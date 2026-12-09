import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# Hand-stage helpers (HandStage v1): letter splits, unit splits, pasting corrections

The hand stage of the straightening core compares a *joint* pseudonaturality cell (a box on one strand and a box on
another strand carried together through a word) with the engine's *sequential* transports (`Word.transport` of each box
in turn). Three kinds of generic lemmas reduce the one to the other.

* **Letter splits.** `braidNat_split cs ct`, `assocNat_split cs ct cr`, `assocInvNat_split cs ct cr`: the pseudonaturality
  cell of a letter (`b`, `a`, `a•`) at 1-cells `P`, `T`, `R` on its strands, each given with a splitting `c : P ≅ p₁ ≫ p₂`
  into two events, is the pasting (`squarePaste`) of the cells at the first events and at the second events, through the
  tensorators of `⊗` built from the splittings. They are the composition axioms of the letters (`braidNat_comp`,
  `assocNat_comp`, `assocInvNat_comp`) read through their naturality in 2-cells; `transport_comp_braid` etc. of
  `SlotRemovalSteps` are the instances at `Obj.homComp`. Chained by `squarePaste_hcomp`, they write the joint cell of a
  composite word as `whiskerRightIso c_src w ≪≫ squarePaste (transport f) (transport g) ≪≫ whiskerLeftIso w c_tgt.symm`.
* **Unit splits.** `lunit_inv_mapId_split`, `runit_inv_mapId_split`: `l⁻¹` (resp. `r⁻¹`) on a tensor followed by the
  engine's unit fixes `ι⁻¹ ; (U ⊗ κ)` is `⊗` applied to the strand-wise unit splittings followed by the tensorator
  (`map₂_left_unitor`, `map₂_whisker_right` of `⊗`, and their mirrors). `blockUnitMerge_symm_fix`,
  `unitBlockMerge_symm_fix`: a dictionary's split of a block (`blockUnitMerge`, `unitBlockMerge`) followed by a unit fix on
  the idle strand is `⊗` applied to the strand-wise splittings followed by the tensorator. Together they identify the
  tensorators `c_src`, `c_tgt` of the letter splits with the dictionaries' merges followed by the engine's `mapId` fixes.
* **Pasting corrections.** `squarePaste_whiskerRight_fst`, `squarePaste_whiskerLeft_snd`: a correction on the first
  event before its square, or on the second event after its square, comes out of the pasting to the front (resp. the
  back); one `whisker_exchange` each. They move the unit fixes from the ends of the joint cell to the positions where the
  engine's steps carry them.

First use: `hsGen_braidNatTensorBoxes` (G4's hand-stage family (B), lemma (4)). No sorry; no `rebr`.
-/

universe u v w

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- `b_{(P,T)}` at split strands `P ≅ p₁ ⊙ p₂`, `T ≅ t₁ ⊙ t₂`: the pasting of `b_{(p₁,t₁)}`, `b_{(p₂,t₂)}` through the
tensorators (`braidNat_comp` at the pieces, `braidNat_natural` at the splittings). -/
theorem braidNat_split {X X' X'' Y Y' Y'' : B} {P : X ⟶ X''} {p₁ : X ⟶ X'} {p₂ : X' ⟶ X''} {T : Y ⟶ Y''} {t₁ : Y ⟶ Y'}
    {t₂ : Y' ⟶ Y''} (cs : P ≅ p₁ ≫ p₂) (ct : T ≅ t₁ ≫ t₂) :
    braidNat P T =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod cs ct) ≪≫ (tensorFun B).mapComp (p₁ ×ₘ t₁) (p₂ ×ₘ t₂))
          (braid X'' Y'') ≪≫
        squarePaste (braidNat p₁ t₁) (braidNat p₂ t₂) ≪≫
        whiskerLeftIso (braid X Y)
          ((tensorFun B).map₂Iso (Iso.prod ct cs) ≪≫ (tensorFun B).mapComp (t₁ ×ₘ p₁) (t₂ ×ₘ p₂)).symm := by
  have hn := braidNat_natural cs.hom ct.hom
  rw [braidNat_comp] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hn
  rw [← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom] at hn
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [← cancel_mono (braid _ _ ◁ ((tensorFun B).map₂Iso (Iso.prod ct cs)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact hn.symm

end Braided

section Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `a•_{(P,T,R)}` at split strands: the pasting of `a•_{(p₁,t₁,r₁)}`, `a•_{(p₂,t₂,r₂)}` through the nested tensorators
(`assocInvNat_comp`, `assocInvNat_natural`). -/
theorem assocInvNat_split {X X' X'' Y Y' Y'' Z Z' Z'' : B} {P : X ⟶ X''} {p₁ : X ⟶ X'} {p₂ : X' ⟶ X''}
    {T : Y ⟶ Y''} {t₁ : Y ⟶ Y'} {t₂ : Y' ⟶ Y''} {R : Z ⟶ Z''} {r₁ : Z ⟶ Z'} {r₂ : Z' ⟶ Z''}
    (cs : P ≅ p₁ ≫ p₂) (ct : T ≅ t₁ ≫ t₂) (cr : R ≅ r₁ ≫ r₂) :
    assocInvNat P T R =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod cs ((tensorFun B).map₂Iso (Iso.prod ct cr) ≪≫
            (tensorFun B).mapComp (t₁ ×ₘ r₁) (t₂ ×ₘ r₂))) ≪≫
          (tensorFun B).mapComp (p₁ ×ₘ (t₁ ⊗ₘ r₁)) (p₂ ×ₘ (t₂ ⊗ₘ r₂))) (assocInv X'' Y'' Z'') ≪≫
        squarePaste (assocInvNat p₁ t₁ r₁) (assocInvNat p₂ t₂ r₂) ≪≫
        whiskerLeftIso (assocInv X Y Z)
          ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod cs ct) ≪≫
            (tensorFun B).mapComp (p₁ ×ₘ t₁) (p₂ ×ₘ t₂)) cr) ≪≫
          (tensorFun B).mapComp ((p₁ ⊗ₘ t₁) ×ₘ r₁) ((p₂ ⊗ₘ t₂) ×ₘ r₂)).symm := by
  have hn := assocInvNat_natural cs.hom ct.hom cr.hom
  rw [assocInvNat_comp] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hn
  rw [← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom,
    ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom] at hn
  rw [map₂Iso_prod_trans_left, map₂Iso_prod_trans_right]
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [← cancel_mono (assocInv _ _ _ ◁ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod cs ct))
    cr)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  simp only [Iso.trans_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc] at hn
  exact hn.symm

/-- `a_{(P,T,R)}` at split strands: the pasting of `a_{(p₁,t₁,r₁)}`, `a_{(p₂,t₂,r₂)}` through the nested tensorators
(`assocNat_comp`, `assocNat_natural`). -/
theorem assocNat_split {X X' X'' Y Y' Y'' Z Z' Z'' : B} {P : X ⟶ X''} {p₁ : X ⟶ X'} {p₂ : X' ⟶ X''}
    {T : Y ⟶ Y''} {t₁ : Y ⟶ Y'} {t₂ : Y' ⟶ Y''} {R : Z ⟶ Z''} {r₁ : Z ⟶ Z'} {r₂ : Z' ⟶ Z''}
    (cs : P ≅ p₁ ≫ p₂) (ct : T ≅ t₁ ≫ t₂) (cr : R ≅ r₁ ≫ r₂) :
    assocNat P T R =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod cs ct) ≪≫
            (tensorFun B).mapComp (p₁ ×ₘ t₁) (p₂ ×ₘ t₂)) cr) ≪≫
          (tensorFun B).mapComp ((p₁ ⊗ₘ t₁) ×ₘ r₁) ((p₂ ⊗ₘ t₂) ×ₘ r₂)) (assoc X'' Y'' Z'') ≪≫
        squarePaste (assocNat p₁ t₁ r₁) (assocNat p₂ t₂ r₂) ≪≫
        whiskerLeftIso (assoc X Y Z)
          ((tensorFun B).map₂Iso (Iso.prod cs ((tensorFun B).map₂Iso (Iso.prod ct cr) ≪≫
            (tensorFun B).mapComp (t₁ ×ₘ r₁) (t₂ ×ₘ r₂))) ≪≫
          (tensorFun B).mapComp (p₁ ×ₘ (t₁ ⊗ₘ r₁)) (p₂ ×ₘ (t₂ ⊗ₘ r₂))).symm := by
  have hn := assocNat_natural cs.hom ct.hom cr.hom
  rw [assocNat_comp] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hn
  rw [← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom,
    ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom] at hn
  rw [map₂Iso_prod_trans_left, map₂Iso_prod_trans_right]
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [← cancel_mono (assoc _ _ _ ◁ ((tensorFun B).map₂Iso (Iso.prod cs
    ((tensorFun B).map₂Iso (Iso.prod ct cr)))).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  simp only [Iso.trans_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc] at hn
  exact hn.symm

end Monoidal

end BraidedMonoidalBicategory


namespace MonoidalBicategory

section SquarePasteCorrections

variable {B : Type u} [Bicategory.{w, v} B]

/-- A correction `c : a₀ ≅ a` on the first event before its square comes out of the pasting, whiskered to the front. -/
theorem squarePaste_whiskerRight_fst {X X' X'' Y Y' Y'' : B} {a₀ a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (c : a₀ ≅ a) (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (whiskerRightIso c w' ≪≫ σ) τ = whiskerRightIso (whiskerRightIso c b) w'' ≪≫ squarePaste σ τ := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc]

/-- A correction `d : b' ≅ b''` on the second event after its square comes out of the pasting, whiskered to the back. -/
theorem squarePaste_whiskerLeft_snd {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' b'' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') (d : b' ≅ b'') :
    squarePaste σ (τ ≪≫ whiskerLeftIso w' d) = squarePaste σ τ ≪≫ whiskerLeftIso w (whiskerLeftIso a' d) := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

end SquarePasteCorrections

section UnitSplits

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `l⁻¹` on a tensor followed by the unit fixes `ι⁻¹ ; (U_Y ⊗ κ)` is `⊗` applied to the strand-wise unit splittings
followed by the tensorator (`map₂_left_unitor`, `map₂_whisker_right` of `⊗`). -/
theorem lunit_inv_mapId_split {Y Y' Z Z' : B} (y : Y ⟶ Y') (z : Z ⟶ Z') {i : Z ⟶ Z} (κ : 𝟙 Z ≅ i) :
    (λ_ (y ⊗ₘ z)).symm ≪≫ whiskerRightIso (((tensorFun B).mapId (Y, Z)).symm ≪≫ tlWhisk Y κ) (y ⊗ₘ z) =
      (tensorFun B).map₂Iso (Iso.prod (λ_ y).symm ((λ_ z).symm ≪≫ whiskerRightIso κ z)) ≪≫
        (tensorFun B).mapComp (𝟙 Y ×ₘ i) (y ×ₘ z) := by
  have hu := (tensorFun B).map₂_left_unitor (y ×ₘ z)
  have hu' : (λ_ (y ⊗ₘ z)).inv ≫ ((tensorFun B).mapId (Y, Z)).inv ▷ (y ⊗ₘ z) =
      (tensorFun B).map₂ (λ_ (y ×ₘ z)).inv ≫ ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 Z) (y ×ₘ z)).hom := by
    rw [← cancel_epi ((tensorFun B).map₂ (λ_ (y ×ₘ z)).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id,
      PrelaxFunctor.map₂_id, Category.id_comp, hu]
    simp
  have hw := (tensorFun B).map₂_whisker_right (𝟙 (𝟙 Y) ×ₘ κ.hom : (𝟙 Y ×ₘ 𝟙 Z) ⟶ (𝟙 Y ×ₘ i)) (y ×ₘ z)
  have hw' : ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 Z) (y ×ₘ z)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ κ.hom) ▷ (y ⊗ₘ z) =
      (tensorFun B).map₂ ((𝟙 (𝟙 Y) ×ₘ κ.hom) ▷ (y ×ₘ z)) ≫ ((tensorFun B).mapComp (𝟙 Y ×ₘ i) (y ×ₘ z)).hom := by
    rw [hw]; simp
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, comp_whiskerRight]
  rw [← Category.assoc, hu', Category.assoc, hw', ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- The mirror: `r⁻¹` on a tensor followed by the unit fixes `ι⁻¹ ; (U_{Y'} ⊗ κ)` (`map₂_right_unitor`,
`map₂_whisker_left`). -/
theorem runit_inv_mapId_split {Y Y' Z Z' : B} (y : Y ⟶ Y') (z : Z ⟶ Z') {i : Z' ⟶ Z'} (κ : 𝟙 Z' ≅ i) :
    (ρ_ (y ⊗ₘ z)).symm ≪≫ whiskerLeftIso (y ⊗ₘ z) (((tensorFun B).mapId (Y', Z')).symm ≪≫ tlWhisk Y' κ) =
      (tensorFun B).map₂Iso (Iso.prod (ρ_ y).symm ((ρ_ z).symm ≪≫ whiskerLeftIso z κ)) ≪≫
        (tensorFun B).mapComp (y ×ₘ z) (𝟙 Y' ×ₘ i) := by
  have hu := (tensorFun B).map₂_right_unitor (y ×ₘ z)
  have hu' : (ρ_ (y ⊗ₘ z)).inv ≫ (y ⊗ₘ z) ◁ ((tensorFun B).mapId (Y', Z')).inv =
      (tensorFun B).map₂ (ρ_ (y ×ₘ z)).inv ≫ ((tensorFun B).mapComp (y ×ₘ z) (𝟙 Y' ×ₘ 𝟙 Z')).hom := by
    rw [← cancel_epi ((tensorFun B).map₂ (ρ_ (y ×ₘ z)).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id,
      PrelaxFunctor.map₂_id, Category.id_comp, hu]
    simp
  have hw := (tensorFun B).map₂_whisker_left (y ×ₘ z) (𝟙 (𝟙 Y') ×ₘ κ.hom : (𝟙 Y' ×ₘ 𝟙 Z') ⟶ (𝟙 Y' ×ₘ i))
  have hw' : ((tensorFun B).mapComp (y ×ₘ z) (𝟙 Y' ×ₘ 𝟙 Z')).hom ≫ (y ⊗ₘ z) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ κ.hom) =
      (tensorFun B).map₂ ((y ×ₘ z) ◁ (𝟙 (𝟙 Y') ×ₘ κ.hom)) ≫ ((tensorFun B).mapComp (y ×ₘ z) (𝟙 Y' ×ₘ i)).hom := by
    rw [hw]; simp
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, whiskerLeft_comp]
  rw [← Category.assoc, hu', Category.assoc, hw', ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- The split `blockUnitMerge f y` of a block, followed by a unit fix `θ : U_Y ≅ m` on the idle strand of the first
event, is `⊗` applied to the strand-wise splittings `(r⁻¹_f, l⁻¹_y ; θ ▷ y)` followed by the tensorator. -/
theorem blockUnitMerge_symm_fix {X X' Y Y' : B} (f : X ⟶ X') (y : Y ⟶ Y') {m : Y ⟶ Y} (θ : 𝟙 Y ≅ m) :
    (blockUnitMerge f y).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) θ)) (𝟙 X' ⊗ₘ y) =
      (tensorFun B).map₂Iso (Iso.prod (ρ_ f).symm ((λ_ y).symm ≪≫ whiskerRightIso θ y)) ≪≫
        (tensorFun B).mapComp (f ×ₘ m) (𝟙 X' ×ₘ y) := by
  have hw := (tensorFun B).map₂_whisker_right (𝟙 f ×ₘ θ.hom : (f ×ₘ 𝟙 Y) ⟶ (f ×ₘ m)) (𝟙 X' ×ₘ y)
  have hw' : ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ y)).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ θ.hom) ▷ (𝟙 X' ⊗ₘ y) =
      (tensorFun B).map₂ ((𝟙 f ×ₘ θ.hom) ▷ (𝟙 X' ×ₘ y)) ≫ ((tensorFun B).mapComp (f ×ₘ m) (𝟙 X' ×ₘ y)).hom := by
    rw [hw]; simp
  ext
  simp only [blockUnitMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
  rw [hw', ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- The mirror: the split `unitBlockMerge g y` followed by a unit fix `θ : U_{Y'} ≅ m` on the idle strand of the
second event. -/
theorem unitBlockMerge_symm_fix {X X' Y Y' : B} (g : X ⟶ X') (y : Y ⟶ Y') {m : Y' ⟶ Y'} (θ : 𝟙 Y' ≅ m) :
    (unitBlockMerge g y).symm ≪≫ whiskerLeftIso (𝟙 X ⊗ₘ y) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) θ)) =
      (tensorFun B).map₂Iso (Iso.prod (λ_ g).symm ((ρ_ y).symm ≪≫ whiskerLeftIso y θ)) ≪≫
        (tensorFun B).mapComp (𝟙 X ×ₘ y) (g ×ₘ m) := by
  have hw := (tensorFun B).map₂_whisker_left (𝟙 X ×ₘ y) (𝟙 g ×ₘ θ.hom : (g ×ₘ 𝟙 Y') ⟶ (g ×ₘ m))
  have hw' : ((tensorFun B).mapComp (𝟙 X ×ₘ y) (g ×ₘ 𝟙 Y')).hom ≫ (𝟙 X ⊗ₘ y) ◁ (tensorFun B).map₂ (𝟙 g ×ₘ θ.hom) =
      (tensorFun B).map₂ ((𝟙 X ×ₘ y) ◁ (𝟙 g ×ₘ θ.hom)) ≫ ((tensorFun B).mapComp (𝟙 X ×ₘ y) (g ×ₘ m)).hom := by
    rw [hw]; simp
  ext
  simp only [unitBlockMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
  rw [hw', ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

end UnitSplits

end MonoidalBicategory

end Cattrace
