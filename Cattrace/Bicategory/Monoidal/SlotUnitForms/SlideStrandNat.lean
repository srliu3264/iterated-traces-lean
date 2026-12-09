import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlideTailNat

/-! # The sink slide is natural in the slid strand (part `SlotUnitForms.SlideStrandNat`)

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G2, 2026-10-26, for the side-B walk blocks of G4's
`gamma1_slot_eq_bridges` in which a letter passes the slot sink `Ca` before it slides over a strand: `g1eBSq27Blk263`,
`g1eBSq30Blk336`, `g1eBSq33Blk514`, `g1eBSq36Blk331`; the brick identifications are the part `BrickSlideNat`). The twin of `SlideTailNat`: there the slides are natural in the *tail* `T` along `e : T ⟶ T'`; here they
are natural in the *slid strand* `z` along `w : z ⟶ z'`: the two instances of each slide satisfy the modification axiom
(`IsModif`) between the square of `w` across the closed word and the pasting of its squares across the letters of the open
word. Each lemma mirrors its tail twin with the event moved from the third to the second tensor factor.

* `splitBoxNatW`, `tensorIdRight_isModif_sqW`: the split box `W ⊗ (U_z ⊗ U_T)` along `u ⊗ (w ⊗ U_T)` and its unit constraint;
* `tlWhisk_isModif_strand`, `tensorLeftComp_isModif_strand`, `tensorLeftComp_inv_isModif_strand`: `w ⊗ −` on a modification
  and the tensorator's naturality in the strand;
* `assocInvNat_isModif_strand`, `assocNat_isModif_strand`, `braidPass_isModif_strand`: the letters `a•`, `a`, `b ⊗ U_T`
  (`IsModif.interchange` of `a•`, `a`, `b` at `(q, idNat w, idNat U_T)`);
* `crossOverTNatW u w T`: the transport of `w` through the crossing `a• ⊙ (b ⊗ U_T) ⊙ a` (letterwise identities, as the
  generated bridges write their `Word.transport`s: G4's `g1eBSq33C445Aux1` is `crossOverTNatW A A* P A*` by `rfl`);
* `unitCross_isModif_strand`, `corePassSplit_isModif_strand`, `sinkSlideUpBlockT_isModif_strand`: the pieces of the block slide;
* `slideOverT_isModif_strand`: **the slide over `z` is natural in `z`**: from `sinkBottomPast F (w ⊗ U_T)` (the sink passes the
  event) to the five-letter transport of `w` pasted with `whiskerNatLeft w (sinkBottomPast F U_T)` (the event passes the slid
  sink). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section Letters

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The square of the split box `W ⊗ (U_z ⊗ U_T)` along the event `u ⊗ (w ⊗ U_T)` on the strand, for a content `W : X ⟶ X'`
whose own square along the event is `q : u ≫ W ≅ W ≫ u'` (`⊗` applied to `(q, idNat w ⊗ U_T)`; the twin of `splitBoxNat`). -/
abbrev splitBoxNatW {X X' : B} {W : X ⟶ X'} {u : X ⟶ X} {u' : X' ⟶ X'} (q : u ≫ W ≅ W ≫ u') {Z Z' : B} (w : Z ⟶ Z')
    (T : B) :
    (u ⊗ₘ (w ⊗ₘ 𝟙 T)) ≫ (W ⊗ₘ (𝟙 Z' ⊗ₘ 𝟙 T)) ≅ (W ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ≫ (u' ⊗ₘ (w ⊗ₘ 𝟙 T)) :=
  postNat (tensorFun B) (Iso.prod q (whiskerNatRight (idNat w) (𝟙 T)))

/-- The unit constraint `S ⊗ (U_z ⊗ U_T) ≅ S ⊗ U_{z⊗T}` is a modification from the split box's square along the strand event to
`whiskerNatRight q (w ⊗ U_T)` (the twin of `tensorIdRight_isModif_sq`). -/
theorem tensorIdRight_isModif_sqW {X X' : B} {S : X ⟶ X'} {u : X ⟶ X} {u' : X' ⟶ X'} (q : u ≫ S ≅ S ≫ u') {Z Z' : B}
    (w : Z ⟶ Z') (T : B) :
    IsModif (splitBoxNatW q w T) (whiskerNatRight q (w ⊗ₘ 𝟙 T)) (tensorIdRight S Z' T).hom (tensorIdRight S Z T).hom := by
  have h := IsModif.map₂ (tensorFun B) ((IsModif.id q).prod (IsModif.mapId (tensorFun B) (w ×ₘ 𝟙 T)))
  rw [idNat_prod] at h
  exact h

/-- `w ⊗ −` carries a modification (`IsModif.map₂` of `⊗` at the identity square of `w`; the twin of `tlWhisk_isModif`). -/
theorem tlWhisk_isModif_strand {Z Z' : B} (w : Z ⟶ Z') {P Q R S : B} {x : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S}
    {y : S ⟶ R} {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ') :
    IsModif (whiskerNatLeft w n) (whiskerNatLeft w n')
      ((tensorFun B).map₂ (𝟙 (𝟙 Z') ×ₘ θ)) ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ')) := by
  rw [whiskerNatLeft_eq_postNat, whiskerNatLeft_eq_postNat]
  exact IsModif.map₂ (tensorFun B) ((IsModif.id (ρ_ w ≪≫ (λ_ w).symm)).prod h)

/-- The tensorator `tensorLeftComp Z s₁ s₂ : (U_Z ⊗ s₁) ⊙ (U_Z ⊗ s₂) ≅ U_Z ⊗ (s₁ ⊙ s₂)` is natural in the strand `Z`: along
`w : Z ⟶ Z'` and squares `m₁`, `m₂` of the 1-cells, its two instances satisfy the modification axiom from
`compNat (whiskerNatLeft w m₁) (whiskerNatLeft w m₂)` to `whiskerNatLeft w (compNat m₁ m₂)` (`IsModif.mapComp` of `⊗` at the
pairs `(idNat w, mᵢ)`, the two unit letters of `w` merged by `λ_` (`IsModif.map₂`); the twin of `tensorLeftComp_isModif`). -/
theorem tensorLeftComp_isModif_strand {Z Z' : B} (w : Z ⟶ Z') {P Q R S T U : B} {x : P ⟶ Q} {s₁' : Q ⟶ R}
    {s₂' : R ⟶ S} {s₁ : P ⟶ T} {c : T ⟶ R} {s₂ : T ⟶ U} {b : U ⟶ S} (m₁ : x ≫ s₁' ≅ s₁ ≫ c) (m₂ : c ≫ s₂' ≅ s₂ ≫ b) :
    IsModif (compNat (whiskerNatLeft w m₁) (whiskerNatLeft w m₂)) (whiskerNatLeft w (compNat m₁ m₂))
      (tensorLeftComp Z' s₁' s₂').hom (tensorLeftComp Z s₁ s₂).hom := by
  have hw : IsModif (compNat (idNat w) (idNat w)) (idNat w) (λ_ (𝟙 Z')).hom (λ_ (𝟙 Z)).hom := by
    unfold IsModif
    simp only [compNat_hom, idNat_hom]
    bicategory
  have h₁ := IsModif.symm (θ := (tensorFun B).mapComp (𝟙 Z' ×ₘ s₁') (𝟙 Z' ×ₘ s₂'))
    (θ' := (tensorFun B).mapComp (𝟙 Z ×ₘ s₁) (𝟙 Z ×ₘ s₂))
    (IsModif.mapComp (tensorFun B)
      (Iso.prod (idNat w) m₁ : (w ×ₘ x) ≫ (𝟙 Z' ×ₘ s₁') ≅ (𝟙 Z ×ₘ s₁) ≫ (w ×ₘ c))
      (Iso.prod (idNat w) m₂ : (w ×ₘ c) ≫ (𝟙 Z' ×ₘ s₂') ≅ (𝟙 Z ×ₘ s₂) ≫ (w ×ₘ b)))
  rw [compNat_prod] at h₁
  have h₂ := IsModif.map₂ (tensorFun B) (hw.prod (IsModif.id (compNat m₁ m₂)))
  exact h₁.comp h₂

/-- `tensorLeftComp_isModif_strand` for the inverse tensorator. -/
theorem tensorLeftComp_inv_isModif_strand {Z Z' : B} (w : Z ⟶ Z') {P Q R S T U : B} {x : P ⟶ Q} {s₁' : Q ⟶ R}
    {s₂' : R ⟶ S} {s₁ : P ⟶ T} {c : T ⟶ R} {s₂ : T ⟶ U} {b : U ⟶ S} (m₁ : x ≫ s₁' ≅ s₁ ≫ c) (m₂ : c ≫ s₂' ≅ s₂ ≫ b) :
    IsModif (whiskerNatLeft w (compNat m₁ m₂)) (compNat (whiskerNatLeft w m₁) (whiskerNatLeft w m₂))
      (tensorLeftComp Z' s₁' s₂').inv (tensorLeftComp Z s₁ s₂).inv :=
  IsModif.symm (θ := tensorLeftComp Z' s₁' s₂') (θ' := tensorLeftComp Z s₁ s₂) (tensorLeftComp_isModif_strand w m₁ m₂)

/-- **The letter `a•_{W,z,T}` is natural in the strand `z`** (`IsModif.interchange` of `a•` at `(q, (idNat w, idNat U_T))`; the
twin of `assocInvNat_isModif_tail`). -/
theorem assocInvNat_isModif_strand {X X' : B} {W : X ⟶ X'} {u : X ⟶ X} {u' : X' ⟶ X'} (q : u ≫ W ≅ W ≫ u')
    {Z Z' : B} (w : Z ⟶ Z') (T : B) :
    IsModif (compNat (splitBoxNatW q w T) (assocInvNat u' w (𝟙 T)))
      (compNat (assocInvNat u w (𝟙 T)) (whiskerNatRight (whiskerNatRight q w) (𝟙 T)))
      (assocInvNat W (𝟙 Z') (𝟙 T)).hom (assocInvNat W (𝟙 Z) (𝟙 T)).hom := by
  have h := IsModif.interchange (assocEquiv B).inv
    (Iso.prod q (Iso.prod (idNat w) (idNat (𝟙 T))) :
      (u ×ₘ (w ×ₘ 𝟙 T)) ≫ (W ×ₘ (𝟙 Z' ×ₘ 𝟙 T)) ≅ (W ×ₘ (𝟙 Z ×ₘ 𝟙 T)) ≫ (u' ×ₘ (w ×ₘ 𝟙 T)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  exact h

/-- **The letter `a_{z,W,T}` is natural in the strand `z`** (`IsModif.interchange` of `a` at `((idNat w, (q, idNat U_T))`; the
twin of `assocNat_isModif_tail`). -/
theorem assocNat_isModif_strand {X X' : B} {W : X ⟶ X'} {u : X ⟶ X} {u' : X' ⟶ X'} (q : u ≫ W ≅ W ≫ u')
    {Z Z' : B} (w : Z ⟶ Z') (T : B) :
    IsModif (compNat (whiskerNatRight (whiskerNatLeft w q) (𝟙 T)) (assocNat w u' (𝟙 T)))
      (compNat (assocNat w u (𝟙 T)) (whiskerNatLeft w (whiskerNatRight q (𝟙 T))))
      (assocNat (𝟙 Z') W (𝟙 T)).hom (assocNat (𝟙 Z) W (𝟙 T)).hom := by
  have h := IsModif.interchange (assocEquiv B).hom
    (Iso.prod (idNat w) (Iso.prod q (idNat (𝟙 T))) :
      (w ×ₘ (u ×ₘ 𝟙 T)) ≫ (𝟙 Z' ×ₘ (W ×ₘ 𝟙 T)) ≅ (𝟙 Z ×ₘ (W ×ₘ 𝟙 T)) ≫ (w ×ₘ (u' ×ₘ 𝟙 T)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  exact h

end Letters

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

open BraidedMonoidalBicategory

/-- The transport of an event `w : z ⟶ z'` on the strand through the crossing `a•_{X,z,T} ⊙ (b_{X,z} ⊗ U_T) ⊙ a_{z,X,T}`, the
letter `X` carrying `u : X ⟶ X` (letterwise identities, as the generated bridges write their `Word.transport`s; the twin of
`crossOverTNat`). -/
abbrev crossOverTNatW {X : B} (u : X ⟶ X) {Z Z' : B} (w : Z ⟶ Z') (T : B) :
    (u ⊗ₘ (w ⊗ₘ 𝟙 T)) ≫ (assocInv X Z' T ≫ (braid X Z' ⊗ₘ 𝟙 T) ≫ assoc Z' X T) ≅
      (assocInv X Z T ≫ (braid X Z ⊗ₘ 𝟙 T) ≫ assoc Z X T) ≫ (w ⊗ₘ (u ⊗ₘ 𝟙 T)) :=
  compNat (assocInvNat u w (𝟙 T)) (compNat (whiskerNatRight (braidNat u w) (𝟙 T)) (assocNat w u (𝟙 T)))

/-- **The letter `b_{X,z} ⊗ U_T` is natural in the strand `z`** (`braidNat_interchange` at `(q, idNat w)`, carried through `⊗` in the
tail factor; the twin of `braidPass_isModif_tail`). -/
theorem braidPass_isModif_strand {X X' : B} {W : X ⟶ X'} {u : X ⟶ X} {u' : X' ⟶ X'} (q : u ≫ W ≅ W ≫ u')
    {Z Z' : B} (w : Z ⟶ Z') (T : B) :
    IsModif (compNat (whiskerNatRight (braidNat u w) (𝟙 T)) (whiskerNatRight (whiskerNatLeft w q) (𝟙 T)))
      (compNat (whiskerNatRight (whiskerNatRight q w) (𝟙 T)) (whiskerNatRight (braidNat u' w) (𝟙 T)))
      (braidPass W Z' T).hom (braidPass W Z T).hom := by
  have hb : IsModif (compNat (braidNat u w) (whiskerNatLeft w q))
      (compNat (whiskerNatRight q w) (braidNat u' w)) (braidNat W (𝟙 Z')).inv (braidNat W (𝟙 Z)).inv :=
    IsModif.symm (θ := braidNat W (𝟙 Z')) (θ' := braidNat W (𝟙 Z)) (braidNat_interchange q (idNat w))
  have ht : IsModif (compNat (idNat (𝟙 T)) (idNat (𝟙 T))) (compNat (idNat (𝟙 T)) (idNat (𝟙 T)))
      (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm).hom (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm).hom := by
    unfold IsModif
    simp only [compNat_hom, idNat_hom, Iso.trans_hom, Iso.symm_hom]
    bicategory
  have hp := IsModif.prod hb ht
  rw [← compNat_prod, ← compNat_prod] at hp
  have h₁ := IsModif.symm (θ := (tensorFun B).mapComp (braid X Z' ×ₘ 𝟙 T) ((𝟙 Z' ⊗ₘ W) ×ₘ 𝟙 T))
    (θ' := (tensorFun B).mapComp (braid X Z ×ₘ 𝟙 T) ((𝟙 Z ⊗ₘ W) ×ₘ 𝟙 T))
    (IsModif.mapComp (tensorFun B)
      (Iso.prod (braidNat u w) (idNat (𝟙 T)) :
        ((u ⊗ₘ w) ×ₘ 𝟙 T) ≫ (braid X Z' ×ₘ 𝟙 T) ≅ (braid X Z ×ₘ 𝟙 T) ≫ ((w ⊗ₘ u) ×ₘ 𝟙 T))
      (Iso.prod (whiskerNatLeft w q) (idNat (𝟙 T)) :
        ((w ⊗ₘ u) ×ₘ 𝟙 T) ≫ ((𝟙 Z' ⊗ₘ W) ×ₘ 𝟙 T) ≅ ((𝟙 Z ⊗ₘ W) ×ₘ 𝟙 T) ≫ ((w ⊗ₘ u') ×ₘ 𝟙 T)))
  have h₂ := IsModif.map₂ (tensorFun B) hp
  have h₃ := IsModif.mapComp (tensorFun B)
    (Iso.prod (whiskerNatRight q w) (idNat (𝟙 T)) :
      ((u ⊗ₘ w) ×ₘ 𝟙 T) ≫ ((W ⊗ₘ 𝟙 Z') ×ₘ 𝟙 T) ≅ ((W ⊗ₘ 𝟙 Z) ×ₘ 𝟙 T) ≫ ((u' ⊗ₘ w) ×ₘ 𝟙 T))
    (Iso.prod (braidNat u' w) (idNat (𝟙 T)) :
      ((u' ⊗ₘ w) ×ₘ 𝟙 T) ≫ (braid X' Z' ×ₘ 𝟙 T) ≅ (braid X' Z ×ₘ 𝟙 T) ≫ ((w ⊗ₘ u') ×ₘ 𝟙 T))
  unfold braidPass
  exact h₁.comp (h₂.comp h₃)

end Braided

end MonoidalBicategory

section Slides

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **`unitCross` is natural in the strand**: along `w : z ⟶ z'`, `unitCross z' T` and `unitCross z T` satisfy the modification
axiom from the naturality of `L` at `w ⊗ U_T` to the transport of `w` through the crossing word followed by the naturality of
`L` at `U_T` under `w ⊗ −` (the twin of `unitCross_isModif_tail`, factor by factor). -/
theorem unitCross_isModif_strand {Z Z' : B} (w : Z ⟶ Z') (T : B) :
    IsModif (lunitNat (w ⊗ₘ 𝟙 T))
      (compNat (crossOverTNatW (𝟙 (unitObj B)) w T) (whiskerNatLeft w (lunitNat (𝟙 T))))
      (unitCross Z' T).hom (unitCross Z T).hom := by
  have hP : IsModif (compNat (assocNat (𝟙 (unitObj B)) w (𝟙 T)) (lunitNat (w ⊗ₘ 𝟙 T)))
      (compNat (whiskerNatRight (braidNat (𝟙 (unitObj B)) w) (𝟙 T))
        (compNat (assocNat w (𝟙 (unitObj B)) (𝟙 T)) (whiskerNatLeft w (lunitNat (𝟙 T)))))
      ((leftTwoUnitor Z' T).symm ≪≫ trWhisk (braidUnitUIso Z').symm T ≪≫
        (tensorRightComp (braid (unitObj B) Z') (runit Z') T).symm ≪≫
        whiskerLeftIso (braid (unitObj B) Z' ⊗ₘ 𝟙 T) (middleTwoUnitor Z' T)).hom
      ((leftTwoUnitor Z T).symm ≪≫ trWhisk (braidUnitUIso Z).symm T ≪≫
        (tensorRightComp (braid (unitObj B) Z) (runit Z) T).symm ≪≫
        whiskerLeftIso (braid (unitObj B) Z ⊗ₘ 𝟙 T) (middleTwoUnitor Z T)).hom := by
    have i1 : IsModif (leftTwoUnitorTgtNat w (𝟙 T)) (leftTwoUnitorSrcNat w (𝟙 T))
        (leftTwoUnitor Z' T).inv (leftTwoUnitor Z T).inv := (leftTwoUnitor_isModif w (𝟙 T)).symm
    have i2 := whiskerNatRight_isModif (IsModif.symm (θ := braidUnitUIso Z') (θ' := braidUnitUIso Z)
      (braidUnitUIso_isModif w)) (𝟙 T)
    have i3 := (tensorRightComp_whiskerNatRight_isModif (braidNat (𝟙 (unitObj B)) w) (runitNat w) (𝟙 T)).symm
    have i4 := IsModif.whiskerLeft (whiskerNatRight (braidNat (𝟙 (unitObj B)) w) (𝟙 T))
      (middleTwoUnitor_isModif w (𝟙 T))
    exact i1.comp (i2.comp (i3.comp i4))
  unfold unitCross
  refine IsModif.trans (IsModif.leftUnitor_inv _) ?_
  refine IsModif.bicategoricalIsoComp
    (IsModif.whiskerRight (IsModif.symm (θ := assocCounit (unitObj B) Z' T) (θ' := assocCounit (unitObj B) Z T)
      (assocCounit_isModif (𝟙 (unitObj B)) w (𝟙 T))) (lunitNat (w ⊗ₘ 𝟙 T))) ?_
    (IsModif.bicategoricalIsoComp (IsModif.whiskerLeft (assocInvNat (𝟙 (unitObj B)) w (𝟙 T)) hP) ?_
      (IsModif.id _))
  all_goals
    unfold IsModif
    simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

/-- **`corePassSplit` is natural in the strand** (the three letters' cubes `assocInvNat_isModif_strand`,
`braidPass_isModif_strand`, `assocNat_isModif_strand`, pasted by `IsModif.squarePaste_tail`; the twin of
`corePassSplit_isModif_tail`). -/
theorem corePassSplit_isModif_strand {X X' : B} {W : X ⟶ X'} {u : X ⟶ X} {u' : X' ⟶ X'} (q : u ≫ W ≅ W ≫ u')
    {Z Z' : B} (w : Z ⟶ Z') (T : B) :
    IsModif (compNat (crossOverTNatW u w T) (whiskerNatLeft w (whiskerNatRight q (𝟙 T))))
      (compNat (splitBoxNatW q w T) (crossOverTNatW u' w T))
      (corePassSplit W Z' T).hom (corePassSplit W Z T).hom := by
  unfold corePassSplit
  exact IsModif.squarePaste_tail
    (IsModif.symm (θ := assocInvNat W (𝟙 Z') (𝟙 T)) (θ' := assocInvNat W (𝟙 Z) (𝟙 T))
      (assocInvNat_isModif_strand q w T))
    (IsModif.squarePaste_tail (braidPass_isModif_strand q w T)
      (IsModif.symm (θ := assocNat (𝟙 Z') W (𝟙 T)) (θ' := assocNat (𝟙 Z) W (𝟙 T)) (assocNat_isModif_strand q w T)))

/-- **The block slide is natural in the strand**: for a sink `F : Y ⟶ I` whose square along the event is
`q : u ≫ F ≅ F ≫ U_I` and the event `w` on the strand, `sinkSlideUpBlockT F Z' T` and `sinkSlideUpBlockT F Z T` satisfy the
modification axiom from the carry of `w ⊗ U_T` past the sink to the transport of `w` through the crossing pasted with the
carry past the open sink under `w ⊗ −` (the twin of `sinkSlideUpBlockT_isModif_tail`). -/
theorem sinkSlideUpBlockT_isModif_strand {Y : B} (F : Y ⟶ unitObj B) {u : Y ⟶ Y} (q : u ≫ F ≅ F ≫ 𝟙 (unitObj B))
    {Z Z' : B} (w : Z ⟶ Z') (T : B) :
    IsModif (compNat (whiskerNatRight q (w ⊗ₘ 𝟙 T)) (lunitNat (w ⊗ₘ 𝟙 T)))
      (compNat (crossOverTNatW u w T) (whiskerNatLeft w (compNat (whiskerNatRight q (𝟙 T)) (lunitNat (𝟙 T)))))
      (sinkSlideUpBlockT F Z' T).hom (sinkSlideUpBlockT F Z T).hom := by
  rw [sinkSlideUpBlockT_eq_core F Z' T, sinkSlideUpBlockT_eq_core F Z T]
  have s1 := IsModif.whiskerRight (IsModif.symm (θ := tensorIdRight F Z' T) (θ' := tensorIdRight F Z T)
    (tensorIdRight_isModif_sqW q w T)) (lunitNat (w ⊗ₘ 𝟙 T))
  have s2 := IsModif.whiskerLeft (splitBoxNatW q w T) (unitCross_isModif_strand w T)
  have s3 := IsModif.associator_inv (splitBoxNatW q w T) (crossOverTNatW (𝟙 (unitObj B)) w T)
    (whiskerNatLeft w (lunitNat (𝟙 T)))
  have s4 := IsModif.whiskerRight (IsModif.symm (θ := corePassSplit F Z' T) (θ' := corePassSplit F Z T)
    (corePassSplit_isModif_strand q w T)) (whiskerNatLeft w (lunitNat (𝟙 T)))
  have s5 := IsModif.associator (crossOverTNatW u w T) (whiskerNatLeft w (whiskerNatRight q (𝟙 T)))
    (whiskerNatLeft w (lunitNat (𝟙 T)))
  have s6 := IsModif.whiskerLeft (crossOverTNatW u w T)
    (tensorLeftComp_isModif_strand w (whiskerNatRight q (𝟙 T)) (lunitNat (𝟙 T)))
  exact s1.comp (s2.comp (s3.comp (s4.comp (s5.comp s6))))

/-- **The slide over `z` is natural in `z`**, in the shape of the generated side-B bridges: along `w : z ⟶ z'`, the slides
`slideOverT F Z' T` and `slideOverT F Z T` satisfy the modification axiom from the carry `sinkBottomPast F (w ⊗ U_T)` of the
event past the closed sink to the transport of `w` through the five letters of the crossing word (letterwise identities)
pasted with the carry `whiskerNatLeft w (sinkBottomPast F U_T)` of the event past the open sink (the twin of
`slideOverT_isModif_tail`). -/
theorem slideOverT_isModif_strand {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {Z Z' : B} (w : Z ⟶ Z') (T : B) :
    IsModif (sinkBottomPast F (w ⊗ₘ 𝟙 T))
      (compNat
        (compNat
          (compNat (compNat (assocInvNat (𝟙 y₁) (𝟙 y₂) (w ⊗ₘ 𝟙 T)) (assocInvNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) w (𝟙 T)))
            (whiskerNatRight (braidNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) w) (𝟙 T)))
          (compNat (assocNat w (𝟙 y₁ ⊗ₘ 𝟙 y₂) (𝟙 T)) (whiskerNatLeft w (assocNat (𝟙 y₁) (𝟙 y₂) (𝟙 T)))))
        (whiskerNatLeft w (sinkBottomPast F (𝟙 T))))
      (slideOverT F Z' T).hom (slideOverT F Z T).hom := by
  rw [sinkBottomPast_eq_letter F (w ⊗ₘ 𝟙 T), sinkBottomPast_eq_letter F (𝟙 T)]
  unfold slideOverT
  rw [sinkSlideUpT_eq_block F Z' T, sinkSlideUpT_eq_block F Z T]
  have hS := (IsModif.whiskerLeft (assocInvNat (𝟙 y₁) (𝟙 y₂) (w ⊗ₘ 𝟙 T))
      (sinkSlideUpBlockT_isModif_strand F (sinkBoxSq F) w T)).comp
    (IsModif.associator_inv (assocInvNat (𝟙 y₁) (𝟙 y₂) (w ⊗ₘ 𝟙 T)) (crossOverTNatW (𝟙 y₁ ⊗ₘ 𝟙 y₂) w T)
      (whiskerNatLeft w (compNat (whiskerNatRight (sinkBoxSq F) (𝟙 T)) (lunitNat (𝟙 T)))))
  have hT := (IsModif.leftUnitor_inv (compNat (whiskerNatRight (sinkBoxSq F) (𝟙 T)) (lunitNat (𝟙 T)))).comp
    ((IsModif.whiskerRight (assocUnit_isModif (𝟙 y₁) (𝟙 y₂) (𝟙 T))
      (compNat (whiskerNatRight (sinkBoxSq F) (𝟙 T)) (lunitNat (𝟙 T)))).comp
      (IsModif.associator (assocNat (𝟙 y₁) (𝟙 y₂) (𝟙 T)) (assocInvNat (𝟙 y₁) (𝟙 y₂) (𝟙 T))
        (compNat (whiskerNatRight (sinkBoxSq F) (𝟙 T)) (lunitNat (𝟙 T)))))
  have hL := (tlWhisk_isModif_strand w hT).comp (tensorLeftComp_inv_isModif_strand w (assocNat (𝟙 y₁) (𝟙 y₂) (𝟙 T))
    (compNat (assocInvNat (𝟙 y₁) (𝟙 y₂) (𝟙 T)) (compNat (whiskerNatRight (sinkBoxSq F) (𝟙 T)) (lunitNat (𝟙 T)))))
  refine IsModif.bicategoricalIsoComp hS ?_
    (IsModif.bicategoricalIsoComp
      (IsModif.whiskerLeft (compNat (assocInvNat (𝟙 y₁) (𝟙 y₂) (w ⊗ₘ 𝟙 T)) (crossOverTNatW (𝟙 y₁ ⊗ₘ 𝟙 y₂) w T)) hL) ?_
      (IsModif.id _))
  all_goals
    unfold IsModif
    simp only [crossOverTNatW, compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

end Slides

end Cattrace
