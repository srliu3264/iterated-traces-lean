import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperTriangle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest

/-! # The naturality of the side-B sink brick in its bundle strand (G3 scratch for the part `SlotUnitForms.BrickNat`,
sink side; a1c63)

The side-B sink brick `sinkAcrossZ` (G4's `g1eBSinkZAcross1-2`, carrying `C*_7` back across a crossing whose bundle is `Z`)
is set by the walk blocks of steps 27 and 29 against a box `P` on the first strand of `Z`. This file states the brick for a
generic sink `F : y₁ ⊗ y₂ ⟶ I` (the twins `sinkAtF`, `sinkNestF`, `sinkNestInvF`, `sinkNestCounitF`, `sinkAcrossZ1F`,
`sinkAcrossZ7F`, `sinkAcrossZF` of the `TwoDualizableData` definitions, same bodies, so that G4's `sinkAcrossZ d … =
sinkAcrossZF d.coevDual …` by `rfl`) and proves that it is a modification in the bundle strand
(`sinkAcrossZ_isModif_strand`): for a 1-cell `g : Z ⟶ Z₂` on the bundle and the transports `nE`, `nE'` of the nesting words
along it, the brick's two instances satisfy the modification axiom between the `Word.transport`-shaped pastings of the
letter transports of its two words. Factor by factor in the `IsModif` calculus, with the new pieces
`IsModif.compNatPaste` (modifications of letter-adjacent squares paste), `IsModif.postNatSq` (a pseudofunctor carries such
a modification), `sinkRegroup_isModif_strand` (the sink regrouping is natural in the regrouped strand, along `g ⊗ k`), and
the unit-constraint conjugations `pentRev_isModif_strand`, `leftTwoUnitorAssocInv_isModif_strand`. -/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory

section Generic

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- **Modifications paste along a shared letter**: for squares `n : x ≫ s ≅ t ≫ y`, `m : y ≫ s' ≅ t' ≫ y'` (the letters
`x`, `y`, `y'` and the words `s`, `t`, `s'`, `t'`) and the transports `ex`, `es`, `et`, `ey`, `es'`, `et'`, `ey'` of the
seven 1-cells along an event `e`, if `n` and `m` are modifications between the transports of their composite words
(`compNat ex es` to `compNat et ey`, `compNat ey es'` to `compNat et' ey'`), so is `compNat n m` (the associators and
whiskerings of `IsModif`). -/
theorem IsModif.compNatPaste {P Q R S T U P₂ Q₂ R₂ S₂ T₂ U₂ : C} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ T} {y : T ⟶ R}
    {s' : R ⟶ S} {t' : T ⟶ U} {y' : U ⟶ S} {x₂ : P₂ ⟶ Q₂} {s₂ : Q₂ ⟶ R₂} {t₂ : P₂ ⟶ T₂} {y₂ : T₂ ⟶ R₂}
    {s₂' : R₂ ⟶ S₂} {t₂' : T₂ ⟶ U₂} {y₂' : U₂ ⟶ S₂}
    {n : x ≫ s ≅ t ≫ y} {m : y ≫ s' ≅ t' ≫ y'} {n₂ : x₂ ≫ s₂ ≅ t₂ ≫ y₂} {m₂ : y₂ ≫ s₂' ≅ t₂' ≫ y₂'}
    {e : P ⟶ P₂} {eQ : Q ⟶ Q₂} {eR : R ⟶ R₂} {eS : S ⟶ S₂} {eT : T ⟶ T₂} {eU : U ⟶ U₂}
    {ex : e ≫ x₂ ≅ x ≫ eQ} {es : eQ ≫ s₂ ≅ s ≫ eR} {et : e ≫ t₂ ≅ t ≫ eT} {ey : eT ≫ y₂ ≅ y ≫ eR}
    {es' : eR ≫ s₂' ≅ s' ≫ eS} {et' : eT ≫ t₂' ≅ t' ≫ eU} {ey' : eU ≫ y₂' ≅ y' ≫ eS}
    (hn : IsModif (compNat ex es) (compNat et ey) n₂.hom n.hom)
    (hm : IsModif (compNat ey es') (compNat et' ey') m₂.hom m.hom) :
    IsModif (compNat ex (compNat es es')) (compNat (compNat et et') ey') (compNat n₂ m₂).hom (compNat n m).hom :=
  (IsModif.associator_inv ex es es').comp ((hn.whiskerRight es').comp ((IsModif.associator et ey es').comp
    ((hm.whiskerLeft et).comp (IsModif.associator_inv et et' ey'))))

/-- A pseudofunctor `H` carries a modification between pastings of two squares to one between the pastings of the carried
squares, the 2-cells being the carried squares `postNat H θ` (with their composition constraints). -/
theorem IsModif.postNatSq (H : C ⥤ᵖ D) {P Q R R' S T T' U : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T}
    {y₁ : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S} {s₁' : Q ⟶ R'} {s₂' : R' ⟶ S} {t₁' : P ⟶ T'} {y₁' : T' ⟶ R'} {t₂' : T' ⟶ U}
    {n₁ : x ≫ s₁ ≅ t₁ ≫ y₁} {n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y} {n₁' : x ≫ s₁' ≅ t₁' ≫ y₁'} {n₂' : y₁' ≫ s₂' ≅ t₂' ≫ y}
    {θ : s₁ ≫ s₂ ≅ s₁' ≫ s₂'} {θ' : t₁ ≫ t₂ ≅ t₁' ≫ t₂'}
    (h : IsModif (compNat n₁ n₂) (compNat n₁' n₂') θ.hom θ'.hom) :
    IsModif (compNat (postNat H n₁) (postNat H n₂)) (compNat (postNat H n₁') (postNat H n₂'))
      (postNat H θ).hom (postNat H θ').hom :=
  (IsModif.symm (θ := H.mapComp s₁ s₂) (θ' := H.mapComp t₁ t₂) (IsModif.mapComp H n₁ n₂)).comp
    ((IsModif.map₂ H h).comp (IsModif.mapComp H n₁' n₂'))

end Generic

namespace MonoidalBicategory

section Mono

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `U_X ⊗ −` carries a modification (`IsModif.map₂` of `⊗` at the identity square of `U_X`). -/
theorem tlWhisk_isModif (X : B) {P Q R S : B} {x : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S} {y : S ⟶ R}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ') :
    IsModif (whiskerNatLeft (𝟙 X) n) (whiskerNatLeft (𝟙 X) n')
      ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ)) ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ')) := by
  rw [whiskerNatLeft_eq_postNat, whiskerNatLeft_eq_postNat]
  exact IsModif.map₂ (tensorFun B) ((IsModif.id (ρ_ (𝟙 X) ≪≫ (λ_ (𝟙 X)).symm)).prod h)

/-- `whiskerNatRight` of a square whose exit is rewritten by `φ`: the rewriting passes through `⊗` as `φ ⊗ U_k`
(the right twin of `whiskerNatLeft_whiskerLeftIso`). -/
theorem whiskerNatRight_whiskerLeftIso {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y y' : Y ⟶ Y'}
    (n : x ≫ s' ≅ s ≫ y) (φ : y ≅ y') {D D' : B} (k : D ⟶ D') :
    whiskerNatRight (n ≪≫ whiskerLeftIso s φ) k =
      whiskerNatRight n k ≪≫ whiskerLeftIso (s ⊗ₘ 𝟙 D) ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl k))) := by
  rw [whiskerNatRight_eq_postNat, whiskerNatRight_eq_postNat, postNat_whiskerLeft]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom,
      CategoryTheory.prod_comp_fst, CategoryTheory.prod_comp_snd]
    simp

/-- The naturality of `a•` at `(U_{y₁} ⊗ U_{y₂}, g, k)` closed by the unit constraint `ι_{y₁,y₂}` on the way out is that at
`(U_{y₁⊗y₂}, g, k)` opened by `ι_{y₁,y₂} ⊗ U_{g⊗k}` on the way in (`assocInvNat_natural` at `(ι, 1, 1)`; the strand twin
of `assocInvNat_tensorIdLeft`). -/
theorem assocInvNat_tensorIdLeft_strand (y₁ y₂ : B) {r r₂ T T₂ : B} (g : r ⟶ r₂) (k : T ⟶ T₂) :
    assocInvNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) g k ≪≫ whiskerLeftIso (assocInv (y₁ ⊗ y₂) r T)
        ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft y₁ y₂ g) (Iso.refl k))) =
      whiskerRightIso (tensorIdLeft y₁ y₂ (g ⊗ₘ k)) (assocInv (y₁ ⊗ y₂) r₂ T₂) ≪≫ assocInvNat (𝟙 (y₁ ⊗ y₂)) g k := by
  have h := assocInvNat_natural ((tensorFun B).mapId (y₁, y₂)).hom (𝟙 g) (𝟙 k)
  rw [show (𝟙 g ×ₘ 𝟙 k : (g ×ₘ k) ⟶ (g ×ₘ k)) = 𝟙 (g ×ₘ k) from rfl, PrelaxFunctor.map₂_id] at h
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorIdLeft, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  exact h.symm

/-- **The reversed pentagonator is natural in its two inner strands**, at the identity boxes `U_{y₁}`, `U_{y₂}` and the
events `g`, `k` on the last two strands, the events on `(y₁ ⊗ y₂) ⊗ −` written through `κ⁻` (the strand twin of
`pentRev_isModif_unit_unit_rest`; from `pentRev_isModif` by `assocInvNat_tensorIdLeft_strand`). -/
theorem pentRev_isModif_strand (y₁ y₂ : B) {r r₂ T T₂ : B} (g : r ⟶ r₂) (k : T ⟶ T₂) :
    IsModif (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) g k))
        (compNat (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) k) (whiskerNatRight (slotKappaInv y₁ y₂ g) k)))
      (compNat (slotKappaInv y₁ y₂ (g ⊗ₘ k)) (assocInvNat (𝟙 (y₁ ⊗ y₂)) g k))
      (pentRev y₁ y₂ r₂ T₂).hom (pentRev y₁ y₂ r T).hom := by
  have h := (pentRev_isModif (𝟙 y₁) (𝟙 y₂) g k).postWhisker
    ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft y₁ y₂ g) (Iso.refl k)))
  rw [compNat_whiskerLeft, compNat_whiskerLeft, ← whiskerNatRight_whiskerLeftIso, compNat_whiskerLeft,
    assocInvNat_tensorIdLeft_strand, ← compNat_conj_middle] at h
  exact h

/-- Stay's `λ` for `a•` is natural in both strands: along `g : r ⟶ r₂`, `k : T ⟶ T₂`, `leftTwoUnitorAssocInv r T :
a•_{I,r,T} ⊙ (L_r ⊗ U_T) ≅ L_{r⊗T}` satisfies the axiom from `compNat (assocInvNat (𝟙 I) g k) (whiskerNatRight (lunitNat g) k)`
to `lunitNat (g ⊗ₘ k)` (`leftTwoUnitor_isModif g k` under `a•`, the counit of `a` at `(U, g, k)`, the unitor; the two-strand
form of `leftTwoUnitorAssocInv_isModif`). -/
theorem leftTwoUnitorAssocInv_isModif_strand {r r₂ T T₂ : B} (g : r ⟶ r₂) (k : T ⟶ T₂) :
    IsModif (compNat (assocInvNat (𝟙 (unitObj B)) g k) (whiskerNatRight (lunitNat g) k))
      (lunitNat (g ⊗ₘ k)) (leftTwoUnitorAssocInv r₂ T₂).hom (leftTwoUnitorAssocInv r T).hom := by
  have h := leftTwoUnitor_isModif g k
  unfold leftTwoUnitorSrcNat leftTwoUnitorTgtNat at h
  unfold leftTwoUnitorAssocInv
  exact (h.whiskerLeft (assocInvNat (𝟙 (unitObj B)) g k)).comp
    ((IsModif.associator_inv _ _ _).comp
      (((assocCounit_isModif (𝟙 (unitObj B)) g k).whiskerRight _).comp (IsModif.leftUnitor _)))

/-! ### The sink regrouping is natural in the regrouped strand -/

/-- **The sink regrouping is a modification in the regrouped strand and the rest**: along `g : r ⟶ r₂`, `k : T ⟶ T₂`, the
instances `sinkRegroup F r T`, `sinkRegroup F r₂ T₂` satisfy the modification axiom from the carry
`sinkBottomPast F (g ⊗ₘ k)` to the pasting of the two squares of the re-nesting (`U ⊗ a•_{(U,g,k)}`, `a•_{(U,U⊗g,k)}`) with
the carry `sinkBottomPast F g` whiskered by `k` (the strand twin of `sinkRegroup_isModif_rest`). Factor by factor: the
tensorator (`tensorRightComp_whiskerNatRight_isModif` twice), the reversed pentagonator (`pentRev_isModif_strand`), `a•`
(`IsModif.interchange` of `a•` at `(λ_F ; ρ_F⁻¹, g, k)`), the unit constraint (`IsModif.mapId` of `⊗` at `g ×ₘ k`), Stay's
`λ` (`leftTwoUnitorAssocInv_isModif_strand`). -/
theorem sinkRegroup_isModif_strand {y₁ y₂ r r₂ T T₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (g : r ⟶ r₂) (k : T ⟶ T₂) :
    IsModif (sinkBottomPast F (g ⊗ₘ k))
      (compNat (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) g k)) (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) k))
        (whiskerNatRight (sinkBottomPast F g) k))
      (sinkRegroup F r₂ T₂).hom (sinkRegroup F r T).hom := by
  -- the tensorator of three factors, natural in them along `k`
  have hA : IsModif
      (compNat (whiskerNatRight (slotKappaInv y₁ y₂ g) k)
        (compNat (whiskerNatRight (blockInterchange F g) k) (whiskerNatRight (lunitNat g) k)))
      (whiskerNatRight (compNat (slotKappaInv y₁ y₂ g) (compNat (blockInterchange F g) (lunitNat g))) k)
      (tensorRightComp₃ (assocInv y₁ y₂ r₂) (F ⊗ₘ 𝟙 r₂) (lunit r₂) T₂).hom
      (tensorRightComp₃ (assocInv y₁ y₂ r) (F ⊗ₘ 𝟙 r) (lunit r) T).hom :=
    ((tensorRightComp_whiskerNatRight_isModif (blockInterchange F g) (lunitNat g) k).whiskerLeft
      (whiskerNatRight (slotKappaInv y₁ y₂ g) k)).comp
      (tensorRightComp_whiskerNatRight_isModif (slotKappaInv y₁ y₂ g) (compNat (blockInterchange F g) (lunitNat g)) k)
  -- `a•_{(F, U_r, U_T)}` natural along `(g, k)`
  have hC : IsModif
      (compNat (postNat (tensorFun B) (Iso.prod (λ_ F ≪≫ (ρ_ F).symm)
          (postNat (tensorFun B) (Iso.prod (ρ_ g ≪≫ (λ_ g).symm) (ρ_ k ≪≫ (λ_ k).symm)))))
        (assocInvNat (𝟙 (unitObj B)) g k))
      (compNat (assocInvNat (𝟙 (y₁ ⊗ y₂)) g k) (whiskerNatRight (blockInterchange F g) k))
      (assocInvNat F (𝟙 r₂) (𝟙 T₂)).hom (assocInvNat F (𝟙 r) (𝟙 T)).hom := by
    have h := IsModif.interchange (assocEquiv B).inv
      (Iso.prod (λ_ F ≪≫ (ρ_ F).symm) (Iso.prod (ρ_ g ≪≫ (λ_ g).symm) (ρ_ k ≪≫ (λ_ k).symm)) :
        (𝟙 (y₁ ⊗ y₂) ×ₘ (g ×ₘ k)) ≫ (F ×ₘ (𝟙 r₂ ×ₘ 𝟙 T₂)) ≅ (F ×ₘ (𝟙 r ×ₘ 𝟙 T)) ≫ (𝟙 (unitObj B) ×ₘ (g ×ₘ k)))
    rw [postNat_assocSource, postNat_assocTarget] at h
    rw [whiskerNatRight_eq_postNat, blockInterchange_eq_postNat]
    exact h
  -- the unit constraint `F ⊗ (U_r ⊗ U_T) ≅ F ⊗ U_{r⊗T}` natural along `(g, k)`
  have hD : IsModif
      (postNat (tensorFun B) (Iso.prod (λ_ F ≪≫ (ρ_ F).symm)
        (postNat (tensorFun B) (Iso.prod (ρ_ g ≪≫ (λ_ g).symm) (ρ_ k ≪≫ (λ_ k).symm)))))
      (blockInterchange F (g ⊗ₘ k)) (tensorIdRight F r₂ T₂).hom (tensorIdRight F r T).hom := by
    have h := IsModif.map₂ (tensorFun B)
      ((IsModif.id (λ_ F ≪≫ (ρ_ F).symm)).prod (IsModif.mapId (tensorFun B) (g ×ₘ k)))
    rw [idNat_prod] at h
    rw [blockInterchange_eq_postNat]
    exact h
  have hE := leftTwoUnitorAssocInv_isModif_strand g k
  simp only [sinkBottomPast_eq_compNat]
  unfold sinkRegroup
  simp only [Iso.symm_hom]
  refine IsModif.symm ?_
  refine IsModif.bicategoricalIsoComp
    (IsModif.whiskerLeft (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) g k)) (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) k))
      (IsModif.symm (θ := tensorRightComp₃ (assocInv y₁ y₂ r₂) (F ⊗ₘ 𝟙 r₂) (lunit r₂) T₂)
        (θ' := tensorRightComp₃ (assocInv y₁ y₂ r) (F ⊗ₘ 𝟙 r) (lunit r) T) hA)) ?_
    (IsModif.bicategoricalIsoComp
      ((pentRev_isModif_strand y₁ y₂ g k).whiskerRight
        (compNat (whiskerNatRight (blockInterchange F g) k) (whiskerNatRight (lunitNat g) k))) ?_
    (IsModif.bicategoricalIsoComp
      (((IsModif.symm (θ := assocInvNat F (𝟙 r₂) (𝟙 T₂)) (θ' := assocInvNat F (𝟙 r) (𝟙 T)) hC).whiskerRight
        (whiskerNatRight (lunitNat g) k)).whiskerLeft (slotKappaInv y₁ y₂ (g ⊗ₘ k))) ?_
    (IsModif.bicategoricalIsoComp
      ((hD.whiskerRight (compNat (assocInvNat (𝟙 (unitObj B)) g k) (whiskerNatRight (lunitNat g) k))).whiskerLeft
        (slotKappaInv y₁ y₂ (g ⊗ₘ k))) ?_
    (IsModif.bicategoricalIsoComp
      ((hE.whiskerLeft (blockInterchange F (g ⊗ₘ k))).whiskerLeft (slotKappaInv y₁ y₂ (g ⊗ₘ k))) ?_
    (IsModif.id _)))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, slotKappaInv, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

/-! ### The sink brick for a generic sink `F : y₁ ⊗ y₂ ⟶ I` (the twins of G4's `TwoDualizableData` definitions) -/

/-- The sink `F : y₁ ⊗ y₂ ⟶ I` fired at the bottom of the stacking `X`: `a• ⊙ (F ⊗ U_X) ⊙ L_X : y₁ ⊗ (y₂ ⊗ X) ⟶ X`
(the generic `c7SinkOn`). -/
abbrev sinkAtF {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (X : B) : y₁ ⊗ (y₂ ⊗ X) ⟶ X :=
  assocInv y₁ y₂ X ≫ (F ⊗ₘ 𝟙 X) ≫ lunit X

/-- The re-nesting `Φ_Y = a ⊙ (U ⊗ a) : (y₁ ⊗ (y₂ ⊗ r)) ⊗ Y ⟶ y₁ ⊗ (y₂ ⊗ (r ⊗ Y))` of the sink's strands over `r` (the
generic `c7Nest`). -/
abbrev sinkNestF (y₁ y₂ r Y : B) : (y₁ ⊗ (y₂ ⊗ r)) ⊗ Y ⟶ y₁ ⊗ (y₂ ⊗ (r ⊗ Y)) :=
  assoc y₁ (y₂ ⊗ r) Y ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r Y)

/-- The adjoint inverse `(U ⊗ a•) ⊙ a•` of `Φ_Y` (the generic `c7NestInv`). -/
abbrev sinkNestInvF (y₁ y₂ r Y : B) : y₁ ⊗ (y₂ ⊗ (r ⊗ Y)) ⟶ (y₁ ⊗ (y₂ ⊗ r)) ⊗ Y :=
  (𝟙 y₁ ⊗ₘ assocInv y₂ r Y) ≫ assocInv y₁ (y₂ ⊗ r) Y

/-- `Φ_Y ⊙ Φ_Y• ≅ U` (the units of the two associator equivalences; the generic `c7Counit`). -/
def sinkNestCounitF (y₁ y₂ r Y : B) : sinkNestF y₁ y₂ r Y ≫ sinkNestInvF y₁ y₂ r Y ≅ 𝟙 _ :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc y₁ (y₂ ⊗ r) Y)
      (whiskerRightIso (tensorLeftComp y₁ (assoc y₂ r Y) (assocInv y₂ r Y) ≪≫
        tlWhisk y₁ (assocUnit y₂ r Y).symm ≪≫ (tensorFun B).mapId (y₁, (y₂ ⊗ r) ⊗ Y))
        (assocInv y₁ (y₂ ⊗ r) Y) ≪≫ λ_ _) ≪⊗≫
    (assocUnit y₁ (y₂ ⊗ r) Y).symm

/-- Letter 1 of the Z-bundle sink brick (the generic `sinkAcrossZ1`): the sink carried past `E`, regrouped onto `Z`
(`sinkRegroup`), the tensorator and the unit constraint `U_W ⊗ U_T ≅ U_{W⊗T}`. -/
def sinkAcrossZ1F {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z W T : B) {Zn : B} (E : Zn ⟶ Z ⊗ (W ⊗ T)) :
    sinkAtF F Zn ≫ E ≅
      ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ assocInv y₂ Z (W ⊗ T))) ≫ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ≫
        (sinkAtF F Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T)) :=
  (sinkBottomPast F E).symm ≪≫
    whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) (sinkRegroup F Z (W ⊗ T)) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso ((α_ _ _ _).symm ≪≫
        whiskerRightIso (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (assocInv y₂ Z (W ⊗ T))) (assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)))
      (sinkAtF F Z ⊗ₘ 𝟙 (W ⊗ T)) ≪≫
    whiskerLeftIso _ (tensorIdRight (sinkAtF F Z) W T).symm

/-- The last letter of the Z-bundle sink brick (the generic `sinkAcrossZ7`): `Φ` cancelled against `Φ•`
(`sinkNestCounitF`), the sink regrouped onto its full rest (`sinkRegroup`) and carried past `E'` (`sinkBottomPast`),
under `U_W ⊗ −`. -/
def sinkAcrossZ7F {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z W T : B) {Zn' : B} (E' : Z ⊗ T ⟶ Zn') :
    (𝟙 W ⊗ₘ (sinkAtF F Z ⊗ₘ 𝟙 T)) ≫ (𝟙 W ⊗ₘ E') ≅
      (𝟙 W ⊗ₘ (assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ Z T ≫ (𝟙 y₂ ⊗ₘ E'))))) ≫ (𝟙 W ⊗ₘ sinkAtF F Zn') :=
  tensorLeftComp W _ _ ≪≫
    tlWhisk W
      ((λ_ _).symm ≪≫
        whiskerRightIso (sinkNestCounitF y₁ y₂ Z T).symm _ ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (sinkNestF y₁ y₂ Z T)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkRegroup F Z T).symm E' ≪≫
            (sinkBottomPast F E').symm) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (assoc y₁ (y₂ ⊗ Z) T)
            (tensorLeftComp y₁ (assoc y₂ Z T) (𝟙 y₂ ⊗ₘ E'))) (sinkAtF F Zn')) ≪≫
    (tensorLeftComp W _ _).symm

/-! ### Their naturality in the bundle strand -/

/-- The counit `Φ ⊙ Φ• ≅ U` of the re-nesting is natural in the strand `r`: along `g : r ⟶ r₂` (rest `Y`), its
instances satisfy the axiom from the pasting of the transports of `Φ` (`a_{(U,U⊗g,U)}`, `U ⊗ a_{(U,g,U)}`) and `Φ•`
(`U ⊗ a•_{(U,g,U)}`, `a•_{(U,U⊗g,U)}`) to the identity square (the units of `a`, the tensorator, the unit constraint). -/
theorem sinkNestCounitF_isModif_strand (y₁ y₂ : B) {r r₂ : B} (g : r ⟶ r₂) (Y : B) :
    IsModif
      (compNat (compNat (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 Y)) (whiskerNatLeft (𝟙 y₁) (assocNat (𝟙 y₂) g (𝟙 Y))))
        (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) g (𝟙 Y))) (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 Y))))
      (idNat ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) ⊗ₘ 𝟙 Y))
      (sinkNestCounitF y₁ y₂ r₂ Y).hom (sinkNestCounitF y₁ y₂ r Y).hom := by
  have hU₂ : IsModif (compNat (assocNat (𝟙 y₂) g (𝟙 Y)) (assocInvNat (𝟙 y₂) g (𝟙 Y))) (idNat ((𝟙 y₂ ⊗ₘ g) ⊗ₘ 𝟙 Y))
      (assocUnit y₂ r₂ Y).inv (assocUnit y₂ r Y).inv :=
    IsModif.symm (θ := assocUnit y₂ r₂ Y) (θ' := assocUnit y₂ r Y) (assocUnit_isModif (𝟙 y₂) g (𝟙 Y))
  have hI : IsModif (whiskerNatLeft (𝟙 y₁) (idNat ((𝟙 y₂ ⊗ₘ g) ⊗ₘ 𝟙 Y))) (idNat (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ g) ⊗ₘ 𝟙 Y)))
      ((tensorFun B).mapId (y₁, (y₂ ⊗ r₂) ⊗ Y)).hom ((tensorFun B).mapId (y₁, (y₂ ⊗ r) ⊗ Y)).hom := by
    have h := IsModif.mapId (tensorFun B) (𝟙 y₁ ×ₘ ((𝟙 y₂ ⊗ₘ g) ⊗ₘ 𝟙 Y))
    rw [idNat_prod] at h
    rw [whiskerNatLeft_eq_postNat]
    exact h
  have hU₁ : IsModif (compNat (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 Y)) (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 Y)))
      (idNat ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) ⊗ₘ 𝟙 Y)) (assocUnit y₁ (y₂ ⊗ r₂) Y).inv (assocUnit y₁ (y₂ ⊗ r) Y).inv :=
    IsModif.symm (θ := assocUnit y₁ (y₂ ⊗ r₂) Y) (θ' := assocUnit y₁ (y₂ ⊗ r) Y)
      (assocUnit_isModif (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 Y))
  unfold sinkNestCounitF
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_
    (IsModif.bicategoricalIsoComp
      (IsModif.whiskerLeft (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 Y))
        ((((tensorLeftComp_isModif y₁ (assocNat (𝟙 y₂) g (𝟙 Y)) (assocInvNat (𝟙 y₂) g (𝟙 Y))).comp
          ((tlWhisk_isModif y₁ hU₂).comp hI)).whiskerRight (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 Y))).comp
          (IsModif.leftUnitor _))) ?_
      hU₁)
  all_goals
    unfold IsModif
    simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

end Mono

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

open BraidedMonoidalBicategory

/-- **The side-B sink brick, Z-bundle** (the generic `sinkAcrossZ`, G4's `g1eBSinkZAcross1-2`): the sink `F` on the pair
`(y₁, y₂)` in front of the crossing bundle `Z` (its strands unnested by `E : Zn ⟶ Z ⊗ (W ⊗ T)` before and re-nested by
`E' : Z ⊗ T ⟶ Zn'` after) carried back across the generated crossing `⟦(y₁ y₂ Z) ▷ W⟧` (rest `T`), in G4's form
`core(cross) ⊙ event-after ≅ event-before ⊙ core(cross')`. -/
def sinkAcrossZF {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z W T : B) {Zn Zn' : B} (E : Zn ⟶ Z ⊗ (W ⊗ T))
    (E' : Z ⊗ T ⟶ Zn') :
    (((((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ assocInv y₂ Z (W ⊗ T))) ≫ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ≫
          assocInv (y₁ ⊗ (y₂ ⊗ Z)) W T) ≫
        (braid (y₁ ⊗ (y₂ ⊗ Z)) W ⊗ₘ 𝟙 T)) ≫
        (assoc W (y₁ ⊗ (y₂ ⊗ Z)) T ≫
          (𝟙 W ⊗ₘ (assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ Z T ≫ (𝟙 y₂ ⊗ₘ E'))))))) ≫
        (𝟙 W ⊗ₘ sinkAtF F Zn') ≅
      sinkAtF F Zn ≫
        (((E ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ (assoc W Z T ≫ (𝟙 W ⊗ₘ E'))) :=
  (compNat (compNat (compNat (sinkAcrossZ1F F Z W T E) (assocInvNat (sinkAtF F Z) (𝟙 W) (𝟙 T)))
      (whiskerNatRight (braidNat (sinkAtF F Z) (𝟙 W)) (𝟙 T)))
    (compNat (assocNat (𝟙 W) (sinkAtF F Z) (𝟙 T)) (sinkAcrossZ7F F Z W T E'))).symm

/-- **Letter 1 of the sink brick is natural in the bundle strand**: along `g : Z ⟶ Z₂` on the bundle, `gn : Zn ⟶ Zn₂` on its
unnested form and the transport `nE : gn ⊙ E₂ ≅ E ⊙ (g ⊗ (U_W ⊗ U_T))` of the nesting word `E`, the instances of
`sinkAcrossZ1F` satisfy the axiom from the transport of `sink ⊙ E` (the carry past `gn`, then `nE`) to the transport of
its letters (`U ⊗ (U ⊗ nE ; a•_{(U,g,U⊗U)})`, `a•_{(U,U⊗g,U⊗U)}`, the sink's carry under `− ⊗ (U_W ⊗ U_T)`). Factor by
factor: `sinkBottomPast_isModif_square`, `sinkRegroup_isModif_strand` at `(g, U_W ⊗ U_T)`, the tensorator
(`tensorLeftComp_isModif`), the unit constraint (`IsModif.mapId` of `⊗` at `U_W ×ₘ U_T`). -/
theorem sinkAcrossZ1F_isModif_strand {y₁ y₂ Z Z₂ W T Zn Zn₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (g : Z ⟶ Z₂) (gn : Zn ⟶ Zn₂)
    {E : Zn ⟶ Z ⊗ (W ⊗ T)} {E₂ : Zn₂ ⟶ Z₂ ⊗ (W ⊗ T)} (nE : gn ≫ E₂ ≅ E ≫ (g ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T))) :
    IsModif (compNat (sinkBottomPast F gn) nE)
      (compNat (compNat (whiskerNatLeft (𝟙 y₁)
            (compNat (whiskerNatLeft (𝟙 y₂) nE) (assocInvNat (𝟙 y₂) g (𝟙 W ⊗ₘ 𝟙 T))))
          (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 W ⊗ₘ 𝟙 T)))
        (postNat (tensorFun B) (Iso.prod (sinkBottomPast F g)
          (postNat (tensorFun B) (Iso.prod (ρ_ (𝟙 W) ≪≫ (λ_ (𝟙 W)).symm) (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm))))))
      (sinkAcrossZ1F F Z₂ W T E₂).hom (sinkAcrossZ1F F Z W T E).hom := by
  have hTIR : IsModif
      (postNat (tensorFun B) (Iso.prod (sinkBottomPast F g)
        (postNat (tensorFun B) (Iso.prod (ρ_ (𝟙 W) ≪≫ (λ_ (𝟙 W)).symm) (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm)))))
      (whiskerNatRight (sinkBottomPast F g) (𝟙 W ⊗ₘ 𝟙 T))
      (tensorIdRight (sinkAtF F Z₂) W T).hom (tensorIdRight (sinkAtF F Z) W T).hom := by
    have h := IsModif.map₂ (tensorFun B)
      ((IsModif.id (sinkBottomPast F g)).prod (IsModif.mapId (tensorFun B) (𝟙 W ×ₘ 𝟙 T)))
    rw [idNat_prod] at h
    rw [whiskerNatRight_eq_postNat]
    exact h
  unfold sinkAcrossZ1F
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact (sinkBottomPast_isModif_square F nE).comp
    ((IsModif.whiskerLeft (whiskerNatLeft (𝟙 y₁) (whiskerNatLeft (𝟙 y₂) nE))
      (sinkRegroup_isModif_strand F g (𝟙 W ⊗ₘ 𝟙 T))).comp
    ((IsModif.associator_inv _ _ _).comp
    ((((IsModif.associator_inv _ _ _).comp
      ((tensorLeftComp_isModif y₁ (whiskerNatLeft (𝟙 y₂) nE) (assocInvNat (𝟙 y₂) g (𝟙 W ⊗ₘ 𝟙 T))).whiskerRight
        (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 W ⊗ₘ 𝟙 T)))).whiskerRight
      (whiskerNatRight (sinkBottomPast F g) (𝟙 W ⊗ₘ 𝟙 T))).comp
    (IsModif.whiskerLeft _
      (IsModif.symm (θ := tensorIdRight (sinkAtF F Z₂) W T) (θ' := tensorIdRight (sinkAtF F Z) W T) hTIR)))))

/-- **The last letter of the sink brick is natural in the bundle strand**: along `g`, `gn' : Zn' ⟶ Zn'₂` and the transport
`nE' : (g ⊗ U_T) ⊙ E'₂ ≅ E' ⊙ gn'` of the re-nesting word `E'`, the instances of `sinkAcrossZ7F` satisfy the axiom from the
transport of `(U_W ⊗ (sink ⊗ U_T)) ⊙ (U_W ⊗ E')` to that of `(U_W ⊗ Φ-chain) ⊙ (U_W ⊗ sink)`, everything under `U_W ⊗ −`.
Factor by factor: the tensorators (`tensorLeftComp_isModif`), the counit of the re-nesting
(`sinkNestCounitF_isModif_strand`), `sinkRegroup_isModif_strand` at `(g, U_T)`, `sinkBottomPast_isModif_square`. -/
theorem sinkAcrossZ7F_isModif_strand {y₁ y₂ Z Z₂ W T Zn' Zn'₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (g : Z ⟶ Z₂)
    (gn' : Zn' ⟶ Zn'₂) {E' : Z ⊗ T ⟶ Zn'} {E'₂ : Z₂ ⊗ T ⟶ Zn'₂} (nE' : (g ⊗ₘ 𝟙 T) ≫ E'₂ ≅ E' ≫ gn') :
    IsModif (compNat (whiskerNatLeft (𝟙 W) (whiskerNatRight (sinkBottomPast F g) (𝟙 T))) (whiskerNatLeft (𝟙 W) nE'))
      (compNat (whiskerNatLeft (𝟙 W) (compNat (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 T))
          (whiskerNatLeft (𝟙 y₁) (compNat (assocNat (𝟙 y₂) g (𝟙 T)) (whiskerNatLeft (𝟙 y₂) nE')))))
        (whiskerNatLeft (𝟙 W) (sinkBottomPast F gn')))
      (sinkAcrossZ7F F Z₂ W T E'₂).hom (sinkAcrossZ7F F Z W T E').hom := by
  have hCounit := IsModif.symm (θ := sinkNestCounitF y₁ y₂ Z₂ T) (θ' := sinkNestCounitF y₁ y₂ Z T)
    (sinkNestCounitF_isModif_strand y₁ y₂ g T)
  have hiv := (IsModif.associator_inv
      (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) g (𝟙 T))) (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 T)))
      (whiskerNatRight (sinkBottomPast F g) (𝟙 T)) nE').comp
    (((IsModif.symm (θ := sinkRegroup F Z₂ T) (θ' := sinkRegroup F Z T)
      (sinkRegroup_isModif_strand F g (𝟙 T))).whiskerRight nE').comp (sinkBottomPast_isModif_square F nE'))
  have hvi := (IsModif.associator (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 T)) (whiskerNatLeft (𝟙 y₁) (assocNat (𝟙 y₂) g (𝟙 T)))
      (whiskerNatLeft (𝟙 y₁) (whiskerNatLeft (𝟙 y₂) nE'))).comp
    ((tensorLeftComp_isModif y₁ (assocNat (𝟙 y₂) g (𝟙 T)) (whiskerNatLeft (𝟙 y₂) nE')).whiskerLeft
      (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 T)))
  have hIn := (IsModif.leftUnitor_inv (compNat (whiskerNatRight (sinkBottomPast F g) (𝟙 T)) nE')).comp
    ((hCounit.whiskerRight (compNat (whiskerNatRight (sinkBottomPast F g) (𝟙 T)) nE')).comp
    ((IsModif.associator _ _ _).comp
    ((IsModif.whiskerLeft _ hiv).comp
    ((IsModif.associator_inv _ _ _).comp (hvi.whiskerRight (sinkBottomPast F gn'))))))
  unfold sinkAcrossZ7F
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tlWhisk, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  exact (tensorLeftComp_isModif W (whiskerNatRight (sinkBottomPast F g) (𝟙 T)) nE').comp
    ((tlWhisk_isModif W hIn).comp (tensorLeftComp_inv_isModif W _ _))

/-- The letter `a•_{(sink, U_W, U_T)}` of the brick is natural in the bundle strand (`IsModif.interchange` of `a•` at the
square `(sinkBottomPast F g, U_W, U_T)`). -/
theorem assocInvNat_sink_isModif_strand {y₁ y₂ Z Z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (g : Z ⟶ Z₂) (W T : B) :
    IsModif
      (compNat (postNat (tensorFun B) (Iso.prod (sinkBottomPast F g)
          (postNat (tensorFun B) (Iso.prod (ρ_ (𝟙 W) ≪≫ (λ_ (𝟙 W)).symm) (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm)))))
        (assocInvNat g (𝟙 W) (𝟙 T)))
      (compNat (assocInvNat (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) (𝟙 W) (𝟙 T))
        (whiskerNatRight (whiskerNatRight (sinkBottomPast F g) (𝟙 W)) (𝟙 T)))
      (assocInvNat (sinkAtF F Z₂) (𝟙 W) (𝟙 T)).hom (assocInvNat (sinkAtF F Z) (𝟙 W) (𝟙 T)).hom := by
  have h := IsModif.interchange (assocEquiv B).inv
    (Iso.prod (sinkBottomPast F g) (Iso.prod (ρ_ (𝟙 W) ≪≫ (λ_ (𝟙 W)).symm) (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm)) :
      ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) ×ₘ (𝟙 W ×ₘ 𝟙 T)) ≫ (sinkAtF F Z₂ ×ₘ (𝟙 W ×ₘ 𝟙 T)) ≅
        (sinkAtF F Z ×ₘ (𝟙 W ×ₘ 𝟙 T)) ≫ (g ×ₘ (𝟙 W ×ₘ 𝟙 T)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  rw [whiskerNatRight_eq_postNat, whiskerNatRight_eq_postNat]
  exact h

/-- The letter `b_{(sink, U_W)} ⊗ U_T` of the brick is natural in the bundle strand (`IsModif.interchange` of `b` at the
square `(sinkBottomPast F g, U_W)`, carried through `− ⊗ U_T` by `IsModif.postNatSq`). -/
theorem braidNat_sink_isModif_strand {y₁ y₂ Z Z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (g : Z ⟶ Z₂) (W T : B) :
    IsModif
      (compNat (whiskerNatRight (whiskerNatRight (sinkBottomPast F g) (𝟙 W)) (𝟙 T))
        (whiskerNatRight (braidNat g (𝟙 W)) (𝟙 T)))
      (compNat (whiskerNatRight (braidNat (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) (𝟙 W)) (𝟙 T))
        (whiskerNatRight (whiskerNatLeft (𝟙 W) (sinkBottomPast F g)) (𝟙 T)))
      (whiskerNatRight (braidNat (sinkAtF F Z₂) (𝟙 W)) (𝟙 T)).hom
      (whiskerNatRight (braidNat (sinkAtF F Z) (𝟙 W)) (𝟙 T)).hom := by
  have h := IsModif.interchange (braidEquiv B).hom
    (Iso.prod (sinkBottomPast F g) (ρ_ (𝟙 W) ≪≫ (λ_ (𝟙 W)).symm) :
      ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) ×ₘ 𝟙 W) ≫ (sinkAtF F Z₂ ×ₘ 𝟙 W) ≅ (sinkAtF F Z ×ₘ 𝟙 W) ≫ (g ×ₘ 𝟙 W))
  rw [postNat_braidTarget, ← whiskerNatRight_eq_postNat, ← whiskerNatLeft_eq_postNat] at h
  have h' := IsModif.postNatSq (tensorRight T) h
  simp only [postNat_tensorRight] at h'
  erw [postNat_tensorRight] at h'
  exact h'

/-- The letter `a_{(U_W, sink, U_T)}` of the brick is natural in the bundle strand (`IsModif.interchange` of `a` at the
square `(U_W, sinkBottomPast F g, U_T)`). -/
theorem assocNat_sink_isModif_strand {y₁ y₂ Z Z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (g : Z ⟶ Z₂) (W T : B) :
    IsModif
      (compNat (whiskerNatRight (whiskerNatLeft (𝟙 W) (sinkBottomPast F g)) (𝟙 T)) (assocNat (𝟙 W) g (𝟙 T)))
      (compNat (assocNat (𝟙 W) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) (𝟙 T))
        (whiskerNatLeft (𝟙 W) (whiskerNatRight (sinkBottomPast F g) (𝟙 T))))
      (assocNat (𝟙 W) (sinkAtF F Z₂) (𝟙 T)).hom (assocNat (𝟙 W) (sinkAtF F Z) (𝟙 T)).hom := by
  have h := IsModif.interchange (assocEquiv B).hom
    (Iso.prod (ρ_ (𝟙 W) ≪≫ (λ_ (𝟙 W)).symm) (Iso.prod (sinkBottomPast F g) (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm)) :
      (𝟙 W ×ₘ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) ×ₘ 𝟙 T)) ≫ (𝟙 W ×ₘ (sinkAtF F Z₂ ×ₘ 𝟙 T)) ≅
        (𝟙 W ×ₘ (sinkAtF F Z ×ₘ 𝟙 T)) ≫ (𝟙 W ×ₘ (g ×ₘ 𝟙 T)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  rw [whiskerNatRight_eq_postNat, whiskerNatLeft_eq_postNat, whiskerNatRight_eq_postNat, whiskerNatLeft_eq_postNat]
  exact h

/-- **The side-B sink brick is a modification in its bundle strand.** Along a 1-cell `g : Z ⟶ Z₂` on the bundle, `gn`, `gn'`
on its unnested forms before and after, and the transports `nE`, `nE'` of the two nesting words, the instances of
`sinkAcrossZF` satisfy the modification axiom from the transport of the crossing-first word (its letters' transports
pasted, ending with the sink's carry under `U_W`) to the transport of the sink-first word (the sink's carry, then the
letters' transports) — the `Word.transport`-shaped pastings G4's walk generates. Factor by factor along the letters
(`IsModif.compNatPaste`): `sinkAcrossZ1F_isModif_strand`, `assocInvNat_sink_isModif_strand`, `braidNat_sink_isModif_strand`,
`assocNat_sink_isModif_strand`, `sinkAcrossZ7F_isModif_strand`. -/
theorem sinkAcrossZ_isModif_strand {y₁ y₂ Z Z₂ W T Zn Zn₂ Zn' Zn'₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (g : Z ⟶ Z₂)
    (gn : Zn ⟶ Zn₂) (gn' : Zn' ⟶ Zn'₂) {E : Zn ⟶ Z ⊗ (W ⊗ T)} {E₂ : Zn₂ ⟶ Z₂ ⊗ (W ⊗ T)} {E' : Z ⊗ T ⟶ Zn'}
    {E'₂ : Z₂ ⊗ T ⟶ Zn'₂} (nE : gn ≫ E₂ ≅ E ≫ (g ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T))) (nE' : (g ⊗ₘ 𝟙 T) ≫ E'₂ ≅ E' ≫ gn') :
    IsModif
      (compNat (compNat (compNat (compNat
            (compNat (whiskerNatLeft (𝟙 y₁) (compNat (whiskerNatLeft (𝟙 y₂) nE) (assocInvNat (𝟙 y₂) g (𝟙 W ⊗ₘ 𝟙 T))))
              (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 W ⊗ₘ 𝟙 T)))
            (assocInvNat (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) (𝟙 W) (𝟙 T)))
          (whiskerNatRight (braidNat (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) (𝟙 W)) (𝟙 T)))
        (compNat (assocNat (𝟙 W) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) (𝟙 T))
          (whiskerNatLeft (𝟙 W) (compNat (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 T))
            (whiskerNatLeft (𝟙 y₁) (compNat (assocNat (𝟙 y₂) g (𝟙 T)) (whiskerNatLeft (𝟙 y₂) nE')))))))
        (whiskerNatLeft (𝟙 W) (sinkBottomPast F gn')))
      (compNat (sinkBottomPast F gn)
        (compNat (compNat (compNat nE (assocInvNat g (𝟙 W) (𝟙 T))) (whiskerNatRight (braidNat g (𝟙 W)) (𝟙 T)))
          (compNat (assocNat (𝟙 W) g (𝟙 T)) (whiskerNatLeft (𝟙 W) nE'))))
      (sinkAcrossZF F Z₂ W T E₂ E'₂).hom (sinkAcrossZF F Z W T E E').hom := by
  have h := IsModif.compNatPaste
    (IsModif.compNatPaste
      (IsModif.compNatPaste (sinkAcrossZ1F_isModif_strand F g gn nE) (assocInvNat_sink_isModif_strand F g W T))
      (braidNat_sink_isModif_strand F g W T))
    (IsModif.compNatPaste (assocNat_sink_isModif_strand F g W T) (sinkAcrossZ7F_isModif_strand F g gn' nE'))
  unfold sinkAcrossZF
  simp only [Iso.symm_hom]
  exact IsModif.symm (θ := compNat (compNat (compNat (sinkAcrossZ1F F Z₂ W T E₂) (assocInvNat (sinkAtF F Z₂) (𝟙 W) (𝟙 T)))
      (whiskerNatRight (braidNat (sinkAtF F Z₂) (𝟙 W)) (𝟙 T)))
      (compNat (assocNat (𝟙 W) (sinkAtF F Z₂) (𝟙 T)) (sinkAcrossZ7F F Z₂ W T E'₂)))
    (θ' := compNat (compNat (compNat (sinkAcrossZ1F F Z W T E) (assocInvNat (sinkAtF F Z) (𝟙 W) (𝟙 T)))
      (whiskerNatRight (braidNat (sinkAtF F Z) (𝟙 W)) (𝟙 T)))
      (compNat (assocNat (𝟙 W) (sinkAtF F Z) (𝟙 T)) (sinkAcrossZ7F F Z W T E'))) h

end Braided

end MonoidalBicategory

end Cattrace
