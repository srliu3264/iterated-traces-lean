import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.ModificationAxioms

/-!
# Stay's `λ` for `L•` is natural in its unitored object, over the weak class (brick (A1) of G1)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv), step (A) of its proof. The cell `lunitInvTensor X W : L•_X ⊗ U_W ≅
L•_{X⊗W} ⊙ a•_{I,X,W}` (`ShadowRearrangement`; Stay's `λ` read for the adjoint inverse `L•` through the counit of `L` and
`Swallowtail.lunitAssocInv`) is a modification: along `f : X ⟶ Y` its two instances are related by `L•` passing `f` under `− ⊗ 1_W`
(`k2Gen W f`) on one side and by the naturality of `L•` at `f ⊗ 1_W` followed by that of `a•` at `(U_I, f, U_W)` on the other.
`SlotUnitForms/Modif.lean` proves the corresponding axiom for `lunitAssocInv` (`lunitAssocInv_block_isModif`) and the tensorator lemma
it rests on (`tensorRightComp_whiskerNatRight_isModif`) in sections bound to the quasistrict class, with proofs that use only the
`IsModif` calculus and the weak-bound `ModificationAxioms`; the `_weak` twins here are those statements and proofs over
`MonoidalBicategoryWeak` (the lead's ruling of 2026-11-14 15:0xZ), then `lunitInvTensor_block_isModif` is the four-step pasting
`λ_⁻¹ ; counit⁻¹ ▷ ; α ; ◁ lunitAssocInv` of the modification squares, and `lunitInvTensor_natural_left` its hom form.
Source: Stay, *Compact closed bicategories*, Definition 3.1 (the 2-unitor `λ` as an invertible modification); Campbell–Ponto, proof of
Proposition 6.11 (the unit cells of the coevaluation moves).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `SlotUnitForms/Modif.lean`'s `tensorRightComp_whiskerNatRight_isModif` over the struct class (the original is stated under the quasistrict
class; the proof is the same): the tensorator `tensorRightComp s₁ s₂ W : (s₁ ⊗ U_W) ⊙ (s₂ ⊗ U_W) ≅ (s₁ ⊙ s₂) ⊗ U_W` is natural in `s₁`, `s₂` and
in the strand `W` at once — at squares `m₁`, `m₂` and `G : W ⟶ W'` its instances satisfy the modification axiom from
`compNat (whiskerNatRight m₁ G) (whiskerNatRight m₂ G)` to `whiskerNatRight (compNat m₁ m₂) G` (`IsModif.mapComp` of `⊗` at the product
squares, the pasting of pairs being the pair of the pastings, the left unitor of `U_W`). -/
theorem tensorRightComp_whiskerNatRight_isModif_weak {P Q R S T U : B} {x : P ⟶ Q} {s₁' : Q ⟶ R} {s₂' : R ⟶ S}
    {s₁ : P ⟶ T} {c : T ⟶ R} {s₂ : T ⟶ U} {b : U ⟶ S} (m₁ : x ≫ s₁' ≅ s₁ ≫ c) (m₂ : c ≫ s₂' ≅ s₂ ≫ b)
    {W W' : B} (G : W ⟶ W') :
    IsModif (compNat (whiskerNatRight m₁ G) (whiskerNatRight m₂ G)) (whiskerNatRight (compNat m₁ m₂) G)
      (tensorRightComp s₁' s₂' W').hom (tensorRightComp s₁ s₂ W).hom := by
  have h := (IsModif.mapComp (tensorFun B)
    (Iso.prod m₁ (ρ_ G ≪≫ (λ_ G).symm) : (x ×ₘ G) ≫ (s₁' ×ₘ 𝟙 W') ≅ (s₁ ×ₘ 𝟙 W) ≫ (c ×ₘ G))
    (Iso.prod m₂ (ρ_ G ≪≫ (λ_ G).symm) : (c ×ₘ G) ≫ (s₂' ×ₘ 𝟙 W') ≅ (s₂ ×ₘ 𝟙 W) ≫ (b ×ₘ G))).symm
  have h2 : IsModif (x := x ×ₘ G) (s := (s₁' ×ₘ 𝟙 W') ≫ (s₂' ×ₘ 𝟙 W')) (s' := (s₁' ≫ s₂') ×ₘ 𝟙 W')
      (t := (s₁ ×ₘ 𝟙 W) ≫ (s₂ ×ₘ 𝟙 W)) (t' := (s₁ ≫ s₂) ×ₘ 𝟙 W) (y := b ×ₘ G)
      (compNat (Iso.prod m₁ (ρ_ G ≪≫ (λ_ G).symm) : (x ×ₘ G) ≫ (s₁' ×ₘ 𝟙 W') ≅ (s₁ ×ₘ 𝟙 W) ≫ (c ×ₘ G))
        (Iso.prod m₂ (ρ_ G ≪≫ (λ_ G).symm) : (c ×ₘ G) ≫ (s₂' ×ₘ 𝟙 W') ≅ (s₂ ×ₘ 𝟙 W) ≫ (b ×ₘ G)))
      (Iso.prod (compNat m₁ m₂) (ρ_ G ≪≫ (λ_ G).symm))
      (𝟙 (s₁' ≫ s₂') ×ₘ (λ_ (𝟙 W')).hom) (𝟙 (s₁ ≫ s₂) ×ₘ (λ_ (𝟙 W)).hom) := by
    unfold IsModif
    refine Prod.ext ?_ ?_
    · exact (IsModif.id (compNat m₁ m₂)).eq
    · exact (IsModif.leftUnitor (ρ_ G ≪≫ (λ_ G).symm)).eq
  exact h.comp (IsModif.map₂ (tensorFun B) h2)

/-- `k2Gen W f` is the naturality cell of `L•` at `f` whiskered by the strand `W` in `whiskerNatRight`'s form (the two
`tensorRightComp` conjugations are the tensorator pair of `whiskerNatRight`, the unitors of `𝟙 W` agreeing). -/
theorem k2Gen_eq_whiskerNatRight (W : B) {X Y : B} (f : X ⟶ Y) :
    k2Gen W f = whiskerNatRight ((lunitEquiv B).inv.naturality f) (𝟙 W) := by
  ext
  show (((tensorFun B).mapComp (f ×ₘ 𝟙 W) (lunitInv Y ×ₘ 𝟙 W)).inv ≫
        (tensorFun B).map₂ (𝟙 (f ≫ lunitInv Y) ×ₘ (λ_ (𝟙 W)).hom)) ≫
      ((tensorFun B).map₂ (((lunitEquiv B).inv.naturality f).hom ×ₘ 𝟙 (𝟙 W)) ≫
        ((tensorFun B).map₂ (𝟙 (lunitInv X ≫ (𝟙 (unitObj B) ⊗ₘ f)) ×ₘ (λ_ (𝟙 W)).inv) ≫
          ((tensorFun B).mapComp (lunitInv X ×ₘ 𝟙 W) ((𝟙 (unitObj B) ⊗ₘ f) ×ₘ 𝟙 W)).hom)) =
    ((tensorFun B).mapComp (f ×ₘ 𝟙 W) (lunitInv Y ×ₘ 𝟙 W)).inv ≫
      ((tensorFun B).map₂ (((lunitEquiv B).inv.naturality f).hom ×ₘ ((ρ_ (𝟙 W)).hom ≫ (λ_ (𝟙 W)).inv)) ≫
        ((tensorFun B).mapComp (lunitInv X ×ₘ 𝟙 W) ((𝟙 (unitObj B) ⊗ₘ f) ×ₘ 𝟙 W)).hom)
  simp only [Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp; erw [Category.comp_id]) (by simp [unitors_equal])

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `SlotUnitForms/Modif.lean`'s `lunitAssocInv_block_isModif` over the weak class (the original is stated under the quasistrict class;
the proof is the same, `lunitInvNaturality E` written as the naturality cell it abbreviates): Stay's `λ` for `L•` is natural in the strand
being unitored — along `E : r ⟶ r'` (the stacking `T` fixed) the instances of `Swallowtail.lunitAssocInv r T : L_{r⊗T} ⊙ (L•_r ⊗ U_T) ≅
a•_{I,r,T}` satisfy the axiom from `compNat (lunitNat (E ⊗ U_T)) (whiskerNatRight (L•-nat E) (𝟙 T))` to `assocInvNat (𝟙 I) E (𝟙 T)`: the
left unitor, the counit of `a` (`assocCounit_isModif`), the left 2-unitor (`leftTwoUnitor_isModif`), the tensorator
(`tensorRightComp_whiskerNatRight_isModif_weak`), the unit of `L` (`lunitUnit_isModif E`), the unit constraint (`IsModif.mapId` at
`(U_I ⊗ E, U_T)`), the right unitor. -/
theorem lunitAssocInv_block_isModif_weak {r r' : B} (E : r ⟶ r') (T : B) :
    IsModif (compNat (lunitNat (E ⊗ₘ 𝟙 T)) (whiskerNatRight ((lunitEquiv B).inv.naturality E) (𝟙 T)))
      (assocInvNat (𝟙 (unitObj B)) E (𝟙 T)) (Swallowtail.lunitAssocInv r' T).hom (Swallowtail.lunitAssocInv r T).hom := by
  have h4 := (leftTwoUnitor_isModif E (𝟙 T)).symm
  unfold leftTwoUnitorTgtNat leftTwoUnitorSrcNat at h4
  have h6 := tensorRightComp_whiskerNatRight_isModif_weak (lunitNat E) ((lunitEquiv B).inv.naturality E) (𝟙 T)
  have h7 := IsModif.map₂ (tensorFun B)
    ((lunitUnit_isModif E).symm.prod (IsModif.id (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm)))
  have h8 := IsModif.mapId (tensorFun B) ((𝟙 (unitObj B) ⊗ₘ E) ×ₘ 𝟙 T)
  rw [idNat_prod] at h8
  unfold Swallowtail.lunitAssocInv
  exact ((IsModif.leftUnitor_inv (lunitNat (E ⊗ₘ 𝟙 T))).whiskerRight _).comp
    ((((assocCounit_isModif (𝟙 (unitObj B)) E (𝟙 T)).symm.whiskerRight _).whiskerRight _).comp
    (((IsModif.associator _ _ _).whiskerRight _).comp
    (((h4.whiskerLeft _).whiskerRight _).comp
    ((IsModif.associator _ _ _).comp
    ((h6.whiskerLeft _).comp
    ((h7.whiskerLeft _).comp
    ((h8.whiskerLeft _).comp (IsModif.rightUnitor (assocInvNat (𝟙 (unitObj B)) E (𝟙 T))))))))))

/-- `SlotUnitForms/Modif.lean`'s `lunitInvTensor_block_isModif` over the weak class (the original is stated under the quasistrict class; the
proof is the same, `lunitInvNaturality` written as the naturality cell it abbreviates): **(A1)**, `lunitInvTensor` is a modification in its
unitored object — along `E : r ⟶ r'` its instances satisfy the axiom from `whiskerNatRight (L•-nat E) (𝟙 T)` (`L•` past `E` under `− ⊗ 1_T`,
= `k2Gen T E`) to `compNat (L•-nat (E ⊗ 1_T)) (assocInvNat (𝟙 I) E (𝟙 T))` (`L•_{(−)⊗T}` past `E ⊗ 1_T`, then `a•_{I,−,T}` past it): the pasting
of the squares of its four cells — the left unitor, the naturality of the counit of `L` at `E ⊗ 1_T` (`lunitCounit_isModif`), the associator,
and `lunitAssocInv_block_isModif_weak` whiskered by `L•_{(−)⊗T}`. -/
theorem lunitInvTensor_block_isModif_weak {r r' : B} (E : r ⟶ r') (T : B) :
    IsModif (whiskerNatRight ((lunitEquiv B).inv.naturality E) (𝟙 T))
      (compNat ((lunitEquiv B).inv.naturality (E ⊗ₘ 𝟙 T)) (assocInvNat (𝟙 (unitObj B)) E (𝟙 T)))
      (lunitInvTensor r' T).hom (lunitInvTensor r T).hom := by
  unfold lunitInvTensor
  exact (IsModif.leftUnitor_inv _).comp (((lunitCounit_isModif (E ⊗ₘ 𝟙 T)).symm.whiskerRight _).comp
    ((IsModif.associator _ _ _).comp ((lunitAssocInv_block_isModif_weak E T).whiskerLeft _)))

/-- **(A1)** in the toolkit's form: the modification axiom of `lunitInvTensor` from `k2Gen W f`. -/
theorem k2Gen_lunitInvTensor_isModif {X Y : B} (f : X ⟶ Y) (W : B) :
    IsModif (k2Gen W f)
      (compNat ((lunitEquiv B).inv.naturality (f ⊗ₘ 𝟙 W)) (assocInvNat (𝟙 (unitObj B)) f (𝟙 W)))
      (lunitInvTensor Y W).hom (lunitInvTensor X W).hom := by
  rw [k2Gen_eq_whiskerNatRight]
  exact lunitInvTensor_block_isModif_weak f W

/-- **(A1), hom form**: `k2Gen W f` followed by `lunitInvTensor X W` equals `lunitInvTensor Y W` followed by the naturality of `L•` at
`f ⊗ 1_W` and `a•_{I,−,W}` past `f` (`(k8Gen I f W)⁻¹`), with the associators of `⊙` between. -/
theorem lunitInvTensor_natural_left {X Y : B} (f : X ⟶ Y) (W : B) :
    (k2Gen W f).hom ≫ (lunitInvTensor X W).hom ▷ ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ 𝟙 W) =
      (f ⊗ₘ 𝟙 W) ◁ (lunitInvTensor Y W).hom ≫ (α_ _ _ _).inv ≫
        ((lunitEquiv B).inv.naturality (f ⊗ₘ 𝟙 W)).hom ▷ assocInv (unitObj B) Y W ≫ (α_ _ _ _).hom ≫
        lunitInv (X ⊗ W) ◁ (k8Gen (unitObj B) f W).inv ≫ (α_ _ _ _).inv := by
  have h := (k2Gen_lunitInvTensor_isModif f W).eq
  erw [compNat_hom] at h
  exact h.symm

end Weak

end Cattrace.MonoidalBicategory
