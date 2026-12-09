import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells2
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.ModificationAxioms

/-!
# The mirror of Stay's `λ` for `R•` is natural in its unitored object, over the weak class (brick (A1°) of G1°)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su), step (A°) of its proof: the mirror, under the design's dictionary
(CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's `SortBotLevelsCoevLambda` (a8d3841b), generated from the
landed text by `gen/gen_lv.py` (token mirror of statements and proofs) except where noted. The cell `runitInvTensor W X : U_W ⊗ R•_X ≅ R•_{W⊗X} ⊙
a_{W,X,I}` (`ShadowRearrangementUpper`; the mirror of Stay's `λ`, read for the adjoint inverse `R•` through the counit of `R` and
`Swallowtail.runitAssoc`) is a modification: along `f : X ⟶ Y` its two instances are related by `R•` passing `f` under `1_W ⊗ −` (`k2MirrorGen W f`)
on one side and by the naturality of `R•` at `1_W ⊗ f` followed by that of `a` at `(U_W, f, U_I)` on the other. Two cells are NOT the token
mirror of lv's: `k2MirrorGen_eq_whiskerNatLeft` (rightB's `k2MirrorGen` is a `postcompNaturality` cell; the bridge is `postNat_tensorLeft`), and
`runitAssoc_block_isModif_weak` (`Swallowtail.runitAssoc` is built from the right 2-unitor directly, without the counit of `a` that
`lunitAssocInv` uses, so its pasting is shorter and is written for its own cells — the right 2-unitor's axiom `rightTwoUnitor_isModif`, the
tensorator, the unit of `R`, the unit constraint, the right unitor). The right-unitor modification facts all exist in `ModificationAxioms`
(`runitUnit_isModif`, `runitCounit_isModif`, `rightTwoUnitor_isModif`); no `_weak` twin of a `SlotUnitForms/Modif` statement is needed on this
side beyond `tensorLeftComp_whiskerNatLeft_isModif_weak` (the mirror of lv's `tensorRightComp_whiskerNatRight_isModif_weak`, written here).
Source: Stay, *Compact closed bicategories*, Definition 3.1; Campbell–Ponto, proof of Proposition 6.11 (the unit cells of the coevaluation moves),
read for the upper side.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- Mirror of `tensorRightComp_whiskerNatRight_isModif_weak` (`SortBotLevelsCoevLambda`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `SlotUnitForms/Modif.lean`'s `tensorLeftComp_whiskerNatRight_isModif` over the struct class (the original is stated under the quasistrict
class; the proof is the same): the tensorator `tensorLeftComp s₁ s₂ W : (s₁ ⊗ U_W) ⊙ (s₂ ⊗ U_W) ≅ (s₁ ⊙ s₂) ⊗ U_W` is natural in `s₁`, `s₂` and
in the strand `W` at once — at squares `m₁`, `m₂` and `G : W ⟶ W'` its instances satisfy the modification axiom from
`compNat (whiskerNatLeft m₁ G) (whiskerNatLeft m₂ G)` to `whiskerNatLeft (compNat m₁ m₂) G` (`IsModif.mapComp` of `⊗` at the product
squares, the pasting of pairs being the pair of the pastings, the left unitor of `U_W`). -/
theorem tensorLeftComp_whiskerNatLeft_isModif_weak {P Q R S T U : B} {x : P ⟶ Q} {s₁' : Q ⟶ R} {s₂' : R ⟶ S}
    {s₁ : P ⟶ T} {c : T ⟶ R} {s₂ : T ⟶ U} {b : U ⟶ S} (m₁ : x ≫ s₁' ≅ s₁ ≫ c) (m₂ : c ≫ s₂' ≅ s₂ ≫ b)
    {W W' : B} (G : W ⟶ W') :
    IsModif (compNat (whiskerNatLeft G m₁) (whiskerNatLeft G m₂)) (whiskerNatLeft G (compNat m₁ m₂)) (tensorLeftComp W' s₁' s₂').hom (tensorLeftComp W s₁ s₂).hom := by
  have h :=
      (IsModif.mapComp (tensorFun B) (Iso.prod (ρ_ G ≪≫ (λ_ G).symm) m₁ : (G ×ₘ x) ≫ (𝟙 W' ×ₘ s₁') ≅ (𝟙 W ×ₘ s₁) ≫ (G ×ₘ c)) (Iso.prod (ρ_ G ≪≫ (λ_ G).symm) m₂ : (G ×ₘ c) ≫ (𝟙 W' ×ₘ s₂') ≅ (𝟙 W ×ₘ s₂) ≫ (G ×ₘ b))).symm
  have h2 : IsModif (x := G ×ₘ x) (s := (𝟙 W' ×ₘ s₁') ≫ (𝟙 W' ×ₘ s₂')) (s' := 𝟙 W' ×ₘ (s₁' ≫ s₂')) (t := (𝟙 W ×ₘ s₁) ≫ (𝟙 W ×ₘ s₂)) (t' := 𝟙 W ×ₘ (s₁ ≫ s₂)) (y := G ×ₘ b) (compNat (Iso.prod (ρ_ G ≪≫ (λ_ G).symm) m₁ : (G ×ₘ x) ≫ (𝟙 W' ×ₘ s₁') ≅ (𝟙 W ×ₘ s₁) ≫ (G ×ₘ c)) (Iso.prod (ρ_ G ≪≫ (λ_ G).symm) m₂ : (G ×ₘ c) ≫ (𝟙 W' ×ₘ s₂') ≅ (𝟙 W ×ₘ s₂) ≫ (G ×ₘ b))) (Iso.prod (ρ_ G ≪≫ (λ_ G).symm) (compNat m₁ m₂)) ((λ_ (𝟙 W')).hom ×ₘ 𝟙 (s₁' ≫ s₂')) ((λ_ (𝟙 W)).hom ×ₘ 𝟙 (s₁ ≫ s₂)) := by
    unfold IsModif
    refine Prod.ext ?_ ?_
    ·  exact (IsModif.leftUnitor (ρ_ G ≪≫ (λ_ G).symm)).eq
    ·  exact (IsModif.id (compNat m₁ m₂)).eq
  exact h.comp (IsModif.map₂ (tensorFun B) h2)

/-- `k2MirrorGen W f` (rightB's `postcompNaturality (runitEquiv B).inv (tensorLeft W) f`) is the naturality cell of `R•` at `f` whiskered on
the left by the strand `W` in `whiskerNatLeft`'s form: `postcompNaturality` is `postNat (tensorLeft W)` of the naturality cell, and
`ModificationAxioms.postNat_tensorLeft` reads the composition constraint of `W ⊗ −` as the tensorator pair of `whiskerNatLeft (𝟙 W)`.
Mirror of lv's `k2Gen_eq_whiskerNatRight` (whose proof unfolds the `tensorRightComp` sandwich; here the bridging lemma does it). -/
theorem k2MirrorGen_eq_whiskerNatLeft (W : B) {X Y : B} (f : X ⟶ Y) :
    k2MirrorGen W f = whiskerNatLeft (𝟙 W) ((runitEquiv B).inv.naturality f) :=
  postNat_tensorLeft W ((runitEquiv B).inv.naturality f)

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The mirror of `SlotUnitForms/Modif.lean`'s `lunitAssocInv_block_isModif` over the weak class: the mirror of Stay's `λ` for `R•`,
`Swallowtail.runitAssoc T r : R_{T⊗r} ⊙ (U_T ⊗ R•_r) ≅ a_{T,r,I}`, is natural in the strand being unitored — along `E : r ⟶ r'` (the stacking
`T` fixed) its instances satisfy the axiom from `compNat (runitNat (U_T ⊗ E)) (whiskerNatLeft (𝟙 T) (R•-nat E))` to `assocNat (𝟙 T) E (𝟙 I)`.
The cells of `runitAssoc` are not the mirror images of those of `lunitAssocInv` (the right 2-unitor `ρ_{T,r} : R_{T⊗r} ≅ a_{T,r,I} ⊙ (U_T ⊗ R_r)` is
used directly, without the counit of `a`), so the pasting is written for them: the right 2-unitor (`rightTwoUnitor_isModif`), the associator,
the tensorator (`tensorLeftComp_whiskerNatLeft_isModif_weak`), the unit of `R` (`runitUnit_isModif E`), the unit constraint
(`IsModif.mapId` at `(U_T, E ⊗ U_I)`), the right unitor. -/
theorem runitAssoc_block_isModif_weak {r r' : B} (E : r ⟶ r') (T : B) :
    IsModif (compNat (runitNat (𝟙 T ⊗ₘ E)) (whiskerNatLeft (𝟙 T) ((runitEquiv B).inv.naturality E)))
      (assocNat (𝟙 T) E (𝟙 (unitObj B))) (Swallowtail.runitAssoc T r').hom (Swallowtail.runitAssoc T r).hom := by
  have h4 := rightTwoUnitor_isModif (𝟙 T) E
  unfold rightTwoUnitorTgtNat rightTwoUnitorSrcNat at h4
  have h6 := tensorLeftComp_whiskerNatLeft_isModif_weak (runitNat E) ((runitEquiv B).inv.naturality E) (𝟙 T)
  have h7 := IsModif.map₂ (tensorFun B)
    ((IsModif.id (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm)).prod (runitUnit_isModif E).symm)
  have h8 := IsModif.mapId (tensorFun B) (𝟙 T ×ₘ (E ⊗ₘ 𝟙 (unitObj B)))
  rw [idNat_prod] at h8
  unfold Swallowtail.runitAssoc
  exact (h4.whiskerRight _).comp
    ((IsModif.associator _ _ _).comp
    ((h6.whiskerLeft _).comp
    ((h7.whiskerLeft _).comp
    ((h8.whiskerLeft _).comp (IsModif.rightUnitor (assocNat (𝟙 T) E (𝟙 (unitObj B))))))))

/-- Mirror of `lunitInvTensor_block_isModif_weak` (`SortBotLevelsCoevLambda`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `SlotUnitForms/Modif.lean`'s `runitInvTensor_block_isModif` over the weak class (the original is stated under the quasistrict class; the
proof is the same, `lunitInvNaturality` written as the naturality cell it abbreviates): **(A1)**, `runitInvTensor` is a modification in its
unitored object — along `E : r ⟶ r'` its instances satisfy the axiom from `whiskerNatLeft (L•-nat E) (𝟙 T)` (`L•` past `E` under `− ⊗ 1_T`,
= `k2MirrorGen T E`) to `compNat (L•-nat (E ⊗ 1_T)) (assocNat (𝟙 I) E (𝟙 T))` (`L•_{(−)⊗T}` past `E ⊗ 1_T`, then `a_{I,−,T}` past it): the pasting
of the squares of its four cells — the left unitor, the naturality of the counit of `L` at `E ⊗ 1_T` (`runitCounit_isModif`), the associator,
and `runitAssoc_block_isModif_weak` whiskered by `L•_{(−)⊗T}`. -/
theorem runitInvTensor_block_isModif_weak {r r' : B} (E : r ⟶ r') (T : B) :
    IsModif (whiskerNatLeft (𝟙 T) ((runitEquiv B).inv.naturality E)) (compNat ((runitEquiv B).inv.naturality (𝟙 T ⊗ₘ E)) (assocNat (𝟙 T) E (𝟙 (unitObj B)))) (runitInvTensor T r').hom (runitInvTensor T r).hom := by
  unfold runitInvTensor
  exact (IsModif.leftUnitor_inv _).comp (((runitCounit_isModif (𝟙 T ⊗ₘ E)).symm.whiskerRight _).comp ((IsModif.associator _ _ _).comp ((runitAssoc_block_isModif_weak E T).whiskerLeft _)))

/-- Mirror of `k2Gen_lunitInvTensor_isModif` (`SortBotLevelsCoevLambda`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(A1)** in the toolkit's form: the modification axiom of `runitInvTensor` from `k2MirrorGen W f`. -/
theorem k2MirrorGen_runitInvTensor_isModif {X Y : B} (f : X ⟶ Y) (W : B) :
    IsModif (k2MirrorGen W f) (compNat ((runitEquiv B).inv.naturality (𝟙 W ⊗ₘ f)) (assocNat (𝟙 W) f (𝟙 (unitObj B)))) (runitInvTensor W Y).hom (runitInvTensor W X).hom := by
  rw [k2MirrorGen_eq_whiskerNatLeft]
  exact runitInvTensor_block_isModif_weak f W

/-- Mirror of `lunitInvTensor_natural_left` (`SortBotLevelsCoevLambda`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(A1), hom form**: `k2MirrorGen W f` followed by `runitInvTensor X W` equals `runitInvTensor Y W` followed by the naturality of `L•` at
`f ⊗ 1_W` and `a_{I,−,W}` past `f` (`(k8MirrorGen I f W)⁻¹`), with the associators of `⊙` between. -/
theorem runitInvTensor_natural_right {X Y : B} (f : X ⟶ Y) (W : B) :
    (k2MirrorGen W f).hom ≫ (runitInvTensor W X).hom ▷ (𝟙 W ⊗ₘ (f ⊗ₘ 𝟙 (unitObj B))) =
      (𝟙 W ⊗ₘ f) ◁ (runitInvTensor W Y).hom ≫ (α_ _ _ _).inv ≫ ((runitEquiv B).inv.naturality (𝟙 W ⊗ₘ f)).hom ▷ assoc W Y (unitObj B) ≫ (α_ _ _ _).hom ≫ runitInv (W ⊗ X) ◁ (k8MirrorGen W f (unitObj B)).inv ≫ (α_ _ _ _).inv := by
  have h := (k2MirrorGen_runitInvTensor_isModif f W).eq
  erw [compNat_hom] at h
  exact h.symm

end Weak

end Cattrace.MonoidalBicategory
