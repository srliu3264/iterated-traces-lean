import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.Gray.InterchangerTensor

/-! # Fuse lemma (b): the stage lemmas of the content direction (a3502's statements, a1c63's proofs)

`slideOverT W z T` (the sink block `a• ⊙ (W ⊗ U_{z⊗T}) ⊙ L_{z⊗T}` slides over the strand `z`) is, up to the unit-strand
bookkeeping and the tensorators, the content `W` passing the three letters `a•_{X,z,T}`, `b_{X,z} ⊗ U_T`, `a_{z,X,T}` of the
crossing. Read with the crossing letters as the `x`/`y` sides and the content words as the `s`/`t` sides (the TRANSPOSED
reading of `IsModif`: `n : x ≫ s ≅ t ≫ y`), the three passes are the squares `assocInvPass`, `braidPass`, `assocPass`
below, `compNat` composes the CONTENT (`W' ≫ F`) and `squarePaste` composes the LETTERS. Fuse lemma (b) is then the
statement that the fuse `(W' ⊗ U) ≫ (F ⊗ U) ≅ (W' ≫ F) ⊗ U` is a modification between the pasted passes of the pieces and
the pass of the composite — which is the composition axiom `naturality_comp` of the pseudonatural transformations `a•`,
`b`, `a`, read as `IsModif` (G1), with the unit `𝟙 z ≫ 𝟙 z ⟶ 𝟙 z` fixed by `naturality_naturality` (G2), transported through
`− ⊗ U_T` (G3) and glued along the letters (G4). The concrete instances S1–S3 are what the assembly of (b) consumes.

Statements verbatim from `FuseB_stage_stmts.lean` (frozen); the definitions are final (the assembly refers to them). -/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory

section Generic

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- **(G1) The composition axiom of a strong transformation as a modification** (transposed reading): along a composite
`f ≫ g`, the pasting `compNat (θ.naturality f).symm (θ.naturality g).symm` of the (inverse) naturality squares and the
square `(θ.naturality (f ≫ g)).symm` satisfy the axiom with the inverse composition constraints `K_{f,g}⁻¹`, `H_{f,g}⁻¹`
as the 2-cells: `θ_P ◁ K_{f,g}⁻¹ ≫ θ_{f≫g}⁻¹ = (compNat θ_f⁻¹ θ_g⁻¹).hom ≫ H_{f,g}⁻¹ ▷ θ_R`.

**Proof.** `StrongTrans.naturality_comp` inverted (`Iso.inv` of both sides, `compNat_hom`). ∎ -/
theorem Pseudofunctor.StrongTrans.naturality_comp_isModif {H K : C ⥤ᵖ D} (θ : Pseudofunctor.StrongTrans H K)
    {P Q R : C} (f : P ⟶ Q) (g : Q ⟶ R) :
    IsModif (compNat (θ.naturality f).symm (θ.naturality g).symm) (θ.naturality (f ≫ g)).symm
      (K.mapComp f g).inv (H.mapComp f g).inv := by
  unfold IsModif
  rw [θ.naturality_comp_iso f g]
  simp only [compNat_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc, whiskerLeft_inv_hom_assoc]

/-- **(G2) The naturality of the naturality squares as a modification** (transposed reading): along a 2-cell `η : f ⟶ g`,
`(θ.naturality f).symm` and `(θ.naturality g).symm` satisfy the axiom with `K.map₂ η`, `H.map₂ η`:
`θ_P ◁ K η ≫ θ_g⁻¹ = θ_f⁻¹ ≫ H η ▷ θ_Q`.

**Proof.** `StrongTrans.naturality_naturality` conjugated by `θ_f⁻¹`, `θ_g⁻¹`. ∎ -/
theorem Pseudofunctor.StrongTrans.naturality_naturality_isModif {H K : C ⥤ᵖ D} (θ : Pseudofunctor.StrongTrans H K)
    {P Q : C} {f g : P ⟶ Q} (η : f ⟶ g) :
    IsModif (θ.naturality f).symm (θ.naturality g).symm (K.map₂ η) (H.map₂ η) := by
  unfold IsModif
  simp only [Iso.symm_hom]
  rw [eq_comm, Iso.inv_comp_eq, ← Category.assoc, ← θ.naturality_naturality η, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- **(G4) Vertical pasting of modifications**: two modifications whose middle 2-cells agree (`σ`'s `s`-side is `τ`'s
`t`-side, both changed by `θ'`) paste to a modification of the `squarePaste`s:
`(a ≫ b) ◁ θ'' ≫ (squarePaste σ' τ').hom = (squarePaste σ τ).hom ≫ θ ▷ (a' ≫ b')`.

**Proof.** `squarePaste_hom`; the two axioms whiskered by `a`, resp. `b'`, and the associators. ∎ -/
theorem IsModif.squarePaste {X X' X'' Y Y' Y'' : C} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w w₁ : X ⟶ Y} {w' w₁' : X' ⟶ Y'} {w'' w₁'' : X'' ⟶ Y''}
    {σ : a ≫ w' ≅ w ≫ a'} {σ' : a ≫ w₁' ≅ w₁ ≫ a'} {τ : b ≫ w'' ≅ w' ≫ b'} {τ' : b ≫ w₁'' ≅ w₁' ≫ b'}
    {θ : w ⟶ w₁} {θ' : w' ⟶ w₁'} {θ'' : w'' ⟶ w₁''}
    (h₁ : IsModif σ σ' θ' θ) (h₂ : IsModif τ τ' θ'' θ') :
    IsModif (squarePaste σ τ) (squarePaste σ' τ') θ'' θ := by
  unfold IsModif at *
  simp only [squarePaste_hom, Category.assoc]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, h₂, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h₁, comp_whiskerRight_assoc,
    associator_naturality_left]

/-- (Helper, a1c63) Isomorphisms `φ : t ≅ t₁`, `φ' : t' ≅ t₁'` of the lower sides pass through the modification axiom,
conjugating the lower 2-cell: `IsModif (n ≪≫ φ ▷ y) (n' ≪≫ φ' ▷ y) θ (φ⁻¹ ≫ θ' ≫ φ')`. -/
theorem IsModif.conjLower {P Q R S : C} {x : P ⟶ Q} {y : S ⟶ R} {s s' : Q ⟶ R} {t t' : P ⟶ S} {n : x ≫ s ≅ t ≫ y}
    {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ') {t₁ t₁' : P ⟶ S} (φ : t ≅ t₁)
    (φ' : t' ≅ t₁') :
    IsModif (n ≪≫ whiskerRightIso φ y) (n' ≪≫ whiskerRightIso φ' y) θ (φ.inv ≫ θ' ≫ φ'.hom) := by
  unfold IsModif at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h, hom_inv_whiskerRight_assoc]

end Generic

section Concrete

open BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **(G3) Transport of a modification through `− ⊗ U_T`**: if the pasting `compNat n₁ n₂` and `n` satisfy the axiom
with the 2-cells `θ : s₁ ≫ s₂ ≅ s`, `θ' : t₁ ≫ t₂ ≅ t`, then so do their `whiskerNatRight (−) (𝟙 T)`s, with the
tensorators `(s₁ ⊗ U) ≫ (s₂ ⊗ U) ≅ (s₁ ≫ s₂) ⊗ U ≅ s ⊗ U` (`tensorRightComp`, `trWhisk`).

**Proof.** `whiskerNatRight n k = postNat ⊗ (Iso.prod n (ρ_ k ≪≫ (λ_ k).symm))` (`whiskerNatRight_eq_postNat`);
`IsModif.mapComp (tensorFun B)` turns `postNat ⊗ (compNat …)` into `compNat (postNat ⊗ …) (postNat ⊗ …)` with the
`mapComp`s; `IsModif.map₂ (tensorFun B)` of `IsModif.prod h (unit square of 𝟙 T)` with `compNat (ρλ (𝟙 T)) (ρλ (𝟙 T))`
against `ρλ (𝟙 T)` along `λ_ (𝟙 T)` (coherence); `tensorRightComp = mapComp⁻¹ ≪≫ map₂Iso (prod refl (λ_ (𝟙 T)))`. ∎
(As compiled: through the pseudofunctor `tensorRight T = − ⊗ U_T`, `IsModif.mapComp`, `IsModif.map₂`,
`postNat_tensorRight`, `tensorRight_mapComp_inv_eq`, `tensorRight_map₂`.) -/
theorem whiskerNatRight_compNat_isModif {P Q R S U V : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {s : Q ⟶ S}
    {t₁ : P ⟶ U} {y₁ : U ⟶ R} {t₂ : U ⟶ V} {y : V ⟶ S} {t : P ⟶ V}
    {n₁ : x ≫ s₁ ≅ t₁ ≫ y₁} {n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y} {n : x ≫ s ≅ t ≫ y} (θ : s₁ ≫ s₂ ≅ s) (θ' : t₁ ≫ t₂ ≅ t)
    (h : IsModif (compNat n₁ n₂) n θ.hom θ'.hom) (T : B) :
    IsModif (compNat (whiskerNatRight n₁ (𝟙 T)) (whiskerNatRight n₂ (𝟙 T))) (whiskerNatRight n (𝟙 T))
      (tensorRightComp s₁ s₂ T ≪≫ trWhisk θ T).hom (tensorRightComp t₁ t₂ T ≪≫ trWhisk θ' T).hom := by
  have h₁ := (IsModif.symm (θ := (tensorRight T).mapComp s₁ s₂) (θ' := (tensorRight T).mapComp t₁ t₂)
    (IsModif.mapComp (tensorRight T) n₁ n₂)).comp (IsModif.map₂ (tensorRight T) h)
  simp only [postNat_tensorRight, tensorRight_mapComp_inv_eq, tensorRight_map₂, tensorRight_obj, tensorRight_map] at h₁
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact h₁

/-- (Helper, a1c63) The unit constraint `ι = ⊗.mapId (z, T) : U_z ⊗ U_T ≅ U_{z⊗T}` against the unitor of `U_{z⊗T}`:
`(ι⁻¹ ▷ U) ; ((U_z ⊗ U_T) ◁ ι⁻¹) ; χ⁻¹ ; ⊗(λ, λ) ; ι = λ_{U_{z⊗T}}` (`map₂_left_unitor` of `⊗` at `𝟙 (z, T)`, one
`whisker_exchange`, the naturality of `λ`). -/
theorem tensor_mapId_unit (z T : B) :
    ((tensorFun B).mapId (z, T)).inv ▷ 𝟙 (z ⊗ T) ≫ (𝟙 z ⊗ₘ 𝟙 T) ◁ ((tensorFun B).mapId (z, T)).inv ≫
        ((tensorFun B).mapComp (𝟙 z ×ₘ 𝟙 T) (𝟙 z ×ₘ 𝟙 T)).inv ≫
        (tensorFun B).map₂ ((λ_ (𝟙 z)).hom ×ₘ (λ_ (𝟙 T)).hom) ≫ ((tensorFun B).mapId (z, T)).hom =
      (λ_ (𝟙 (z ⊗ T))).hom := by
  have h : (tensorFun B).map₂ ((λ_ (𝟙 z)).hom ×ₘ (λ_ (𝟙 T)).hom) =
      ((tensorFun B).mapComp (𝟙 z ×ₘ 𝟙 T) (𝟙 z ×ₘ 𝟙 T)).hom ≫ ((tensorFun B).mapId (z, T)).hom ▷ (𝟙 z ⊗ₘ 𝟙 T) ≫
        (λ_ (𝟙 z ⊗ₘ 𝟙 T)).hom :=
    (tensorFun B).map₂_left_unitor (𝟙 (z, T))
  have e₁ : (𝟙 z ⊗ₘ 𝟙 T) ◁ ((tensorFun B).mapId (z, T)).inv ≫ ((tensorFun B).mapId (z, T)).hom ▷ (𝟙 z ⊗ₘ 𝟙 T) =
      ((tensorFun B).mapId (z, T)).hom ▷ 𝟙 (z ⊗ T) ≫ 𝟙 (z ⊗ T) ◁ ((tensorFun B).mapId (z, T)).inv :=
    whisker_exchange _ _
  have e₂ : 𝟙 (z ⊗ T) ◁ ((tensorFun B).mapId (z, T)).inv ≫ (λ_ (𝟙 z ⊗ₘ 𝟙 T)).hom =
      (λ_ (𝟙 (z ⊗ T))).hom ≫ ((tensorFun B).mapId (z, T)).inv :=
    leftUnitor_naturality _
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% e₁, inv_hom_whiskerRight_assoc, reassoc_of% e₂, Iso.inv_hom_id, Category.comp_id]

/-! ### The three passes of a content `W : X ⟶ X'` through the letters of the crossing `⟦X ▷ z⟧`, rest `T`
(the transposed squares: letters on the `x`/`y` sides, content words on the `s`/`t` sides). -/

/-- The content `W` passes `a•_{X,z,T}`, read from the merged box `W ⊗ U_{z⊗T}`:
`a•_{X,z,T} ⊙ ((W ⊗ U_z) ⊗ U_T) ≅ (W ⊗ U_{z⊗T}) ⊙ a•_{X',z,T}` (`assocInvNat W (𝟙 z) (𝟙 T)` reversed, `tensorIdRight`). -/
def assocInvPass {X X' : B} (W : X ⟶ X') (z T : B) :
    assocInv X z T ≫ ((W ⊗ₘ 𝟙 z) ⊗ₘ 𝟙 T) ≅ (W ⊗ₘ 𝟙 (z ⊗ T)) ≫ assocInv X' z T :=
  (assocInvNat W (𝟙 z) (𝟙 T)).symm ≪≫ whiskerRightIso (tensorIdRight W z T) (assocInv X' z T)

/-- The content `W` passes `b_{X,z} ⊗ U_T`: `(b_{X,z} ⊗ U_T) ⊙ ((U_z ⊗ W) ⊗ U_T) ≅ ((W ⊗ U_z) ⊗ U_T) ⊙ (b_{X',z} ⊗ U_T)`
(`braidNat W (𝟙 z)` reversed, whiskered by `U_T`). -/
def braidPass {X X' : B} (W : X ⟶ X') (z T : B) :
    (braid X z ⊗ₘ 𝟙 T) ≫ ((𝟙 z ⊗ₘ W) ⊗ₘ 𝟙 T) ≅ ((W ⊗ₘ 𝟙 z) ⊗ₘ 𝟙 T) ≫ (braid X' z ⊗ₘ 𝟙 T) :=
  whiskerNatRight (braidNat W (𝟙 z)).symm (𝟙 T)

/-- The content `W` passes `a_{z,X,T}`: `a_{z,X,T} ⊙ (U_z ⊗ (W ⊗ U_T)) ≅ ((U_z ⊗ W) ⊗ U_T) ⊙ a_{z,X',T}`
(`assocNat (𝟙 z) W (𝟙 T)` reversed). -/
def assocPass {X X' : B} (W : X ⟶ X') (z T : B) :
    assoc z X T ≫ (𝟙 z ⊗ₘ (W ⊗ₘ 𝟙 T)) ≅ ((𝟙 z ⊗ₘ W) ⊗ₘ 𝟙 T) ≫ assoc z X' T :=
  (assocNat (𝟙 z) W (𝟙 T)).symm

/-- **(S1)** The pass of a composite content through `a•` is the pasting of the passes of its pieces, with the tensorators
`(W' ⊗ U) ≫ (F ⊗ U) ≅ (W' ≫ F) ⊗ U` as the 2-cells (G1 for `a•` at `(W' ×ₘ (𝟙 z ×ₘ 𝟙 T))`, `(F ×ₘ …)`; G2 along
`λ_ (𝟙 z)`, `λ_ (𝟙 T)`; the unit constraint `tensorIdRight` of the merged box, by `mapComp`-naturality). -/
theorem assocInvPass_comp_isModif {X X' X'' : B} (W' : X ⟶ X') (F : X' ⟶ X'') (z T : B) :
    IsModif (compNat (assocInvPass W' z T) (assocInvPass F z T)) (assocInvPass (W' ≫ F) z T)
      (tensorRightComp (W' ⊗ₘ 𝟙 z) (F ⊗ₘ 𝟙 z) T ≪≫ trWhisk (tensorRightComp W' F z) T).hom
      (tensorRightComp W' F (z ⊗ T)).hom := by
  -- G1 and G2 for `a•` at `(W' ×ₘ (𝟙 z ×ₘ 𝟙 T))`, `(F ×ₘ (𝟙 z ×ₘ 𝟙 T))`, along `λ_ (𝟙 z)`, `λ_ (𝟙 T)`
  have h₁ := (Pseudofunctor.StrongTrans.naturality_comp_isModif (assocEquiv B).inv (W' ×ₘ (𝟙 z ×ₘ 𝟙 T))
      (F ×ₘ (𝟙 z ×ₘ 𝟙 T))).comp
    (Pseudofunctor.StrongTrans.naturality_naturality_isModif (assocEquiv B).inv
      (𝟙 (W' ≫ F) ×ₘ ((λ_ (𝟙 z)).hom ×ₘ (λ_ (𝟙 T)).hom) :
        (W' ×ₘ (𝟙 z ×ₘ 𝟙 T)) ≫ (F ×ₘ (𝟙 z ×ₘ 𝟙 T)) ⟶ (W' ≫ F) ×ₘ (𝟙 z ×ₘ 𝟙 T)))
  -- the unit constraints `tensorIdRight` of the merged boxes on the lower sides
  have h₂ := h₁.conjLower (whiskerLeftIso (W' ⊗ₘ (𝟙 z ⊗ₘ 𝟙 T)) (tensorIdRight F z T) ≪≫
      whiskerRightIso (tensorIdRight W' z T) (F ⊗ₘ 𝟙 (z ⊗ T))) (tensorIdRight (W' ≫ F) z T)
  -- the squares
  have hsq : compNat (assocInvPass W' z T) (assocInvPass F z T) =
      compNat (assocInvNat W' (𝟙 z) (𝟙 T)).symm (assocInvNat F (𝟙 z) (𝟙 T)).symm ≪≫
        whiskerRightIso (whiskerLeftIso (W' ⊗ₘ (𝟙 z ⊗ₘ 𝟙 T)) (tensorIdRight F z T) ≪≫
          whiskerRightIso (tensorIdRight W' z T) (F ⊗ₘ 𝟙 (z ⊗ T))) (assocInv X'' z T) := by
    unfold assocInvPass
    rw [compNat_conj_lower, compNat_conj_lower₂, Iso.trans_assoc]
    congr 1
    ext
    simp
  -- the raw 2-cells of `⊗ ∘ (⊗ × 1)` and `⊗ ∘ (1 × ⊗)`, written through `⊗` alone
  have rawS : ((assocSource B (tensorFun B)).mapComp (W' ×ₘ (𝟙 z ×ₘ 𝟙 T)) (F ×ₘ (𝟙 z ×ₘ 𝟙 T))).inv ≫
      (assocSource B (tensorFun B)).map₂ (𝟙 (W' ≫ F) ×ₘ ((λ_ (𝟙 z)).hom ×ₘ (λ_ (𝟙 T)).hom)) =
      ((((tensorFun B).mapComp ((W' ⊗ₘ 𝟙 z) ×ₘ 𝟙 T) ((F ⊗ₘ 𝟙 z) ×ₘ 𝟙 T)).inv ≫
        (tensorFun B).map₂ (((tensorFun B).mapComp (W' ×ₘ 𝟙 z) (F ×ₘ 𝟙 z)).inv ×ₘ 𝟙 (𝟙 T ≫ 𝟙 T))) ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (W' ≫ F) ×ₘ (λ_ (𝟙 z)).hom) ×ₘ (λ_ (𝟙 T)).hom) :
        ((W' ⊗ₘ 𝟙 z) ⊗ₘ 𝟙 T) ≫ ((F ⊗ₘ 𝟙 z) ⊗ₘ 𝟙 T) ⟶ ((W' ≫ F) ⊗ₘ 𝟙 z) ⊗ₘ 𝟙 T) := by
    rw [assocSource_mapComp_inv, assocSource_map₂]
    rfl
  -- the upper 2-cell: the tensorators of `⊗ ∘ (⊗ × 1)`
  have e_s : (tensorRightComp (W' ⊗ₘ 𝟙 z) (F ⊗ₘ 𝟙 z) T ≪≫ trWhisk (tensorRightComp W' F z) T).hom =
      ((assocSource B (tensorFun B)).mapComp (W' ×ₘ (𝟙 z ×ₘ 𝟙 T)) (F ×ₘ (𝟙 z ×ₘ 𝟙 T))).inv ≫
        (assocSource B (tensorFun B)).map₂ (𝟙 (W' ≫ F) ×ₘ ((λ_ (𝟙 z)).hom ×ₘ (λ_ (𝟙 T)).hom)) := by
    rw [rawS]
    simp only [Iso.trans_hom, tensorRightComp, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
      Category.assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    refine Prod.ext ?_ ?_ <;> simp
  -- the lower 2-cell: the tensorator of `⊗ ∘ (1 × ⊗)` (written through `⊗` alone, `assocTarget_mapComp_inv`,
  -- `assocTarget_map₂` being `rfl`) conjugated by `tensorIdRight`
  have e_t : (tensorRightComp W' F (z ⊗ T)).hom =
      (whiskerLeftIso (W' ⊗ₘ (𝟙 z ⊗ₘ 𝟙 T)) (tensorIdRight F z T) ≪≫
          whiskerRightIso (tensorIdRight W' z T) (F ⊗ₘ 𝟙 (z ⊗ T))).inv ≫
        ((((tensorFun B).mapComp (W' ×ₘ (𝟙 z ⊗ₘ 𝟙 T)) (F ×ₘ (𝟙 z ⊗ₘ 𝟙 T))).inv ≫
            (tensorFun B).map₂ (𝟙 (W' ≫ F) ×ₘ ((tensorFun B).mapComp (𝟙 z ×ₘ 𝟙 T) (𝟙 z ×ₘ 𝟙 T)).inv)) ≫
          (tensorFun B).map₂ (𝟙 (W' ≫ F) ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 z)).hom ×ₘ (λ_ (𝟙 T)).hom))) ≫
        (tensorIdRight (W' ≫ F) z T).hom := by
    simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, tensorIdRight, tensorRightComp, Iso.trans_hom,
      Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
      Iso.refl_inv, Category.assoc]
    rw [map₂_whiskerRight_eq, whiskerLeft_map₂_eq]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    refine Prod.ext ?_ ?_
    · simp
    · exact (tensor_mapId_unit z T).symm
  rw [hsq]
  unfold assocInvPass
  rw [e_s, e_t]
  exact h₂

/-- **(S2)** The pass of a composite content through `b ⊗ U_T` is the pasting of the passes of its pieces (G1 for `b` at
`(W' ×ₘ 𝟙 z)`, `(F ×ₘ 𝟙 z)`, G2 along `λ_ (𝟙 z)`, giving `tensorRightComp W' F z`, `tensorLeftComp z W' F`; then G3). -/
theorem braidPass_comp_isModif {X X' X'' : B} (W' : X ⟶ X') (F : X' ⟶ X'') (z T : B) :
    IsModif (compNat (braidPass W' z T) (braidPass F z T)) (braidPass (W' ≫ F) z T)
      (tensorRightComp (𝟙 z ⊗ₘ W') (𝟙 z ⊗ₘ F) T ≪≫ trWhisk (tensorLeftComp z W' F) T).hom
      (tensorRightComp (W' ⊗ₘ 𝟙 z) (F ⊗ₘ 𝟙 z) T ≪≫ trWhisk (tensorRightComp W' F z) T).hom := by
  -- G1 and G2 for `b` at `(W' ×ₘ 𝟙 z)`, `(F ×ₘ 𝟙 z)`, along `λ_ (𝟙 z)`
  have h₁ := (Pseudofunctor.StrongTrans.naturality_comp_isModif (braidEquiv B).hom (W' ×ₘ 𝟙 z) (F ×ₘ 𝟙 z)).comp
    (Pseudofunctor.StrongTrans.naturality_naturality_isModif (braidEquiv B).hom
      (𝟙 (W' ≫ F) ×ₘ (λ_ (𝟙 z)).hom : (W' ×ₘ 𝟙 z) ≫ (F ×ₘ 𝟙 z) ⟶ (W' ≫ F) ×ₘ 𝟙 z))
  have e₁ : ((braidTarget B (tensorFun B)).mapComp (W' ×ₘ 𝟙 z) (F ×ₘ 𝟙 z)).inv ≫
      (braidTarget B (tensorFun B)).map₂ (𝟙 (W' ≫ F) ×ₘ (λ_ (𝟙 z)).hom) = (tensorLeftComp z W' F).hom := by
    rw [braidTarget_mapComp_inv']
    rfl
  have e₂ : ((tensorFun B).mapComp (W' ×ₘ 𝟙 z) (F ×ₘ 𝟙 z)).inv ≫
      (tensorFun B).map₂ (𝟙 (W' ≫ F) ×ₘ (λ_ (𝟙 z)).hom) = (tensorRightComp W' F z).hom := rfl
  rw [e₁, e₂] at h₁
  unfold braidPass
  exact whiskerNatRight_compNat_isModif (tensorLeftComp z W' F) (tensorRightComp W' F z) h₁ T

/-- **(S3)** The pass of a composite content through `a` is the pasting of the passes of its pieces (G1 for `a` at
`(𝟙 z ×ₘ (W' ×ₘ 𝟙 T))`, `(𝟙 z ×ₘ (F ×ₘ 𝟙 T))`, G2 along `λ_ (𝟙 z)`, `λ_ (𝟙 T)`). -/
theorem assocPass_comp_isModif {X X' X'' : B} (W' : X ⟶ X') (F : X' ⟶ X'') (z T : B) :
    IsModif (compNat (assocPass W' z T) (assocPass F z T)) (assocPass (W' ≫ F) z T)
      (tensorLeftComp z (W' ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) ≪≫ tlWhisk z (tensorRightComp W' F T)).hom
      (tensorRightComp (𝟙 z ⊗ₘ W') (𝟙 z ⊗ₘ F) T ≪≫ trWhisk (tensorLeftComp z W' F) T).hom := by
  -- G1 and G2 for `a` at `(𝟙 z ×ₘ (W' ×ₘ 𝟙 T))`, `(𝟙 z ×ₘ (F ×ₘ 𝟙 T))`, along `λ_ (𝟙 z)`, `λ_ (𝟙 T)`
  have h₁ := (Pseudofunctor.StrongTrans.naturality_comp_isModif (assocEquiv B).hom (𝟙 z ×ₘ (W' ×ₘ 𝟙 T))
      (𝟙 z ×ₘ (F ×ₘ 𝟙 T))).comp
    (Pseudofunctor.StrongTrans.naturality_naturality_isModif (assocEquiv B).hom
      ((λ_ (𝟙 z)).hom ×ₘ (𝟙 (W' ≫ F) ×ₘ (λ_ (𝟙 T)).hom) :
        (𝟙 z ×ₘ (W' ×ₘ 𝟙 T)) ≫ (𝟙 z ×ₘ (F ×ₘ 𝟙 T)) ⟶ 𝟙 z ×ₘ ((W' ≫ F) ×ₘ 𝟙 T)))
  have rawT : ((assocTarget B (tensorFun B)).mapComp (𝟙 z ×ₘ (W' ×ₘ 𝟙 T)) (𝟙 z ×ₘ (F ×ₘ 𝟙 T))).inv ≫
      (assocTarget B (tensorFun B)).map₂ ((λ_ (𝟙 z)).hom ×ₘ (𝟙 (W' ≫ F) ×ₘ (λ_ (𝟙 T)).hom)) =
      ((((tensorFun B).mapComp (𝟙 z ×ₘ (W' ⊗ₘ 𝟙 T)) (𝟙 z ×ₘ (F ⊗ₘ 𝟙 T))).inv ≫
        (tensorFun B).map₂ (𝟙 (𝟙 z ≫ 𝟙 z) ×ₘ ((tensorFun B).mapComp (W' ×ₘ 𝟙 T) (F ×ₘ 𝟙 T)).inv)) ≫
        (tensorFun B).map₂ ((λ_ (𝟙 z)).hom ×ₘ (tensorFun B).map₂ (𝟙 (W' ≫ F) ×ₘ (λ_ (𝟙 T)).hom)) :
        (𝟙 z ⊗ₘ (W' ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ (F ⊗ₘ 𝟙 T)) ⟶ 𝟙 z ⊗ₘ ((W' ≫ F) ⊗ₘ 𝟙 T)) := rfl
  have rawS : ((assocSource B (tensorFun B)).mapComp (𝟙 z ×ₘ (W' ×ₘ 𝟙 T)) (𝟙 z ×ₘ (F ×ₘ 𝟙 T))).inv ≫
      (assocSource B (tensorFun B)).map₂ ((λ_ (𝟙 z)).hom ×ₘ (𝟙 (W' ≫ F) ×ₘ (λ_ (𝟙 T)).hom)) =
      ((((tensorFun B).mapComp ((𝟙 z ⊗ₘ W') ×ₘ 𝟙 T) ((𝟙 z ⊗ₘ F) ×ₘ 𝟙 T)).inv ≫
        (tensorFun B).map₂ (((tensorFun B).mapComp (𝟙 z ×ₘ W') (𝟙 z ×ₘ F)).inv ×ₘ 𝟙 (𝟙 T ≫ 𝟙 T))) ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 z)).hom ×ₘ 𝟙 (W' ≫ F)) ×ₘ (λ_ (𝟙 T)).hom) :
        ((𝟙 z ⊗ₘ W') ⊗ₘ 𝟙 T) ≫ ((𝟙 z ⊗ₘ F) ⊗ₘ 𝟙 T) ⟶ (𝟙 z ⊗ₘ (W' ≫ F)) ⊗ₘ 𝟙 T) := by
    rw [assocSource_mapComp_inv, assocSource_map₂]
    rfl
  have e_s : (tensorLeftComp z (W' ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) ≪≫ tlWhisk z (tensorRightComp W' F T)).hom =
      ((assocTarget B (tensorFun B)).mapComp (𝟙 z ×ₘ (W' ×ₘ 𝟙 T)) (𝟙 z ×ₘ (F ×ₘ 𝟙 T))).inv ≫
        (assocTarget B (tensorFun B)).map₂ ((λ_ (𝟙 z)).hom ×ₘ (𝟙 (W' ≫ F) ×ₘ (λ_ (𝟙 T)).hom)) := by
    rw [rawT]
    simp only [Iso.trans_hom, tensorLeftComp, tensorRightComp, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom, Category.assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    refine Prod.ext ?_ ?_ <;> simp
  have e_t : (tensorRightComp (𝟙 z ⊗ₘ W') (𝟙 z ⊗ₘ F) T ≪≫ trWhisk (tensorLeftComp z W' F) T).hom =
      ((assocSource B (tensorFun B)).mapComp (𝟙 z ×ₘ (W' ×ₘ 𝟙 T)) (𝟙 z ×ₘ (F ×ₘ 𝟙 T))).inv ≫
        (assocSource B (tensorFun B)).map₂ ((λ_ (𝟙 z)).hom ×ₘ (𝟙 (W' ≫ F) ×ₘ (λ_ (𝟙 T)).hom)) := by
    rw [rawS]
    simp only [Iso.trans_hom, tensorLeftComp, tensorRightComp, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom, Category.assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    refine Prod.ext ?_ ?_ <;> simp
  unfold assocPass
  rw [e_s, e_t]
  exact h₁

end Concrete

end Cattrace
