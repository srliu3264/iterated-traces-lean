import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Fuse
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseStages
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv

/-!
# The slot bricks at the closed slot, part `FuseCore`: the core forms of the sink and slot slides

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (imports the parts `Fuse` and `FuseStages`; `Fuse` itself
stays as it is for its importers). Fuse lemma (b) — the slide of the fused sink `Z ⊙ (P ⊗ U) ⊙ C*_2` over a strand is the
unfuse, the slides of its pieces and the fuse — is proved on a *core form* of the slides: every slide is the unit-strand
bookkeeping (`unitCross`: the counit of `a`, Stay's `λ`, the unit `u_z : b_{I,z} ⊙ R_z ≅ L_z`, the tensorator, Stay's `μ`,
building the unit strand's crossing `a•_{I,z,T} ⊙ (b_{I,z} ⊗ U_T) ⊙ a_{z,I,T}`), then the content passing the three letters
of the crossing (`corePass W z T`, the `squarePaste` of `FuseStages`' passes `assocInvPass`, `braidPass`, `assocPass`),
then the regrouping tensorator. This module:

* `Pseudofunctor.map₂_shape₂₃` (generic): a pseudofunctor applied to "a unit cell creates a letter, then a square passes
  it", in the bracketing of `trComp₂₃`; with the `rfl` bridges `tensorRightComp_eq_mapComp_symm`, `trWhisk_eq_map₂Iso`,
  `trComp₂₂_eq_postNat` it gives the braid stage `trComp₂₃_sinkSlideUp` of `sinkSlideUpBlockT` (`sinkSlideUp_eq`,
  `braidPass_inv_eq`).
* `corePass`, `corePassSplit` (the content in the split box `W ⊗ (U_z ⊗ U_T)`), `corePass_eq_split`, `unitCross`.
* **`sinkSlideUpBlockT_eq_core`** / **`sinkSlideUpBlockT_eq_core'`**: the block slide `sinkSlideUpBlockT F Z T` (any sink
  `F : Y ⟶ I`) in core form, split resp. merged box — the unit-strand cells moved before the content's passes by
  `whisker_exchange`; `sinkSlideUpT_eq_block` (the pair's `sinkSlideUpT`, hence `slideOverT`, is the block slide under `a•`).
* **`slotOverT_eq_core`**: the slot slide `slotOverT Z z T` in core form (coherence).
* (v2) **the core law for a composite sink**: `corePass_comp_isModif` / `corePass_comp` (the pass of `K ≫ F` is the pasting
  of the passes of `K` and `F`, with the fuse `tensorRightComp K F (z ⊗ T)` on the way in and the regrouping on the way out;
  `FuseStages`' S1–S3 pasted along the letters by `IsModif.squarePaste`, `compNat_squarePaste`), `tensorLeftComp_assoc` and
  `tensorLeftComp_regroup` (the associativity of the tensorator of `U_Z ⊗ −`), and **`sinkSlideUpBlockT_comp K F Z T`**:
  the block slide of `K ≫ F` is the unfuse, the slide of `F` under `K ⊗ U`, the content `K` passing the crossing created
  by it (`corePass K Z T`), and the regrouping of the two pieces with the fuse `tensorRightComp K F T`.

* (v3) **the two-piece law of `slideOverT`**: `slotSinkFuse W' F R : (a• ⊙ (W' ⊗ U_R) ⊙ a) ⊙ (a• ⊙ (F ⊗ U_R) ⊙ L_R) ≅
  a• ⊙ ((W' ⊙ F) ⊗ U_R) ⊙ L_R` (the unit of `a` cancelled, the tensorator), `slotSinkFuse_inv`; `Pseudofunctor.map₂_shape_slotFuse`
  (generic: a pseudofunctor on "fuse `s ⊙ f`, then insert `a ⊙ a•` in front" = "insert `a ⊙ a•` after `s`, pass `s ⊙ a`, fuse
  the two blocks"), its instance `slotFuse_tensorLeft` at `z ⊗ −` (`tensorLeft_mapComp_eq`), and the base identity
  `slotFuse_base` (two `whisker_exchange`, one `assocUnit` cancellation); **`slideOverT_comp W' F z T`**: the slide of the
  fused sink `W' ⊙ F` over `z` is the unfuse `slotSinkFuse W' F (z ⊗ T)`⁻¹, the slide of `F` under the slot block of `W'`,
  the slot block passing the crossing (`slotOverT W' z T`), and the regrouping with the fuse `slotSinkFuse W' F T` under
  `U_z ⊗ −` (`sinkSlideUpBlockT_comp`, `slotOverT_eq_core`, `slotFuse_tensorLeft`, two `whisker_exchange`).

* (v4) **fuse lemma (b)**: `assocNat_inv_eq` (the mate relation of `a`'s pseudonaturality cell, the twin of
  `assocInvNat_inv_eq`: `assocCounit_isModif`, the left triangle identity), the `U_W ⊗ −` helpers `map₂_id_prod_comp`,
  `map₂_id_prod_id`, `map₂_id_prod_whiskerRight_hom_inv`; **`slotBoxSinkFuse_eq_split Z P F R`**: the fuse of slot, box and
  sink is the box lowered into its slot (`slotBoxLower`⁻¹), the fuse of that slot with the sink (`slotSinkFuse (P ⊗ U) F R`),
  then the fuse of `Z` with the fused sink (`slotSinkFuse Z ((P ⊗ U) ⊙ F) R`) — hom-level form `slotBoxSinkFuse_split_aux`
  (the mate relation, two interchanges, the cancellations of `tensorIdRight`, the counit and `assocInvNat`); and
  **`slotBoxSinkFuse_slideOverT Z P F z T`** (side-B step 24; statement as in the G3 scratch `FuseLemmas.lean`): the slide
  of the fused sink `Z ⊙ (P ⊗ U) ⊙ F` is the unfuse, `slideOverT F z T` under slot and box, `boxOverT P z T`, `slotOverT Z z T`,
  the regrouping `tensorLeftComp₃` and the fuse under `U_z ⊗ −` — by `slideOverT_comp` twice, `slotBoxSinkFuse_eq_split`
  at `z ⊗ T` and at `T`, three `whisker_exchange` and the naturality of `tensorLeftComp` in both arguments.

* (v5) **the lifts of fuse lemma (b) for the side-B stage squares**: `Pseudofunctor.map₂_shape_slide` (generic: a
  pseudofunctor on the slide shape "unfuse, slide of the last piece, two passes, fuse behind the letter"), `tlComp_lift_slide`
  (the shape lifted through `U_X ⊗ −`: `tlComp₁₂ X S` is `tlComp₃₁ X θ`⁻¹, the lifted slide, `tlComp₂₂ X n₂`, `tlComp₂₂ X n₁`
  and `tlComp₃₁ X θ'`), `slide₃_rest_of` (the shape whiskered by the rest of the word, in the generated form
  `step ≫ Op_N = Op_{N-1} ≫ slide ≫ box across ≫ slot across`), `tlComp₂₂_symm`. Used by `g1eBStg24A`.

To come (FuseCore v6): `corePass_natural`, `sinkSlideUpBlockT_swap`, the step-28 twin.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

noncomputable section

section Generic

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- A pseudofunctor applied to the 2-to-3 shape "a unit cell `ι : b ≅ b₁ ⊙ c` creates a letter, then the square `n` passes
it": with the composition constraints at both ends, it is the created letter's cell under `F a` followed by the carried
square `postNat F n` whiskered by `F c` (the pseudofunctor laws `map₂_whisker_left/right`, `map₂_associator`). Stated at
the hom level in the bracketing of `trComp₂₃`, so that it applies to `− ⊗ T` by `Iso.ext`. -/
theorem Pseudofunctor.map₂_shape₂₃ {P Q R S Q' : C} {a : P ⟶ Q} {b : Q ⟶ S} {b₁ : Q ⟶ R} {c : R ⟶ S} {a' : P ⟶ Q'}
    {b₁' : Q' ⟶ R} (ι : b ≅ b₁ ≫ c) (n : a ≫ b₁ ≅ a' ≫ b₁') :
    (F.mapComp a b).inv ≫ F.map₂ (a ◁ ι.hom ≫ (α_ a b₁ c).inv ≫ n.hom ▷ c ≫ (α_ a' b₁' c).hom) ≫
        (F.mapComp a' (b₁' ≫ c)).hom ≫ F.map a' ◁ (F.mapComp b₁' c).hom =
      F.map a ◁ (F.map₂ ι.hom ≫ (F.mapComp b₁ c).hom) ≫ (α_ _ _ _).inv ≫
        (((F.mapComp a b₁).inv ≫ F.map₂ n.hom) ≫ (F.mapComp a' b₁').hom) ▷ F.map c ≫ (α_ _ _ _).hom := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_comp, comp_whiskerRight, whiskerLeft_inv_hom, Category.comp_id]


/-- A pseudofunctor applied to the slot-fuse shape: in the base, "fuse `s ⊙ f` by `χ₁`, insert `a ⊙ a•` in front by `χ₂`"
equals "insert `a ⊙ a•` after `s` (`ψ₁`), pass `s ⊙ a ≅ a ⊙ (a• ⊙ s ⊙ a)` (`h₂`), fuse the two blocks (`ψ₃`)" (the hypothesis
`H`); then the same holds for the images under `F` with its composition constraints in the places the slot bricks put them
(`map₂_whisker_left/right`, `map₂_associator`). Stated at the hom level, flattened. -/
theorem Pseudofunctor.map₂_shape_slotFuse {P X Y₀ Y₁ : C} {s : X ⟶ X} {f : X ⟶ Y₀} {l : Y₀ ⟶ Y₁} {a : X ⟶ P}
    {ai : P ⟶ X} {sf : X ⟶ Y₀} (ψ₁ : f ≫ l ≅ a ≫ (ai ≫ (f ≫ l))) (h₂ : s ≫ a ≅ a ≫ (ai ≫ (s ≫ a)))
    (ψ₃ : (ai ≫ (s ≫ a)) ≫ (ai ≫ (f ≫ l)) ≅ ai ≫ (sf ≫ l)) (χ₁ : s ≫ (f ≫ l) ≅ sf ≫ l)
    (χ₂ : sf ≫ l ≅ a ≫ (ai ≫ (sf ≫ l)))
    (H : χ₁ ≪≫ χ₂ = whiskerLeftIso s ψ₁ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso h₂ (ai ≫ (f ≫ l)) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso a ψ₃) :
    (F.mapComp s (f ≫ l)).inv ≫ F.map₂ χ₁.hom ≫ F.map₂ χ₂.hom ≫ (F.mapComp a (ai ≫ (sf ≫ l))).hom =
      F.map s ◁ F.map₂ ψ₁.hom ≫ F.map s ◁ (F.mapComp a (ai ≫ (f ≫ l))).hom ≫ (α_ _ _ _).inv ≫
        (F.mapComp s a).inv ▷ F.map (ai ≫ (f ≫ l)) ≫ F.map₂ h₂.hom ▷ F.map (ai ≫ (f ≫ l)) ≫
        (F.mapComp a (ai ≫ (s ≫ a))).hom ▷ F.map (ai ≫ (f ≫ l)) ≫ (α_ _ _ _).hom ≫
        F.map a ◁ (F.mapComp (ai ≫ (s ≫ a)) (ai ≫ (f ≫ l))).inv ≫ F.map a ◁ F.map₂ ψ₃.hom := by
  have h := congrArg (fun e : s ≫ (f ≫ l) ≅ a ≫ (ai ≫ (sf ≫ l)) => F.map₂ e.hom) H
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator,
    Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc] at h
  rw [← cancel_epi (F.mapComp s (f ≫ l)).hom, ← cancel_mono (F.mapComp a (ai ≫ (sf ≫ l))).inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  exact h

/-- A pseudofunctor applied to the slide shape of fuse lemma (b): if the slide `S` of a fused event `K ≅ s₁ ⊙ s₂ ⊙ s₃`
over the letter `c₀` is the unfuse, the slide `S₃` of the last piece, the passes `n₂`, `n₁` of the other two and the fuse
`θ'` behind the letter (`H`), the same holds for the images under `F` with its composition constraints in the places the
lifted bricks (`tlComp₁₂`, `tlComp₂₂`, `tlComp₃₁`) put them. Stated at the hom level, flattened. -/
theorem Pseudofunctor.map₂_shape_slide {P P₁ P₂ Q R R₁ R₂ : C} {K : P ⟶ Q} {c₀ : P ⟶ R} {y : R ⟶ Q}
    {s₁ : P ⟶ P₁} {s₂ : P₁ ⟶ P₂} {s₃ : P₂ ⟶ Q} {c₁ : P₁ ⟶ R₁} {c₂ : P₂ ⟶ R₂}
    {y₁ : R ⟶ R₁} {y₂ : R₁ ⟶ R₂} {y₃ : R₂ ⟶ Q}
    (S : K ≅ c₀ ≫ y) (θ : s₁ ≫ s₂ ≫ s₃ ≅ K) (S₃ : s₃ ≅ c₂ ≫ y₃) (n₂ : s₂ ≫ c₂ ≅ c₁ ≫ y₂) (n₁ : s₁ ≫ c₁ ≅ c₀ ≫ y₁)
    (θ' : y₁ ≫ y₂ ≫ y₃ ≅ y)
    (H : S = θ.symm ≪≫ whiskerLeftIso s₁ (whiskerLeftIso s₂ S₃) ≪≫
      whiskerLeftIso s₁ ((α_ s₂ c₂ y₃).symm ≪≫ whiskerRightIso n₂ y₃ ≪≫ α_ c₁ y₂ y₃) ≪≫
      (α_ s₁ c₁ (y₂ ≫ y₃)).symm ≪≫ whiskerRightIso n₁ (y₂ ≫ y₃) ≪≫ α_ c₀ y₁ (y₂ ≫ y₃) ≪≫ whiskerLeftIso c₀ θ') :
    F.map₂ S.hom ≫ (F.mapComp c₀ y).hom =
      F.map₂ θ.inv ≫ (F.mapComp s₁ (s₂ ≫ s₃)).hom ≫ F.map s₁ ◁ (F.mapComp s₂ s₃).hom ≫
        F.map s₁ ◁ F.map s₂ ◁ F.map₂ S₃.hom ≫ F.map s₁ ◁ F.map s₂ ◁ (F.mapComp c₂ y₃).hom ≫
        F.map s₁ ◁ (α_ _ _ _).inv ≫ F.map s₁ ◁ (F.mapComp s₂ c₂).inv ▷ F.map y₃ ≫
        F.map s₁ ◁ F.map₂ n₂.hom ▷ F.map y₃ ≫ F.map s₁ ◁ (F.mapComp c₁ y₂).hom ▷ F.map y₃ ≫
        F.map s₁ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
        (F.mapComp s₁ c₁).inv ▷ (F.map y₂ ≫ F.map y₃) ≫ F.map₂ n₁.hom ▷ (F.map y₂ ≫ F.map y₃) ≫
        (F.mapComp c₀ y₁).hom ▷ (F.map y₂ ≫ F.map y₃) ≫ (α_ _ _ _).hom ≫
        F.map c₀ ◁ F.map y₁ ◁ (F.mapComp y₂ y₃).inv ≫ F.map c₀ ◁ (F.mapComp y₁ (y₂ ≫ y₃)).inv ≫
        F.map c₀ ◁ F.map₂ θ'.hom := by
  have h := congrArg (fun e : K ≅ c₀ ≫ y => F.map₂ e.hom) H
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator,
    Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp,
    whiskerLeft_inv_hom_assoc] at h
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  iterate 10 congr 1
  calc _ = 𝟙 _ ⊗≫ ((F.map s₁ ≫ F.map c₁) ◁ (F.mapComp y₂ y₃).inv ≫
          ((F.mapComp s₁ c₁).inv ≫ F.map₂ n₁.hom ≫ (F.mapComp c₀ y₁).hom) ▷ F.map (y₂ ≫ y₃)) ⊗≫
          F.map c₀ ◁ (F.mapComp y₁ (y₂ ≫ y₃)).inv ⊗≫ F.map c₀ ◁ F.map₂ θ'.hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ (((F.mapComp s₁ c₁).inv ≫ F.map₂ n₁.hom ≫ (F.mapComp c₀ y₁).hom) ▷ (F.map y₂ ≫ F.map y₃) ≫
          (F.map c₀ ≫ F.map y₁) ◁ (F.mapComp y₂ y₃).inv) ⊗≫
          F.map c₀ ◁ (F.mapComp y₁ (y₂ ≫ y₃)).inv ⊗≫ F.map c₀ ◁ F.map₂ θ'.hom := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- The slide shape of fuse lemma (b) whiskered by the rest of the word, in the generated form
`step ≫ Op_N = Op_{N-1} ≫ slide ≫ box across ≫ slot across` with `Op = fuse⁻¹` (`H` as in `map₂_shape_slide`). -/
theorem slide₃_rest_of {P P₁ P₂ Q R R₁ R₂ Y : C} {K : P ⟶ Q} {c₀ : P ⟶ R} {y : R ⟶ Q}
    {s₁ : P ⟶ P₁} {s₂ : P₁ ⟶ P₂} {s₃ : P₂ ⟶ Q} {c₁ : P₁ ⟶ R₁} {c₂ : P₂ ⟶ R₂}
    {y₁ : R ⟶ R₁} {y₂ : R₁ ⟶ R₂} {y₃ : R₂ ⟶ Q}
    {S : K ≅ c₀ ≫ y} {θ : s₁ ≫ s₂ ≫ s₃ ≅ K} {S₃ : s₃ ≅ c₂ ≫ y₃} {n₂ : s₂ ≫ c₂ ≅ c₁ ≫ y₂} {n₁ : s₁ ≫ c₁ ≅ c₀ ≫ y₁}
    {θ' : y₁ ≫ y₂ ≫ y₃ ≅ y}
    (H : S = θ.symm ≪≫ whiskerLeftIso s₁ (whiskerLeftIso s₂ S₃) ≪≫
      whiskerLeftIso s₁ ((α_ s₂ c₂ y₃).symm ≪≫ whiskerRightIso n₂ y₃ ≪≫ α_ c₁ y₂ y₃) ≪≫
      (α_ s₁ c₁ (y₂ ≫ y₃)).symm ≪≫ whiskerRightIso n₁ (y₂ ≫ y₃) ≪≫ α_ c₀ y₁ (y₂ ≫ y₃) ≪≫ whiskerLeftIso c₀ θ') (rest : Q ⟶ Y) :
    S.hom ▷ rest ≫ (α_ _ _ _).hom ≫ c₀ ◁ (θ'.inv ▷ rest ≫ (α_ _ _ _).hom ≫ y₁ ◁ (α_ _ _ _).hom) =
      θ.inv ▷ rest ≫ (α_ _ _ _).hom ≫ s₁ ◁ (α_ _ _ _).hom ≫ s₁ ◁ s₂ ◁ (S₃.hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        s₁ ◁ ((α_ _ _ _).inv ≫ n₂.hom ▷ (y₃ ≫ rest) ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ n₁.hom ▷ (y₂ ≫ y₃ ≫ rest) ≫ (α_ _ _ _).hom := by
  have h := congrArg Iso.hom H
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  rw [h]
  calc _ = 𝟙 _ ⊗≫ θ.inv ▷ rest ⊗≫ (s₁ ≫ s₂) ◁ (S₃.hom ▷ rest) ⊗≫ s₁ ◁ (n₂.hom ▷ (y₃ ≫ rest)) ⊗≫
          n₁.hom ▷ (y₂ ≫ (y₃ ≫ rest)) ⊗≫ c₀ ◁ (θ'.hom ▷ rest ≫ θ'.inv ▷ rest) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ θ.inv ▷ rest ⊗≫ (s₁ ≫ s₂) ◁ (S₃.hom ▷ rest) ⊗≫ s₁ ◁ (n₂.hom ▷ (y₃ ≫ rest)) ⊗≫
          n₁.hom ▷ (y₂ ≫ (y₃ ≫ rest)) ⊗≫ 𝟙 _ := by
        simp only [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = _ := by
        bicategory

end Generic

section Passes

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-! The passes `assocInvPass`, `braidPass`, `assocPass` and the stage lemmas S1–S3 are a1c63's part `FuseStages`. -/

/-! ### The core form of the block slide -/

/-- The content `W` passes the whole crossing `a• ⊙ (b ⊗ U_T) ⊙ a` (the three passes pasted along the letters). -/
def corePass {X X' : B} (W : X ⟶ X') (z T : B) :
    (assocInv X z T ≫ (braid X z ⊗ₘ 𝟙 T) ≫ assoc z X T) ≫ (𝟙 z ⊗ₘ (W ⊗ₘ 𝟙 T)) ≅
      (W ⊗ₘ 𝟙 (z ⊗ T)) ≫ (assocInv X' z T ≫ (braid X' z ⊗ₘ 𝟙 T) ≫ assoc z X' T) :=
  squarePaste (assocInvPass W z T) (squarePaste (braidPass W z T) (assocPass W z T))

/-- The unit strand's crossing: `L_{z⊗T} ≅ (a•_{I,z,T} ⊙ (b_{I,z} ⊗ U_T) ⊙ a_{z,I,T}) ⊙ (U_z ⊗ L_T)` (the counit of `a`, Stay's
`λ`, the unit `u_z : b_{I,z} ⊙ R_z ≅ L_z`, the tensorator, Stay's `μ`): all the unit-strand bookkeeping of `sinkSlideUpBlockT`. -/
def unitCross (z T : B) :
    lunit (z ⊗ T) ≅
      (assocInv (unitObj B) z T ≫ (braid (unitObj B) z ⊗ₘ 𝟙 T) ≫ assoc z (unitObj B) T) ≫ (𝟙 z ⊗ₘ lunit T) :=
  (λ_ _).symm ≪≫ whiskerRightIso (assocCounit (unitObj B) z T).symm (lunit (z ⊗ T)) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) z T) ((leftTwoUnitor z T).symm ≪≫ trWhisk (braidUnitUIso z).symm T ≪≫
      (tensorRightComp (braid (unitObj B) z) (runit z) T).symm ≪≫
      whiskerLeftIso (braid (unitObj B) z ⊗ₘ 𝟙 T) (middleTwoUnitor z T)) ≪⊗≫ Iso.refl _

end Passes

section PassesMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The pseudonaturality cell of `a` is the mate of that of `a•`: `a_{(f,g,h)}⁻¹ : a ⊙ (f ⊗ (g ⊗ h)) ≅ ((f ⊗ g) ⊗ h) ⊙ a`
is "insert `a• ⊙ a` by the counit at the target, apply `(a•)_{(f,g,h)}`, remove `a ⊙ a•` by the unit at the source"
(`assocCounit_isModif`, the left triangle identity of `a ⊣ a•`, one interchange): the twin of `assocInvNat_inv_eq`. -/
theorem assocNat_inv_eq {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocNat f g h).inv =
      𝟙 _ ⊗≫ assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv) ⊗≫
        assoc X Y Z ◁ ((assocInvNat f g h).hom ▷ assoc X' Y' Z') ⊗≫
        (assocUnit X Y Z).inv ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ⊗≫ 𝟙 _ := by
  have E := (assocCounit_isModif f g h).eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at E
  have T : assoc X Y Z ◁ (assocCounit X Y Z).inv ⊗≫ (assocUnit X Y Z).inv ▷ assoc X Y Z =
      (ρ_ (assoc X Y Z)).hom ≫ (λ_ (assoc X Y Z)).inv := by
    have h := congrArg Iso.inv ((assocEquiv B).app (X, Y, Z)).left_triangle
    rw [leftZigzagIso_inv, Iso.trans_inv, Iso.symm_inv] at h
    exact h
  rw [← cancel_mono (assocNat f g h).hom, Iso.inv_hom_id]
  symm
  calc _ = 𝟙 _ ⊗≫ assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv) ⊗≫
          assoc X Y Z ◁ ((assocInvNat f g h).hom ▷ assoc X' Y' Z') ⊗≫
          ((assocUnit X Y Z).inv ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ≫ 𝟙 _ ◁ (assocNat f g h).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv) ⊗≫
          assoc X Y Z ◁ ((assocInvNat f g h).hom ▷ assoc X' Y' Z') ⊗≫
          ((assoc X Y Z ≫ assocInv X Y Z) ◁ (assocNat f g h).hom ≫
            (assocUnit X Y Z).inv ▷ (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv ≫
          ((α_ _ _ _).inv ≫ (assocInvNat f g h).hom ▷ assoc X' Y' Z' ≫ (α_ _ _ _).hom ≫
            assocInv X Y Z ◁ (assocNat f g h).hom ≫ (α_ _ _ _).inv ≫ (assocCounit X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h))) ≫
          (assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫
          (assocUnit X Y Z).inv ▷ (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫ 𝟙 _ := by
        simp only [Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
        bicategory
    _ = 𝟙 _ ⊗≫ assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv ≫
          ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').hom ≫ (ρ_ _).hom ≫ (λ_ _).inv) ≫
          (assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫
          (assocUnit X Y Z).inv ▷ (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫ 𝟙 _ := by
        rw [← E]
    _ = 𝟙 _ ⊗≫ (assoc X Y Z ◁ (assocCounit X Y Z).inv ⊗≫ (assocUnit X Y Z).inv ▷ assoc X Y Z) ▷
          (f ⊗ₘ (g ⊗ₘ h)) ⊗≫ 𝟙 _ := by
        simp only [Category.assoc, whiskerLeft_inv_hom_assoc]
        bicategory
    _ = 𝟙 _ := by
        rw [T]
        bicategory

/-- `U_W ⊗ −` on a vertical composite of 2-cells, split (`map₂_comp` of `⊗`). -/
theorem map₂_id_prod_comp (W : B) {Y Y' : B} {f g h : Y ⟶ Y'} (c₁ : f ⟶ g) (c₂ : g ⟶ h) :
    (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ (c₁ ≫ c₂) : (𝟙 W ×ₘ f) ⟶ (𝟙 W ×ₘ h))) =
      (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ c₁ : (𝟙 W ×ₘ f) ⟶ (𝟙 W ×ₘ g))) ≫
        (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ c₂ : (𝟙 W ×ₘ g) ⟶ (𝟙 W ×ₘ h))) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

/-- `U_W ⊗ −` on an identity 2-cell (`map₂_id` of `⊗`). -/
theorem map₂_id_prod_id (W : B) {Y Y' : B} (f : Y ⟶ Y') :
    (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ 𝟙 f : (𝟙 W ×ₘ f) ⟶ (𝟙 W ×ₘ f))) = 𝟙 (𝟙 W ⊗ₘ f) :=
  (tensorFun B).map₂_id (𝟙 W ×ₘ f)

/-- `U_W ⊗ −` on a whiskered 2-isomorphism against its inverse. -/
theorem map₂_id_prod_whiskerRight_hom_inv (W : B) {Y Y' Y'' : B} {f g : Y ⟶ Y'} (e : f ≅ g) (h : Y' ⟶ Y'') :
    (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ (e.hom ▷ h) : (𝟙 W ×ₘ (f ≫ h)) ⟶ (𝟙 W ×ₘ (g ≫ h)))) ≫
        (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ (e.inv ▷ h) : (𝟙 W ×ₘ (g ≫ h)) ⟶ (𝟙 W ×ₘ (f ≫ h)))) = 𝟙 _ := by
  rw [← map₂_id_prod_comp, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, map₂_id_prod_id]

/-- `tlComp₂₂ X` of an inverse square is the inverse of `tlComp₂₂ X` of the square (`tlComp₂₂_symm_hom` as isos). -/
theorem tlComp₂₂_symm (X : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (h : a ≫ b ≅ a' ≫ b') : tlComp₂₂ X h.symm = (tlComp₂₂ X h).symm := by
  ext
  simp only [tlComp₂₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]

/-- **Lifting the slide shape of fuse lemma (b) through `U_X ⊗ −`**: the lifted slide `tlComp₁₂ X S` is the lifted unfuse
`tlComp₃₁ X θ`⁻¹, the lifted slide of the last piece, the lifted passes `tlComp₂₂ X n₂`, `tlComp₂₂ X n₁` and the lifted fuse
`tlComp₃₁ X θ'` behind the letter (`Pseudofunctor.map₂_shape_slide` at `tensorLeft X`). -/
theorem tlComp_lift_slide (X : B) {P P₁ P₂ Q R R₁ R₂ : B} {K : P ⟶ Q} {c₀ : P ⟶ R} {y : R ⟶ Q}
    {s₁ : P ⟶ P₁} {s₂ : P₁ ⟶ P₂} {s₃ : P₂ ⟶ Q} {c₁ : P₁ ⟶ R₁} {c₂ : P₂ ⟶ R₂}
    {y₁ : R ⟶ R₁} {y₂ : R₁ ⟶ R₂} {y₃ : R₂ ⟶ Q}
    {S : K ≅ c₀ ≫ y} {θ : s₁ ≫ s₂ ≫ s₃ ≅ K} {S₃ : s₃ ≅ c₂ ≫ y₃} {n₂ : s₂ ≫ c₂ ≅ c₁ ≫ y₂} {n₁ : s₁ ≫ c₁ ≅ c₀ ≫ y₁}
    {θ' : y₁ ≫ y₂ ≫ y₃ ≅ y}
    (H : S = θ.symm ≪≫ whiskerLeftIso s₁ (whiskerLeftIso s₂ S₃) ≪≫
      whiskerLeftIso s₁ ((α_ s₂ c₂ y₃).symm ≪≫ whiskerRightIso n₂ y₃ ≪≫ α_ c₁ y₂ y₃) ≪≫
      (α_ s₁ c₁ (y₂ ≫ y₃)).symm ≪≫ whiskerRightIso n₁ (y₂ ≫ y₃) ≪≫ α_ c₀ y₁ (y₂ ≫ y₃) ≪≫ whiskerLeftIso c₀ θ') :
    tlComp₁₂ X S = (tlComp₃₁ X θ).symm ≪≫
      whiskerLeftIso (𝟙 X ⊗ₘ s₁) (whiskerLeftIso (𝟙 X ⊗ₘ s₂) (tlComp₁₂ X S₃)) ≪≫
      whiskerLeftIso (𝟙 X ⊗ₘ s₁) ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ X n₂) (𝟙 X ⊗ₘ y₃) ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ X n₁) ((𝟙 X ⊗ₘ y₂) ≫ (𝟙 X ⊗ₘ y₃)) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 X ⊗ₘ c₀) (tlComp₃₁ X θ') := by
  have h := Pseudofunctor.map₂_shape_slide (tensorLeft X) S θ S₃ n₂ n₁ θ' H
  have e : ∀ {Y Y' Y'' : B} (f : Y ⟶ Y') (g : Y' ⟶ Y''),
      ((tensorLeft X).mapComp f g).hom = (tensorLeftComp X f g).inv := fun f g => by
    rw [tensorLeft_mapComp_eq]; rfl
  simp only [e, tensorLeft_mapComp_inv_eq, tensorLeft_map, tensorLeft_map₂] at h
  ext
  simp only [tlComp₁₂, tlComp₂₂, tlComp₃₁, tensorLeftComp₃, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  exact h

end PassesMonoidal

section Slides

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `sinkSlideUpT` is `sinkSlideUpBlockT` under `a•_{y₁,y₂,Z⊗T}`. -/
theorem sinkSlideUpT_eq_block {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z T : B) :
    sinkSlideUpT F Z T = whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T)) (sinkSlideUpBlockT F Z T) ≪≫ (α_ _ _ _).symm := by
  ext
  simp only [sinkSlideUpT, sinkSlideUpBlockT, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- `tensorRightComp` is the inverse composition constraint of the pseudofunctor `− ⊗ T`. -/
theorem tensorRightComp_eq_mapComp_symm {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (T : B) :
    tensorRightComp f g T = ((tensorRight T).mapComp f g).symm := Iso.ext rfl

/-- `trWhisk h T` is `− ⊗ T` applied to `h`. -/
theorem trWhisk_eq_map₂Iso {X Y : B} {a a' : X ⟶ Y} (h : a ≅ a') (T : B) :
    trWhisk h T = (tensorRight T).map₂Iso h := Iso.ext rfl

/-- `trComp₂₂ h T` is the square `h` carried through `− ⊗ T`. -/
theorem trComp₂₂_eq_postNat {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V} (h : a ≫ b ≅ a' ≫ b')
    (T : B) : trComp₂₂ h T = postNat (tensorRight T) h := Iso.ext rfl

/-- `sinkSlideUp F Z` with its coherence glue made explicit. -/
theorem sinkSlideUp_eq {Y : B} (F : Y ⟶ unitObj B) (Z : B) :
    sinkSlideUp F Z = whiskerLeftIso (F ⊗ₘ 𝟙 Z) (braidUnitUIso Z).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (braidNat F (𝟙 Z)) (runit Z) ≪≫ α_ _ _ _ := by
  ext
  simp only [sinkSlideUp, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- The braid stage of `sinkSlideUpBlockT`: the unit cell `u_Z⁻¹ ⊗ U_T` and the tensorator create the letter `b_{I,Z} ⊗ U_T`
on the unit strand, then the content passes it (`braidPass`). -/
theorem trComp₂₃_sinkSlideUp {Y : B} (F : Y ⟶ unitObj B) (Z T : B) :
    trComp₂₃ (sinkSlideUp F Z) T =
      whiskerLeftIso ((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T) (trWhisk (braidUnitUIso Z).symm T ≪≫
          (tensorRightComp (braid (unitObj B) Z) (runit Z) T).symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (braidPass F Z T).symm (runit Z ⊗ₘ 𝟙 T) ≪≫ α_ _ _ _ := by
  rw [sinkSlideUp_eq, braidPass, ← trComp₂₂_eq_whiskerNatRight]
  exact Iso.ext (Pseudofunctor.map₂_shape₂₃ (tensorRight T) (braidUnitUIso Z).symm (braidNat F (𝟙 Z)))

/-- The content `F` in the split box `F ⊗ (U_Z ⊗ U_T)` passes the whole crossing (`corePass` before the unit constraint
`tensorIdRight`). -/
def corePassSplit {X X' : B} (W : X ⟶ X') (z T : B) :
    (assocInv X z T ≫ (braid X z ⊗ₘ 𝟙 T) ≫ assoc z X T) ≫ (𝟙 z ⊗ₘ (W ⊗ₘ 𝟙 T)) ≅
      (W ⊗ₘ (𝟙 z ⊗ₘ 𝟙 T)) ≫ (assocInv X' z T ≫ (braid X' z ⊗ₘ 𝟙 T) ≫ assoc z X' T) :=
  squarePaste (assocInvNat W (𝟙 z) (𝟙 T)).symm (squarePaste (braidPass W z T) (assocPass W z T))

theorem corePass_eq_split {X X' : B} (W : X ⟶ X') (z T : B) :
    corePass W z T = corePassSplit W z T ≪≫ whiskerRightIso (tensorIdRight W z T) _ := by
  ext
  simp only [corePass, corePassSplit, assocInvPass, squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- **The core form of the block slide**: `sinkSlideUpBlockT` is the unit constraint of the box, the unit strand's crossing
`unitCross` built first, the content passing the three letters (`corePassSplit`), and the tensorator `tensorLeftComp` — the
unit-strand bookkeeping and the content's passes separated (two interchanges). -/
theorem sinkSlideUpBlockT_eq_core {Y : B} (F : Y ⟶ unitObj B) (Z T : B) :
    sinkSlideUpBlockT F Z T =
      whiskerRightIso (tensorIdRight F Z T).symm (lunit (Z ⊗ T)) ≪≫
        whiskerLeftIso (F ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) (unitCross Z T) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (corePassSplit F Z T).symm (𝟙 Z ⊗ₘ lunit T) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv Y Z T ≫ (braid Y Z ⊗ₘ 𝟙 T) ≫ assoc Z Y T) (tensorLeftComp Z (F ⊗ₘ 𝟙 T) (lunit T)) := by
  unfold sinkSlideUpBlockT
  rw [trComp₂₃_sinkSlideUp]
  ext
  simp only [bicategoricalIsoComp, unitCross, corePassSplit, assocPass, varSrcLast, squarePaste, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = (tensorIdRight F Z T).inv ▷ lunit (Z ⊗ T) ⊗≫
        ((F ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ◁ (assocCounit (unitObj B) Z T).inv) ▷ lunit (Z ⊗ T) ⊗≫
        ((assocInvNat F (𝟙 Z) (𝟙 T)).hom ▷ assoc (unitObj B) Z T) ▷ lunit (Z ⊗ T) ⊗≫
        assocInv Y Z T ◁ (((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T) ◁ (leftTwoUnitor Z T).inv) ⊗≫
        assocInv Y Z T ◁ (((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T) ◁ ((trWhisk (braidUnitUIso Z).symm T).hom ≫
          (tensorRightComp (braid (unitObj B) Z) (runit Z) T).inv)) ⊗≫
        assocInv Y Z T ◁ ((braidPass F Z T).inv ▷ (runit Z ⊗ₘ 𝟙 T) ≫
          ((braid Y Z ⊗ₘ 𝟙 T) ≫ ((𝟙 Z ⊗ₘ F) ⊗ₘ 𝟙 T)) ◁ (middleTwoUnitor Z T).hom) ⊗≫
        assocInv Y Z T ◁ ((braid Y Z ⊗ₘ 𝟙 T) ◁ ((assocNat (𝟙 Z) F (𝟙 T)).hom ▷ (𝟙 Z ⊗ₘ lunit T))) ⊗≫
        assocInv Y Z T ◁ ((braid Y Z ⊗ₘ 𝟙 T) ◁ (assoc Z Y T ◁ (tensorLeftComp Z (F ⊗ₘ 𝟙 T) (lunit T)).hom)) ⊗≫
        𝟙 _ := by
          bicategory
    _ = (tensorIdRight F Z T).inv ▷ lunit (Z ⊗ T) ⊗≫
        ((F ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ◁ (assocCounit (unitObj B) Z T).inv) ▷ lunit (Z ⊗ T) ⊗≫
        ((assocInvNat F (𝟙 Z) (𝟙 T)).hom ▷ assoc (unitObj B) Z T) ▷ lunit (Z ⊗ T) ⊗≫
        assocInv Y Z T ◁ (((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T) ◁ (leftTwoUnitor Z T).inv) ⊗≫
        assocInv Y Z T ◁ (((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T) ◁ ((trWhisk (braidUnitUIso Z).symm T).hom ≫
          (tensorRightComp (braid (unitObj B) Z) (runit Z) T).inv)) ⊗≫
        assocInv Y Z T ◁ ((((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T) ≫ (braid (unitObj B) Z ⊗ₘ 𝟙 T)) ◁ (middleTwoUnitor Z T).hom ≫
          (braidPass F Z T).inv ▷ (assoc Z (unitObj B) T ≫ (𝟙 Z ⊗ₘ lunit T))) ⊗≫
        assocInv Y Z T ◁ ((braid Y Z ⊗ₘ 𝟙 T) ◁ ((assocNat (𝟙 Z) F (𝟙 T)).hom ▷ (𝟙 Z ⊗ₘ lunit T))) ⊗≫
        assocInv Y Z T ◁ ((braid Y Z ⊗ₘ 𝟙 T) ◁ (assoc Z Y T ◁ (tensorLeftComp Z (F ⊗ₘ 𝟙 T) (lunit T)).hom)) ⊗≫
        𝟙 _ := by
          rw [← whisker_exchange (braidPass F Z T).inv (middleTwoUnitor Z T).hom]
    _ = (tensorIdRight F Z T).inv ▷ lunit (Z ⊗ T) ⊗≫
        ((F ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ◁ (assocCounit (unitObj B) Z T).inv) ▷ lunit (Z ⊗ T) ⊗≫
        ((assocInvNat F (𝟙 Z) (𝟙 T)).hom ▷ (assoc (unitObj B) Z T ≫ lunit (Z ⊗ T)) ≫
          (assocInv Y Z T ≫ ((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T)) ◁ ((leftTwoUnitor Z T).inv ≫ (trWhisk (braidUnitUIso Z).symm T).hom ≫
            (tensorRightComp (braid (unitObj B) Z) (runit Z) T).inv ≫
            (braid (unitObj B) Z ⊗ₘ 𝟙 T) ◁ (middleTwoUnitor Z T).hom)) ⊗≫
        assocInv Y Z T ◁ ((braidPass F Z T).inv ▷ (assoc Z (unitObj B) T ≫ (𝟙 Z ⊗ₘ lunit T))) ⊗≫
        assocInv Y Z T ◁ ((braid Y Z ⊗ₘ 𝟙 T) ◁ ((assocNat (𝟙 Z) F (𝟙 T)).hom ▷ (𝟙 Z ⊗ₘ lunit T))) ⊗≫
        assocInv Y Z T ◁ ((braid Y Z ⊗ₘ 𝟙 T) ◁ (assoc Z Y T ◁ (tensorLeftComp Z (F ⊗ₘ 𝟙 T) (lunit T)).hom)) ⊗≫
        𝟙 _ := by
          bicategory
    _ = (tensorIdRight F Z T).inv ▷ lunit (Z ⊗ T) ⊗≫
        ((F ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ◁ (assocCounit (unitObj B) Z T).inv) ▷ lunit (Z ⊗ T) ⊗≫
        (((F ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ≫ assocInv (unitObj B) Z T) ◁ ((leftTwoUnitor Z T).inv ≫
            (trWhisk (braidUnitUIso Z).symm T).hom ≫ (tensorRightComp (braid (unitObj B) Z) (runit Z) T).inv ≫
            (braid (unitObj B) Z ⊗ₘ 𝟙 T) ◁ (middleTwoUnitor Z T).hom) ≫
          (assocInvNat F (𝟙 Z) (𝟙 T)).hom ▷
            ((braid (unitObj B) Z ⊗ₘ 𝟙 T) ≫ (assoc Z (unitObj B) T ≫ (𝟙 Z ⊗ₘ lunit T)))) ⊗≫
        assocInv Y Z T ◁ ((braidPass F Z T).inv ▷ (assoc Z (unitObj B) T ≫ (𝟙 Z ⊗ₘ lunit T))) ⊗≫
        assocInv Y Z T ◁ ((braid Y Z ⊗ₘ 𝟙 T) ◁ ((assocNat (𝟙 Z) F (𝟙 T)).hom ▷ (𝟙 Z ⊗ₘ lunit T))) ⊗≫
        assocInv Y Z T ◁ ((braid Y Z ⊗ₘ 𝟙 T) ◁ (assoc Z Y T ◁ (tensorLeftComp Z (F ⊗ₘ 𝟙 T) (lunit T)).hom)) ⊗≫
        𝟙 _ := by
          rw [← whisker_exchange (assocInvNat F (𝟙 Z) (𝟙 T)).hom]
    _ = _ := by
          bicategory

/-- The core form of the block slide with the content in the merged box `F ⊗ U_{Z⊗T}` (`corePass`; the unit constraint
`tensorIdRight` moved into the pass by one more interchange with the unit-strand bookkeeping). -/
theorem sinkSlideUpBlockT_eq_core' {Y : B} (F : Y ⟶ unitObj B) (Z T : B) :
    sinkSlideUpBlockT F Z T =
      whiskerLeftIso (F ⊗ₘ 𝟙 (Z ⊗ T)) (unitCross Z T) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (corePass F Z T).symm (𝟙 Z ⊗ₘ lunit T) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv Y Z T ≫ (braid Y Z ⊗ₘ 𝟙 T) ≫ assoc Z Y T) (tensorLeftComp Z (F ⊗ₘ 𝟙 T) (lunit T)) := by
  rw [sinkSlideUpBlockT_eq_core, corePass_eq_split]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc, comp_whiskerRight]
  calc _ = ((tensorIdRight F Z T).inv ▷ lunit (Z ⊗ T) ≫ (F ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ◁ (unitCross Z T).hom) ⊗≫
        (corePassSplit F Z T).inv ▷ (𝟙 Z ⊗ₘ lunit T) ⊗≫
        (assocInv Y Z T ≫ (braid Y Z ⊗ₘ 𝟙 T) ≫ assoc Z Y T) ◁ (tensorLeftComp Z (F ⊗ₘ 𝟙 T) (lunit T)).hom := by
          bicategory
    _ = ((F ⊗ₘ 𝟙 (Z ⊗ T)) ◁ (unitCross Z T).hom ≫ (tensorIdRight F Z T).inv ▷
          ((assocInv (unitObj B) Z T ≫ (braid (unitObj B) Z ⊗ₘ 𝟙 T) ≫ assoc Z (unitObj B) T) ≫ (𝟙 Z ⊗ₘ lunit T))) ⊗≫
        (corePassSplit F Z T).inv ▷ (𝟙 Z ⊗ₘ lunit T) ⊗≫
        (assocInv Y Z T ≫ (braid Y Z ⊗ₘ 𝟙 T) ≫ assoc Z Y T) ◁ (tensorLeftComp Z (F ⊗ₘ 𝟙 T) (lunit T)).hom := by
          rw [← whisker_exchange]
    _ = _ := by
          bicategory

/-- `braidPass` reversed is the braid square `trComp₂₂ (braidNat W (𝟙 z)) T` of the slot bricks. -/
theorem braidPass_inv_eq {X X' : B} (W : X ⟶ X') (z T : B) :
    (braidPass W z T).inv = (trComp₂₂ (braidNat W (𝟙 z)) T).hom := by
  rw [braidPass, ← trComp₂₂_eq_whiskerNatRight]
  simp only [trComp₂₂, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, PrelaxFunctor.map₂Iso_inv,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom, Category.assoc]

/-- **The core form of the slot slide**: `slotOverT` is the cancellation `a ⊙ a• ≅ U` at the slot's top, the slot content
passing the crossing (`corePass`), and the regrouping `tlComp₂₂` at the bottom. -/
theorem slotOverT_eq_core {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (z T : B) :
    slotOverT Z z T =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)))
          (whiskerRightIso (assocUnit y₁ y₂ (z ⊗ T)).symm
            (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ (assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T)))) ≪⊗≫
        whiskerLeftIso (assocInv y₁ y₂ (z ⊗ T)) (whiskerRightIso (corePass Z z T).symm (𝟙 z ⊗ₘ assoc y₁ y₂ T)) ≪⊗≫
        whiskerLeftIso (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫
            assoc z (y₁ ⊗ y₂) T)
          (tlComp₂₂ z ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ T) ((Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≪≫
            α_ _ _ _)) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [slotOverT, corePass, assocInvPass, assocPass, squarePaste, bicategoricalIsoComp, trComp₂₂, tensorRightIso₁₁,
    trWhisk, braidPass_inv_eq, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-! ### The core law for a composite content -/

/-- **The pass of a composite content is the pasting of the passes of its pieces**, with the fuse `(K ⊗ U) ≫ (F ⊗ U) ≅
(K ≫ F) ⊗ U` on the way in and the regrouping `(U_z ⊗ (K ⊗ U_T)) ≫ (U_z ⊗ (F ⊗ U_T)) ≅ U_z ⊗ ((K ≫ F) ⊗ U_T)` on the way out:
`FuseStages`' S1–S3 pasted along the letters (`IsModif.squarePaste`, `compNat_squarePaste`). -/
theorem corePass_comp_isModif {X X' X'' : B} (K : X ⟶ X') (F : X' ⟶ X'') (z T : B) :
    IsModif (compNat (corePass K z T) (corePass F z T)) (corePass (K ≫ F) z T)
      (tensorLeftComp z (K ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) ≪≫ tlWhisk z (tensorRightComp K F T)).hom
      (tensorRightComp K F (z ⊗ T)).hom := by
  unfold corePass
  rw [compNat_squarePaste, compNat_squarePaste]
  exact IsModif.squarePaste (assocInvPass_comp_isModif K F z T)
    (IsModif.squarePaste (braidPass_comp_isModif K F z T) (assocPass_comp_isModif K F z T))

/-- `corePass_comp_isModif` solved for the pass of the composite. -/
theorem corePass_comp {X X' X'' : B} (K : X ⟶ X') (F : X' ⟶ X'') (z T : B) :
    corePass (K ≫ F) z T =
      whiskerLeftIso (assocInv X z T ≫ (braid X z ⊗ₘ 𝟙 T) ≫ assoc z X T)
          (tensorLeftComp z (K ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) ≪≫ tlWhisk z (tensorRightComp K F T)).symm ≪≫
        compNat (corePass K z T) (corePass F z T) ≪≫
        whiskerRightIso (tensorRightComp K F (z ⊗ T)) (assocInv X'' z T ≫ (braid X'' z ⊗ₘ 𝟙 T) ≫ assoc z X'' T) := by
  have h := (corePass_comp_isModif K F z T).eq
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [← h, whiskerLeft_inv_hom_assoc]

end Slides

section
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The associativity of the tensorator of `U_Z ⊗ −` (`(tensorLeft Z).map₂_associator` in the vocabulary of
`tensorLeftComp`): regrouping the last two factors then the first two is regrouping the first two then the last two, up
to `U_Z ⊗ α`. -/
theorem tensorLeftComp_assoc (Z : B) {P Q R S : B} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) :
    (α_ _ _ _).hom ≫ (𝟙 Z ⊗ₘ a) ◁ (tensorLeftComp Z b c).hom ≫ (tensorLeftComp Z a (b ≫ c)).hom =
      (tensorLeftComp Z a b).hom ▷ (𝟙 Z ⊗ₘ c) ≫ (tensorLeftComp Z (a ≫ b) c).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (α_ a b c).hom) := by
  have h := (tensorLeft Z).map₂_associator a b c
  have e : ∀ {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X''),
      ((tensorLeft Z).mapComp f g).hom = (tensorLeftComp Z f g).inv := fun f g => by
    rw [tensorLeft_mapComp_eq]; rfl
  rw [e, e, tensorLeft_mapComp_inv_eq, tensorLeft_mapComp_inv_eq] at h
  simp only [tensorLeft_map, tensorLeft_map₂] at h
  rw [← cancel_epi ((tensorLeftComp Z (a ≫ b) c).inv ≫ (tensorLeftComp Z a b).inv ▷ (𝟙 Z ⊗ₘ c))]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]
  exact h.symm

end

section Slides
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The regrouping of `U_Z ⊗ (a ⊙ b ⊙ c)` with the first two factors fused by `e : a ⊙ b ≅ d`: fusing first then regrouping
is regrouping the last two, then the first two, then `U_Z ⊗ (α⁻¹ ; e ▷ c)` (`tensorLeftComp_assoc`, the naturality of
`tensorLeftComp`). -/
theorem tensorLeftComp_regroup (Z : B) {P Q R S : B} {a : P ⟶ Q} {b : Q ⟶ R} {d : P ⟶ R} (e : a ≫ b ≅ d) (c : R ⟶ S) :
    (tensorLeftComp Z a b).hom ▷ (𝟙 Z ⊗ₘ c) ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ e.hom) ▷ (𝟙 Z ⊗ₘ c) ≫
        (tensorLeftComp Z d c).hom =
      (α_ _ _ _).hom ≫ (𝟙 Z ⊗ₘ a) ◁ (tensorLeftComp Z b c).hom ≫ (tensorLeftComp Z a (b ≫ c)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ ((α_ a b c).inv ≫ e.hom ▷ c)) := by
  rw [DualPair.tensorLeftComp_natural_left Z e.hom c, reassoc_of% tensorLeftComp_assoc Z a b c, ← PrelaxFunctor.map₂_comp]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- **The core law**: the block slide of a composite sink `K ≫ F` is the unfuse `tensorRightComp K F (Z ⊗ T)`⁻¹, the slide
of `F` under `K ⊗ U`, the content `K` passing the crossing created by it (`corePass K Z T`), and the regrouping of the two
pieces under `U_Z ⊗ −` with the fuse `tensorRightComp K F T` (`corePass_comp`, the two core forms, two interchanges and
`tensorLeftComp_regroup`). -/
theorem sinkSlideUpBlockT_comp {Y Y' : B} (K : Y ⟶ Y') (F : Y' ⟶ unitObj B) (Z T : B) :
    sinkSlideUpBlockT (K ≫ F) Z T =
      whiskerRightIso (tensorRightComp K F (Z ⊗ T)).symm (lunit (Z ⊗ T)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (K ⊗ₘ 𝟙 (Z ⊗ T)) (sinkSlideUpBlockT F Z T) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (corePass K Z T).symm (𝟙 Z ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv Y Z T ≫ (braid Y Z ⊗ₘ 𝟙 T) ≫ assoc Z Y T)
          (tensorLeftComp Z (K ⊗ₘ 𝟙 T) ((F ⊗ₘ 𝟙 T) ≫ lunit T) ≪≫
            tlWhisk Z ((α_ _ _ _).symm ≪≫ whiskerRightIso (tensorRightComp K F T) (lunit T))) := by
  rw [sinkSlideUpBlockT_eq_core', sinkSlideUpBlockT_eq_core', corePass_comp]
  ext
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = (((K ≫ F) ⊗ₘ 𝟙 (Z ⊗ T)) ◁ (unitCross Z T).hom ≫ (tensorRightComp K F (Z ⊗ T)).inv ▷
          ((assocInv (unitObj B) Z T ≫ (braid (unitObj B) Z ⊗ₘ 𝟙 T) ≫ assoc Z (unitObj B) T) ≫ (𝟙 Z ⊗ₘ lunit T))) ⊗≫
        (K ⊗ₘ 𝟙 (Z ⊗ T)) ◁ ((corePass F Z T).inv ▷ (𝟙 Z ⊗ₘ lunit T)) ⊗≫
        (corePass K Z T).inv ▷ ((𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ (𝟙 Z ⊗ₘ lunit T)) ⊗≫
        (assocInv Y Z T ≫ (braid Y Z ⊗ₘ 𝟙 T) ≫ assoc Z Y T) ◁
          ((tensorLeftComp Z (K ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T)).hom ▷ (𝟙 Z ⊗ₘ lunit T) ≫
            (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (tensorRightComp K F T).hom) ▷ (𝟙 Z ⊗ₘ lunit T) ≫
            (tensorLeftComp Z ((K ≫ F) ⊗ₘ 𝟙 T) (lunit T)).hom) := by
          bicategory
    _ = ((tensorRightComp K F (Z ⊗ T)).inv ▷ lunit (Z ⊗ T) ≫
          ((K ⊗ₘ 𝟙 (Z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (Z ⊗ T))) ◁ (unitCross Z T).hom) ⊗≫
        (K ⊗ₘ 𝟙 (Z ⊗ T)) ◁ ((corePass F Z T).inv ▷ (𝟙 Z ⊗ₘ lunit T)) ⊗≫
        (corePass K Z T).inv ▷ ((𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ (𝟙 Z ⊗ₘ lunit T)) ⊗≫
        (assocInv Y Z T ≫ (braid Y Z ⊗ₘ 𝟙 T) ≫ assoc Z Y T) ◁
          ((tensorLeftComp Z (K ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T)).hom ▷ (𝟙 Z ⊗ₘ lunit T) ≫
            (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (tensorRightComp K F T).hom) ▷ (𝟙 Z ⊗ₘ lunit T) ≫
            (tensorLeftComp Z ((K ≫ F) ⊗ₘ 𝟙 T) (lunit T)).hom) := by
          rw [whisker_exchange (tensorRightComp K F (Z ⊗ T)).inv (unitCross Z T).hom]
    _ = ((tensorRightComp K F (Z ⊗ T)).inv ▷ lunit (Z ⊗ T) ≫
          ((K ⊗ₘ 𝟙 (Z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (Z ⊗ T))) ◁ (unitCross Z T).hom) ⊗≫
        (K ⊗ₘ 𝟙 (Z ⊗ T)) ◁ ((corePass F Z T).inv ▷ (𝟙 Z ⊗ₘ lunit T)) ⊗≫
        (corePass K Z T).inv ▷ ((𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ (𝟙 Z ⊗ₘ lunit T)) ⊗≫
        (assocInv Y Z T ≫ (braid Y Z ⊗ₘ 𝟙 T) ≫ assoc Z Y T) ◁
          ((α_ _ _ _).hom ≫ (𝟙 Z ⊗ₘ (K ⊗ₘ 𝟙 T)) ◁ (tensorLeftComp Z (F ⊗ₘ 𝟙 T) (lunit T)).hom ≫
            (tensorLeftComp Z (K ⊗ₘ 𝟙 T) ((F ⊗ₘ 𝟙 T) ≫ lunit T)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ ((α_ (K ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) (lunit T)).inv ≫
              (tensorRightComp K F T).hom ▷ lunit T))) := by
          rw [tensorLeftComp_regroup]
    _ = ((tensorRightComp K F (Z ⊗ T)).inv ▷ lunit (Z ⊗ T) ≫
          ((K ⊗ₘ 𝟙 (Z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (Z ⊗ T))) ◁ (unitCross Z T).hom) ⊗≫
        (K ⊗ₘ 𝟙 (Z ⊗ T)) ◁ ((corePass F Z T).inv ▷ (𝟙 Z ⊗ₘ lunit T)) ⊗≫
        ((corePass K Z T).inv ▷ ((𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ (𝟙 Z ⊗ₘ lunit T)) ≫
          ((assocInv Y Z T ≫ (braid Y Z ⊗ₘ 𝟙 T) ≫ assoc Z Y T) ≫ (𝟙 Z ⊗ₘ (K ⊗ₘ 𝟙 T))) ◁
            (tensorLeftComp Z (F ⊗ₘ 𝟙 T) (lunit T)).hom) ⊗≫
        (assocInv Y Z T ≫ (braid Y Z ⊗ₘ 𝟙 T) ≫ assoc Z Y T) ◁
          ((tensorLeftComp Z (K ⊗ₘ 𝟙 T) ((F ⊗ₘ 𝟙 T) ≫ lunit T)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ ((α_ (K ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) (lunit T)).inv ≫
              (tensorRightComp K F T).hom ▷ lunit T))) := by
          bicategory
    _ = ((tensorRightComp K F (Z ⊗ T)).inv ▷ lunit (Z ⊗ T) ≫
          ((K ⊗ₘ 𝟙 (Z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (Z ⊗ T))) ◁ (unitCross Z T).hom) ⊗≫
        (K ⊗ₘ 𝟙 (Z ⊗ T)) ◁ ((corePass F Z T).inv ▷ (𝟙 Z ⊗ₘ lunit T)) ⊗≫
        (((K ⊗ₘ 𝟙 (Z ⊗ T)) ≫ (assocInv Y' Z T ≫ (braid Y' Z ⊗ₘ 𝟙 T) ≫ assoc Z Y' T)) ◁
            (tensorLeftComp Z (F ⊗ₘ 𝟙 T) (lunit T)).hom ≫
          (corePass K Z T).inv ▷ (𝟙 Z ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
        (assocInv Y Z T ≫ (braid Y Z ⊗ₘ 𝟙 T) ≫ assoc Z Y T) ◁
          ((tensorLeftComp Z (K ⊗ₘ 𝟙 T) ((F ⊗ₘ 𝟙 T) ≫ lunit T)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ ((α_ (K ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) (lunit T)).inv ≫
              (tensorRightComp K F T).hom ▷ lunit T))) := by
          rw [← whisker_exchange (corePass K Z T).inv (tensorLeftComp Z (F ⊗ₘ 𝟙 T) (lunit T)).hom]
    _ = _ := by
          bicategory

/-! ### The two-piece law of `slideOverT`: a slot content before the sink -/

/-- The fuse of a slot block and a sink block on the pair: `(a• ⊙ (W' ⊗ U_R) ⊙ a) ⊙ (a• ⊙ (F ⊗ U_R) ⊙ L_R) ≅
a• ⊙ ((W' ⊙ F) ⊗ U_R) ⊙ L_R` (the unit of `a`, the tensorator; the two-piece twin of `slotBoxSinkFuse`). -/
def slotSinkFuse {y₁ y₂ : B} (W' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (F : y₁ ⊗ y₂ ⟶ unitObj B) (R : B) :
    (assocInv y₁ y₂ R ≫ (W' ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ≫ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≅
      assocInv y₁ y₂ R ≫ ((W' ≫ F) ⊗ₘ 𝟙 R) ≫ lunit R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R ≫ (W' ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocUnit y₁ y₂ R).symm ((F ⊗ₘ 𝟙 R) ≫ lunit R)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso (tensorRightComp W' F R) (lunit R)) ≪⊗≫ Iso.refl _

/-- `slotSinkFuse`⁻¹ at the hom level: the unfuse `tensorRightComp W' F R`⁻¹, then the unit `a ⊙ a•` inserted between the
slot content and the sink. -/
theorem slotSinkFuse_inv {y₁ y₂ : B} (W' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (F : y₁ ⊗ y₂ ⟶ unitObj B) (R : B) :
    (slotSinkFuse W' F R).inv =
      𝟙 _ ⊗≫ assocInv y₁ y₂ R ◁ ((tensorRightComp W' F R).inv ▷ lunit R) ⊗≫
        (assocInv y₁ y₂ R ≫ (W' ⊗ₘ 𝟙 R)) ◁ ((assocUnit y₁ y₂ R).hom ▷ ((F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫ 𝟙 _ := by
  simp only [slotSinkFuse, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc]
  bicategory

/-- The base identity of the slot fuse: "fuse `(W' ⊗ U) ⊙ (F ⊗ U)` by the tensorator, then insert `a ⊙ a•` in front"
equals "insert `a ⊙ a•` after the slot content (the sink's regrouping), pass `a` behind the slot content by the unit again
(the slot's regrouping), then `slotSinkFuse`" — two interchanges and one `assocUnit` cancellation. -/
theorem slotFuse_base {y₁ y₂ : B} (W' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (F : y₁ ⊗ y₂ ⟶ unitObj B) (T : B) :
    ((α_ (W' ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) (lunit T)).symm ≪≫ whiskerRightIso (tensorRightComp W' F T) (lunit T)) ≪≫
        ((λ_ (((W' ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)).symm ≪≫
          whiskerRightIso (assocUnit y₁ y₂ T) (((W' ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T) ≪≫ α_ _ _ _) =
      whiskerLeftIso (W' ⊗ₘ 𝟙 T) ((λ_ ((F ⊗ₘ 𝟙 T) ≫ lunit T)).symm ≪≫
          whiskerRightIso (assocUnit y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T) ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso ((λ_ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).symm ≪≫
            whiskerRightIso (assocUnit y₁ y₂ T) ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≪≫ α_ _ _ _)
          (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T)) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (assoc y₁ y₂ T) (slotSinkFuse W' F T) := by
  ext
  simp only [slotSinkFuse, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((α_ (W' ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) (lunit T)).inv ≫ (tensorRightComp W' F T).hom ▷ lunit T) ≫
          (assocUnit y₁ y₂ T).hom ▷ (((W' ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ ((assocUnit y₁ y₂ T).hom ▷ ((W' ⊗ₘ 𝟙 T) ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T)) ≫
          (assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ◁
            ((α_ (W' ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) (lunit T)).inv ≫ (tensorRightComp W' F T).hom ▷ lunit T)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocUnit y₁ y₂ T).hom ▷ ((W' ⊗ₘ 𝟙 T) ≫ (𝟙 _ ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          (assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ◁
            ((α_ (W' ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) (lunit T)).inv ≫ (tensorRightComp W' F T).hom ▷ lunit T) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit y₁ y₂ T).hom ▷ ((W' ⊗ₘ 𝟙 T) ≫ (𝟙 _ ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          ((assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ◁ ((W' ⊗ₘ 𝟙 T) ◁ ((assocUnit y₁ y₂ T).hom ▷ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ≫
            (assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ◁ ((W' ⊗ₘ 𝟙 T) ◁ ((assocUnit y₁ y₂ T).inv ▷ ((F ⊗ₘ 𝟙 T) ≫ lunit T)))) ⊗≫
          (assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ◁
            ((α_ (W' ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) (lunit T)).inv ≫ (tensorRightComp W' F T).hom ▷ lunit T) ⊗≫ 𝟙 _ := by
          simp only [← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
          bicategory
    _ = 𝟙 _ ⊗≫ ((assocUnit y₁ y₂ T).hom ▷ ((W' ⊗ₘ 𝟙 T) ≫ (𝟙 _ ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ≫
          (assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ◁ ((W' ⊗ₘ 𝟙 T) ◁ ((assocUnit y₁ y₂ T).hom ▷ ((F ⊗ₘ 𝟙 T) ≫ lunit T)))) ⊗≫
          (assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ◁ ((W' ⊗ₘ 𝟙 T) ◁ ((assocUnit y₁ y₂ T).inv ▷ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          (assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ◁
            ((α_ (W' ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) (lunit T)).inv ≫ (tensorRightComp W' F T).hom ▷ lunit T) ⊗≫ 𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((W' ⊗ₘ 𝟙 T) ◁ ((assocUnit y₁ y₂ T).hom ▷ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ≫
          (assocUnit y₁ y₂ T).hom ▷ ((W' ⊗ₘ 𝟙 T) ≫ ((assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T)))) ⊗≫
          (assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ◁ ((W' ⊗ₘ 𝟙 T) ◁ ((assocUnit y₁ y₂ T).inv ▷ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          (assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ◁
            ((α_ (W' ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) (lunit T)).inv ≫ (tensorRightComp W' F T).hom ▷ lunit T) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
    _ = _ := by
          bicategory

/-- `Pseudofunctor.map₂_shape_slotFuse` at `z ⊗ −`, in the vocabulary of `tensorLeftComp` (`tensorLeft_mapComp_eq`). -/
theorem slotFuse_tensorLeft (z : B) {P X Y₀ Y₁ : B} {s : X ⟶ X} {f : X ⟶ Y₀} {l : Y₀ ⟶ Y₁} {a : X ⟶ P}
    {ai : P ⟶ X} {sf : X ⟶ Y₀} (ψ₁ : f ≫ l ≅ a ≫ (ai ≫ (f ≫ l))) (h₂ : s ≫ a ≅ a ≫ (ai ≫ (s ≫ a)))
    (ψ₃ : (ai ≫ (s ≫ a)) ≫ (ai ≫ (f ≫ l)) ≅ ai ≫ (sf ≫ l)) (χ₁ : s ≫ (f ≫ l) ≅ sf ≫ l)
    (χ₂ : sf ≫ l ≅ a ≫ (ai ≫ (sf ≫ l)))
    (H : χ₁ ≪≫ χ₂ = whiskerLeftIso s ψ₁ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso h₂ (ai ≫ (f ≫ l)) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso a ψ₃) :
    (tensorLeftComp z s (f ≫ l)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ χ₁.hom) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ χ₂.hom) ≫ (tensorLeftComp z a (ai ≫ (sf ≫ l))).inv =
      (𝟙 z ⊗ₘ s) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ψ₁.hom) ≫ (𝟙 z ⊗ₘ s) ◁ (tensorLeftComp z a (ai ≫ (f ≫ l))).inv ≫
        (α_ _ _ _).inv ≫ (tensorLeftComp z s a).hom ▷ (𝟙 z ⊗ₘ (ai ≫ (f ≫ l))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ h₂.hom) ▷ (𝟙 z ⊗ₘ (ai ≫ (f ≫ l))) ≫
        (tensorLeftComp z a (ai ≫ (s ≫ a))).inv ▷ (𝟙 z ⊗ₘ (ai ≫ (f ≫ l))) ≫ (α_ _ _ _).hom ≫
        (𝟙 z ⊗ₘ a) ◁ (tensorLeftComp z (ai ≫ (s ≫ a)) (ai ≫ (f ≫ l))).hom ≫
        (𝟙 z ⊗ₘ a) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ψ₃.hom) := by
  have h := Pseudofunctor.map₂_shape_slotFuse (tensorLeft z) ψ₁ h₂ ψ₃ χ₁ χ₂ H
  have e : ∀ {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X''),
      ((tensorLeft z).mapComp f g).hom = (tensorLeftComp z f g).inv := fun f g => by
    rw [tensorLeft_mapComp_eq]; rfl
  simp only [e, tensorLeft_mapComp_inv_eq, tensorLeft_map, tensorLeft_map₂] at h
  exact h

/-- **The two-piece law**: the slide of the fused sink `W' ⊙ F` over `z` is the unfuse, the slide of `F` under the slot block,
the slot block passing the crossing (`slotOverT`), and the regrouping with the fuse under `U_z ⊗ −`. -/
theorem slideOverT_comp {y₁ y₂ : B} (W' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (F : y₁ ⊗ y₂ ⟶ unitObj B) (z T : B) :
    slideOverT (W' ≫ F) z T =
      (slotSinkFuse W' F (z ⊗ T)).symm ≪≫
        whiskerLeftIso (assocInv y₁ y₂ (z ⊗ T) ≫ (W' ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) (slideOverT F z T) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (slotOverT W' z T) (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (crossOverT y₁ y₂ z T)
          (tensorLeftComp z (assocInv y₁ y₂ T ≫ (W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)
              (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T) ≪≫
            tlWhisk z (slotSinkFuse W' F T)) := by
  unfold slideOverT
  rw [sinkSlideUpT_eq_block, sinkSlideUpT_eq_block, sinkSlideUpBlockT_comp, slotOverT_eq_core]
  ext
  simp only [bicategoricalIsoComp, tlComp₁₂, tlComp₂₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, slotSinkFuse_inv, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  have I := slotFuse_tensorLeft z ((λ_ ((F ⊗ₘ 𝟙 T) ≫ lunit T)).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T) ≪≫ α_ _ _ _)
    ((λ_ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ T) ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≪≫ α_ _ _ _)
    (slotSinkFuse W' F T) ((α_ (W' ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) (lunit T)).symm ≪≫ whiskerRightIso (tensorRightComp W' F T) (lunit T))
    ((λ_ (((W' ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ T) (((W' ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T) ≪≫ α_ _ _ _)
    (slotFuse_base W' F T)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom] at I
  calc _ = 𝟙 _ ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((tensorRightComp W' F (z ⊗ T)).inv ▷ lunit (z ⊗ T)) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((W' ⊗ₘ 𝟙 (z ⊗ T)) ◁ (sinkSlideUpBlockT F z T).hom) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((corePass W' z T).inv ▷ (𝟙 z ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
        assocInv y₁ y₂ (z ⊗ T) ◁ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorLeftComp z (W' ⊗ₘ 𝟙 T) ((F ⊗ₘ 𝟙 T) ≫ lunit T)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((α_ (W' ⊗ₘ 𝟙 T) (F ⊗ₘ 𝟙 T) (lunit T)).inv ≫ (tensorRightComp W' F T).hom ▷ lunit T)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ (((W' ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ (((W' ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) (((W' ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)).hom)) ≫ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (((W' ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T))).inv)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((tensorRightComp W' F (z ⊗ T)).inv ▷ lunit (z ⊗ T)) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((W' ⊗ₘ 𝟙 (z ⊗ T)) ◁ (sinkSlideUpBlockT F z T).hom) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((corePass W' z T).inv ▷ (𝟙 z ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
        assocInv y₁ y₂ (z ⊗ T) ◁ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((𝟙 z ⊗ₘ (W' ⊗ₘ 𝟙 T)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((F ⊗ₘ 𝟙 T) ≫ lunit T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((F ⊗ₘ 𝟙 T) ≫ lunit T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T)).hom)) ≫ (𝟙 z ⊗ₘ (W' ⊗ₘ 𝟙 T)) ◁ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))).inv ≫ (α_ _ _ _).inv ≫ (tensorLeftComp z (W' ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom)) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ≫
          (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T))).inv ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ≫ (α_ _ _ _).hom ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T) ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))).hom ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (slotSinkFuse W' F T).hom))) ⊗≫ 𝟙 _ := by
        rw [I]
    _ = 𝟙 _ ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((tensorRightComp W' F (z ⊗ T)).inv ▷ lunit (z ⊗ T)) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((W' ⊗ₘ 𝟙 (z ⊗ T)) ◁ (sinkSlideUpBlockT F z T).hom) ⊗≫
        assocInv y₁ y₂ (z ⊗ T) ◁ ((corePass W' z T).inv ▷ (𝟙 z ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T)) ≫ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ≫ (𝟙 z ⊗ₘ (W' ⊗ₘ 𝟙 T))) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((F ⊗ₘ 𝟙 T) ≫ lunit T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((F ⊗ₘ 𝟙 T) ≫ lunit T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T)).hom)) ≫ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))).inv)) ⊗≫
        assocInv y₁ y₂ (z ⊗ T) ◁ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorLeftComp z (W' ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))))) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom)) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))))) ⊗≫
        assocInv y₁ y₂ (z ⊗ T) ◁ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T))).inv ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))))) ⊗≫
        assocInv y₁ y₂ (z ⊗ T) ◁ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((𝟙 z ⊗ₘ assoc y₁ y₂ T) ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))).hom)) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((𝟙 z ⊗ₘ assoc y₁ y₂ T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (slotSinkFuse W' F T).hom))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((tensorRightComp W' F (z ⊗ T)).inv ▷ lunit (z ⊗ T)) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((W' ⊗ₘ 𝟙 (z ⊗ T)) ◁ (sinkSlideUpBlockT F z T).hom) ⊗≫
        assocInv y₁ y₂ (z ⊗ T) ◁ (((W' ⊗ₘ 𝟙 (z ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((F ⊗ₘ 𝟙 T) ≫ lunit T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((F ⊗ₘ 𝟙 T) ≫ lunit T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T)).hom)) ≫ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))).inv) ≫ (corePass W' z T).inv ▷ ((𝟙 z ⊗ₘ assoc y₁ y₂ T) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))))) ⊗≫
        assocInv y₁ y₂ (z ⊗ T) ◁ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorLeftComp z (W' ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))))) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom)) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))))) ⊗≫
        assocInv y₁ y₂ (z ⊗ T) ◁ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T))).inv ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))))) ⊗≫
        assocInv y₁ y₂ (z ⊗ T) ◁ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((𝟙 z ⊗ₘ assoc y₁ y₂ T) ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))).hom)) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((𝟙 z ⊗ₘ assoc y₁ y₂ T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (slotSinkFuse W' F T).hom))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((tensorRightComp W' F (z ⊗ T)).inv ▷ lunit (z ⊗ T)) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (W' ⊗ₘ 𝟙 (z ⊗ T))) ◁ (𝟙 _ ◁ ((sinkSlideUpBlockT F z T).hom ≫ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((F ⊗ₘ 𝟙 T) ≫ lunit T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((F ⊗ₘ 𝟙 T) ≫ lunit T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T)).hom)) ≫ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))).inv))) ⊗≫
        (assocInv y₁ y₂ (z ⊗ T) ◁ ((corePass W' z T).inv ▷ (𝟙 z ⊗ₘ assoc y₁ y₂ T))) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ ((((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (W' ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ ((((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom))) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
        ((((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T))).inv) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))).hom ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (slotSinkFuse W' F T).hom) := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((tensorRightComp W' F (z ⊗ T)).inv ▷ lunit (z ⊗ T)) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (W' ⊗ₘ 𝟙 (z ⊗ T))) ◁ ((𝟙 _ ◁ ((sinkSlideUpBlockT F z T).hom ≫ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((F ⊗ₘ 𝟙 T) ≫ lunit T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((F ⊗ₘ 𝟙 T) ≫ lunit T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T)).hom)) ≫ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))).inv)) ≫ (assocUnit y₁ y₂ (z ⊗ T)).hom ▷ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ≫ ((𝟙 z ⊗ₘ assoc y₁ y₂ T) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T)))))) ≫ (assocUnit y₁ y₂ (z ⊗ T)).inv ▷ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ≫ ((𝟙 z ⊗ₘ assoc y₁ y₂ T) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T)))))) ⊗≫
        (assocInv y₁ y₂ (z ⊗ T) ◁ ((corePass W' z T).inv ▷ (𝟙 z ⊗ₘ assoc y₁ y₂ T))) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ ((((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (W' ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ ((((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom))) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
        ((((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T))).inv) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))).hom ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (slotSinkFuse W' F T).hom) := by
        simp only [Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
    _ = 𝟙 _ ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((tensorRightComp W' F (z ⊗ T)).inv ▷ lunit (z ⊗ T)) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (W' ⊗ₘ 𝟙 (z ⊗ T))) ◁ (((assocUnit y₁ y₂ (z ⊗ T)).hom ▷ ((F ⊗ₘ 𝟙 (z ⊗ T)) ≫ lunit (z ⊗ T)) ≫ (assoc y₁ y₂ (z ⊗ T) ≫ assocInv y₁ y₂ (z ⊗ T)) ◁ ((sinkSlideUpBlockT F z T).hom ≫ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((F ⊗ₘ 𝟙 T) ≫ lunit T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((F ⊗ₘ 𝟙 T) ≫ lunit T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T)).hom)) ≫ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))).inv))) ≫ (assocUnit y₁ y₂ (z ⊗ T)).inv ▷ ((assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ≫ ((𝟙 z ⊗ₘ assoc y₁ y₂ T) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T)))))) ⊗≫
        (assocInv y₁ y₂ (z ⊗ T) ◁ ((corePass W' z T).inv ▷ (𝟙 z ⊗ₘ assoc y₁ y₂ T))) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ ((((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (W' ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ ((((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom))) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
        ((((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T))).inv) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ ((W' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) (assocInv y₁ y₂ T ≫ ((F ⊗ₘ 𝟙 T) ≫ lunit T))).hom ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (slotSinkFuse W' F T).hom) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-! ### The identification of `slotBoxSinkFuse` -/

/-- The hom-level form of `slotBoxSinkFuse_eq_split`: with the box lowered into the slot `(P ⊗ U) ⊗ U` first
(`slotBoxLower P R`), the fuse of slot, box and sink is the fuse of the box's slot with the sink, then of the slot with
the fused sink (the mate relation `assocNat_inv_eq`, one interchange, the cancellations of `tensorIdRight`, the counit
and `assocInvNat`, one interchange). -/
theorem slotBoxSinkFuse_split_aux {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (P : y₁ ⟶ y₁) (F : y₁ ⊗ y₂ ⟶ unitObj B) (R : B) :
    (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁
        ((slotBoxLower P R).hom ▷ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) ≫ (slotBoxSinkFuse Z P F R).hom =
      (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F R).hom ≫
        (slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) R).hom := by
  simp only [slotBoxSinkFuse, slotBoxLower, slotSinkFuse, tensorRightComp₃, bicategoricalIsoComp, bicategoricalComp,
    assocNat_inv_eq, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((assocInvNat P (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁ y₂ R) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫
          (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((tensorIdRight P y₂ R).hom ▷ (assocInv y₁ y₂ R ≫ assoc y₁ y₂ R) ≫ (P ⊗ₘ 𝟙 (y₂ ⊗ R)) ◁ (assocCounit y₁ y₂ R).hom) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ ((tensorIdRight P y₂ R).inv ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫
          (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ◁ (assocCounit y₁ y₂ R).inv) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((assocInvNat P (𝟙 y₂) (𝟙 R)).hom ▷ assoc y₁ y₂ R) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R)) ◁ (((assocUnit y₁ y₂ R).inv ▷ (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R)) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫
          (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R)) ◁ ((assocUnit y₁ y₂ R).inv ▷ ((F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫ assocInv y₁ y₂ R ◁ (((Z ⊗ₘ 𝟙 R) ◁ (tensorRightComp (P ⊗ₘ 𝟙 y₂) F R).hom) ▷ lunit R) ⊗≫ assocInv y₁ y₂ R ◁ ((tensorRightComp Z ((P ⊗ₘ 𝟙 y₂) ≫ F) R).hom ▷ lunit R) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((assocInvNat P (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁ y₂ R) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫
          (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ◁ (assocCounit y₁ y₂ R).hom ≫ (tensorIdRight P y₂ R).hom ▷ 𝟙 _) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ ((tensorIdRight P y₂ R).inv ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫
          (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ◁ (assocCounit y₁ y₂ R).inv) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((assocInvNat P (𝟙 y₂) (𝟙 R)).hom ▷ assoc y₁ y₂ R) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R)) ◁ (((assocUnit y₁ y₂ R).inv ▷ (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R)) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫
          (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R)) ◁ ((assocUnit y₁ y₂ R).inv ▷ ((F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫ assocInv y₁ y₂ R ◁ (((Z ⊗ₘ 𝟙 R) ◁ (tensorRightComp (P ⊗ₘ 𝟙 y₂) F R).hom) ▷ lunit R) ⊗≫ assocInv y₁ y₂ R ◁ ((tensorRightComp Z ((P ⊗ₘ 𝟙 y₂) ≫ F) R).hom ▷ lunit R) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((assocInvNat P (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁ y₂ R) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ◁ (assocCounit y₁ y₂ R).hom) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫
          (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ ((tensorIdRight P y₂ R).hom ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R)) ≫ (tensorIdRight P y₂ R).inv ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ◁ (assocCounit y₁ y₂ R).inv) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((assocInvNat P (𝟙 y₂) (𝟙 R)).hom ▷ assoc y₁ y₂ R) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R)) ◁ (((assocUnit y₁ y₂ R).inv ▷ (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R)) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫
          (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R)) ◁ ((assocUnit y₁ y₂ R).inv ▷ ((F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫ assocInv y₁ y₂ R ◁ (((Z ⊗ₘ 𝟙 R) ◁ (tensorRightComp (P ⊗ₘ 𝟙 y₂) F R).hom) ▷ lunit R) ⊗≫ assocInv y₁ y₂ R ◁ ((tensorRightComp Z ((P ⊗ₘ 𝟙 y₂) ≫ F) R).hom ▷ lunit R) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((assocInvNat P (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁ y₂ R) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ◁ (assocCounit y₁ y₂ R).hom) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ◁ (assocCounit y₁ y₂ R).inv) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((assocInvNat P (𝟙 y₂) (𝟙 R)).hom ▷ assoc y₁ y₂ R) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R)) ◁ (((assocUnit y₁ y₂ R).inv ▷ (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R)) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫
          (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R)) ◁ ((assocUnit y₁ y₂ R).inv ▷ ((F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫ assocInv y₁ y₂ R ◁ (((Z ⊗ₘ 𝟙 R) ◁ (tensorRightComp (P ⊗ₘ 𝟙 y₂) F R).hom) ▷ lunit R) ⊗≫ assocInv y₁ y₂ R ◁ ((tensorRightComp Z ((P ⊗ₘ 𝟙 y₂) ≫ F) R).hom ▷ lunit R) ⊗≫ 𝟙 _ := by
        simp only [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((assocInvNat P (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁ y₂ R) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ◁ (assocCounit y₁ y₂ R).hom ≫ (P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 R)) ◁ (assocCounit y₁ y₂ R).inv) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((assocInvNat P (𝟙 y₂) (𝟙 R)).hom ▷ assoc y₁ y₂ R) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R)) ◁ (((assocUnit y₁ y₂ R).inv ▷ (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R)) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫
          (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R)) ◁ ((assocUnit y₁ y₂ R).inv ▷ ((F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫ assocInv y₁ y₂ R ◁ (((Z ⊗ₘ 𝟙 R) ◁ (tensorRightComp (P ⊗ₘ 𝟙 y₂) F R).hom) ▷ lunit R) ⊗≫ assocInv y₁ y₂ R ◁ ((tensorRightComp Z ((P ⊗ₘ 𝟙 y₂) ≫ F) R).hom ▷ lunit R) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((assocInvNat P (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁ y₂ R) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((assocInvNat P (𝟙 y₂) (𝟙 R)).hom ▷ assoc y₁ y₂ R) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R)) ◁ (((assocUnit y₁ y₂ R).inv ▷ (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R)) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫
          (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R)) ◁ ((assocUnit y₁ y₂ R).inv ▷ ((F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫ assocInv y₁ y₂ R ◁ (((Z ⊗ₘ 𝟙 R) ◁ (tensorRightComp (P ⊗ₘ 𝟙 y₂) F R).hom) ▷ lunit R) ⊗≫ assocInv y₁ y₂ R ◁ ((tensorRightComp Z ((P ⊗ₘ 𝟙 y₂) ≫ F) R).hom ▷ lunit R) ⊗≫ 𝟙 _ := by
        simp only [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ◁ (((assocInvNat P (𝟙 y₂) (𝟙 R)).inv ▷ assoc y₁ y₂ R ≫ (assocInvNat P (𝟙 y₂) (𝟙 R)).hom ▷ assoc y₁ y₂ R) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R)) ◁ (((assocUnit y₁ y₂ R).inv ▷ (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R)) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫
          (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R)) ◁ ((assocUnit y₁ y₂ R).inv ▷ ((F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫ assocInv y₁ y₂ R ◁ (((Z ⊗ₘ 𝟙 R) ◁ (tensorRightComp (P ⊗ₘ 𝟙 y₂) F R).hom) ▷ lunit R) ⊗≫ assocInv y₁ y₂ R ◁ ((tensorRightComp Z ((P ⊗ₘ 𝟙 y₂) ≫ F) R).hom ▷ lunit R) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R)) ◁ (((assocUnit y₁ y₂ R).inv ▷ (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R)) ▷ (assocInv y₁ y₂ R ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ⊗≫
          (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R)) ◁ ((assocUnit y₁ y₂ R).inv ▷ ((F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫ assocInv y₁ y₂ R ◁ (((Z ⊗ₘ 𝟙 R) ◁ (tensorRightComp (P ⊗ₘ 𝟙 y₂) F R).hom) ▷ lunit R) ⊗≫ assocInv y₁ y₂ R ◁ ((tensorRightComp Z ((P ⊗ₘ 𝟙 y₂) ≫ F) R).hom ▷ lunit R) ⊗≫ 𝟙 _ := by
        simp only [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R)) ◁ ((assocUnit y₁ y₂ R).inv ▷ (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ≫ ((assoc y₁ y₂ R ≫ assocInv y₁ y₂ R) ≫ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) ≫ 𝟙 _ ◁ (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ◁ ((assocUnit y₁ y₂ R).inv ▷ ((F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫ (tensorRightComp (P ⊗ₘ 𝟙 y₂) F R).hom ▷ lunit R)) ⊗≫
          assocInv y₁ y₂ R ◁ ((tensorRightComp Z ((P ⊗ₘ 𝟙 y₂) ≫ F) R).hom ▷ lunit R) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R)) ◁ ((assoc y₁ y₂ R ≫ assocInv y₁ y₂ R) ◁ (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 R) ◁ ((assocUnit y₁ y₂ R).inv ▷ ((F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫ (tensorRightComp (P ⊗ₘ 𝟙 y₂) F R).hom ▷ lunit R) ≫ (assocUnit y₁ y₂ R).inv ▷ ((((P ⊗ₘ 𝟙 y₂) ≫ F) ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫
          assocInv y₁ y₂ R ◁ ((tensorRightComp Z ((P ⊗ₘ 𝟙 y₂) ≫ F) R).hom ▷ lunit R) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- **`slotBoxSinkFuse` splits**: the fuse of slot `Z`, box `P` and sink `F` is the box lowered into its slot
(`slotBoxLower`⁻¹), the fuse of that slot with the sink, then the fuse of `Z` with the fused sink. -/
theorem slotBoxSinkFuse_eq_split {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (P : y₁ ⟶ y₁) (F : y₁ ⊗ y₂ ⟶ unitObj B) (R : B) :
    slotBoxSinkFuse Z P F R =
      whiskerLeftIso (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R)
        (whiskerRightIso (slotBoxLower P R).symm (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≪≫
          slotSinkFuse (P ⊗ₘ 𝟙 y₂) F R) ≪≫
      slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) R := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeft_comp, Category.assoc]
  rw [← slotBoxSinkFuse_split_aux, ← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    whiskerLeft_id, Category.id_comp]

/-! ### Fuse lemma (b) -/

set_option maxHeartbeats 1000000 in
/-- **Fuse lemma (b)**: the fused sink slides over the strand `z` (`slideOverT` at the composite content) as the unfuse,
the slides of its pieces (`slotOverT Z z T`, `boxOverT P z T`, `slideOverT F z T`), the regrouping of the three
pieces under `U_z ⊗ −` (`tensorLeftComp₃`) and the fuse inside. -/
theorem slotBoxSinkFuse_slideOverT {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (P : y₁ ⟶ y₁) (F : y₁ ⊗ y₂ ⟶ unitObj B)
    (z T : B) :
    slideOverT (Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F) z T =
      (slotBoxSinkFuse Z P F (z ⊗ T)).symm ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (slideOverT F z T)) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (boxOverT P z T) _ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (slotOverT Z z T) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (crossOverT y₁ y₂ z T)
          (tensorLeftComp₃ z _ _ _ ≪≫ tlWhisk z (slotBoxSinkFuse Z P F T)) := by
  rw [slideOverT_comp, slideOverT_comp, slotBoxSinkFuse_eq_split, slotBoxSinkFuse_eq_split]
  ext
  simp only [boxOverT, tensorLeftComp₃, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [map₂_id_prod_comp, map₂_id_prod_comp]
  simp only [whiskerLeft_comp]
  symm
  calc _ = 𝟙 _ ⊗≫ (slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) (z ⊗ T)).inv ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F (z ⊗ T)).inv ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((slotBoxLower P (z ⊗ T)).hom ▷ (assocInv y₁ y₂ (z ⊗ T) ≫ (F ⊗ₘ 𝟙 (z ⊗ T)) ≫ lunit (z ⊗ T)) ≫ (P ⊗ₘ 𝟙 (y₂ ⊗ (z ⊗ T))) ◁ (slideOverT F z T).hom) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (((slotBoxLower P (z ⊗ T)).inv ▷ crossOverT y₁ y₂ z T) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((slotOverT (P ⊗ₘ 𝟙 y₂) z T).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotBoxLower P T).hom))) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ (slotOverT Z z T).hom ▷ ((𝟙 z ⊗ₘ (P ⊗ₘ 𝟙 (y₂ ⊗ T))) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ◁ (tensorLeftComp z (P ⊗ₘ 𝟙 (y₂ ⊗ T)) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ((P ⊗ₘ 𝟙 (y₂ ⊗ T)) ≫ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))).hom ⊗≫
          crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ ((slotBoxLower P T).inv ▷ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)))) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F T).hom)) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) T).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) (z ⊗ T)).inv ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F (z ⊗ T)).inv ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((assocInv y₁ y₂ (z ⊗ T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slideOverT F z T).hom ≫ (slotBoxLower P (z ⊗ T)).hom ▷ (crossOverT y₁ y₂ z T ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)))) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (((slotBoxLower P (z ⊗ T)).inv ▷ crossOverT y₁ y₂ z T) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((slotOverT (P ⊗ₘ 𝟙 y₂) z T).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotBoxLower P T).hom))) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ (slotOverT Z z T).hom ▷ ((𝟙 z ⊗ₘ (P ⊗ₘ 𝟙 (y₂ ⊗ T))) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ◁ (tensorLeftComp z (P ⊗ₘ 𝟙 (y₂ ⊗ T)) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ((P ⊗ₘ 𝟙 (y₂ ⊗ T)) ≫ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))).hom ⊗≫
          crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ ((slotBoxLower P T).inv ▷ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)))) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F T).hom)) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) T).hom)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) (z ⊗ T)).inv ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F (z ⊗ T)).inv ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((assocInv y₁ y₂ (z ⊗ T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slideOverT F z T).hom) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (((slotBoxLower P (z ⊗ T)).hom ▷ crossOverT y₁ y₂ z T ≫ (slotBoxLower P (z ⊗ T)).inv ▷ crossOverT y₁ y₂ z T) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((slotOverT (P ⊗ₘ 𝟙 y₂) z T).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotBoxLower P T).hom))) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ (slotOverT Z z T).hom ▷ ((𝟙 z ⊗ₘ (P ⊗ₘ 𝟙 (y₂ ⊗ T))) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ◁ (tensorLeftComp z (P ⊗ₘ 𝟙 (y₂ ⊗ T)) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ((P ⊗ₘ 𝟙 (y₂ ⊗ T)) ≫ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))).hom ⊗≫
          crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ ((slotBoxLower P T).inv ▷ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)))) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F T).hom)) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) T).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) (z ⊗ T)).inv ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F (z ⊗ T)).inv ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((assocInv y₁ y₂ (z ⊗ T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slideOverT F z T).hom) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((slotOverT (P ⊗ₘ 𝟙 y₂) z T).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotBoxLower P T).hom))) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ (slotOverT Z z T).hom ▷ ((𝟙 z ⊗ₘ (P ⊗ₘ 𝟙 (y₂ ⊗ T))) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ◁ (tensorLeftComp z (P ⊗ₘ 𝟙 (y₂ ⊗ T)) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ((P ⊗ₘ 𝟙 (y₂ ⊗ T)) ≫ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))).hom ⊗≫
          crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ ((slotBoxLower P T).inv ▷ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)))) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F T).hom)) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) T).hom)) ⊗≫ 𝟙 _ := by
        simp only [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) (z ⊗ T)).inv ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F (z ⊗ T)).inv ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((assocInv y₁ y₂ (z ⊗ T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slideOverT F z T).hom) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((slotOverT (P ⊗ₘ 𝟙 y₂) z T).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          (((assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ≫ crossOverT y₁ y₂ z T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotBoxLower P T).hom)) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ≫ (slotOverT Z z T).hom ▷ ((𝟙 z ⊗ₘ (P ⊗ₘ 𝟙 (y₂ ⊗ T))) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)))) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ◁ (tensorLeftComp z (P ⊗ₘ 𝟙 (y₂ ⊗ T)) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ((P ⊗ₘ 𝟙 (y₂ ⊗ T)) ≫ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))).hom ⊗≫
          crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ ((slotBoxLower P T).inv ▷ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)))) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F T).hom)) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) T).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) (z ⊗ T)).inv ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F (z ⊗ T)).inv ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((assocInv y₁ y₂ (z ⊗ T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slideOverT F z T).hom) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((slotOverT (P ⊗ₘ 𝟙 y₂) z T).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          ((slotOverT Z z T).hom ▷ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ≫ (crossOverT y₁ y₂ z T ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T))) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotBoxLower P T).hom)) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)))) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ◁ (tensorLeftComp z (P ⊗ₘ 𝟙 (y₂ ⊗ T)) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ((P ⊗ₘ 𝟙 (y₂ ⊗ T)) ≫ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))).hom ⊗≫
          crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ ((slotBoxLower P T).inv ▷ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)))) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F T).hom)) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) T).hom)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) (z ⊗ T)).inv ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F (z ⊗ T)).inv ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((assocInv y₁ y₂ (z ⊗ T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slideOverT F z T).hom) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((slotOverT (P ⊗ₘ 𝟙 y₂) z T).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ (slotOverT Z z T).hom ▷ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotBoxLower P T).hom)) ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) ≫ (tensorLeftComp z (P ⊗ₘ 𝟙 (y₂ ⊗ T)) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom)) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((tensorLeftComp z (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ((P ⊗ₘ 𝟙 (y₂ ⊗ T)) ≫ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ ((slotBoxLower P T).inv ▷ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))))) ⊗≫
          crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F T).hom)) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) T).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) (z ⊗ T)).inv ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F (z ⊗ T)).inv ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((assocInv y₁ y₂ (z ⊗ T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slideOverT F z T).hom) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((slotOverT (P ⊗ₘ 𝟙 y₂) z T).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ (slotOverT Z z T).hom ▷ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ◁ ((tensorLeftComp z (assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotBoxLower P T).hom ▷ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))))) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotBoxLower P T).inv ▷ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ≫ (tensorLeftComp z (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ((assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))).hom) ⊗≫
          crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F T).hom)) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) T).hom)) ⊗≫ 𝟙 _ := by
        rw [DualPair.tensorLeftComp_natural_left z (slotBoxLower P T).hom (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T),
          ← DualPair.tensorLeftComp_natural_right z (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ((slotBoxLower P T).inv ▷ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))]
    _ = 𝟙 _ ⊗≫ (slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) (z ⊗ T)).inv ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F (z ⊗ T)).inv ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((assocInv y₁ y₂ (z ⊗ T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slideOverT F z T).hom) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((slotOverT (P ⊗ₘ 𝟙 y₂) z T).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ (slotOverT Z z T).hom ▷ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom) ⊗≫ crossOverT y₁ y₂ z T ◁ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotBoxLower P T).hom ▷ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotBoxLower P T).inv ▷ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))))) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((tensorLeftComp z (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ((assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F T).hom))) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) T).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) (z ⊗ T)).inv ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F (z ⊗ T)).inv ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((assocInv y₁ y₂ (z ⊗ T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slideOverT F z T).hom) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((slotOverT (P ⊗ₘ 𝟙 y₂) z T).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ (slotOverT Z z T).hom ▷ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((tensorLeftComp z (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ((assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F T).hom))) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) T).hom)) ⊗≫ 𝟙 _ := by
        rw [map₂_id_prod_whiskerRight_hom_inv]
        bicategory
    _ = 𝟙 _ ⊗≫ (slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) (z ⊗ T)).inv ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F (z ⊗ T)).inv ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((assocInv y₁ y₂ (z ⊗ T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slideOverT F z T).hom) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((slotOverT (P ⊗ₘ 𝟙 y₂) z T).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫ (slotOverT Z z T).hom ▷ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom) ⊗≫
          crossOverT y₁ y₂ z T ◁ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse (P ⊗ₘ 𝟙 y₂) F T).hom)) ≫ (tensorLeftComp z (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (((P ⊗ₘ 𝟙 y₂) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)).hom) ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) T).hom)) ⊗≫ 𝟙 _ := by
        rw [← DualPair.tensorLeftComp_natural_right z (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F T).hom]
    _ = 𝟙 _ ⊗≫ (slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) (z ⊗ T)).inv ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F (z ⊗ T)).inv ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((assocInv y₁ y₂ (z ⊗ T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slideOverT F z T).hom) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((slotOverT (P ⊗ₘ 𝟙 y₂) z T).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          ((slotOverT Z z T).hom ▷ ((𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ≫ (crossOverT y₁ y₂ z T ≫ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T))) ◁ ((tensorLeftComp z (assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse (P ⊗ₘ 𝟙 y₂) F T).hom)))) ⊗≫
          crossOverT y₁ y₂ z T ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (((P ⊗ₘ 𝟙 y₂) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)).hom ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) T).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) (z ⊗ T)).inv ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slotSinkFuse (P ⊗ₘ 𝟙 y₂) F (z ⊗ T)).inv ⊗≫
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((assocInv y₁ y₂ (z ⊗ T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ (slideOverT F z T).hom) ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ◁ ((slotOverT (P ⊗ₘ 𝟙 y₂) z T).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          (((assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) ≫ crossOverT y₁ y₂ z T) ◁ ((tensorLeftComp z (assocInv y₁ y₂ T ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse (P ⊗ₘ 𝟙 y₂) F T).hom))) ≫ (slotOverT Z z T).hom ▷ (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (((P ⊗ₘ 𝟙 y₂) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T))) ⊗≫
          crossOverT y₁ y₂ z T ◁ (tensorLeftComp z (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (((P ⊗ₘ 𝟙 y₂) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)).hom ⊗≫ crossOverT y₁ y₂ z T ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((slotSinkFuse Z ((P ⊗ₘ 𝟙 y₂) ≫ F) T).hom)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

end Slides

end

end Cattrace
