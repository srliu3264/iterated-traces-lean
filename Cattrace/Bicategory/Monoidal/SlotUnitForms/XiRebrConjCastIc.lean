import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.Gray.InterchangerTensor
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm

/-! # `XiRebrConjCastIc`: every interchange atom of the Ξ chains is a cast

G3 (D2 core hand), 2026-10-30; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc` (a tool module, sorry-free), the
sibling of G2's `XiRebrConjCastD2`, whose braid-free `isCast_icW_of`/`isCast_icW'_of` it supersedes. Under the quasistrict fields
(`coord/changes/quasistrict.md`) the interchanger `Σ_{f,g} = interchanger f g` is a cast when one argument is a braiding COMPONENT
`braid a b` (Schommer-Pries (QS.3): `isCast_interchanger_braid_fst/snd`, `Cattrace.Bicategory.Monoidal.Quasistrict`), and the Gray-monoid
laws of `Gray/InterchangerTensor` ((GM4): `id_tensorHom_interchanger_heq`, `interchanger_tensorHom_id_id_tensorHom_heq`) and
G4's `blockInterchange_comp_left_hom` (`NecklaceSigma/Basic`) carry this through whiskers and compositions. So for EVERY coherence word
`u : Word s s'` of `ThreeFoldBraidCompat.Words` — its letters are identities, associators (casts in the strict `⊗`), braidings, under
`whiskerL`/`whiskerR` and `comp` — the interchanger `interchanger u.eval k` is a cast for every 1-cell `k` (`isCast_interchanger_eval`,
by structural induction on `u`), hence so is `blockInterchange u.eval v.eval` and the Ξ atoms `icW' u v`, `icW u v` (`XiNormalForm`) for
ALL words `u`, `v` (`isCast_icW'`, `isCast_icW`): the interchange of two braiding letters (G2's residue of `xcLD2_core`,
`lean/.sandbox/G2/quasistrict/d2core/NOTES_d2core.md`) is a cast too, and the left bookkeeping cores are pure cast computations.

Bridges: `isCast_tensor_mapComp_of_interchanger` (the tensorator at `(U_X, g), (f, U_{Y'})` — the "U-merge" — is a cast when
`Σ_{f,g}` is: `interchanger` is that tensorator conjugated by the cubical tensorator and `⊗` of the unitor pairs, by definition),
`isCast_blockInterchange_of_interchanger` (`blockInterchange = unitBlockMerge ≪≫ blockUnitMerge⁻¹`, `isCast_unitBlockMerge_of`,
`isCast_blockUnitMerge_of`). The transport of a cast along a heterogeneous equality of 2-cells over equal objects and 1-cells is
`IsCast.of_heq` (the GM4 laws are stated heterogeneously); `heq_of_eq_conj` gives the 1-cell equalities from their equation up to the
casts of `tensorObj_assoc` (in the strict `B`). Strictness enters only through the local instances `MonoidalBicategory.strict`,
`MonoidalBicategory.isGrayMonoid` of this module (§5.3 of the change record: no global instance, no simp attribute). Nothing here
is an instance or a simp lemma. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Transport

variable {B : Type u} [Bicategory.{w, v} B]

/-- **A cast transports along a heterogeneous equality**: over equal 0-cells and heterogeneously equal 1-cells, a 2-cell
heterogeneously equal to a cast is a cast. -/
theorem IsCast.of_heq {X Y X' Y' : B} (hX : X = X') (hY : Y = Y') {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    (hf : HEq f f') (hg : HEq g g') {θ : f ⟶ g} {θ' : f' ⟶ g'} (h : HEq θ θ') (hθ : IsCast θ) : IsCast θ' := by
  subst hX hY
  cases hf
  cases hg
  cases h
  exact hθ

/-- `IsCast.of_heq` for isomorphisms, through their `hom`s. -/
theorem IsCastIso.of_heq_hom {X Y X' Y' : B} (hX : X = X') (hY : Y = Y') {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    (hf : HEq f f') (hg : HEq g g') {e : f ≅ g} {e' : f' ≅ g'} (h : HEq e.hom e'.hom) (he : IsCastIso e) :
    IsCastIso e' :=
  IsCast.of_heq hX hY hf hg h he

/-- Two 1-cells of a strict bicategory over equal 0-cells are heterogeneously equal when one is the other conjugated by the
casts of the 0-cell equalities (strictness: `𝟙 ≫ a ≫ 𝟙 = a` as 1-cells). -/
theorem heq_of_eq_conj [Bicategory.Strict B] {X Y X' Y' : B} (hX : X = X') (hY : Y = Y') {a : X ⟶ Y} {a' : X' ⟶ Y'}
    (h : a' = eqToHom hX.symm ≫ a ≫ eqToHom hY) : HEq a a' := by
  subst hX hY
  subst h
  simp only [eqToHom_refl, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id, heq_eq_eq]

end Transport

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] Cattrace.MonoidalBicategory.strict Cattrace.MonoidalBicategory.isGrayMonoid

namespace BraidedMonoidalBicategory

/-- `Σ_{f,k}` is a cast when `f` is a cast 1-cell (the identity case of `isCast_interchanger_eqToHom_fst`, for an `f` given by
an equation; used for the associator letters `assoc`, `assocInv`, which are casts in the strict `⊗`). -/
theorem isCast_interchanger_of_eq_eqToHom {X X' Y Y' : B} {f : X ⟶ X'} (p : X = X') (hf : f = eqToHom p) (k : Y ⟶ Y') :
    IsCastIso (interchanger f k) := by
  subst hf
  exact isCast_interchanger_eqToHom_fst p k

/-- **The U-merge is a cast when the interchanger is**: `interchanger f g` is, by definition, the inverse cubical tensorator at
`(f, U_Y), (U_{X'}, g)`, then `⊗` of the unitor pairs, then the tensorator at `(U_X, g), (f, U_{Y'})`; the first two are casts
(`isCast_tensor_mapComp_cubical_snd`, the unitors of the strict `B`), so the last is a cast iff `Σ_{f,g}` is. -/
theorem isCast_tensor_mapComp_of_interchanger {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : IsCastIso (interchanger f g)) : IsCastIso ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y')) := by
  have e : (tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y') =
      ((tensorFun B).map₂Iso (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ g ≪≫ (ρ_ g).symm))).symm ≪≫
        ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g) ≪≫ interchanger f g) := by
    simp only [interchanger, Iso.self_symm_id_assoc, Iso.symm_self_id_assoc]
  rw [e]
  exact IsCastIso.trans
    (IsCastIso.tensor_map₂_prod (IsCastIso.trans (IsCastIso.rightUnitor _) (IsCastIso.leftUnitor _).symm)
      (IsCastIso.trans (IsCastIso.leftUnitor _) (IsCastIso.rightUnitor _).symm)).symm
    (IsCastIso.trans (isCast_tensor_mapComp_cubical_snd _ _ _) h)

/-- **`blockInterchange` is a cast when the interchanger is** (`blockInterchange f g = unitBlockMerge f g ≪≫ (blockUnitMerge f g)⁻¹`,
`ShadowRearrangement`; the first through the U-merge, the second through the cubical tensorator). -/
theorem isCast_blockInterchange_of_interchanger {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : IsCastIso (interchanger f g)) : IsCastIso (blockInterchange f g) :=
  IsCastIso.trans (isCast_unitBlockMerge_of _ _ (isCast_tensor_mapComp_of_interchanger f g h))
    (isCast_blockUnitMerge_of _ _ (isCast_tensor_mapComp_cubical_snd _ _ _)).symm

/-- The two 1-cells of the source of `Σ_{U_Z ⊗ f, k}` and of `U_Z ⊗ Σ_{f,k}` agree up to the casts of `tensorObj_assoc`
(`(U_Z ⊗ f) ⊗ U_Y = U_Z ⊗ (f ⊗ U_Y)`, `U_{Z ⊗ X'} ⊗ k = U_Z ⊗ (U_{X'} ⊗ k)`, `U_Z ⊗ (a ⊙ b) = (U_Z ⊗ a) ⊙ (U_Z ⊗ b)`). -/
theorem heq_src_id_tensorHom_interchanger (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEq (𝟙 Z ⊗ₘ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k))) (((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 Y) ≫ (𝟙 (Z ⊗ X') ⊗ₘ k)) := by
  refine heq_of_eq_conj (tensorObj_assoc Z X Y).symm (tensorObj_assoc Z X' Y').symm ?_
  have h₂ : 𝟙 (Z ⊗ X') ⊗ₘ k =
      eqToHom (tensorObj_assoc Z X' Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X' ⊗ₘ k)) ≫ eqToHom (tensorObj_assoc Z X' Y').symm := by
    rw [← id_tensorHom_id Z X', tensorHom_assoc]
  rw [id_tensorHom_id_assoc, h₂, id_tensorHom_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The target side of `heq_src_id_tensorHom_interchanger`. -/
theorem heq_tgt_id_tensorHom_interchanger (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEq (𝟙 Z ⊗ₘ ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y'))) ((𝟙 (Z ⊗ X) ⊗ₘ k) ≫ ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 Y')) := by
  refine heq_of_eq_conj (tensorObj_assoc Z X Y).symm (tensorObj_assoc Z X' Y').symm ?_
  have h₁ : 𝟙 (Z ⊗ X) ⊗ₘ k =
      eqToHom (tensorObj_assoc Z X Y) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ k)) ≫ eqToHom (tensorObj_assoc Z X Y').symm := by
    rw [← id_tensorHom_id Z X, tensorHom_assoc]
  rw [h₁, id_tensorHom_id_assoc, id_tensorHom_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **The interchanger is a cast when the U-merge is** (the converse of `isCast_tensor_mapComp_of_interchanger`). -/
theorem isCast_interchanger_of_tensor_mapComp {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : IsCastIso ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y'))) : IsCastIso (interchanger f g) :=
  IsCastIso.trans (isCast_tensor_mapComp_cubical_snd _ _ _).symm
    (IsCastIso.trans
      (IsCastIso.tensor_map₂_prod (IsCastIso.trans (IsCastIso.rightUnitor _) (IsCastIso.leftUnitor _).symm)
        (IsCastIso.trans (IsCastIso.leftUnitor _) (IsCastIso.rightUnitor _).symm)) h)

/-- **The U-merge is a cast when `blockInterchange` is**: `unitBlockMerge = blockInterchange ≪≫ blockUnitMerge`, and the U-merge
is `⊗` of the unitors `(l_f, r_g)` followed by `unitBlockMerge⁻¹`. -/
theorem isCast_tensor_mapComp_of_blockInterchange {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : IsCastIso (blockInterchange f g)) : IsCastIso ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y')) := by
  have e : (tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y') =
      (tensorFun B).map₂Iso (Iso.prod (λ_ f) (ρ_ g)) ≪≫ (blockInterchange f g ≪≫ blockUnitMerge f g).symm := by
    simp only [blockInterchange, unitBlockMerge, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc,
      Iso.self_symm_id_assoc, Iso.symm_self_id_assoc]
  rw [e]
  exact IsCastIso.trans (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor _) (IsCastIso.rightUnitor _))
    (IsCastIso.trans h (isCast_blockUnitMerge_of _ _ (isCast_tensor_mapComp_cubical_snd _ _ _))).symm

/-- `blockInterchange f g` a cast gives `interchanger f g` a cast. -/
theorem isCast_interchanger_of_blockInterchange {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : IsCastIso (blockInterchange f g)) : IsCastIso (interchanger f g) :=
  isCast_interchanger_of_tensor_mapComp f g (isCast_tensor_mapComp_of_blockInterchange f g h)

/-- The source 1-cells of `Σ_{f ⊗ U_Z, k}` and of `Σ_{f, U_Z ⊗ k}` agree up to the casts of `tensorObj_assoc`
(`(f ⊗ U_Z) ⊗ U_Y = f ⊗ U_{Z ⊗ Y}`, `U_{X' ⊗ Z} ⊗ k = U_{X'} ⊗ (U_Z ⊗ k)`). -/
theorem heq_src_tensorHom_id_interchanger {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    HEq ((f ⊗ₘ 𝟙 (Z ⊗ Y)) ≫ (𝟙 X' ⊗ₘ (𝟙 Z ⊗ₘ k))) (((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ k)) := by
  refine heq_of_eq_conj (tensorObj_assoc X Z Y).symm (tensorObj_assoc X' Z Y').symm ?_
  have h₂ : 𝟙 (X' ⊗ Z) ⊗ₘ k =
      eqToHom (tensorObj_assoc X' Z Y) ≫ (𝟙 X' ⊗ₘ (𝟙 Z ⊗ₘ k)) ≫ eqToHom (tensorObj_assoc X' Z Y').symm := by
    rw [← id_tensorHom_id X' Z, tensorHom_assoc]
  rw [tensorHom_id_id_assoc, h₂]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The target side of `heq_src_tensorHom_id_interchanger`. -/
theorem heq_tgt_tensorHom_id_interchanger {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    HEq ((𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ k)) ≫ (f ⊗ₘ 𝟙 (Z ⊗ Y'))) ((𝟙 (X ⊗ Z) ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y')) := by
  refine heq_of_eq_conj (tensorObj_assoc X Z Y).symm (tensorObj_assoc X' Z Y').symm ?_
  have h₁ : 𝟙 (X ⊗ Z) ⊗ₘ k =
      eqToHom (tensorObj_assoc X Z Y) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ k)) ≫ eqToHom (tensorObj_assoc X Z Y').symm := by
    rw [← id_tensorHom_id X Z, tensorHom_assoc]
  rw [h₁, tensorHom_id_id_assoc]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **Every coherence word interchanges by a cast**: for every `u : Word s s'` and every 1-cell `k`, `blockInterchange u.eval k` is
a cast. Induction on `u`: the identity and the associator letters by `isCast_blockInterchange_id_fst` and the cast 1-cells
`assoc_eqToHom`/`assocInv_eqToHom`; the braiding letter by (QS.3), `isCast_blockInterchange_braid_fst`; a composite by
`blockInterchange_comp_left_hom` (whiskers, associators and `tensorRightComp`, all casts); the whiskers `U_p ⊗ u`, `u ⊗ U_q` by the
Gray laws `id_tensorHom_interchanger_heq`, `interchanger_tensorHom_id_id_tensorHom_heq` on `interchanger`, transported by
`IsCastIso.of_heq_hom` over the casts of `tensorObj_assoc`. -/
theorem isCast_blockInterchange_eval {s s' : Obj B} (u : Word s s') {Y Y' : B} (k : Y ⟶ Y') :
    IsCastIso (blockInterchange u.eval k) := by
  induction u generalizing Y Y' k with
  | id s => exact isCast_blockInterchange_id_fst _ k
  | assoc s t r =>
    exact isCast_blockInterchange_of_interchanger _ _ (isCast_interchanger_of_eq_eqToHom _ (assoc_eqToHom _ _ _) k)
  | assocInv s t r =>
    exact isCast_blockInterchange_of_interchanger _ _ (isCast_interchanger_of_eq_eqToHom _ (assocInv_eqToHom _ _ _) k)
  | braid s t => exact isCast_blockInterchange_braid_fst k
  | comp f g ihf ihg =>
    show IsCast (blockInterchange (f.eval ≫ g.eval) k).hom
    rw [blockInterchange_comp_left_hom]
    exact IsCast.comp (IsCast.whiskerLeft _ (isCast_tensorRightComp _ _ _).inv)
      (IsCast.comp (IsCastIso.associator _ _ _).inv
        (IsCast.comp (IsCast.whiskerRight (ihf k) _)
          (IsCast.comp (IsCastIso.associator _ _ _)
            (IsCast.comp (IsCast.whiskerLeft _ (ihg k))
              (IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.whiskerRight (isCast_tensorRightComp _ _ _) _))))))
  | whiskerL p f ih =>
    show IsCastIso (blockInterchange (𝟙 p.eval ⊗ₘ f.eval) k)
    refine isCast_blockInterchange_of_interchanger _ _ ?_
    exact IsCastIso.of_heq_hom (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm
      (heq_src_id_tensorHom_interchanger _ _ _) (heq_tgt_id_tensorHom_interchanger _ _ _)
      (id_tensorHom_interchanger_heq p.eval f.eval k)
      (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (isCast_interchanger_of_blockInterchange _ _ (ih k)))
  | whiskerR f q ih =>
    show IsCastIso (blockInterchange (f.eval ⊗ₘ 𝟙 q.eval) k)
    refine isCast_blockInterchange_of_interchanger _ _ ?_
    exact IsCastIso.of_heq_hom (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm
      (heq_src_tensorHom_id_interchanger _ _ _) (heq_tgt_tensorHom_id_interchanger _ _ _)
      (interchanger_tensorHom_id_id_tensorHom_heq f.eval q.eval k).symm
      (isCast_interchanger_of_blockInterchange _ _ (ih (𝟙 q.eval ⊗ₘ k)))

/-- `interchanger u.eval k` is a cast for every coherence word `u` and every 1-cell `k`. -/
theorem isCast_interchanger_eval {s s' : Obj B} (u : Word s s') {Y Y' : B} (k : Y ⟶ Y') :
    IsCastIso (interchanger u.eval k) :=
  isCast_interchanger_of_blockInterchange _ _ (isCast_blockInterchange_eval u k)

/-- **The interchange atom `icW' u v = blockInterchange u.eval v.eval` is a cast for ALL words `u`, `v`** (no braid-free hypothesis:
supersedes `isCast_icW'_of` of `XiRebrConjCastD2`). -/
theorem isCast_icW' {s s' t t' : Obj B} (u : Word s s') (v : Word t t') : IsCastIso (icW' u v) :=
  isCast_blockInterchange_eval u v.eval

/-- **The interchange atom `icW u v = (blockInterchange u.eval v.eval).symm` is a cast for ALL words `u`, `v`** (supersedes
`isCast_icW_of`). -/
theorem isCast_icW {s s' t t' : Obj B} (u : Word s s') (v : Word t t') : IsCastIso (icW u v) :=
  (isCast_blockInterchange_eval u v.eval).symm

end BraidedMonoidalBicategory

end Braided

end Cattrace
