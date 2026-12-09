import Cattrace.Bicategory.Monoidal.Gray
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Gray.InterchangerNaturality
import Cattrace.Bicategory.Monoidal.Gray.InterchangerComp
import Cattrace.Bicategory.Monoidal.Gray.InterchangerTensor
import Cattrace.Bicategory.Monoidal.GraySwallowtailForm
import Cattrace.Bicategory.Monoidal.Gray.SwallowtailEvThroughPsi
import Cattrace.Bicategory.Monoidal.Gray.SwallowtailCoevThroughPhi
import Cattrace.Bicategory.Monoidal.Gray.SwallowtailCoherenceCells
import Cattrace.Bicategory.UnitCellWhisker

/-!
# Strictification for dual pairs in a Gray monoid: the statements

DAG node `pstragowski_thm_strictification_gray_case`. Source: P. Pstrągowski, *On dualizable objects
in monoidal bicategories, framed surfaces and the Cobordism Hypothesis* (arXiv:1411.6691;
`literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`),
Theorem `thm:strictification_for_dual_pairs` (lines 835-840) restricted to Gray monoids, its Corollary
(lines 842-844), and its proof "Proof (of strictification for dual pairs in Gray-monoids)", lines
851-1245: the Swallowtail equations (C) and (E) in Gray-monoid form (852-870), "(E) implies (C), the
other case is analogous" through Lemma `lem:hom_equivalences` and the naturality of the interchanger
(870-1100), the unit fact and the coherence cells (1100-1245).

The statement, for a Gray monoid `G` (`Cattrace.IsGrayMonoid`) and a dual pair `(L, R, e, c, α, β)` in it
(`Cattrace.MonoidalBicategory.DualPair`):

1. if the pair satisfies one of the two Swallowtail equations (C), (E)
   (`DualPair.swallowtailCoev = 𝟙`, `DualPair.swallowtailEv = 𝟙`, `Cattrace.Bicategory.Monoidal.CoherentDualPair`)
   then it satisfies both (`swallowtailCoev_iff_swallowtailEv_gray`);
2. keeping `L, R, e, c` fixed, for every cusp isomorphism `α` there is a unique cusp isomorphism `β`
   making the pair coherent (`existsUnique_cuspR_isCoherent_gray`), and for every `β` a unique `α`
   (`existsUnique_cuspL_isCoherent_gray`; the node's step 10, written out directly, no reversed Gray
   monoid). In particular any dual pair in `G` can be made coherent by changing `β` only, or `α` only.

## Form of the statements

Coherence is the proposition `DualPair.IsCoherent` of `Cattrace.Bicategory.Monoidal.CoherentDualPair`
(both Swallowtail composites are identities), so part (1) is an `Iff` between the two equations and part
(2) is `∃!` over the cusp with the pair `{ p with cuspR := β' }` (resp. `{ p with cuspL := α' }`) required
to be coherent. These are exactly the forms of the general statements in
`Cattrace.Bicategory.Monoidal.DualPairStrictification` (`DualPair.existsUnique_cuspR_isCoherent`, whose
`p.withCuspR β'` is by definition `{ p with cuspR := β' }`), whose node lists this Gray case as a proof
dependency; that module therefore imports this one, which is why the structure update is written here
directly and the names carry the suffix `_gray`. The type of a cusp `β'` is `𝟙 R ≅ triangleOneCell p.coev p.ev`
(`DualPair.cuspR_target`), of a cusp `α'` it is `𝟙 L ≅ triangleOneCellDual p.coev p.ev` (`DualPair.cuspL_target`).

## Conventions

As in the four modules imported: composition is diagrammatic (`f ≫ g` is "`f` then `g`"); `X ⊗ Y`,
`f ⊗ₘ g`; Pstrągowski's `a•, l•, r•` are `assocInv`, `lunitInv`, `runitInv`; his `X ⊗ f` is `𝟙 X ⊗ₘ f`.
In a Gray monoid the associator and unitors of `⊗` are casts and the interchanger
`MonoidalBicategory.interchanger` is the only non-identity constraint cell (`Cattrace.Bicategory.Monoidal.Gray`).
The letters of the paper's lower one-sided datum `(A', C', E', △, △')` (`def_shadow_functor_either_side`):
`L = A'`, `R = A`, `c = C'`, `e = E'`, `β = △`, `α = △'`.

-- used by: `pstragowski_thm_strictification_for_dual_pairs` (`Cattrace.Bicategory.Monoidal.DualPairStrictification`,
step 1 of each of its proofs) and, through it, `lem_shadow_triangle_rotation`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.MonoidalBicategory.DualPair

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] [IsGrayMonoid B]
variable {L R : B} (p : DualPair L R)

section ShapeLemmas

omit [IsGrayMonoid B]

/-! Private scaffolding for part (2), sorry-free: how the Swallowtail composites depend on the cusp
that is being changed. In `swallowtailEv` the cusp `β = cuspR` enters only through the last region
`(U_L ⊗ β)⁻¹ ▷ e` (`tensorLCuspR`), in `swallowtailCoev` the cusp `α = cuspL` only through the last
region `c ◁ (R ⊗ α)⁻¹` (`tensorRCuspL`); every other region is built from `L, R, e, c` and the other cusp. -/

/-- Changing `β` changes `swallowtailEv` by the last region only. -/
private theorem swallowtailEv_withCuspR (β' : 𝟙 R ≅ triangleOneCell p.coev p.ev) :
    ({ p with cuspR := β' } : DualPair L R).swallowtailEv =
      p.swallowtailEv ≫ (λ_ p.ev).inv ≫
        (p.tensorLCuspR.hom ≫ ({ p with cuspR := β' } : DualPair L R).tensorLCuspR.inv) ▷ p.ev ≫
        (λ_ p.ev).hom := by
  simp only [swallowtailEv, bicategoricalComp, Category.assoc, Iso.hom_inv_id_assoc,
    comp_whiskerRight, inv_hom_whiskerRight_assoc]
  rfl

/-- Changing `α` changes `swallowtailCoev` by the last region only. -/
private theorem swallowtailCoev_withCuspL (α' : 𝟙 L ≅ triangleOneCellDual p.coev p.ev) :
    ({ p with cuspL := α' } : DualPair L R).swallowtailCoev =
      p.swallowtailCoev ≫ (ρ_ p.coev).inv ≫
        p.coev ◁ (p.tensorRCuspL.hom ≫ ({ p with cuspL := α' } : DualPair L R).tensorRCuspL.inv) ≫
        (ρ_ p.coev).hom := by
  simp only [swallowtailCoev, bicategoricalComp, Category.assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_comp, whiskerLeft_inv_hom_assoc]
  rfl


/-- The four inverse tensorators of `tensorLCuspR`, which do not involve the cusp. -/
private def tensorLCuspRCoh :
    (𝟙 L ⊗ₘ triangleOneCell p.coev p.ev) ≅
      (𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫
        (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ p.ev)) ≫ (𝟙 L ⊗ₘ runit R) :=
  (tensorLeftComp L _ _).symm ≪≫
    whiskerLeftIso _ ((tensorLeftComp L _ _).symm ≪≫
      whiskerLeftIso _ ((tensorLeftComp L _ _).symm ≪≫
        whiskerLeftIso _ (tensorLeftComp L _ _).symm))

/-- `tensorLCuspR` of the pair with cusp `β'`: the unit constraint, `U_L ⊗ β'`, then the tensorators. -/
private theorem tensorLCuspR_hom (β' : 𝟙 R ≅ triangleOneCell p.coev p.ev) :
    ({ p with cuspR := β' } : DualPair L R).tensorLCuspR.hom =
      ((tensorFun B).mapId (L, R)).inv ≫ (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 L)) β'.hom) ≫
        p.tensorLCuspRCoh.hom := by
  simp only [tensorLCuspR, tensorLCuspRCoh, Iso.trans_hom, Iso.symm_hom]
  rfl

/-- Step 9, the equation. For the pair `(L, R, e, c, α, β')`, the Swallowtail equation (E) holds iff
`Θ(β') = ω_α`, where `Θ(β') := (U_L ⊗ β') ▷ e` and `ω_α` is the invertible 2-cell on the right, built
from `p` alone (through `p.swallowtailEv` and `p.tensorLCuspR`, whose `β`-dependence cancels). -/
private theorem swallowtailEv_withCuspR_eq_id_iff (β' : 𝟙 R ≅ triangleOneCell p.coev p.ev) :
    ({ p with cuspR := β' } : DualPair L R).swallowtailEv = 𝟙 p.ev ↔
      (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 L)) β'.hom) ▷ p.ev =
        ((tensorFun B).mapId (L, R)).hom ▷ p.ev ≫ (λ_ p.ev).hom ≫ p.swallowtailEv ≫
          (λ_ p.ev).inv ≫ p.tensorLCuspR.hom ▷ p.ev ≫ p.tensorLCuspRCoh.inv ▷ p.ev := by
  rw [swallowtailEv_withCuspR]
  constructor
  · intro h
    -- `p.swallowtailEv` is the inverse of the last-region correction
    have h' : p.swallowtailEv = (λ_ p.ev).inv ≫
        (({ p with cuspR := β' } : DualPair L R).tensorLCuspR.hom ≫ p.tensorLCuspR.inv) ▷ p.ev ≫
          (λ_ p.ev).hom := by
      rw [← Category.id_comp ((λ_ p.ev).inv), ← h]
      simp only [Category.assoc, Iso.inv_hom_id,
        comp_whiskerRight, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [h', tensorLCuspR_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, hom_inv_whiskerRight_assoc,
      hom_inv_whiskerRight, inv_hom_whiskerRight_assoc, Category.comp_id]
  · intro h
    have hK : ({ p with cuspR := β' } : DualPair L R).tensorLCuspR.hom ▷ p.ev =
        (λ_ p.ev).hom ≫ p.swallowtailEv ≫ (λ_ p.ev).inv ≫ p.tensorLCuspR.hom ▷ p.ev := by
      rw [tensorLCuspR_hom, comp_whiskerRight, comp_whiskerRight, h]
      simp only [Category.assoc, inv_hom_whiskerRight_assoc,
        inv_hom_whiskerRight, Category.comp_id]
    have h2 : p.swallowtailEv ≫ (λ_ p.ev).inv ≫ p.tensorLCuspR.hom ▷ p.ev =
        (λ_ p.ev).inv ≫ ({ p with cuspR := β' } : DualPair L R).tensorLCuspR.hom ▷ p.ev := by
      rw [hK, Iso.inv_hom_id_assoc]
    rw [comp_whiskerRight, Category.assoc, reassoc_of% h2]
    simp only [hom_inv_whiskerRight_assoc, Iso.inv_hom_id]

/-- The four inverse tensorators of `tensorRCuspL`, which do not involve the cusp. -/
private def tensorRCuspLCoh :
    (𝟙 R ⊗ₘ triangleOneCellDual p.coev p.ev) ≅
      (𝟙 R ⊗ₘ runitInv L) ≫ (𝟙 R ⊗ₘ (𝟙 L ⊗ₘ p.coev)) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫
        (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L) :=
  (tensorLeftComp R _ _).symm ≪≫
    whiskerLeftIso _ ((tensorLeftComp R _ _).symm ≪≫
      whiskerLeftIso _ ((tensorLeftComp R _ _).symm ≪≫
        whiskerLeftIso _ (tensorLeftComp R _ _).symm))

/-- `tensorRCuspL` of the pair with cusp `α'`: the unit constraint, `U_R ⊗ α'`, then the tensorators. -/
private theorem tensorRCuspL_hom (α' : 𝟙 L ≅ triangleOneCellDual p.coev p.ev) :
    ({ p with cuspL := α' } : DualPair L R).tensorRCuspL.hom =
      ((tensorFun B).mapId (R, L)).inv ≫ (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 R)) α'.hom) ≫
        p.tensorRCuspLCoh.hom := by
  simp only [tensorRCuspL, tensorRCuspLCoh, Iso.trans_hom, Iso.symm_hom]
  rfl

/-- Step 10, the equation. For the pair `(L, R, e, c, α', β)`, the Swallowtail equation (C) holds iff
`Φ'(α') = ω'_β`, where `Φ'(α') := c ◁ (U_R ⊗ α')` and `ω'_β` is the invertible 2-cell on the right, built
from `p` alone (through `p.swallowtailCoev` and `p.tensorRCuspL`, whose `α`-dependence cancels). -/
private theorem swallowtailCoev_withCuspL_eq_id_iff (α' : 𝟙 L ≅ triangleOneCellDual p.coev p.ev) :
    ({ p with cuspL := α' } : DualPair L R).swallowtailCoev = 𝟙 p.coev ↔
      p.coev ◁ (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 R)) α'.hom) =
        p.coev ◁ ((tensorFun B).mapId (R, L)).hom ≫ (ρ_ p.coev).hom ≫ p.swallowtailCoev ≫
          (ρ_ p.coev).inv ≫ p.coev ◁ p.tensorRCuspL.hom ≫ p.coev ◁ p.tensorRCuspLCoh.inv := by
  rw [swallowtailCoev_withCuspL]
  constructor
  · intro h
    have h' : p.swallowtailCoev = (ρ_ p.coev).inv ≫
        p.coev ◁ (({ p with cuspL := α' } : DualPair L R).tensorRCuspL.hom ≫ p.tensorRCuspL.inv) ≫
          (ρ_ p.coev).hom := by
      rw [← Category.id_comp ((ρ_ p.coev).inv), ← h]
      simp only [Category.assoc, Iso.inv_hom_id,
        whiskerLeft_comp, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [h', tensorRCuspL_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp, whiskerLeft_hom_inv_assoc,
      whiskerLeft_hom_inv, whiskerLeft_inv_hom_assoc, Category.comp_id]
  · intro h
    have hK : p.coev ◁ ({ p with cuspL := α' } : DualPair L R).tensorRCuspL.hom =
        (ρ_ p.coev).hom ≫ p.swallowtailCoev ≫ (ρ_ p.coev).inv ≫ p.coev ◁ p.tensorRCuspL.hom := by
      rw [tensorRCuspL_hom, whiskerLeft_comp, whiskerLeft_comp, h]
      simp only [Category.assoc, whiskerLeft_inv_hom_assoc,
        whiskerLeft_inv_hom, Category.comp_id]
    have h2 : p.swallowtailCoev ≫ (ρ_ p.coev).inv ≫ p.coev ◁ p.tensorRCuspL.hom =
        (ρ_ p.coev).inv ≫ p.coev ◁ ({ p with cuspL := α' } : DualPair L R).tensorRCuspL.hom := by
      rw [hK, Iso.inv_hom_id_assoc]
    rw [whiskerLeft_comp, Category.assoc, reassoc_of% h2]
    simp only [whiskerLeft_hom_inv_assoc, Iso.inv_hom_id]
end ShapeLemmas

section CuspFunctorR

/-! Private scaffolding for part (2), `β` from `α` (step 9): Pstrągowski's functor `Θ = (L ⊗ −) ⊙ e` on
`G(R, R)`, identified with `Ψ' = tensorLeftHomInv R I` of `Cattrace.Bicategory.Monoidal.DualPairHomEquiv`
after `g ↦ g ⊙ r•_R`, hence fully faithful; `p.swallowtailEv` is an isomorphism. -/

/-- `Θ : G(R, R) ⥤ G(L ⊗ R, I)`, `g ↦ (U_L ⊗ g) ⊙ e`, `β ↦ (U_L ⊗ β) ▷ e`. -/
private def thetaR : (R ⟶ R) ⥤ (L ⊗ R ⟶ unitObj B) :=
  (tensorLeft L).mapFunctor R R ⋙ Bicategory.postcomp (L ⊗ R) p.ev

omit [IsGrayMonoid B] in
private theorem thetaR_map {g g' : R ⟶ R} (β : g ⟶ g') :
    (thetaR p).map β = (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 L)) β) ▷ p.ev := rfl

/-- `(U_L ⊗ r•_R) ⊙ (a• ⊙ (e ⊗ U_I) ⊙ l_I) = e` in a Gray monoid: all factors but `e` are casts. -/
private theorem idTensor_runitInv_comp_evLegLeft :
    (𝟙 L ⊗ₘ runitInv R) ≫ p.evLegLeft (unitObj B) = p.ev := by
  dsimp only [evLegLeft]
  simp only [tensorHom_id, assocInv_eqToHom, lunit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]

omit [IsGrayMonoid B] in
/-- The Swallowtail composite (E) is a composite of isomorphisms. -/
private instance swallowtailEv_isIso : IsIso p.swallowtailEv := by
  dsimp only [swallowtailEv, bicategoricalComp]; infer_instance

omit [MonoidalBicategory B] [IsGrayMonoid B] in
/-- Postcomposition with a cast 1-cell is fully faithful (it is `g ↦ g ⊙ U` up to `ρ_`). -/
private theorem postcomp_eqToHom_full_faithful {a b c : B} (h : b = c) :
    (Bicategory.postcomp a (eqToHom h)).Full ∧ (Bicategory.postcomp a (eqToHom h)).Faithful := by
  subst h
  have e : Bicategory.postcomp a (𝟙 b) ≅ 𝟭 (a ⟶ b) :=
    NatIso.ofComponents (fun f => ρ_ f) (fun η => rightUnitor_naturality η)
  exact ⟨Functor.Full.of_iso e.symm, Functor.Faithful.of_iso e.symm⟩

/-- The component at `g` of `P ⋙ Ψ' ≅ Θ`: the composition constraint of `L ⊗ −` at `(g, r•_R)` (written
out through `tensorFun`), the associator, and the cast `(U_L ⊗ r•_R) ⊙ K_I = e` (`K_I = evLegLeft I`). -/
private def thetaRIsoApp (g : R ⟶ R) :
    (𝟙 L ⊗ₘ (g ≫ runitInv R)) ≫ p.evLegLeft (unitObj B) ≅ (𝟙 L ⊗ₘ g) ≫ p.ev :=
  whiskerRightIso
    ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 L)).symm (Iso.refl (g ≫ runitInv R))) ≪≫
      (tensorFun B).mapComp (Prod.mkHom (𝟙 L) g) (Prod.mkHom (𝟙 L) (runitInv R)))
    (p.evLegLeft (unitObj B)) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 L ⊗ₘ g) (eqToIso p.idTensor_runitInv_comp_evLegLeft)

private theorem thetaRIsoApp_hom (g : R ⟶ R) :
    (thetaRIsoApp p g).hom =
      ((tensorFun B).map₂ (Prod.mkHom (ρ_ (𝟙 L)).inv (𝟙 (g ≫ runitInv R))) ≫
          ((tensorFun B).mapComp (Prod.mkHom (𝟙 L) g) (Prod.mkHom (𝟙 L) (runitInv R))).hom) ▷
        p.evLegLeft (unitObj B) ≫ (α_ _ _ _).hom ≫
        (𝟙 L ⊗ₘ g) ◁ eqToHom p.idTensor_runitInv_comp_evLegLeft := rfl

omit [IsGrayMonoid B] in
/-- In `B × B`: `(1, β ▷ r•) ; (ρ•, 1) = (ρ•, 1) ; ((1, β) ▷ (U_L, r•))`, componentwise. -/
private theorem prodHom_whisker_eq {g g' : R ⟶ R} (β : g ⟶ g') :
    Prod.mkHom (𝟙 (𝟙 L)) (β ▷ runitInv R) ≫ Prod.mkHom (ρ_ (𝟙 L)).inv (𝟙 (g' ≫ runitInv R)) =
      Prod.mkHom (ρ_ (𝟙 L)).inv (𝟙 (g ≫ runitInv R)) ≫
        ((Prod.mkHom (𝟙 (𝟙 L)) β ▷ Prod.mkHom (𝟙 L) (runitInv R) :
          Prod.mkHom (𝟙 L) g ≫ Prod.mkHom (𝟙 L) (runitInv R) ⟶
            Prod.mkHom (𝟙 L) g' ≫ Prod.mkHom (𝟙 L) (runitInv R))) :=
  Prod.hom_ext
    (by show 𝟙 (𝟙 L) ≫ (ρ_ (𝟙 L)).inv = (ρ_ (𝟙 L)).inv ≫ 𝟙 (𝟙 L) ▷ 𝟙 L; simp)
    (by show (β ▷ runitInv R) ≫ 𝟙 _ = 𝟙 _ ≫ (β ▷ runitInv R); simp)

/-- Naturality of `thetaRIsoApp` in `g`: the naturality of the composition constraint of `⊗` in its
first argument, of the associator, and the interchange law for the cast. -/
private theorem thetaRIsoApp_naturality {g g' : R ⟶ R} (β : g ⟶ g') :
    (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 L)) (β ▷ runitInv R)) ▷ p.evLegLeft (unitObj B) ≫
        (thetaRIsoApp p g').hom =
      (thetaRIsoApp p g).hom ≫ (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 L)) β) ▷ p.ev := by
  have hnat : (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 L)) (β ▷ runitInv R)) ≫
      (tensorFun B).map₂ (Prod.mkHom (ρ_ (𝟙 L)).inv (𝟙 (g' ≫ runitInv R))) ≫
        ((tensorFun B).mapComp (Prod.mkHom (𝟙 L) g') (Prod.mkHom (𝟙 L) (runitInv R))).hom =
      (tensorFun B).map₂ (Prod.mkHom (ρ_ (𝟙 L)).inv (𝟙 (g ≫ runitInv R))) ≫
        ((tensorFun B).mapComp (Prod.mkHom (𝟙 L) g) (Prod.mkHom (𝟙 L) (runitInv R))).hom ≫
        (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 L)) β) ▷ (𝟙 L ⊗ₘ runitInv R) := by
    rw [← Category.assoc, ← (tensorFun B).map₂_comp, prodHom_whisker_eq β, (tensorFun B).map₂_comp,
      Category.assoc, (tensorFun B).map₂_whisker_right, Category.assoc, Category.assoc,
      Iso.inv_hom_id]
    simp only [Category.comp_id]
  rw [thetaRIsoApp_hom, thetaRIsoApp_hom, ← comp_whiskerRight_assoc, hnat]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange]

/-- `Θ` is `Ψ' = tensorLeftHomInv R I` after `g ↦ g ⊙ r•_R`, naturally in `g`. -/
private def thetaRIso :
    Bicategory.postcomp R (runitInv R) ⋙ p.tensorLeftHomInv R (unitObj B) ≅ thetaR p :=
  NatIso.ofComponents (thetaRIsoApp p) (fun β => thetaRIsoApp_naturality p β)

/-- `Θ` is fully faithful (Pstrągowski's Lemma `lem:hom_equivalences` through `thetaRIso`). -/
private theorem thetaR_full_faithful : (thetaR p).Full ∧ (thetaR p).Faithful := by
  obtain ⟨hF, hf⟩ := postcomp_eqToHom_full_faithful (a := R) (tensorObj_unit R).symm
  rw [← runitInv_eqToHom] at hF hf
  have := hF; have := hf
  have : (p.tensorLeftHomInv R (unitObj B)).Full := (p.tensorLeftHomEquiv R (unitObj B)).full_inverse
  have : (p.tensorLeftHomInv R (unitObj B)).Faithful :=
    (p.tensorLeftHomEquiv R (unitObj B)).faithful_inverse
  exact ⟨Functor.Full.of_iso (thetaRIso p), Functor.Faithful.of_iso (thetaRIso p)⟩

end CuspFunctorR

section CuspFunctorL

/-! Private scaffolding for part (2), `α` from `β` (step 10): Pstrągowski's functor `Φ' = c ⊙ (R ⊗ −)` on
`G(L, L)`, identified with `Φ' = tensorLeftHomFunctor I L` of `DualPairHomEquiv` after `f ↦ r_L ⊙ f`, hence
fully faithful; `p.swallowtailCoev` is an isomorphism. -/

/-- `Φ' : G(L, L) ⥤ G(I, R ⊗ L)`, `f ↦ c ⊙ (U_R ⊗ f)`, `α ↦ c ◁ (U_R ⊗ α)`. -/
private def thetaL : (L ⟶ L) ⥤ (unitObj B ⟶ R ⊗ L) :=
  (tensorLeft R).mapFunctor L L ⋙ Bicategory.precomp (R ⊗ L) p.coev

omit [IsGrayMonoid B] in
private theorem thetaL_map {f f' : L ⟶ L} (α : f ⟶ f') :
    (thetaL p).map α = p.coev ◁ (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 R)) α) := rfl

/-- `K''_I ⊙ (U_R ⊗ r_L) = c` in a Gray monoid (`K''_I = coevLegLeft I`): all factors but `c` are casts. -/
private theorem coevLegLeft_comp_idTensor_runit :
    p.coevLegLeft (unitObj B) ≫ (𝟙 R ⊗ₘ runit L) = p.coev := by
  dsimp only [coevLegLeft]
  simp only [tensorHom_id, assoc_eqToHom, lunitInv_eqToHom, runit_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]

omit [IsGrayMonoid B] in
/-- The Swallowtail composite (C) is a composite of isomorphisms. -/
private instance swallowtailCoev_isIso : IsIso p.swallowtailCoev := by
  dsimp only [swallowtailCoev, bicategoricalComp]; infer_instance

omit [MonoidalBicategory B] [IsGrayMonoid B] in
/-- Precomposition with a cast 1-cell is fully faithful (it is `g ↦ U ⊙ g` up to `λ_`). -/
private theorem precomp_eqToHom_full_faithful {a b c : B} (h : a = b) :
    (Bicategory.precomp c (eqToHom h)).Full ∧ (Bicategory.precomp c (eqToHom h)).Faithful := by
  subst h
  have e : Bicategory.precomp c (𝟙 a) ≅ 𝟭 (a ⟶ c) :=
    NatIso.ofComponents (fun f => λ_ f) (fun η => leftUnitor_naturality η)
  exact ⟨Functor.Full.of_iso e.symm, Functor.Faithful.of_iso e.symm⟩

/-- The component at `f` of `Q ⋙ Φ' ≅ Φ'`: the composition constraint of `R ⊗ −` at `(r_L, f)`, the inverse
associator, and the cast `K''_I ⊙ (U_R ⊗ r_L) = c`. -/
private def thetaLIsoApp (f : L ⟶ L) :
    p.coevLegLeft (unitObj B) ≫ (𝟙 R ⊗ₘ (runit L ≫ f)) ≅ p.coev ≫ (𝟙 R ⊗ₘ f) :=
  whiskerLeftIso (p.coevLegLeft (unitObj B))
    ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 R)).symm (Iso.refl (runit L ≫ f))) ≪≫
      (tensorFun B).mapComp (Prod.mkHom (𝟙 R) (runit L)) (Prod.mkHom (𝟙 R) f)) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (eqToIso p.coevLegLeft_comp_idTensor_runit) (𝟙 R ⊗ₘ f)

private theorem thetaLIsoApp_hom (f : L ⟶ L) :
    (thetaLIsoApp p f).hom =
      p.coevLegLeft (unitObj B) ◁ ((tensorFun B).map₂ (Prod.mkHom (ρ_ (𝟙 R)).inv (𝟙 (runit L ≫ f))) ≫
          ((tensorFun B).mapComp (Prod.mkHom (𝟙 R) (runit L)) (Prod.mkHom (𝟙 R) f)).hom) ≫
        (α_ _ _ _).inv ≫ eqToHom p.coevLegLeft_comp_idTensor_runit ▷ (𝟙 R ⊗ₘ f) := rfl

omit [IsGrayMonoid B] in
/-- In `B × B`: `(1, r ◁ α) ; (ρ•, 1) = (ρ•, 1) ; ((U_R, r) ◁ (1, α))`, componentwise. -/
private theorem prodHom_whiskerLeft_eq {f f' : L ⟶ L} (α : f ⟶ f') :
    Prod.mkHom (𝟙 (𝟙 R)) (runit L ◁ α) ≫ Prod.mkHom (ρ_ (𝟙 R)).inv (𝟙 (runit L ≫ f')) =
      Prod.mkHom (ρ_ (𝟙 R)).inv (𝟙 (runit L ≫ f)) ≫
        ((Prod.mkHom (𝟙 R) (runit L) ◁ Prod.mkHom (𝟙 (𝟙 R)) α :
          Prod.mkHom (𝟙 R) (runit L) ≫ Prod.mkHom (𝟙 R) f ⟶
            Prod.mkHom (𝟙 R) (runit L) ≫ Prod.mkHom (𝟙 R) f')) :=
  Prod.hom_ext
    (by show 𝟙 (𝟙 R) ≫ (ρ_ (𝟙 R)).inv = (ρ_ (𝟙 R)).inv ≫ 𝟙 R ◁ 𝟙 (𝟙 R); simp)
    (by show (runit L ◁ α) ≫ 𝟙 _ = 𝟙 _ ≫ (runit L ◁ α); simp)

/-- Naturality of `thetaLIsoApp` in `f`: the naturality of the composition constraint of `⊗` in its
second argument, of the associator, and the interchange law for the cast. -/
private theorem thetaLIsoApp_naturality {f f' : L ⟶ L} (α : f ⟶ f') :
    p.coevLegLeft (unitObj B) ◁ (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 R)) (runit L ◁ α)) ≫
        (thetaLIsoApp p f').hom =
      (thetaLIsoApp p f).hom ≫ p.coev ◁ (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 R)) α) := by
  have hnat : (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 R)) (runit L ◁ α)) ≫
      (tensorFun B).map₂ (Prod.mkHom (ρ_ (𝟙 R)).inv (𝟙 (runit L ≫ f'))) ≫
        ((tensorFun B).mapComp (Prod.mkHom (𝟙 R) (runit L)) (Prod.mkHom (𝟙 R) f')).hom =
      (tensorFun B).map₂ (Prod.mkHom (ρ_ (𝟙 R)).inv (𝟙 (runit L ≫ f))) ≫
        ((tensorFun B).mapComp (Prod.mkHom (𝟙 R) (runit L)) (Prod.mkHom (𝟙 R) f)).hom ≫
        (𝟙 R ⊗ₘ runit L) ◁ (tensorFun B).map₂ (Prod.mkHom (𝟙 (𝟙 R)) α) := by
    rw [← Category.assoc, ← (tensorFun B).map₂_comp, prodHom_whiskerLeft_eq α,
      (tensorFun B).map₂_comp, Category.assoc, (tensorFun B).map₂_whisker_left, Category.assoc,
      Category.assoc, Iso.inv_hom_id]
    simp only [Category.comp_id]
  rw [thetaLIsoApp_hom, thetaLIsoApp_hom, ← whiskerLeft_comp_assoc, hnat]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange]

/-- `Φ'` is `tensorLeftHomFunctor I L` after `f ↦ r_L ⊙ f`, naturally in `f`. -/
private def thetaLIso :
    Bicategory.precomp L (runit L) ⋙ p.tensorLeftHomFunctor (unitObj B) L ≅ thetaL p :=
  NatIso.ofComponents (thetaLIsoApp p) (fun α => thetaLIsoApp_naturality p α)

/-- `Φ'` is fully faithful (Pstrągowski's Lemma `lem:hom_equivalences` through `thetaLIso`). -/
private theorem thetaL_full_faithful : (thetaL p).Full ∧ (thetaL p).Faithful := by
  obtain ⟨hF, hf⟩ := precomp_eqToHom_full_faithful (c := L) (tensorObj_unit L)
  rw [← runit_eqToHom] at hF hf
  have := hF; have := hf
  have : (p.tensorLeftHomFunctor (unitObj B) L).Full :=
    (p.tensorLeftHomEquiv (unitObj B) L).full_functor
  have : (p.tensorLeftHomFunctor (unitObj B) L).Faithful :=
    (p.tensorLeftHomEquiv (unitObj B) L).faithful_functor
  exact ⟨Functor.Full.of_iso (thetaLIso p), Functor.Faithful.of_iso (thetaLIso p)⟩

end CuspFunctorL

section Assembly

omit [IsGrayMonoid B] in
/-- **Step 8 of the node, the assembly of part (1)**, stated for any common target `Zc` and cells of the
shapes the five children deliver (`lem_gray_swallowtail_coev_through_phi`, `_left_side`,
`_coherence_cells`, `_ev_through_psi`, `_right_side`): if (C) ⟺ `starC = X` where
`starC = r_g⁻¹ ; (g ◁ β) ; K_L`, (E) ⟺ `X = starE` where `starE = l_g⁻¹ ; (β ▷ g) ; K_R`, and `K_L = K_R`,
then (C) ⟺ (E), by the unit fact `r_g⁻¹ ; (g ◁ β) = l_g⁻¹ ; (β ▷ g)` for the invertible `β : U_R ⇒ g`
(`rightUnitor_inv_whiskerLeft_eq_leftUnitor_inv_whiskerRight`, `lem_unit_cell_whisker_either_side`). -/
private theorem swallowtail_iff_of_children {Zc : R ⟶ R}
    {X starC starE : triangleOneCell p.coev p.ev ⟶ Zc}
    {kL kR : triangleOneCell p.coev p.ev ≫ triangleOneCell p.coev p.ev ⟶ Zc}
    (hC : p.swallowtailCoev = 𝟙 p.coev ↔ starC = X)
    (hL : starC = (ρ_ (triangleOneCell p.coev p.ev)).inv ≫
      triangleOneCell p.coev p.ev ◁ p.cuspR.hom ≫ kL)
    (hK : kL = kR)
    (hE : p.swallowtailEv = 𝟙 p.ev ↔ X = starE)
    (hR : starE = (λ_ (triangleOneCell p.coev p.ev)).inv ≫
      p.cuspR.hom ▷ triangleOneCell p.coev p.ev ≫ kR) :
    p.swallowtailCoev = 𝟙 p.coev ↔ p.swallowtailEv = 𝟙 p.ev := by
  rw [hC, hE, hL, hR, hK, ← Category.assoc, ← Category.assoc,
    rightUnitor_inv_whiskerLeft_eq_leftUnitor_inv_whiskerRight p.cuspR.hom]
  exact eq_comm

end Assembly

/-- **Strictification for dual pairs in a Gray monoid, part (1)** (Pstrągowski, Theorem
`thm:strictification_for_dual_pairs`, lines 835-836, for a Gray monoid; DAG node
`pstragowski_thm_strictification_gray_case`, steps 1-8): a dual pair `(L, R, e, c, α, β)` satisfies the
Swallowtail equation (C) (around the coevaluation) if and only if it satisfies (E) (around the
evaluation); so a pair satisfying one satisfies both.

Proof (the node's steps). Step 1: in a Gray monoid the associator and unitors are casts and the
tensorator reduces to the interchanger `Σ_{f,k} : (f ⊗ Y) ⊙ (X' ⊗ k) ⇒ (X ⊗ k) ⊙ (f ⊗ Y')`, which is
natural in both arguments (GM1), compatible with composition (GM2), with units (GM3) and with the
0-cell whiskerings (GM4); (C) and (E) take their Gray forms (lines 852-870). Step 2: the functor
`Φ = (− ⊗ R) ⊙ (R ⊗ e)` of Lemma `lem:hom_equivalences` (`Cattrace.Bicategory.Monoidal.DualPairHomEquiv`:
the equivalences `DualPair.tensorRightHomEquiv`, `DualPair.tensorLeftHomEquiv` of hom-categories and their
inverse functors `tensorRightHomInv`, `tensorLeftHomInv`, of which `Φ`, `Ψ`, `Θ`, `Φ'` below are instances)
is faithful, so (C) holds iff `Φ(C-left) = Φ(C-right)`, an equation `(★)` of 2-cells
`(S ⊙ U_{RLR}) ⊙ E₁ ⇒ Z` with `S = c ⊗ R`, `E₁ = R ⊗ e`, `g = S ⊙ E₁`. Step 3: by the naturality of `Σ` in
its first argument at `β : U_R ⇒ g` and (GM3), the left side of `(★)` is `r_g⁻¹ ; (g ◁ β) ; K_L` for a
coherence cell `K_L` built from `Σ_{g,e}⁻¹` and `Σ_{c,c⊗R}⁻¹`. Step 4: likewise `Ψ = (c ⊗ R) ⊙ (R ⊗ −)` is
faithful, so (E) holds iff an equation `(★')` holds. Step 5: by the naturality of `Σ` in its second
argument at `β`, the right side of `(★')` is `l_g⁻¹ ; (β ▷ g) ; K_R` with `K_R` built from `Σ_{c,g}⁻¹` and
`R ⊗ Σ_{e,e}⁻¹`. Step 6 (the unit fact, lines 1100-1112): `r_g⁻¹ ; (g ◁ β) = l_g⁻¹ ; (β ▷ g)` for the
invertible `β : U_R ⇒ g` in the monoidal category `G(R, R)` (`lem_unit_cell_whisker_either_side`).
Step 7 (lines 1112-1245): `K_L = K_R` by the compatibility of the interchanger with composition (GM2),
(GM4) and one interchange square (`whisker_exchange`). Step 8: both (C) and (E) are therefore
equivalent to the one equation `X = Y₀`, hence to each other; Pstrągowski proves (E) ⇒ (C) and calls the
other direction analogous; the equivalence contains both. -/
theorem swallowtailCoev_iff_swallowtailEv_gray :
    p.swallowtailCoev = 𝟙 p.coev ↔ p.swallowtailEv = 𝟙 p.ev :=
  swallowtail_iff_of_children p (swallowtailCoev_gray_iff_through_phi p) (leftSide p) (kL_eq_kR p)
    (swallowtailEv_gray_iff_through_psi p) (starE_eq_rightSide p)

/-- **Strictification for dual pairs in a Gray monoid, part (2)**: with `L, R, e, c` and `α = p.cuspL`
those of `p`, there is exactly one cusp isomorphism `β'` such that `(L, R, e, c, α, β')` is coherent
(Pstrągowski, lines 837-839: "if we keep the objects and (co)evaluation maps fixed, then for any choice
of a cusp isomorphism α there is a unique cusp isomorphism β such that together they satisfy both
Swallowtail equations"; DAG node `pstragowski_thm_strictification_gray_case`, step 9).

Proof (step 9; the mechanism is Pstrągowski's standard one, lines 1849 and 3382). The Swallowtail
equation (E) for `(L, R, e, c, α, β')` reads `Θ(β') = ω_α`, where `Θ = (L ⊗ −) ⊙ e : G(R, R) → G(L ⊗ R, I)`
is the functor of Lemma `lem:hom_equivalences` (`Cattrace.Bicategory.Monoidal.DualPairHomEquiv`) and
`ω_α := ((α ⊗ R) ▷ e) ; ((L ⊗ c ⊗ R) ◁ Σ_{e,e})` is an invertible 2-cell determined by `α` alone. `Θ` is
fully faithful, so exactly one 2-cell `β₀ : U_R ⇒ g` has `Θ(β₀) = ω_α`, and `β₀` is invertible because
`ω_α` is (a fully faithful functor reflects isomorphisms). So `β₀` is the unique cusp isomorphism
satisfying (E) with the given `α`; by part (1) (`swallowtailCoev_iff_swallowtailEv_gray`) the pair
`(L, R, e, c, α, β₀)` is coherent; and any `β'` making the pair coherent satisfies (E), hence equals `β₀`. -/
theorem existsUnique_cuspR_isCoherent_gray :
    ∃! β' : 𝟙 R ≅ triangleOneCell p.coev p.ev, ({ p with cuspR := β' } : DualPair L R).IsCoherent := by
  obtain ⟨hF, hf⟩ := thetaR_full_faithful p
  have := hF; have := hf
  -- `ω_α`, an isomorphism (`Θ(U_R) = (U_L ⊗ U_R) ⊙ e ⇒ Θ(g) = (U_L ⊗ g) ⊙ e`)
  have := swallowtailEv_isIso p
  let ωIso : (thetaR p).obj (𝟙 R) ≅ (thetaR p).obj (triangleOneCell p.coev p.ev) :=
    whiskerRightIso ((tensorFun B).mapId (L, R)) p.ev ≪≫ λ_ p.ev ≪≫ asIso p.swallowtailEv ≪≫
      (λ_ p.ev).symm ≪≫ whiskerRightIso p.tensorLCuspR p.ev ≪≫
      whiskerRightIso p.tensorLCuspRCoh.symm p.ev
  let ω : (thetaR p).obj (𝟙 R) ⟶ (thetaR p).obj (triangleOneCell p.coev p.ev) := ωIso.hom
  have hω : IsIso ω := inferInstance
  -- (E) for `(L, R, e, c, α, β')` reads `Θ(β') = ω_α` (`swallowtailEv_withCuspR_eq_id_iff`)
  have key : ∀ β' : 𝟙 R ≅ triangleOneCell p.coev p.ev,
      ({ p with cuspR := β' } : DualPair L R).swallowtailEv = 𝟙 p.ev ↔ (thetaR p).map β'.hom = ω :=
    fun β' => swallowtailEv_withCuspR_eq_id_iff p β'
  -- `Θ` is fully faithful: exactly one `β₀` with `Θ(β₀) = ω_α`, invertible since `ω_α` is
  let β₀ : 𝟙 R ⟶ triangleOneCell p.coev p.ev := (thetaR p).preimage ω
  have hβ₀ : (thetaR p).map β₀ = ω := (thetaR p).map_preimage ω
  have : IsIso β₀ := by
    have : IsIso ((thetaR p).map β₀) := by rw [hβ₀]; exact hω
    exact isIso_of_fully_faithful (thetaR p) β₀
  refine ⟨asIso β₀, ?_, ?_⟩
  · -- `β₀` satisfies (E); by part (1) the pair is coherent
    have hE : ({ p with cuspR := asIso β₀ } : DualPair L R).swallowtailEv = 𝟙 p.ev :=
      (key (asIso β₀)).2 (by rw [asIso_hom]; exact hβ₀)
    exact ⟨(swallowtailCoev_iff_swallowtailEv_gray _).2 hE, hE⟩
  · -- a coherent `β'` satisfies (E), so `Θ(β'.hom) = ω_α = Θ(β₀)`, and `Θ` is faithful
    intro β' hβ'
    apply Iso.ext
    apply (thetaR p).map_injective
    rw [asIso_hom, hβ₀]
    exact (key β').1 hβ'.swallowtail_ev

/-- **Strictification for dual pairs in a Gray monoid, part (2), mirror**: with `L, R, e, c` and
`β = p.cuspR` those of `p`, there is exactly one cusp isomorphism `α'` such that `(L, R, e, c, α', β)` is
coherent (DAG node `pstragowski_thm_strictification_gray_case`, step 10; the direction
`lem_shadow_triangle_rotation` needs, with `β = △` the paper's triangle 2-cell and `α' = △'_coh`).

Proof (step 10, written out directly; no reversed Gray monoid). The Swallowtail equation (C) for
`(L, R, e, c, α', β)` reads `Φ'(α') = ω'_β`, where `Φ' = c ⊙ (R ⊗ −) : G(L, L) → G(I, R ⊗ L)` is the
functor of Lemma `lem:hom_equivalences` and `ω'_β := (c ◁ (β ⊗ L)) ; (Σ_{c,c}⁻¹ ▷ (R ⊗ e ⊗ L))` is an
invertible 2-cell determined by `β` alone. `Φ'` is fully faithful, so exactly one 2-cell `α₀ : U_L ⇒ g'`
has `Φ'(α₀) = ω'_β`, invertible since `ω'_β` is. So `α₀` is the unique cusp isomorphism satisfying (C)
with the given `β`; by part (1) the pair `(L, R, e, c, α₀, β)` is coherent, and any `α'` making it
coherent satisfies (C), hence equals `α₀`. (The node's remark: the mirror can also be read as the
theorem for the dual pair `(R, L, e, c, β, α)` in the reversed Gray monoid, under which (C) and (E) are
each carried to themselves and `α, β` exchanged; the direct proof avoids it.) -/
theorem existsUnique_cuspL_isCoherent_gray :
    ∃! α' : 𝟙 L ≅ triangleOneCellDual p.coev p.ev, ({ p with cuspL := α' } : DualPair L R).IsCoherent := by
  obtain ⟨hF, hf⟩ := thetaL_full_faithful p
  have := hF; have := hf
  have := swallowtailCoev_isIso p
  -- `ω'_β`, an isomorphism (`Φ'(U_L) = c ⊙ (U_R ⊗ U_L) ⇒ Φ'(g') = c ⊙ (U_R ⊗ g')`)
  let ωIso : (thetaL p).obj (𝟙 L) ≅ (thetaL p).obj (triangleOneCellDual p.coev p.ev) :=
    whiskerLeftIso p.coev ((tensorFun B).mapId (R, L)) ≪≫ ρ_ p.coev ≪≫ asIso p.swallowtailCoev ≪≫
      (ρ_ p.coev).symm ≪≫ whiskerLeftIso p.coev p.tensorRCuspL ≪≫
      whiskerLeftIso p.coev p.tensorRCuspLCoh.symm
  let ω : (thetaL p).obj (𝟙 L) ⟶ (thetaL p).obj (triangleOneCellDual p.coev p.ev) := ωIso.hom
  have hω : IsIso ω := inferInstance
  -- (C) for `(L, R, e, c, α', β)` reads `Φ'(α') = ω'_β` (`swallowtailCoev_withCuspL_eq_id_iff`)
  have key : ∀ α' : 𝟙 L ≅ triangleOneCellDual p.coev p.ev,
      ({ p with cuspL := α' } : DualPair L R).swallowtailCoev = 𝟙 p.coev ↔
        (thetaL p).map α'.hom = ω :=
    fun α' => swallowtailCoev_withCuspL_eq_id_iff p α'
  -- `Φ'` is fully faithful: exactly one `α₀` with `Φ'(α₀) = ω'_β`, invertible since `ω'_β` is
  let α₀ : 𝟙 L ⟶ triangleOneCellDual p.coev p.ev := (thetaL p).preimage ω
  have hα₀ : (thetaL p).map α₀ = ω := (thetaL p).map_preimage ω
  have : IsIso α₀ := by
    have : IsIso ((thetaL p).map α₀) := by rw [hα₀]; exact hω
    exact isIso_of_fully_faithful (thetaL p) α₀
  refine ⟨asIso α₀, ?_, ?_⟩
  · -- `α₀` satisfies (C); by part (1) the pair is coherent
    have hC : ({ p with cuspL := asIso α₀ } : DualPair L R).swallowtailCoev = 𝟙 p.coev :=
      (key (asIso α₀)).2 (by rw [asIso_hom]; exact hα₀)
    exact ⟨hC, (swallowtailCoev_iff_swallowtailEv_gray _).1 hC⟩
  · -- a coherent `α'` satisfies (C), so `Φ'(α'.hom) = ω'_β = Φ'(α₀)`, and `Φ'` is faithful
    intro α' hα'
    apply Iso.ext
    apply (thetaL p).map_injective
    rw [asIso_hom, hα₀]
    exact (key α').1 hα'.swallowtail_coev

end Cattrace.MonoidalBicategory.DualPair
