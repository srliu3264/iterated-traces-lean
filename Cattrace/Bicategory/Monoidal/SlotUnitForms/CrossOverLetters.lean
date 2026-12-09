import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpOverNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpOverNat2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageSquares
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideHex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.AcrossSq
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxAcrossCross
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxOverTNest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TwoHoleTransport

/-!
# The crossing's naturality cells in `Word.transport` convention

G3 (a450e), for the walk block `g1eRASq21Blk537` (right side A). The jumps' naturality cells of JumpOverNat/JumpOverNat2
(`crossOver_natural`, `crossOver_strandNat`) and G4's interchange cells `(blockInterchange M …).symm` are written with the
idle identities merged (`slotKappa`/`slotKappaInv`, `tensorIdRight`, `𝟙 (z₁ ⊗ z₂)`), while G4's bookkeeping cells
(`g1eRASq21C532Aux1`, `g1eRASq21C526Aux1`) and the merge `rebr_transport` speak `Word.transport` (strand-wise identity movers
`G ⊗ (U_{z₁} ⊗ (U_{z₂} ⊗ U_T))`, letters `assocInvNat`/`braidNat`/`assocNat` at the strands' identities, `whiskerNatLeft`
for `whiskerL`). This file converts the former into the latter letter by letter: each letter of the merged form is the
`Word.transport` letter conjugated by the merges of the idle identities (`tensorIdLeft`/`tensorIdRight`/`mapId`), and the
merges cancel between adjacent letters (`compNat_conj_step`).

* `compNat_conj_step`, `compNat_conj_step₀`: the merges cancel between adjacent letters of a `compNat` chain.
* `blockInterchange_symm_split_isModif`: the interchange of a box with a composite `g ≅ g₁ ≫ g₂` splits along the
  tensorator (`blockInterchange_split` as an `IsModif`); `IsModif.conj_first`: conjugating a square by a 2-cell of its
  source mover on both sides keeps a modification.
* `crossOver_strandNat_eq_letters`: `crossOver_strandNat G T` (the crossing's naturality in the jumped strand) is the
  letterwise transport, up to the merge `strandMerge₀` of the idle strands at the start (letters `col_letter₁..₅`).
* `blockInterchange_braidAssoc_symm_eq_letters`: the interchange of a box with the idle letters `b_{T,Z} ⊙ a_{z₁,z₂,T}` is
  `whiskerNatLeft G` of their letterwise transport, up to the merges at both ends (`col_idle_compNat`: the idle letters'
  transport is the trivial square conjugated by the merges).
* `crossOver_natural_eq_letters`: `crossOver_natural w a` (the crossing's naturality in the tail, JumpOverNat) is the
  letterwise transport (letters `crossOver_natural_letter₁..₅`, merges `crossOverMerge₁..₄`).

Lessons (for the BODIES briefs): `rw` fails on the `(tensorFun B).obj (z₁, z₂)`/`(tensorFun B).map (𝟙 (z₁, z₂))` forms that
instantiating a library lemma produces — restate the instance with the reduced types (`have h : <reduced> := lemma …`)
before `rw`; at the hom level normalize with `Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom,
whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, PrelaxFunctor.map₂Iso_hom,
PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv` and the unfoldings of
`tensorIdLeft`/`tensorIdRight`/`tlWhisk`/`trWhisk`/`tensorIsoL`/`tensorIsoR`, use `rw [reassoc_of% h]`/`rw [← h]`, and cancel
inverse pairs by `rw` with `← comp_whiskerRight_assoc, ← whiskerLeft_comp, map₂_mkHom_comp_id(_assoc),
map₂_id_mkHom_comp(_assoc), Iso.inv_hom_id, map₂_mkHom_id_id` (Mathlib's `prod_comp` and `simp` with `map₂_mkHom_comp_id`
do not fire on these composites, `rw` does); `cancel_mono` needs an `Iso.hom` form (`(tensorIsoL ι g).hom`, not its
`map₂` normal form) to find the `Mono` instance.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- (7) The interchange of a box `f` with a composite `g ≅ g₁ ≫ g₂` splits along the tensorator: the cell
`(blockInterchange f g).symm` and the pasting of the two interchanges are a modification through `tlComp₁₂ X h`
(`blockInterchange_split`, StageSquares). -/
theorem blockInterchange_symm_split_isModif {X X' Y Y' Y'' : B} (f : X ⟶ X') {g : Y ⟶ Y''} {g₁ : Y ⟶ Y'}
    {g₂ : Y' ⟶ Y''} (h : g ≅ g₁ ≫ g₂) :
    IsModif (blockInterchange f g).symm (compNat (blockInterchange f g₁).symm (blockInterchange f g₂).symm)
      (tlComp₁₂ X' h).hom (tlComp₁₂ X h).hom := by
  have hs := blockInterchange_split f h
  have hc : (compNat (blockInterchange f g₁).symm (blockInterchange f g₂).symm).hom =
      (squarePaste (blockInterchange f g₁) (blockInterchange f g₂)).inv := by
    simp only [compNat, squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  unfold IsModif
  rw [Iso.symm_hom, ← cancel_epi (blockInterchange f g).hom, Iso.hom_inv_id_assoc, ← reassoc_of% hs, hc,
    Iso.hom_inv_id, Category.comp_id]

omit [MonoidalBicategory B] in
/-- A square conjugated by a 2-cell of the source mover on both sides stays a modification. -/
theorem IsModif.conj_first {P Q R S : B} {x x' : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S} {y : S ⟶ R}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ') (φ : x' ≅ x) :
    IsModif (whiskerRightIso φ s ≪≫ n) (whiskerRightIso φ s' ≪≫ n') θ θ' := by
  have h' := IsModif.conj_letters h φ (Iso.refl y)
  simpa only [whiskerLeftIso_refl', Iso.trans_refl] using h'

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Chain

variable {B : Type u} [Bicategory.{w, v} B]

/-- **Merges cancel between adjacent letters**: the pasting of `▷e ≪≫ n ≪≫ ◁φ` with `▷φ.symm ≪≫ m` is `▷e ≪≫ (n ; m)`. -/
theorem compNat_conj_step {P Q R S T U : B} {x x' : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ y₁' : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (e : x' ≅ x) (n : x ≫ s₁ ≅ t₁ ≫ y₁') (φ : y₁' ≅ y₁) (m : y₁' ≫ s₂ ≅ t₂ ≫ y) :
    compNat (whiskerRightIso e s₁ ≪≫ n ≪≫ whiskerLeftIso t₁ φ) (whiskerRightIso φ.symm s₂ ≪≫ m) =
      whiskerRightIso e (s₁ ≫ s₂) ≪≫ compNat n m := by
  rw [compNat_conj_first]
  congr 1
  have h := compNat_cancel_mid n φ.symm m
  simpa only [Iso.symm_symm_eq] using h

/-- `compNat_conj_step` without the leading merge. -/
theorem compNat_conj_step₀ {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ y₁' : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁') (φ : y₁' ≅ y₁) (m : y₁' ≫ s₂ ≅ t₂ ≫ y) :
    compNat (n ≪≫ whiskerLeftIso t₁ φ) (whiskerRightIso φ.symm s₂ ≪≫ m) = compNat n m := by
  have h := compNat_cancel_mid n φ.symm m
  simpa only [Iso.symm_symm_eq] using h

end Chain

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

section StrandLetters

variable {z₁ z₂ : B}

/-- The merge of the three idle strands under the box: `G ⊗ (U_{z₁} ⊗ (U_{z₂} ⊗ U_T)) ≅ G ⊗ U_{z₁ ⊗ (z₂ ⊗ T)}`
(`idMerge₃`: `U_{z₂} ⊗ U_T` first, then `U_{z₁} ⊗ U_{z₂ ⊗ T}`). -/
def strandMerge₀ {w w' : B} (G : w ⟶ w') (z₁ z₂ T : B) :
    G ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ 𝟙 T)) ≅ G ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ T)) :=
  tensorIsoR G (idMerge₃ z₁ z₂ T)

section Helpers

variable {w w' : B} (G : w ⟶ w') (z₁ z₂ T : B)

/-- Merge 1: `G ⊗ ((U ⊗ U) ⊗ U) ≅ G ⊗ U_{(z₁ ⊗ z₂) ⊗ T}`. -/
def col_merge₁ : G ⊗ₘ ((𝟙 z₁ ⊗ₘ 𝟙 z₂) ⊗ₘ 𝟙 T) ≅ G ⊗ₘ 𝟙 ((z₁ ⊗ z₂) ⊗ T) :=
  tensorIsoR G (tensorIdLeft z₁ z₂ (𝟙 T) ≪≫ (tensorFun B).mapId (z₁ ⊗ z₂, T))

/-- Merge 2: `(G ⊗ (U ⊗ U)) ⊗ U ≅ (G ⊗ U_{z₁ ⊗ z₂}) ⊗ U`. -/
def col_merge₂ : (G ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ⊗ₘ 𝟙 T ≅ (G ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ⊗ₘ 𝟙 T :=
  trWhisk (tensorIsoR G ((tensorFun B).mapId (z₁, z₂))) T

/-- Merge 3: `((U ⊗ U) ⊗ G) ⊗ U ≅ (U_{z₁ ⊗ z₂} ⊗ G) ⊗ U`. -/
def col_merge₃ : ((𝟙 z₁ ⊗ₘ 𝟙 z₂) ⊗ₘ G) ⊗ₘ 𝟙 T ≅ (𝟙 (z₁ ⊗ z₂) ⊗ₘ G) ⊗ₘ 𝟙 T :=
  trWhisk (tensorIsoL ((tensorFun B).mapId (z₁, z₂)) G) T

/-- Merge 4: `(U ⊗ U) ⊗ (G ⊗ U) ≅ U_{z₁ ⊗ z₂} ⊗ (G ⊗ U)`. -/
def col_merge₄ : (𝟙 z₁ ⊗ₘ 𝟙 z₂) ⊗ₘ (G ⊗ₘ 𝟙 T) ≅ 𝟙 (z₁ ⊗ z₂) ⊗ₘ (G ⊗ₘ 𝟙 T) :=
  tensorIdLeft z₁ z₂ (G ⊗ₘ 𝟙 T)

/-- Letter 1: the interchange with `U_w ⊗ a•` is `whiskerNatLeft G` of the idle `assocInvNat`, conjugated. -/
theorem col_letter₁ :
    (blockInterchange G (assocInv z₁ z₂ T)).symm =
      whiskerRightIso (strandMerge₀ G z₁ z₂ T).symm (𝟙 w' ⊗ₘ assocInv z₁ z₂ T) ≪≫
        whiskerNatLeft G (assocInvNat (𝟙 z₁) (𝟙 z₂) (𝟙 T)) ≪≫
        whiskerLeftIso (𝟙 w ⊗ₘ assocInv z₁ z₂ T) (col_merge₁ G z₁ z₂ T) := by
  have h : whiskerNatLeft G (assocInvNat (𝟙 z₁) (𝟙 z₂) (𝟙 T)) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl G)
          (tlWhisk z₁ ((tensorFun B).mapId (z₂, T)) ≪≫ (tensorFun B).mapId (z₁, z₂ ⊗ T)))) (𝟙 w' ⊗ₘ assocInv z₁ z₂ T) ≪≫
        (blockInterchange G (assocInv z₁ z₂ T)).symm ≪≫
        whiskerLeftIso (𝟙 w ⊗ₘ assocInv z₁ z₂ T) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl G)
          (tensorIdLeft z₁ z₂ (𝟙 T) ≪≫ (tensorFun B).mapId (z₁ ⊗ z₂, T)).symm)) := by
    rw [assocInvNat_id_id_id]
    exact whiskerNatLeft_unitSwapIso' _ _ _ G
  rw [h]
  ext
  simp only [strandMerge₀, col_merge₁, idMerge₃, tensorIsoR, tensorIdLeft, tlWhisk, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv]
  rw [← comp_whiskerRight_assoc, map₂_id_mkHom_comp]
  simp only [Category.assoc]
  rw [map₂_id_mkHom_comp_assoc, Iso.inv_hom_id, map₂_mkHom_id_id, Category.id_comp, Iso.inv_hom_id, map₂_mkHom_id_id,
    id_whiskerRight, Category.id_comp, ← whiskerLeft_comp, map₂_id_mkHom_comp]
  simp only [Category.assoc]
  rw [map₂_mkHom_comp_id_assoc, Iso.inv_hom_id, map₂_mkHom_id_id, Category.id_comp, Iso.inv_hom_id, map₂_mkHom_id_id,
    whiskerLeft_id, Category.comp_id]

/-- Letter 2: `a•` at `(G, U_{z₁ ⊗ z₂}, U_T)` with the unit constraint against `a•` at `(G, U ⊗ U, U_T)`. -/
theorem col_letter₂ :
    whiskerRightIso (tensorIdRight G (z₁ ⊗ z₂) T).symm (assocInv w' (z₁ ⊗ z₂) T) ≪≫
        assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T) =
      whiskerRightIso (col_merge₁ G z₁ z₂ T).symm (assocInv w' (z₁ ⊗ z₂) T) ≪≫
        assocInvNat G (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 T) ≪≫
        whiskerLeftIso (assocInv w (z₁ ⊗ z₂) T) (col_merge₂ G z₁ z₂ T) := by
  have h : (tensorFun B).map₂ (𝟙 G ×ₘ (tensorFun B).map₂ (((tensorFun B).mapId (z₁, z₂)).hom ×ₘ 𝟙 (𝟙 T))) ▷
        assocInv w' (z₁ ⊗ z₂) T ≫ (assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T)).hom =
      (assocInvNat G (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 T)).hom ≫ assocInv w (z₁ ⊗ z₂) T ◁
        (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 G ×ₘ ((tensorFun B).mapId (z₁, z₂)).hom) ×ₘ 𝟙 (𝟙 T)) := by
    have h₀ := congrArg Iso.hom (assocInvNat_conj₂ G ((tensorFun B).mapId (z₁, z₂)) (𝟙 T))
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom] at h₀
    exact h₀
  ext
  simp only [col_merge₁, col_merge₂, tensorIdRight, tensorIdLeft, tensorIsoR, trWhisk, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [← h, ← comp_whiskerRight_assoc, map₂_id_mkHom_comp]
  simp only [Category.assoc]
  rw [map₂_mkHom_comp_id, Iso.inv_hom_id, map₂_mkHom_id_id, Category.comp_id]

/-- `braidNat G` at the merged identity `U_{z₁ ⊗ z₂}` against `U_{z₁} ⊗ U_{z₂}` (`braidNat_natural`). -/
theorem col_braidNat_conj :
    braidNat G (𝟙 (z₁ ⊗ z₂)) =
      whiskerRightIso (tensorIsoR G ((tensorFun B).mapId (z₁, z₂))).symm (braid w' (z₁ ⊗ z₂)) ≪≫
        braidNat G (𝟙 z₁ ⊗ₘ 𝟙 z₂) ≪≫
        whiskerLeftIso (braid w (z₁ ⊗ z₂)) (tensorIsoL ((tensorFun B).mapId (z₁, z₂)) G) := by
  have h : (tensorFun B).map₂ (𝟙 G ×ₘ ((tensorFun B).mapId (z₁, z₂)).hom) ▷ braid w' (z₁ ⊗ z₂) ≫
        (braidNat G (𝟙 (z₁ ⊗ z₂))).hom =
      (braidNat G (𝟙 z₁ ⊗ₘ 𝟙 z₂)).hom ≫ braid w (z₁ ⊗ z₂) ◁
        (tensorFun B).map₂ (((tensorFun B).mapId (z₁, z₂)).hom ×ₘ 𝟙 G) :=
    braidNat_natural (𝟙 G) ((tensorFun B).mapId (z₁, z₂)).hom
  ext
  simp only [tensorIsoR, tensorIsoL, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv]
  rw [← h, ← comp_whiskerRight_assoc, map₂_id_mkHom_comp, Iso.inv_hom_id, map₂_mkHom_id_id, id_whiskerRight,
    Category.id_comp]

/-- Letter 3: `b_{G, U_{z₁ ⊗ z₂}} ⊗ U_T` against `b_{G, U ⊗ U} ⊗ U_T`. -/
theorem col_letter₃ :
    whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T) =
      whiskerRightIso (col_merge₂ G z₁ z₂ T).symm (braid w' (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≪≫
        whiskerNatRight (braidNat G (𝟙 z₁ ⊗ₘ 𝟙 z₂)) (𝟙 T) ≪≫
        whiskerLeftIso (braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) (col_merge₃ G z₁ z₂ T) := by
  have h : whiskerNatRight (whiskerRightIso (tensorIsoR G ((tensorFun B).mapId (z₁, z₂))).symm (braid w' (z₁ ⊗ z₂)) ≪≫
        braidNat G (𝟙 z₁ ⊗ₘ 𝟙 z₂) ≪≫
        whiskerLeftIso (braid w (z₁ ⊗ z₂)) (tensorIsoL ((tensorFun B).mapId (z₁, z₂)) G)) (𝟙 T) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorIsoR G ((tensorFun B).mapId (z₁, z₂))).symm
          (Iso.refl (𝟙 T)))) (braid w' (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≪≫
        whiskerNatRight (braidNat G (𝟙 z₁ ⊗ₘ 𝟙 z₂)) (𝟙 T) ≪≫
        whiskerLeftIso (braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ((tensorFun B).map₂Iso (Iso.prod
          (tensorIsoL ((tensorFun B).mapId (z₁, z₂)) G) (Iso.refl (𝟙 T)))) := by
    have h₀ := whiskerNatRight_conj_edges (tensorIsoR G ((tensorFun B).mapId (z₁, z₂))).symm
      (braidNat G (𝟙 z₁ ⊗ₘ 𝟙 z₂)) (tensorIsoL ((tensorFun B).mapId (z₁, z₂)) G).symm (𝟙 T)
    simpa only [Iso.symm_symm_eq] using h₀
  rw [← col_braidNat_conj] at h
  rw [h]
  ext
  simp only [col_merge₂, col_merge₃, tensorIsoR, tensorIsoL, trWhisk, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]

/-- Letter 4: `a` at `(U_{z₁ ⊗ z₂}, G, U_T)` against `a` at `(U ⊗ U, G, U_T)`. -/
theorem col_letter₄ :
    assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T) =
      whiskerRightIso (col_merge₃ G z₁ z₂ T).symm (assoc (z₁ ⊗ z₂) w' T) ≪≫
        assocNat (𝟙 z₁ ⊗ₘ 𝟙 z₂) G (𝟙 T) ≪≫
        whiskerLeftIso (assoc (z₁ ⊗ z₂) w T) (col_merge₄ G z₁ z₂ T) := by
  have h : (tensorFun B).map₂ ((tensorFun B).map₂ (((tensorFun B).mapId (z₁, z₂)).hom ×ₘ 𝟙 G) ×ₘ 𝟙 (𝟙 T)) ▷
        assoc (z₁ ⊗ z₂) w' T ≫ (assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T)).hom =
      (assocNat (𝟙 z₁ ⊗ₘ 𝟙 z₂) G (𝟙 T)).hom ≫
        assoc (z₁ ⊗ z₂) w T ◁ (tensorFun B).map₂ (((tensorFun B).mapId (z₁, z₂)).hom ×ₘ 𝟙 (G ⊗ₘ 𝟙 T)) := by
    have h₀ := assocNat_natural ((tensorFun B).mapId (z₁, z₂)).hom (𝟙 G) (𝟙 (𝟙 T))
    rw [map₂_mkHom_id_id] at h₀
    exact h₀
  ext
  simp only [col_merge₃, col_merge₄, tensorIdLeft, tensorIsoL, trWhisk, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [← h, ← comp_whiskerRight_assoc, map₂_mkHom_comp_id, map₂_mkHom_comp_id, Iso.inv_hom_id, map₂_mkHom_id_id,
    map₂_mkHom_id_id, id_whiskerRight, Category.id_comp]

/-- Letter 5: `slotKappa` is `a` at `(U, U, G ⊗ U_T)` with the unit constraint (by definition). -/
theorem col_letter₅ :
    slotKappa z₁ z₂ (G ⊗ₘ 𝟙 T) =
      whiskerRightIso (col_merge₄ G z₁ z₂ T).symm (assoc z₁ z₂ (w' ⊗ T)) ≪≫
        assocNat (𝟙 z₁) (𝟙 z₂) (G ⊗ₘ 𝟙 T) := rfl

omit [SyllepticMonoidalBicategory B] in
/-- The pasting of two trivial squares is the trivial square. -/
theorem col_triv_compNat {X Y Z : B} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) :
    compNat (λ_ g₁ ≪≫ (ρ_ g₁).symm) (λ_ g₂ ≪≫ (ρ_ g₂).symm) = λ_ (g₁ ≫ g₂) ≪≫ (ρ_ (g₁ ≫ g₂)).symm := by
  ext
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The idle letter `b_{T, Z}` at `(U_T, U ⊗ U)`: the trivial square conjugated by the merges (`braidNat_natural`,
`braidNat_id_id`). -/
theorem col_braidNat_idle :
    braidNat (𝟙 T) (𝟙 z₁ ⊗ₘ 𝟙 z₂) =
      whiskerRightIso (idMerge₃ T z₁ z₂) (braid T (z₁ ⊗ z₂)) ≪≫
        (λ_ (braid T (z₁ ⊗ z₂)) ≪≫ (ρ_ (braid T (z₁ ⊗ z₂))).symm) ≪≫
        whiskerLeftIso (braid T (z₁ ⊗ z₂)) (tensorIdLeft z₁ z₂ (𝟙 T) ≪≫ (tensorFun B).mapId (z₁ ⊗ z₂, T)).symm := by
  have hn : (tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ ((tensorFun B).mapId (z₁, z₂)).hom) ▷ braid T (z₁ ⊗ z₂) ≫
        (braidNat (𝟙 T) (𝟙 (z₁ ⊗ z₂))).hom =
      (braidNat (𝟙 T) (𝟙 z₁ ⊗ₘ 𝟙 z₂)).hom ≫ braid T (z₁ ⊗ z₂) ◁
        (tensorFun B).map₂ (((tensorFun B).mapId (z₁, z₂)).hom ×ₘ 𝟙 (𝟙 T)) :=
    braidNat_natural (𝟙 (𝟙 T)) ((tensorFun B).mapId (z₁, z₂)).hom
  have hi := braidNat_id_id T (z₁ ⊗ z₂)
  ext
  simp only [idMerge₃, tensorIdLeft, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [← cancel_mono (braid T (z₁ ⊗ z₂) ◁ (tensorIsoL ((tensorFun B).mapId (z₁, z₂)) (𝟙 T)).hom),
    ← cancel_mono (braid T (z₁ ⊗ z₂) ◁ ((tensorFun B).mapId (z₁ ⊗ z₂, T)).hom)]
  simp only [tensorIsoL, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [← reassoc_of% hn, hi]
  simp only [← whiskerLeft_comp]
  rw [map₂_mkHom_comp_id_assoc, Iso.inv_hom_id, map₂_mkHom_id_id, Category.id_comp, Iso.inv_hom_id, whiskerLeft_id,
    Category.comp_id]

/-- The letterwise transport of the idle letters `b_{T,Z} ⊙ a_{z₁,z₂,T}` is the trivial square conjugated by the merges. -/
theorem col_idle_compNat :
    compNat (braidNat (𝟙 T) (𝟙 z₁ ⊗ₘ 𝟙 z₂)) (assocNat (𝟙 z₁) (𝟙 z₂) (𝟙 T)) =
      whiskerRightIso (idMerge₃ T z₁ z₂) (braid T (z₁ ⊗ z₂) ≫ assoc z₁ z₂ T) ≪≫
        (λ_ (braid T (z₁ ⊗ z₂) ≫ assoc z₁ z₂ T) ≪≫ (ρ_ (braid T (z₁ ⊗ z₂) ≫ assoc z₁ z₂ T)).symm) ≪≫
        whiskerLeftIso (braid T (z₁ ⊗ z₂) ≫ assoc z₁ z₂ T) (idMerge₃ z₁ z₂ T).symm := by
  have h₂ : assocNat (𝟙 z₁) (𝟙 z₂) (𝟙 T) =
      whiskerRightIso (tensorIdLeft z₁ z₂ (𝟙 T) ≪≫ (tensorFun B).mapId (z₁ ⊗ z₂, T)) (assoc z₁ z₂ T) ≪≫
        (λ_ (assoc z₁ z₂ T) ≪≫ (ρ_ (assoc z₁ z₂ T)).symm) ≪≫
        whiskerLeftIso (assoc z₁ z₂ T) (idMerge₃ z₁ z₂ T).symm := by
    rw [assocNat_id_id_id, unitSwapIso_eq_conj, idMerge₃]
    simp only [idNat, Iso.trans_symm, Iso.symm_symm_eq]
  rw [col_braidNat_idle, h₂, compNat_conj_first, compNat_cancel_mid, compNat_conj_last, col_triv_compNat]

end Helpers

/-- **`crossOver_strandNat` is the letterwise transport of the crossing** (`Word.transport` convention: strand-wise
identity movers, `assocInvNat`/`braidNat`/`assocNat` at the strands' identities, `whiskerNatLeft G` for the first letter),
up to the merge of the idle strands at the start. Letter by letter (`μ₀ := strandMerge₀ G z₁ z₂ T`, the others the
`map₂Iso (Iso.prod …)` merges of `(𝟙 z₁ ⊗ₘ 𝟙 z₂)` into `𝟙 (z₁ ⊗ z₂)` under `G ⊗ (− ⊗ 𝟙 T)`, `(G ⊗ −) ⊗ 𝟙 T`, `− ⊗ (G ⊗ 𝟙 T)`):
`(blockInterchange G (assocInv z₁ z₂ T)).symm = ▷μ₀.symm ≪≫ whiskerNatLeft G (assocInvNat (𝟙 z₁) (𝟙 z₂) (𝟙 T)) ≪≫ ◁μ₁`
(`assocInvNat_id_id_id`, `whiskerNatLeft_unitSwapIso'`); `▷(tensorIdRight G (z₁ ⊗ z₂) T).symm ≪≫ assocInvNat G (𝟙 (z₁ ⊗ z₂)) (𝟙 T)
= ▷μ₁.symm ≪≫ assocInvNat G (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 T) ≪≫ ◁μ₂` (`assocInvNat_conj₂`); `whiskerNatRight (braidNat G (𝟙 (z₁ ⊗ z₂))) (𝟙 T)
= ▷μ₂.symm ≪≫ whiskerNatRight (braidNat G (𝟙 z₁ ⊗ₘ 𝟙 z₂)) (𝟙 T) ≪≫ ◁μ₃` (`braidNat_natural`, `whiskerNatRight_conj_edges`);
`assocNat (𝟙 (z₁ ⊗ z₂)) G (𝟙 T) = ▷μ₃.symm ≪≫ assocNat (𝟙 z₁ ⊗ₘ 𝟙 z₂) G (𝟙 T) ≪≫ ◁μ₄` (`assocNat_natural`);
`slotKappa z₁ z₂ (G ⊗ₘ 𝟙 T) = ▷μ₄.symm ≪≫ assocNat (𝟙 z₁) (𝟙 z₂) (G ⊗ₘ 𝟙 T)` (`rfl`); then `compNat_conj_step` four times. -/
theorem crossOver_strandNat_eq_letters {w w' : B} (G : w ⟶ w') (T : B) :
    crossOver_strandNat (z₁ := z₁) (z₂ := z₂) G T =
      whiskerRightIso (strandMerge₀ G z₁ z₂ T).symm _ ≪≫
        compNat (whiskerNatLeft G (assocInvNat (𝟙 z₁) (𝟙 z₂) (𝟙 T)))
          (compNat (assocInvNat G (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 T))
            (compNat (whiskerNatRight (braidNat G (𝟙 z₁ ⊗ₘ 𝟙 z₂)) (𝟙 T))
              (compNat (assocNat (𝟙 z₁ ⊗ₘ 𝟙 z₂) G (𝟙 T)) (assocNat (𝟙 z₁) (𝟙 z₂) (G ⊗ₘ 𝟙 T))))) := by
  rw [crossOver_strandNat, col_letter₁, col_letter₂, col_letter₃, col_letter₄, col_letter₅, compNat_conj_step,
    compNat_conj_step, compNat_conj_step, compNat_conj_step]

/-- **The interchange of the box with the idle letters `b_{T,Z} ⊙ a_{z₁,z₂,T}` is their letterwise transport** under
`G ⊗ −` (`whiskerNatLeft G` of `braidNat (𝟙 T) (𝟙 z₁ ⊗ₘ 𝟙 z₂) ; assocNat (𝟙 z₁) (𝟙 z₂) (𝟙 T)`), up to the merges of the idle
strands at both ends (G4's merge `(mapId (T, z₁ ⊗ z₂)).symm ≪≫ tlWhisk T (mapId (z₁, z₂)).symm` at the start,
`strandMerge₀` at the end). Route: `blockInterchange_symm_eq_whiskerNatLeft` writes the left side as
`whiskerNatLeft G (λ_ ≪≫ ρ_.symm)`; the two idle letters are unit swaps (`braidNat_id_id` after `braidNat_id_conj` at
`mapId (z₁, z₂)`, `assocNat_id_id_id`), so their pasting is `λ_ ≪≫ ρ_.symm` conjugated by the merges
(`unitSwapIso_eq_conj`, `compNat_conj_first`, `compNat_conj_last`, `compNat_cancel_mid`); `whiskerNatLeft_whiskerRightIso`,
`whiskerNatLeft_whiskerLeftIso` pass the merges out of `whiskerNatLeft G`. -/
theorem blockInterchange_braidAssoc_symm_eq_letters {w w' : B} (G : w ⟶ w') (T : B) :
    (blockInterchange G (braid T (z₁ ⊗ z₂) ≫ assoc z₁ z₂ T)).symm =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl G)
          (((tensorFun B).mapId (T, z₁ ⊗ z₂)).symm ≪≫ tlWhisk T ((tensorFun B).mapId (z₁, z₂)).symm))) _ ≪≫
        whiskerNatLeft G (compNat (braidNat (𝟙 T) (𝟙 z₁ ⊗ₘ 𝟙 z₂)) (assocNat (𝟙 z₁) (𝟙 z₂) (𝟙 T))) ≪≫
        whiskerLeftIso _ (strandMerge₀ G z₁ z₂ T) := by
  rw [col_idle_compNat, whiskerNatLeft_whiskerRightIso, whiskerNatLeft_whiskerLeftIso,
    whiskerNatLeft_triv_eq_blockInterchange_symm]
  ext
  simp only [strandMerge₀, idMerge₃, tensorIsoR, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [← comp_whiskerRight_assoc, map₂_id_mkHom_comp]
  simp only [Category.assoc]
  rw [map₂_id_mkHom_comp_assoc, Iso.inv_hom_id, map₂_mkHom_id_id, Category.id_comp, Iso.inv_hom_id, map₂_mkHom_id_id,
    id_whiskerRight, Category.id_comp, ← whiskerLeft_comp, map₂_id_mkHom_comp]
  simp only [Category.assoc]
  rw [map₂_id_mkHom_comp_assoc, Iso.inv_hom_id, map₂_mkHom_id_id, Category.id_comp, Iso.inv_hom_id, map₂_mkHom_id_id,
    whiskerLeft_id, Category.comp_id]

end StrandLetters

/-! ### The tail-side letters: `crossOver_natural` (JumpOverNat) against the `Word.transport` letters -/

section Merges

variable (w z₁ z₂ : B) {T T' : B} (a : T ⟶ T')

/-- merge 1 -/
def crossOverMerge₁ : 𝟙 w ⊗ₘ ((𝟙 z₁ ⊗ₘ 𝟙 z₂) ⊗ₘ a) ≅ 𝟙 w ⊗ₘ (𝟙 (z₁ ⊗ z₂) ⊗ₘ a) :=
  tlWhisk w (tensorIdLeft z₁ z₂ a)

/-- merge 2 -/
def crossOverMerge₂ : (𝟙 w ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ⊗ₘ a ≅ 𝟙 (w ⊗ (z₁ ⊗ z₂)) ⊗ₘ a :=
  tensorIsoL (tlWhisk w ((tensorFun B).mapId (z₁, z₂))) a ≪≫ tensorIdLeft w (z₁ ⊗ z₂) a

/-- merge 3 -/
def crossOverMerge₃ : ((𝟙 z₁ ⊗ₘ 𝟙 z₂) ⊗ₘ 𝟙 w) ⊗ₘ a ≅ 𝟙 ((z₁ ⊗ z₂) ⊗ w) ⊗ₘ a :=
  tensorIsoL (trWhisk ((tensorFun B).mapId (z₁, z₂)) w) a ≪≫ tensorIdLeft (z₁ ⊗ z₂) w a

/-- merge 4 -/
def crossOverMerge₄ : (𝟙 z₁ ⊗ₘ 𝟙 z₂) ⊗ₘ (𝟙 w ⊗ₘ a) ≅ 𝟙 (z₁ ⊗ z₂) ⊗ₘ (𝟙 w ⊗ₘ a) :=
  tensorIdLeft z₁ z₂ (𝟙 w ⊗ₘ a)

theorem crossOver_natural_letter₁ :
    tlComp₂₂ w (slotKappaInv z₁ z₂ a) =
      whiskerNatLeft (𝟙 w) (assocInvNat (𝟙 z₁) (𝟙 z₂) a) ≪≫
        whiskerLeftIso (𝟙 w ⊗ₘ assocInv z₁ z₂ T) (crossOverMerge₁ w z₁ z₂ a) := by
  rw [tlComp₂₂_eq_whiskerNatLeft, whiskerNatLeft_slotKappaInv_letter]; rfl

theorem crossOver_natural_letter₂ :
    slotKappaInv w (z₁ ⊗ z₂) a =
      whiskerRightIso (crossOverMerge₁ w z₁ z₂ a).symm (assocInv w (z₁ ⊗ z₂) T') ≪≫
        assocInvNat (𝟙 w) (𝟙 z₁ ⊗ₘ 𝟙 z₂) a ≪≫
        whiskerLeftIso (assocInv w (z₁ ⊗ z₂) T) (crossOverMerge₂ w z₁ z₂ a) := by
  have h := congrArg Iso.hom (assocInvNat_tensorIdMid w z₁ z₂ a)
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  ext
  simp only [slotKappaInv, crossOverMerge₁, crossOverMerge₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeft_comp, tensorIsoL, tlWhisk]
  rw [← reassoc_of% h, inv_hom_whiskerRight_assoc]

theorem crossOver_natural_letter₃ :
    blockInterchange (braid w (z₁ ⊗ z₂)) a =
      whiskerRightIso (crossOverMerge₂ w z₁ z₂ a).symm (braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T') ≪≫
        whiskerNatRight (braidNat (𝟙 w) (𝟙 z₁ ⊗ₘ 𝟙 z₂)) a ≪≫
        whiskerLeftIso (braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) (crossOverMerge₃ w z₁ z₂ a) := by
  have h₁ : braidNat (𝟙 w) (𝟙 (z₁ ⊗ z₂)) =
      whiskerRightIso (tlWhisk w ((tensorFun B).mapId (z₁, z₂))).symm (braid w (z₁ ⊗ z₂)) ≪≫
        braidNat (𝟙 w) (𝟙 z₁ ⊗ₘ 𝟙 z₂) ≪≫
        whiskerLeftIso (braid w (z₁ ⊗ z₂)) (trWhisk ((tensorFun B).mapId (z₁, z₂)) w) :=
    braidNat_id_conj w ((tensorFun B).mapId (z₁, z₂))
  have h₂ := whiskerNatRight_conj_edges (tlWhisk w ((tensorFun B).mapId (z₁, z₂))).symm
    (braidNat (𝟙 w) (𝟙 z₁ ⊗ₘ 𝟙 z₂)) (trWhisk ((tensorFun B).mapId (z₁, z₂)) w).symm a
  simp only [Iso.symm_symm_eq] at h₂
  rw [← h₁] at h₂
  have h₃ := whiskerNatRight_braidNat_id_id w (z₁ ⊗ z₂) a
  rw [h₂] at h₃
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, tensorIsoL, tlWhisk,
    trWhisk] at h₃
  ext
  simp only [crossOverMerge₂, crossOverMerge₃, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, tensorIdLeft,
    tensorIsoL, tlWhisk, trWhisk, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv]
  rw [reassoc_of% h₃]
  simp only [← comp_whiskerRight_assoc, ← whiskerLeft_comp]
  rw [map₂_mkHom_comp_id, map₂_mkHom_comp_id, Iso.inv_hom_id, Iso.inv_hom_id, map₂_mkHom_id_id, map₂_mkHom_id_id,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

theorem crossOver_natural_letter₄ :
    slotKappa (z₁ ⊗ z₂) w a =
      whiskerRightIso (crossOverMerge₃ w z₁ z₂ a).symm (assoc (z₁ ⊗ z₂) w T') ≪≫
        assocNat (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 w) a ≪≫
        whiskerLeftIso (assoc (z₁ ⊗ z₂) w T) (crossOverMerge₄ w z₁ z₂ a) := by
  have h : (tensorFun B).map₂ ((tensorFun B).map₂ (((tensorFun B).mapId (z₁, z₂)).hom ×ₘ 𝟙 (𝟙 w)) ×ₘ 𝟙 a) ▷
        assoc (z₁ ⊗ z₂) w T' ≫ (assocNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w) a).hom =
      (assocNat (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 w) a).hom ≫
        assoc (z₁ ⊗ z₂) w T ◁ (tensorFun B).map₂ (((tensorFun B).mapId (z₁, z₂)).hom ×ₘ 𝟙 (𝟙 w ⊗ₘ a)) := by
    have h₀ := assocNat_natural ((tensorFun B).mapId (z₁, z₂)).hom (𝟙 (𝟙 w)) (𝟙 a)
    rw [← prod_id, PrelaxFunctor.map₂_id] at h₀
    exact h₀
  ext
  simp only [slotKappa, crossOverMerge₃, crossOverMerge₄, tensorIdLeft, tensorIsoL, trWhisk, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    comp_whiskerRight, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv]
  rw [← h]
  congr 1
  rw [← comp_whiskerRight_assoc, map₂_mkHom_comp_id, map₂_mkHom_comp_id, Iso.inv_hom_id, map₂_mkHom_id_id,
    map₂_mkHom_id_id, id_whiskerRight, Category.id_comp]

theorem crossOver_natural_letter₅ :
    slotKappa z₁ z₂ (𝟙 w ⊗ₘ a) =
      whiskerRightIso (crossOverMerge₄ w z₁ z₂ a).symm (assoc z₁ z₂ (w ⊗ T')) ≪≫
        assocNat (𝟙 z₁) (𝟙 z₂) (𝟙 w ⊗ₘ a) := rfl

end Merges

section Letters

variable {z₁ z₂ : B}

/-- `crossOver_natural` as the letterwise transport. -/
theorem crossOver_natural_eq_letters (w : B) {T T' : B} (a : T ⟶ T') :
    crossOver_natural (z₁ := z₁) (z₂ := z₂) w a =
      compNat (whiskerNatLeft (𝟙 w) (assocInvNat (𝟙 z₁) (𝟙 z₂) a))
        (compNat (assocInvNat (𝟙 w) (𝟙 z₁ ⊗ₘ 𝟙 z₂) a)
          (compNat (whiskerNatRight (braidNat (𝟙 w) (𝟙 z₁ ⊗ₘ 𝟙 z₂)) a)
            (compNat (assocNat (𝟙 z₁ ⊗ₘ 𝟙 z₂) (𝟙 w) a) (assocNat (𝟙 z₁) (𝟙 z₂) (𝟙 w ⊗ₘ a))))) := by
  rw [crossOver_natural, crossOver_natural_letter₁, crossOver_natural_letter₂, crossOver_natural_letter₃,
    crossOver_natural_letter₄, crossOver_natural_letter₅, compNat_conj_step, compNat_conj_step, compNat_conj_step,
    compNat_conj_step₀]

end Letters

end BraidedMonoidalBicategory
end Cattrace
