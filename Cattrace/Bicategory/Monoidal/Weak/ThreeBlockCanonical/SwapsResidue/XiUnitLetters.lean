import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.UnitStock
import Cattrace.Bicategory.Monoidal.SyllepsisPassPairKit
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.PassPairKit

/-!
# The unit companion "Prefix" of (Σ), part `XiUnitLetters`

Regions L9, L10: the letters (x4) `b_{(b,U)}` and (x5) `U ⊗ ν_{I,I}` of `Ξ_{I,I,I}` are letterwise `β`-trivialisations.

DAG node `lem_three_block_swaps_residue_prefix_units` (G2's node, the unit companion "Prefix" of the lower swaps residue (Σ) of
`lem_three_block_cyclic_shift_compat_weak`; proved by G3 hand PX under the text protocol, split `REGIONS.md` of 2026-12-02). Source:
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111); the region
decomposition is the agent's (direct, from Stay's axioms through landed lemmas; no coherence theorem). Conventions: `I := unitObj B`,
composition diagrammatic, `b = b_{I,I}`, `b₂ = b_{I⊗I,I}`, `b₂' = b_{I,I⊗I}`, `a = a_{I,I,I}`; the canonical stock is `β := braidUnitBetaIso`,
`b₂a := Shuffle22.b₂aTriv β : b₂ ≅ a`, `b₂'ā := Shuffle22.b₂'āTriv β : b₂' ≅ a•`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- **L9.** The pseudonaturality cell `b_{(b,U)}` of the braiding at `(b_{I,I}, U_I)` is the letterwise trivialisation, for any `β`. -/
theorem braidNat_braid_unit_eq_stock (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    braidNat (braid I I) (𝟙 I) =
      whiskerRightIso (Shuffle22.trivbU β) (braid (I ⊗ I) I) ≪≫ λ_ _ ≪≫ (ρ_ _).symm ≪≫
        whiskerLeftIso (braid (I ⊗ I) I) (Shuffle22.trivUb β).symm := by
  -- the naturality of `b` in the 2-cell `(β, 𝟙)` and its unit axiom at `(I ⊗ I, I)`
  have h := braidNat_natural β.hom (𝟙 (𝟙 I))
  rw [braidNat_id_id_hom] at h
  have h' : (braidNat (braid I I) (𝟙 I)).hom = _ :=
    (Iso.eq_comp_inv (whiskerLeftIso (braid (I ⊗ I) I)
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) β) : (𝟙 I ⊗ₘ braid I I) ≅ (𝟙 I ⊗ₘ 𝟙 (I ⊗ I))))).mpr h.symm
  ext
  rw [h']
  simp only [Shuffle22.trivbU, Shuffle22.trivUb, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerLeftIso_hom, whiskerLeftIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rfl

end Braided

section Symmetric

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- **L10.** The cancellation cell (x5) of `Ξ_{I,I,I}`, `whiskerLeftEquivCounit I ν_{I,I} : (U ⊗ b) ⊙ (U ⊗ b) ≅ 𝟙`, is the letterwise
`β`-trivialisation (`braidUnitBetaPair_eq_syllepsis` under the pseudofunctor `I ⊗ −`). -/
theorem whiskerLeftEquivCounit_syllepsis_unit_eq_stock :
    whiskerLeftEquivCounit I (syllepsis I I) =
      whiskerRightIso (Shuffle22.trivUb (pxBeta (B := B))) (𝟙 I ⊗ₘ braid I I) ≪≫ λ_ _ ≪≫ Shuffle22.trivUb pxBeta := by
  have hν := braidUnitBetaPair_eq_syllepsis (B := B)
  have hT : (Shuffle22.trivUb (pxBeta (B := B))).hom =
      (tensorLeft I).map₂ (braidUnitBetaIso (B := B)).hom ≫ ((tensorLeft I).mapId (I ⊗ I)).hom := by
    rw [tensorLeft_mapId]
    rfl
  have h1 : (whiskerLeftEquivCounit I (syllepsis I I)).hom =
      ((tensorLeft I).mapComp (braid I I) (braid I I)).inv ≫ (tensorLeft I).map₂ (syllepsis I I).hom ≫
        ((tensorLeft I).mapId (I ⊗ I)).hom := by
    rw [tensorLeft_mapComp_inv_eq, tensorLeft_mapId]
    rfl
  ext
  -- `U ⊗ ν_{I,I}` with `ν_{I,I} = (b ◁ β) ; r° ; β`: the two whiskering axioms of the pseudofunctor `I ⊗ −`, then one interchange
  rw [h1, ← hν, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_right_unitor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.trans_hom, whiskerRightIso_hom]
  rw [Cattrace.PassPair.whiskerRight_comp_eq_whiskerLeft_comp, hT]
  show _ = (tensorLeft I).map (braid I I) ◁
      ((tensorLeft I).map₂ (braidUnitBetaIso (B := B)).hom ≫ ((tensorLeft I).mapId (I ⊗ I)).hom) ≫
    (ρ_ ((tensorLeft I).map (braid I I))).hom ≫ (tensorLeft I).map₂ (braidUnitBetaIso (B := B)).hom ≫
      ((tensorLeft I).mapId (I ⊗ I)).hom
  rw [Bicategory.whiskerLeft_comp, Category.assoc]

end Symmetric

end Cattrace.BraidedMonoidalBicategory
