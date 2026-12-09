import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.BraidingNaturality

/-!
# FROZEN STUB for hand BB (G1 hand SU2, 2026-11-17 20:2xZ): the heads of `Ψ_Z`, `Ψ'_Z` with the tensorators cancelled, and the B4a brick

Part module of DAG node `lem_syllepsis_unit_left_weak`; imports the Bricks module (set `set_bricks/`, trial-ready) — compiles in SU2's private root
over the built Bricks until the set lands. Text protocol inside G1: BB proves the `sorry`s below in BB's sandbox and delivers the proof texts to the lead;
the STATEMENTS are frozen (atoms, order and the `⊗≫`/`𝟙 _` padding; BB may not change a statement — if one is wrong, report it).

## Why these, and not B5/B6 yet
`PAPER_W.md` §6 (20:2xZ): the hexagon `R_{Z,I,I}` cannot be cancelled before the dressings are matched, so the part lemmas of regions B5/B6 have no
statable frame yet — their exact whiskering contexts are fixed only by the chase B5 → B4a → B4b → B3 → B6, which SU2 is carrying out. What every region
consumes, and is statable now, are the NORMAL FORMS of the two heads: `Ψ'_Z = R⁻¹_{b'⊙L_Z} ; (χ' ▷ R_Z) ; (Φ'_Z ▷ R_Z) ; R_{R_Z}` and
`Ψ_Z = L⁻¹_{b⊙R_Z} ; (χ ▷ L_Z) ; (Φ_Z ▷ L_Z) ; L_{L_Z}` (landed `braidUnitZetaPsi_eq`, `braidUnitUPsi_eq`) with the pseudonaturality 2-cell of the unitor at
the COMPOSITE 1-cell opened by `naturality_comp` (Mathlib `StrongTrans`: `(σ.naturality (f ≫ g)).hom ≫ F.mapComp f g ▷ σ.app c = σ.app a ◁ G.mapComp f g ≫
a°⁻¹ ≫ (σ.naturality f).hom ▷ G.map g ≫ a° ≫ F.map f ◁ (σ.naturality g).hom ≫ a°⁻¹`, with `G = 𝟭` whose `mapComp` is `Iso.refl`), so that the tensorator
`χ' = braidUnitZetaChi Z = (tensorRight I).mapComp b' L_Z` resp. `χ = braidUnitUChi Z = (tensorLeft I).mapComp b R_Z` CANCELS against the `F.mapComp` of
`naturality_comp` — `F.mapComp` of the unitor's source pseudofunctor is the same term as `(tensorRight I).mapComp` / `(tensorLeft I).mapComp` (S15's remark in
`BraidingLeftUnitor`/`BraidingUnit`: `braidUnitZetaChi` "is the same term as `(tensorRight I).mapComp b L`"; the identification may need
`MonoidalBicategory.tensorRight_mapComp_eq` / `tensorLeft_mapComp_eq` of `TensorWith`, or `rfl`). RESULT: the heads are `R_{b'}⁻¹ ▷ L_Z ; (b'⊗I) ◁ R_{L_Z}⁻¹`
and `L_b⁻¹ ▷ R_Z ; (I⊗b) ◁ L_{R_Z}⁻¹` up to the associators of `B` — exactly the cells `PAPER_W.md` §2 lists (`R_{b'}, R_{L_Z}` | `L_b, L_{R_Z}`), the
cells that T3 (`R_{L_Z}`, `L_{R_Z}`) and the kit (`R_{b'}` vs `R_{b^•}` through `syllepsisMateInv`, `L_b` vs `L_{b'^•}` through `v`) pair.

## What B3/B5/B6 consume from here (so the pieces compose in `W.lean`)
`syllepsis_unit_left_weak_W Z` (the (W) target, `W.lean`) has `braidUnitZetaPsi Z` and `braidUnitUPsi Z` as atoms; the chase rewrites them by
`braidUnitZetaPsi_eq_heads` and `braidUnitUPsi_eq_heads` below, then `braidUnitUPhi_eq_omega` and `braidUnitUPhiHead_eq_sylleptic` (Bricks) on `Φ_Z`.
The B4a brick `braidNat_unit_lunit_runit_upsilon` (proved here) is the `υ_I`-conjugation of `b_{(U_Z,L_I)}` (Φ8' of `ζ`) with `b_{(U_Z,R_I)}`
(from `syllepsis_tensor_unit_whiskerRight_runit_tensor`, `lem_syllepsis_mate_unit_transport`).

## Names BB must NOT redefine (cite them)
Everything of `Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks` (S15's `tensorLeftHom₁₁`, `tensorRightHom₁₁`, `lunitNat_natural₂`,
`runitNat_natural₂`, `eq_of_tensorLeftHom₁₁_eq`, `braidUnitUPsi_eq`, `braidUnitZetaPsi_eq`, `lunit_whiskerLeft_braidUnitU`, `runit_whiskerLeft_braidUnitZeta`,
`tensorLeftHom₁₁_braidUnitU`, `tensorRightHom₁₁_braidUnitZeta`, `syllepsis_unit_left_weak_of_tensorLeft`; SU2's `lunitRightCancel`, `braidUnitOmegaIso`,
`lunit_braid_whiskerLeft_braidUnitZeta`, `braidUnitUPhiHead`, `syllepsis_unit_left_weak_of_whiskered`, `braidUnitOmega_inv_tail`, `braidUnitUPhi_eq_omega`,
`hexSSyllepticForm`, `hexS_eq_syllepticForm`, `braidUnitUPhiHead_eq_sylleptic`); `W.lean`'s `syllepsis_unit_left_weak_W`, `syllepsis_unit_left_weak_of_W`;
G4's kit (`Weak.SyllepsisMateInverse`: `syllepsisMateInv` …; `Weak.SyllepsisCounitForms`; `Weak.BraidInvNatMate`: `braidInvNat_eq_vmate`); G1's
`Weak.SyllepsisMateUnitTransport` (three bricks). Conventions as in `SyllepsisUnitLeftWeak`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **The head of `Ψ'_Z` with the tensorator cancelled** (BB; PAPER_W.md §2): `R⁻¹_{b'⊙L_Z} ; (χ' ▷ R_Z) = (R_{b'}⁻¹ ▷ L_Z) ; ((b'⊗I) ◁ R_{L_Z}⁻¹)` up to the
associators of `B`. PROOF: `naturality_comp` of `R = (runitEquiv B).hom` at `(b', L_Z)` (Mathlib `StrongTrans.naturality_comp`, the identity pseudofunctor's
`mapComp` being `Iso.refl`), inverted (`Iso.inv` of both sides, or `rw [← cancel_mono …]`), and `braidUnitZetaChi Z` identified with the source
pseudofunctor's `mapComp b' L_Z` (`rfl`, or `TensorWith`'s `tensorRight_mapComp_eq`); then `bicategory` for the associators. -/
theorem runitNat_braid_lunit_inv_chi (Z : B) :
    (runitNat (braid Z (unitObj B) ≫ lunit Z)).inv ≫ (braidUnitZetaChi Z).hom ▷ runit Z =
      𝟙 (runit (Z ⊗ unitObj B) ≫ (braid Z (unitObj B) ≫ lunit Z)) ⊗≫
        (runitNat (braid Z (unitObj B))).inv ▷ lunit Z ⊗≫
        (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat (lunit Z)).inv ⊗≫
        𝟙 (((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (lunit Z ⊗ₘ 𝟙 (unitObj B))) ≫ runit Z) := by
  -- Mathlib's `StrongTrans.naturality_comp` of `R = (runitEquiv B).hom` at `(b', L_Z)`, read in the module's vocabulary: the source
  -- pseudofunctor `rightUnitSource` IS `tensorRight I` (so its `mapComp` is `braidUnitZetaChi Z`) and the identity's `mapComp` is `Iso.refl`.
  have h0 : (runitNat (braid Z (unitObj B) ≫ lunit Z)).hom ≫
        runit (Z ⊗ unitObj B) ◁ 𝟙 (braid Z (unitObj B) ≫ lunit Z) =
      (braidUnitZetaChi Z).hom ▷ runit Z ≫ (α_ _ _ _).hom ≫
        (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat (lunit Z)).hom ≫ (α_ _ _ _).inv ≫
        (runitNat (braid Z (unitObj B))).hom ▷ lunit Z ≫ (α_ _ _ _).hom :=
    (runitEquiv B).hom.naturality_comp (braid Z (unitObj B)) (lunit Z)
  rw [Bicategory.whiskerLeft_id, Category.comp_id] at h0
  -- the same as an equation of isomorphisms, then inverted
  have hI : runitNat (braid Z (unitObj B) ≫ lunit Z) =
      whiskerRightIso (braidUnitZetaChi Z) (runit Z) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (runitNat (lunit Z)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (runitNat (braid Z (unitObj B))) (lunit Z) ≪≫ α_ _ _ _ :=
    Iso.ext (by simpa only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc] using h0)
  rw [hI]
  simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc, inv_hom_whiskerRight,
    Category.comp_id]
  bicategory

/-- **The head of `Ψ_Z` with the tensorator cancelled** (BB): `L⁻¹_{b⊙R_Z} ; (χ ▷ L_Z) = (L_b⁻¹ ▷ R_Z) ; ((I⊗b) ◁ L_{R_Z}⁻¹)` up to associators.
PROOF: as `runitNat_braid_lunit_inv_chi`, with `L = (lunitEquiv B).hom` at `(b, R_Z)` and `braidUnitUChi Z = (tensorLeft I).mapComp b R_Z`. -/
theorem lunitNat_braid_runit_inv_chi (Z : B) :
    (lunitNat (braid (unitObj B) Z ≫ runit Z)).inv ≫ (braidUnitUChi Z).hom ▷ lunit Z =
      𝟙 (lunit (unitObj B ⊗ Z) ≫ (braid (unitObj B) Z ≫ runit Z)) ⊗≫
        (lunitNat (braid (unitObj B) Z)).inv ▷ runit Z ⊗≫
        (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ◁ (lunitNat (runit Z)).inv ⊗≫
        𝟙 (((𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)) ≫ lunit Z) := by
  -- the mirror: `StrongTrans.naturality_comp` of `L = (lunitEquiv B).hom` at `(b, R_Z)`; `leftUnitSource` IS `tensorLeft I`, whose
  -- `mapComp` is `braidUnitUChi Z`.
  have h0 : (lunitNat (braid (unitObj B) Z ≫ runit Z)).hom ≫
        lunit (unitObj B ⊗ Z) ◁ 𝟙 (braid (unitObj B) Z ≫ runit Z) =
      (braidUnitUChi Z).hom ▷ lunit Z ≫ (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ◁ (lunitNat (runit Z)).hom ≫ (α_ _ _ _).inv ≫
        (lunitNat (braid (unitObj B) Z)).hom ▷ runit Z ≫ (α_ _ _ _).hom :=
    (lunitEquiv B).hom.naturality_comp (braid (unitObj B) Z) (runit Z)
  rw [Bicategory.whiskerLeft_id, Category.comp_id] at h0
  have hI : lunitNat (braid (unitObj B) Z ≫ runit Z) =
      whiskerRightIso (braidUnitUChi Z) (lunit Z) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) (lunitNat (runit Z)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (lunitNat (braid (unitObj B) Z)) (runit Z) ≪≫ α_ _ _ _ :=
    Iso.ext (by simpa only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc] using h0)
  rw [hI]
  simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc, inv_hom_whiskerRight,
    Category.comp_id]
  bicategory

/-- **`Ψ'_Z` in head normal form** (BB): `braidUnitZetaPsi_eq` with `runitNat_braid_lunit_inv_chi`. The form the chase of (W) consumes. -/
theorem braidUnitZetaPsi_eq_heads (Z : B) :
    braidUnitZetaPsi Z =
      𝟙 (runit (Z ⊗ unitObj B) ≫ (braid Z (unitObj B) ≫ lunit Z)) ⊗≫
        (runitNat (braid Z (unitObj B))).inv ▷ lunit Z ⊗≫
        (braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat (lunit Z)).inv ⊗≫
        braidUnitZetaPhi Z ▷ runit Z ⊗≫ (runitNat (runit Z)).hom := by
  rw [braidUnitZetaPsi_eq, reassoc_of% (runitNat_braid_lunit_inv_chi Z)]
  bicategory

/-- **`Ψ_Z` in head normal form** (BB): `braidUnitUPsi_eq` with `lunitNat_braid_runit_inv_chi`. -/
theorem braidUnitUPsi_eq_heads (Z : B) :
    braidUnitUPsi Z =
      𝟙 (lunit (unitObj B ⊗ Z) ≫ (braid (unitObj B) Z ≫ runit Z)) ⊗≫
        (lunitNat (braid (unitObj B) Z)).inv ▷ runit Z ⊗≫
        (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ◁ (lunitNat (runit Z)).inv ⊗≫
        braidUnitUPhi Z ▷ lunit Z ⊗≫ (lunitNat (lunit Z)).hom := by
  rw [braidUnitUPsi_eq, reassoc_of% (lunitNat_braid_runit_inv_chi Z)]
  bicategory

/-- **B4a brick (proved): `b_{(U_Z,L_I)}` and `b_{(U_Z,R_I)}` are conjugate by `U_Z ⊗ υ_I` and `υ_I ⊗ U_Z`** — `braidNat_natural (𝟙 (𝟙 Z)) υ_I`
(`Cattrace.Bicategory.Monoidal.BraidingNaturality`, weak struct); `PAPER_W.md` §4 row 6, where `υ_I` enters the braided part and meets the
right-hand sides of T1 (`U_Z ⊗ υ_I⁻¹`) and T2 (`υ_I ⊗ U_Z`). -/
theorem braidNat_unit_lunit_runit_upsilon (Z : B) :
    (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ unitorsAgree) ▷ braid Z (unitObj B) ≫ (braidNat (𝟙 Z) (runit (unitObj B))).hom =
      (braidNat (𝟙 Z) (lunit (unitObj B))).hom ≫
        braid Z (unitObj B ⊗ unitObj B) ◁ (tensorFun B).map₂ (unitorsAgree ×ₘ 𝟙 (𝟙 Z)) :=
  braidNat_natural (𝟙 (𝟙 Z)) unitorsAgree

end BraidedMonoidalBicategory
end Cattrace
