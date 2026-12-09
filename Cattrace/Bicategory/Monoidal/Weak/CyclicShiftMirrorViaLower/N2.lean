import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickBlockSlideSnd
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickBlockSlideFst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp

/-!
# (u6), region N2: the pseudonaturality cell `braidNat (b_{R',R}) (b_{S',S})` between the opened block crossings is an explicit path

Part module of DAG node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak` ((u6)), step 4 of its proof (G1 hand UA, 2026-12-02;
`lean/.sandbox/G1/direct_plans/U6/NODE_FRAGMENT.md` §1 step 4, `P0.md` §2).
Letters as in `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower`: the lower kit (`Weak/CyclicShiftSyllepsisMate`) at
`(R, R', S, S')`, the mirror kit (`Weak/CyclicShiftMirrorSyllepsisMate`) at `(S, S', R, R')`; `PRE = braid S' R ⊗ₘ braid R' S`,
`SUF = braid S' S ⊗ₘ braid R' R`; in crossing words `XY` is `braid X Y`, `YB`/`YBi` a Yang–Baxter cell and its inverse, `K`/`U` a syllepsis
and its inverse in a slot, `F` an interchange of two disjoint crossings.

* `cyclicShiftMirrorN2Open R R' S S'` (G4 hand TR2's definition, text unchanged) — `N2 = braidNat (b_{R',R}) (b_{S',S})` between the
  mirror kit's opened `b_{R⊗R',S⊗S'}` (`blockBraidOpenL R R' S S'`) and the lower kit's opened `b_{R'⊗R,S'⊗S}` (`blockBraidOpenR R' R S' S`).
* `cyclicShiftMirrorN2Path R R' S S'` — the path: the tensorator splitting `b_{R',R} ⊗ b_{S',S}` (`blockUnitMerge`); the letter `b_{S',S}`
  passes the block `R ⊗ R'` (`(blockBraidSlideSndPath R R' S' S)⁻¹`: `YBi(R';S',S)`, `YBi(R;S',S)`); the two openings of the middle
  block crossing `b_{R⊗R',S'⊗S}` are exchanged (`(blockBraidDressing R R' S' S)⁻¹`); the letter `b_{R',R}` passes the block `S' ⊗ S`
  (`(blockBraidSlideFstPath R' R S' S)⁻¹`: `YB(R';R,S')`, `YB(R';R,S)`); the tensorator merging `b_{S',S} ⊗ b_{R',R}` (`unitBlockMerge`).
* `cyclicShiftMirrorN2Open_eq_path` — the two agree.

THE ORDER OF THE SPLITTING IS PART OF THE PROOF OF (u6): `b_{R',R} ⊗ b_{S',S} ≅ (b_{R',R} ⊗ U) ⊙ (U ⊗ b_{S',S})` — the second-argument
crossing next to the block crossing. With the other order the tail half differs from the mirror kit's reduction by a tetrahedron.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `N2` between the opened block crossings: the mirror kit's opened `b_{R⊗R',S⊗S'}` (closed by `blockBraidOpenL R R' S S'` and its frame),
the cell `braidNat (b_{R',R}) (b_{S',S})`, the lower kit's opening of `b_{R'⊗R,S'⊗S}` (`blockBraidOpenR R' R S' S` in its frame). -/
def cyclicShiftMirrorN2Open (R R' S S' : B) :
    (braid R' R ⊗ₘ braid S' S) ≫ (blockBraidFront R R' S S' ≫ blockBraidWordL R R' S S' ≫ blockBraidBack R R' S S') ≅
      (blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) ≫ (braid S' S ⊗ₘ braid R' R) :=
  whiskerLeftIso (braid R' R ⊗ₘ braid S' S)
      (blockBraidFramedIso R R' S S' ≪≫
        whiskerLeftIso (blockBraidFront R R' S S')
          (whiskerRightIso (blockBraidOpenL R R' S S') (blockBraidBack R R' S S'))).symm ≪≫
    braidNat (braid R' R) (braid S' S) ≪≫
    whiskerRightIso
      (blockBraidFramedIso R' R S' S ≪≫
        whiskerLeftIso (blockBraidFront R' R S' S)
          (whiskerRightIso (blockBraidOpenR R' R S' S) (blockBraidBack R' R S' S)))
      (braid S' S ⊗ₘ braid R' R)

/-- The explicit path of `N2` between the opened block crossings: `(blockUnitMerge (b_{R',R}) (b_{S',S}))⁻¹`, the slide of `b_{S',S}` past
`R ⊗ R'` on the L-word (`(blockBraidSlideSndPath R R' S' S)⁻¹`), `(blockBraidDressing R R' S' S)⁻¹` in its frame, the slide of `b_{R',R}`
past `S' ⊗ S` on the R-word (`(blockBraidSlideFstPath R' R S' S)⁻¹`), `unitBlockMerge (b_{S',S}) (b_{R',R})`. In crossing words:
`YBi(R';S',S)`, `YBi(R;S',S)`, `F`, `YB(R';R,S')`, `YB(R';R,S)`; the four Yang–Baxter cells are `breenFramedIsoMirrorR R' S' S` under
`R ⊗ −`, `breenFramedIsoMirrorR R S' S` under `− ⊗ R'`, `breenFramedIsoMirror R' R S'` under `− ⊗ S`, `breenFramedIsoMirror R' R S` under
`S' ⊗ −`. -/
def cyclicShiftMirrorN2Path (R R' S S' : B) :
    (braid R' R ⊗ₘ braid S' S) ≫ (blockBraidFront R R' S S' ≫ blockBraidWordL R R' S S' ≫ blockBraidBack R R' S S') ≅
      (blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) ≫ (braid S' S ⊗ₘ braid R' R) :=
  whiskerRightIso (blockUnitMerge (braid R' R) (braid S' S)).symm
      (blockBraidFront R R' S S' ≫ blockBraidWordL R R' S S' ≫ blockBraidBack R R' S S') ≪⊗≫
    whiskerLeftIso (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) (blockBraidSlideSndPath R R' S' S).symm ≪⊗≫
    whiskerLeftIso (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))
      (whiskerRightIso
        (whiskerLeftIso (blockBraidFront R R' S' S)
          (whiskerRightIso (blockBraidDressing R R' S' S).symm (blockBraidBack R R' S' S)))
        (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (blockBraidSlideFstPath R' R S' S).symm (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S)
      (unitBlockMerge (braid S' S) (braid R' R))

/-- The pasting behind region N2, in a bare bicategory (the forward twin of N1's): if `N` is the pasting of two squares `σ`, `τ` between
two merges `m₂⁻¹`, `m₁` (`hN`), the three block 1-cells `β₁`, `β₂`, `β₃` have openings `E₁`, `E₂L`/`E₂R`, `E₃`, the two openings of the
middle one differ by `Di` (`hD`), and the two inverse squares between the openings are `PS`, `PF` (`hS`, `hF`), then `N` between the
outer openings is the composite of `m₂⁻¹`, `PS⁻¹`, `Di`, `PF⁻¹`, `m₁`. Whisker exchange twice, `Iso.hom_inv_id` twice, coherence. -/
private theorem n2_pasting {C : Type u} [Bicategory.{w, v} C] {c₀ c₂ c₃ d₀ d₂ d₃ : C}
    {fg : c₀ ⟶ c₃} {f1 : c₀ ⟶ c₂} {g1' : c₂ ⟶ c₃} {gf : d₀ ⟶ d₃} {f1' : d₀ ⟶ d₂} {g1 : d₂ ⟶ d₃}
    {β₁ w₁ : c₀ ⟶ d₀} {β₂ w₂L w₂R : c₂ ⟶ d₂} {β₃ w₃ : c₃ ⟶ d₃}
    (E₁ : β₁ ≅ w₁) (E₂L : β₂ ≅ w₂L) (E₂R : β₂ ≅ w₂R) (E₃ : β₃ ≅ w₃)
    (σ : f1 ≫ β₂ ≅ β₁ ≫ f1') (τ : g1' ≫ β₃ ≅ β₂ ≫ g1) (m₂ : f1 ≫ g1' ≅ fg) (m₁ : f1' ≫ g1 ≅ gf)
    (N : fg ≫ β₃ ≅ β₁ ≫ gf) (hN : N.hom = m₂.inv ▷ β₃ ≫ (squarePaste σ τ).hom ≫ β₁ ◁ m₁.hom)
    (Di : w₂L ≅ w₂R) (hD : E₂L ≪≫ Di = E₂R)
    (PS : w₂L ≫ g1 ≅ g1' ≫ w₃) (hS : whiskerRightIso E₂L.symm g1 ≪≫ τ.symm ≪≫ whiskerLeftIso g1' E₃ = PS)
    (PF : w₁ ≫ f1' ≅ f1 ≫ w₂R) (hF : whiskerRightIso E₁.symm f1' ≪≫ σ.symm ≪≫ whiskerLeftIso f1 E₂R = PF) :
    whiskerLeftIso fg E₃.symm ≪≫ N ≪≫ whiskerRightIso E₁ gf =
      whiskerRightIso m₂.symm w₃ ≪⊗≫ whiskerLeftIso f1 PS.symm ≪⊗≫ whiskerLeftIso f1 (whiskerRightIso Di g1) ≪⊗≫
        whiskerRightIso PF.symm g1 ≪⊗≫ whiskerLeftIso w₁ m₁ := by
  subst hS hF hD
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  rw [hN]
  calc fg ◁ E₃.inv ≫ (m₂.inv ▷ β₃ ≫ (squarePaste σ τ).hom ≫ β₁ ◁ m₁.hom) ≫ E₁.hom ▷ gf
      = (fg ◁ E₃.inv ≫ m₂.inv ▷ β₃) ≫ (squarePaste σ τ).hom ≫ (β₁ ◁ m₁.hom ≫ E₁.hom ▷ gf) := by
        simp only [Category.assoc]
    _ = (m₂.inv ▷ w₃ ≫ (f1 ≫ g1') ◁ E₃.inv) ≫ (squarePaste σ τ).hom ≫ (E₁.hom ▷ (f1' ≫ g1) ≫ w₁ ◁ m₁.hom) := by
        rw [whisker_exchange m₂.inv E₃.inv, whisker_exchange E₁.hom m₁.hom]
    _ = m₂.inv ▷ w₃ ⊗≫ f1 ◁ g1' ◁ E₃.inv ⊗≫ f1 ◁ τ.hom ⊗≫ f1 ◁ ((E₂L.hom ≫ Di.hom ≫ Di.inv ≫ E₂L.inv) ▷ g1) ⊗≫
          σ.hom ▷ g1 ⊗≫ E₁.hom ▷ f1' ▷ g1 ⊗≫ w₁ ◁ m₁.hom := by
        rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id]
        simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
        bicategory
    _ = _ := by
        bicategory

/-- **Region N2 of (u6).** `N2` between the opened block crossings is the explicit path.

**Source.** The agents' statement (G1; `lean/.sandbox/G1/direct_plans/U6/P0.md` §2, §5); content as for region N1.

**Proof (complete, in words).** Write `f = b_{R',R}`, `g = b_{S',S}`, `E_L`, `E_R` the framed openings as in region N1. (1)
`braidNat_blockUnitMerge_hom f g` (`Weak/ThreeBlockCells/BraidNatSlotComp`): `braidNat f g` is `(blockUnitMerge f g)⁻¹ ▷ b`, the pasting
`squarePaste (braidNat f (𝟙 (S' ⊗ S))) (braidNat (𝟙 (R ⊗ R')) g)`, `b ◁ unitBlockMerge g f`; with `squarePaste` unfolded:
`(f ⊗ U) ◁ braidNat (𝟙 (R ⊗ R')) g`, then `braidNat f (𝟙 (S' ⊗ S)) ▷ (g ⊗ U)`. (2) In `cyclicShiftMirrorN2Open` the closing
`(f ⊗ g) ◁ E_L(R,R',S,S')⁻¹` passes the first merge and the opening `E_R(R',R,S',S) ▷ (g ⊗ f)` the last (exchange law); insert
`E_L(R,R',S',S) ≪≫ E_L(R,R',S',S)⁻¹` and `E_R(R,R',S',S) ≪≫ E_R(R,R',S',S)⁻¹` at the middle block braiding `b_{R⊗R',S'⊗S}`. (3) The first
group `(U ⊗ g) ◁ E_L(R,R',S,S')⁻¹ ; braidNat (𝟙 (R ⊗ R')) g ; E_L(R,R',S',S) ▷ (g ⊗ U)` is `(blockBraidSlideSndOpen R R' S' S)⁻¹`, hence
`(blockBraidSlideSndPath R R' S' S)⁻¹`; the last group `(f ⊗ U) ◁ E_R(R,R',S',S)⁻¹ ; braidNat f (𝟙 (S' ⊗ S)) ; E_R(R',R,S',S) ▷ (U ⊗ f)` is
`(blockBraidSlideFstOpen R' R S' S)⁻¹`, hence `(blockBraidSlideFstPath R' R S' S)⁻¹`. (4) The middle group
`E_L(R,R',S',S)⁻¹ ≪≫ E_R(R,R',S',S)` is `Front ◁ (blockBraidDressing R R' S' S)⁻¹ ▷ Back` by
`blockBraiding_openLeft_eq_openRight R R' S' S`. The composite is `cyclicShiftMirrorN2Path`; the glue is associators of `B`. -/
theorem cyclicShiftMirrorN2Open_eq_path (R R' S S' : B) :
    cyclicShiftMirrorN2Open R R' S S' = cyclicShiftMirrorN2Path R R' S S' := by
  have hD : (blockBraidFramedIso R R' S' S ≪≫
        whiskerLeftIso (blockBraidFront R R' S' S)
          (whiskerRightIso (blockBraidOpenL R R' S' S) (blockBraidBack R R' S' S))) ≪≫
      whiskerLeftIso (blockBraidFront R R' S' S)
        (whiskerRightIso (blockBraidDressing R R' S' S).symm (blockBraidBack R R' S' S)) =
      blockBraidFramedIso R R' S' S ≪≫
        whiskerLeftIso (blockBraidFront R R' S' S)
          (whiskerRightIso (blockBraidOpenR R R' S' S) (blockBraidBack R R' S' S)) := by
    rw [← blockBraiding_openLeft_eq_openRight R R' S' S]
    ext
    simp
  refine (n2_pasting _ _ _ _ (braidNat (braid R' R) (𝟙 (S' ⊗ S))) (braidNat (𝟙 (R ⊗ R')) (braid S' S))
    (blockUnitMerge (braid R' R) (braid S' S)) (unitBlockMerge (braid S' S) (braid R' R))
    (braidNat (braid R' R) (braid S' S)) (braidNat_blockUnitMerge_hom (braid R' R) (braid S' S))
    _ hD
    _ (blockBraidSlideSndOpen_eq_path R R' S' S)
    _ (blockBraidSlideFstOpen_eq_path R' R S' S)).trans ?_
  ext
  simp only [cyclicShiftMirrorN2Path, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
