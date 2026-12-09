import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickBlockSlideSnd
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickBlockSlideFst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp

/-!
# (u6), region N1: the pseudonaturality cell `braidNat (b_{S',R}) (b_{R',S})` between the opened block crossings is an explicit path

Part module of DAG node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak` ((u6)), step 4 of its proof (G1 hand UA, 2026-12-02;
`lean/.sandbox/G1/direct_plans/U6/NODE_FRAGMENT.md` §1 step 4, `P0.md` §2).
Letters as in `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower`: the lower kit (`Weak/CyclicShiftSyllepsisMate`) at
`(R, R', S, S')`, the mirror kit (`Weak/CyclicShiftMirrorSyllepsisMate`) at `(S, S', R, R')`; `PRE = braid S' R ⊗ₘ braid R' S`,
`SUF = braid S' S ⊗ₘ braid R' R`; in crossing words `XY` is `braid X Y`, `YB`/`YBi` a Yang–Baxter cell and its inverse, `K`/`U` a syllepsis
and its inverse in a slot, `F` an interchange of two disjoint crossings.

* `cyclicShiftMirrorN1Open R R' S S'` (G4 hand TR2's definition, text unchanged) — `N1⁻¹ = (braidNat (b_{S',R}) (b_{R',S}))⁻¹` between the
  mirror kit's opened `b_{S'⊗R,R'⊗S}` (`blockBraidOpenL S' R R' S`) and the lower kit's opened `b_{R⊗S',S⊗R'}` (`blockBraidOpenR R S' S R'`).
* `cyclicShiftMirrorN1Path R R' S S'` — the path: the tensorator splitting `b_{R',S} ⊗ b_{S',R}` (`blockUnitMerge`); the letter `b_{R',S}`
  passes the block `S' ⊗ R` (`blockBraidSlideSndPath S' R R' S`: `YB(S';R',S)`, `YB(R;R',S)`); the two openings of the middle block
  crossing `b_{S'⊗R,S⊗R'}` are exchanged (`(blockBraidDressing S' R S R')⁻¹`: the interchange `F` and frames); the letter `b_{S',R}`
  passes the block `S ⊗ R'` (`blockBraidSlideFstPath S' R S R'`: `YBi(S';R,R')`, `YBi(S';R,S)`); the tensorator merging
  `b_{S',R} ⊗ b_{R',S}` (`unitBlockMerge`).
* `cyclicShiftMirrorN1Open_eq_path` — the two agree.

THE ORDER OF THE SPLITTING IS PART OF THE PROOF OF (u6): `b_{S',R} ⊗ b_{R',S} ≅ (U ⊗ b_{R',S}) ⊙ (b_{S',R} ⊗ U)` — the first-argument
crossing next to the block crossing. With the other order the head half differs from the mirror kit's reduction by a tetrahedron (P0 §2).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `N1⁻¹` between the opened block crossings: the mirror kit's opened `b_{S'⊗R,R'⊗S}` (closed by `blockBraidOpenL S' R R' S` and its
frame), the cell `(braidNat (b_{S',R}) (b_{R',S}))⁻¹`, the lower kit's opening of `b_{R⊗S',S⊗R'}` (`blockBraidOpenR R S' S R'` in its frame). -/
def cyclicShiftMirrorN1Open (R R' S S' : B) :
    (blockBraidFront S' R R' S ≫ blockBraidWordL S' R R' S ≫ blockBraidBack S' R R' S) ≫ (braid R' S ⊗ₘ braid S' R) ≅
      (braid S' R ⊗ₘ braid R' S) ≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') :=
  whiskerRightIso
      (blockBraidFramedIso S' R R' S ≪≫
        whiskerLeftIso (blockBraidFront S' R R' S)
          (whiskerRightIso (blockBraidOpenL S' R R' S) (blockBraidBack S' R R' S))).symm
      (braid R' S ⊗ₘ braid S' R) ≪≫
    (braidNat (braid S' R) (braid R' S)).symm ≪≫
    whiskerLeftIso (braid S' R ⊗ₘ braid R' S)
      (blockBraidFramedIso R S' S R' ≪≫
        whiskerLeftIso (blockBraidFront R S' S R')
          (whiskerRightIso (blockBraidOpenR R S' S R') (blockBraidBack R S' S R')))

/-- The explicit path of `N1⁻¹` between the opened block crossings: `(blockUnitMerge (b_{R',S}) (b_{S',R}))⁻¹`, the slide of `b_{R',S}` past
`S' ⊗ R` on the L-word (`blockBraidSlideSndPath S' R R' S`), `(blockBraidDressing S' R S R')⁻¹` in its frame, the slide of `b_{S',R}` past
`S ⊗ R'` on the R-word (`blockBraidSlideFstPath S' R S R'`), `unitBlockMerge (b_{S',R}) (b_{R',S})`. In crossing words:
`YB(S';R',S)`, `YB(R;R',S)`, `F`, `YBi(S';R,R')`, `YBi(S';R,S)`; the four Yang–Baxter cells are
`(breenFramedIsoMirrorR S' R' S)⁻¹` under `− ⊗ R`, `(breenFramedIsoMirrorR R R' S)⁻¹` under `S' ⊗ −` (r1ᵐ, r3ᵐ of
`cyclicShiftMirrorReduce₀ S S' R R'`), `(breenFramedIsoMirror S' R R')⁻¹` under `S ⊗ −`, `(breenFramedIsoMirror S' R S)⁻¹` under `− ⊗ R'`. -/
def cyclicShiftMirrorN1Path (R R' S S' : B) :
    (blockBraidFront S' R R' S ≫ blockBraidWordL S' R R' S ≫ blockBraidBack S' R R' S) ≫ (braid R' S ⊗ₘ braid S' R) ≅
      (braid S' R ⊗ₘ braid R' S) ≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') :=
  whiskerLeftIso (blockBraidFront S' R R' S ≫ blockBraidWordL S' R R' S ≫ blockBraidBack S' R R' S)
      (blockUnitMerge (braid R' S) (braid S' R)).symm ≪⊗≫
    whiskerRightIso (blockBraidSlideSndPath S' R R' S) (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≪⊗≫
    whiskerLeftIso (𝟙 (S' ⊗ R) ⊗ₘ braid R' S)
      (whiskerRightIso
        (whiskerLeftIso (blockBraidFront S' R S R')
          (whiskerRightIso (blockBraidDressing S' R S R').symm (blockBraidBack S' R S R')))
        (𝟙 (S ⊗ R') ⊗ₘ braid S' R)) ≪⊗≫
    whiskerLeftIso (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) (blockBraidSlideFstPath S' R S R') ≪⊗≫
    whiskerRightIso (unitBlockMerge (braid S' R) (braid R' S))
      (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')

/-- The pasting behind region N1, in a bare bicategory: if `N` is the pasting of two squares `σ`, `τ` between two merges `m₂⁻¹`, `m₁`
(`hN`), the three block 1-cells `β₁`, `β₂`, `β₃` have openings `E₁`, `E₂L`/`E₂R`, `E₃`, the two openings of the middle one differ by `Di`
(`hD`), and the two squares between the openings are `PS`, `PF` (`hS`, `hF`), then `N⁻¹` between the outer openings is the composite of
`m₁⁻¹`, `PS`, `Di`, `PF`, `m₂`. Whisker exchange twice, `Iso.hom_inv_id` twice, coherence. -/
private theorem n1_pasting {C : Type u} [Bicategory.{w, v} C] {a₀ a₁ a₂ a₃ b₁ b₂ : C}
    {β₁ w₁ : a₀ ⟶ a₁} {gf : a₁ ⟶ a₃} {g1 : a₁ ⟶ a₂} {f1' : a₂ ⟶ a₃} {g1' : a₀ ⟶ b₁} {f1 : b₁ ⟶ b₂} {fg : a₀ ⟶ b₂}
    {β₂ w₂L w₂R : b₁ ⟶ a₂} {β₃ w₃ : b₂ ⟶ a₃}
    (E₁ : β₁ ≅ w₁) (E₂L : β₂ ≅ w₂L) (E₂R : β₂ ≅ w₂R) (E₃ : β₃ ≅ w₃)
    (σ : g1' ≫ β₂ ≅ β₁ ≫ g1) (τ : f1 ≫ β₃ ≅ β₂ ≫ f1') (m₁ : g1 ≫ f1' ≅ gf) (m₂ : g1' ≫ f1 ≅ fg)
    (N : fg ≫ β₃ ≅ β₁ ≫ gf) (hN : N.hom = m₂.inv ▷ β₃ ≫ (squarePaste σ τ).hom ≫ β₁ ◁ m₁.hom)
    (Di : w₂L ≅ w₂R) (hD : E₂L ≪≫ Di = E₂R)
    (PS : w₁ ≫ g1 ≅ g1' ≫ w₂L) (hS : whiskerRightIso E₁.symm g1 ≪≫ σ.symm ≪≫ whiskerLeftIso g1' E₂L = PS)
    (PF : w₂R ≫ f1' ≅ f1 ≫ w₃) (hF : whiskerRightIso E₂R.symm f1' ≪≫ τ.symm ≪≫ whiskerLeftIso f1 E₃ = PF) :
    whiskerRightIso E₁.symm gf ≪≫ N.symm ≪≫ whiskerLeftIso fg E₃ =
      whiskerLeftIso w₁ m₁.symm ≪⊗≫ whiskerRightIso PS f1' ≪⊗≫ whiskerLeftIso g1' (whiskerRightIso Di f1') ≪⊗≫
        whiskerLeftIso g1' PF ≪⊗≫ whiskerRightIso m₂ w₃ := by
  subst hS hF hD
  have hNi : N.inv = β₁ ◁ m₁.inv ≫ (squarePaste σ τ).inv ≫ m₂.hom ▷ β₃ := by
    rw [← cancel_epi N.hom, Iso.hom_inv_id, hN]
    simp
  ext
  show E₁.inv ▷ gf ≫ N.inv ≫ fg ◁ E₃.hom =
    w₁ ◁ m₁.inv ⊗≫ (E₁.inv ▷ g1 ≫ σ.inv ≫ g1' ◁ E₂L.hom) ▷ f1' ⊗≫ g1' ◁ (Di.hom ▷ f1') ⊗≫
      g1' ◁ ((Di.inv ≫ E₂L.inv) ▷ f1' ≫ τ.inv ≫ f1 ◁ E₃.hom) ⊗≫ m₂.hom ▷ w₃
  rw [hNi]
  calc E₁.inv ▷ gf ≫ (β₁ ◁ m₁.inv ≫ (squarePaste σ τ).inv ≫ m₂.hom ▷ β₃) ≫ fg ◁ E₃.hom
      = (E₁.inv ▷ gf ≫ β₁ ◁ m₁.inv) ≫ (squarePaste σ τ).inv ≫ (m₂.hom ▷ β₃ ≫ fg ◁ E₃.hom) := by
        simp only [Category.assoc]
    _ = (w₁ ◁ m₁.inv ≫ E₁.inv ▷ (g1 ≫ f1')) ≫ (squarePaste σ τ).inv ≫ ((g1' ≫ f1) ◁ E₃.hom ≫ m₂.hom ▷ w₃) := by
        rw [← whisker_exchange E₁.inv m₁.inv, ← whisker_exchange m₂.hom E₃.hom]
    _ = w₁ ◁ m₁.inv ⊗≫ E₁.inv ▷ g1 ▷ f1' ⊗≫ σ.inv ▷ f1' ⊗≫ g1' ◁ ((E₂L.hom ≫ Di.hom ≫ Di.inv ≫ E₂L.inv) ▷ f1') ⊗≫
          g1' ◁ τ.inv ⊗≫ g1' ◁ f1 ◁ E₃.hom ⊗≫ m₂.hom ▷ w₃ := by
        rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id]
        simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
        bicategory
    _ = _ := by
        bicategory

/-- **Region N1 of (u6).** `N1⁻¹` between the opened block crossings is the explicit path.

**Source.** The agents' statement (G1; `lean/.sandbox/G1/direct_plans/U6/P0.md` §2, §5). Its content is the naturality of the braiding
(`StrongTrans.naturality_comp`), the modification axioms of the two hexagons (through `blockBraidSlideSndOpen_eq_path`,
`blockBraidSlideFstOpen_eq_path`) and Stay's axiom (2,2) (through `blockBraiding_openLeft_eq_openRight`).

**Proof (complete, in words).** Write `f = b_{S',R}`, `g = b_{R',S}`, `E_L(X,Y,Z,W) = blockBraidFramedIso ≪≫ Front ◁ blockBraidOpenL ▷ Back`
and `E_R` the same with `blockBraidOpenR` (the framed openings of `b_{X⊗Y,Z⊗W}`). (1) `braidNat_unitBlockMerge_hom f g`
(`Weak/ThreeBlockCells/BraidNatSlotComp`): `braidNat f g` is `(unitBlockMerge f g)⁻¹ ▷ b`, the pasting
`squarePaste (braidNat (𝟙 (S' ⊗ R)) g) (braidNat f (𝟙 (S ⊗ R')))`, `b ◁ blockUnitMerge g f`. Inverted and with `squarePaste` unfolded,
`(braidNat f g)⁻¹` is `b ◁ (blockUnitMerge g f)⁻¹`, `(braidNat (𝟙 (S' ⊗ R)) g)⁻¹ ▷ (U ⊗ f)`, `(U ⊗ g) ◁ (braidNat f (𝟙 (S ⊗ R')))⁻¹`,
`unitBlockMerge f g ▷ b`, with associators of `B`. (2) In `cyclicShiftMirrorN1Open` the closing `E_L(S',R,R',S)⁻¹ ▷ (g ⊗ f)` passes the
first merge by the exchange law, and the opening `(f ⊗ g) ◁ E_R(R,S',S,R')` passes the last. Insert `E_L(S',R,S,R') ≪≫ E_L(S',R,S,R')⁻¹`
and `E_R(S',R,S,R') ≪≫ E_R(S',R,S,R')⁻¹` at the middle block braiding `b_{S'⊗R,S⊗R'}` between the two slides (`Iso.hom_inv_id`). (3) The
first group `E_L(S',R,R',S)⁻¹ ▷ (g ⊗ U) ; (braidNat (𝟙 (S' ⊗ R)) g)⁻¹ ; (U ⊗ g) ◁ E_L(S',R,S,R')` is `blockBraidSlideSndOpen S' R R' S` by
definition, hence `blockBraidSlideSndPath S' R R' S` (`blockBraidSlideSndOpen_eq_path`); the last group
`E_R(S',R,S,R')⁻¹ ▷ (U ⊗ f) ; (braidNat f (𝟙 (S ⊗ R')))⁻¹ ; (f ⊗ U) ◁ E_R(R,S',S,R')` is `blockBraidSlideFstOpen S' R S R'`, hence
`blockBraidSlideFstPath S' R S R'` (`blockBraidSlideFstOpen_eq_path`). (4) The middle group `E_L(S',R,S,R')⁻¹ ≪≫ E_R(S',R,S,R')` is
`Front ◁ (blockBraidDressing S' R S R')⁻¹ ▷ Back`: `blockBraidFramedIso` cancels and
`blockBraidOpenR ≪≫ blockBraidDressing = blockBraidOpenL` (`blockBraiding_openLeft_eq_openRight S' R S R'`). The composite is
`cyclicShiftMirrorN1Path`; the glue is associators of `B` (`bicategory`). -/
theorem cyclicShiftMirrorN1Open_eq_path (R R' S S' : B) :
    cyclicShiftMirrorN1Open R R' S S' = cyclicShiftMirrorN1Path R R' S S' := by
  have hD : (blockBraidFramedIso S' R S R' ≪≫
        whiskerLeftIso (blockBraidFront S' R S R')
          (whiskerRightIso (blockBraidOpenL S' R S R') (blockBraidBack S' R S R'))) ≪≫
      whiskerLeftIso (blockBraidFront S' R S R')
        (whiskerRightIso (blockBraidDressing S' R S R').symm (blockBraidBack S' R S R')) =
      blockBraidFramedIso S' R S R' ≪≫
        whiskerLeftIso (blockBraidFront S' R S R')
          (whiskerRightIso (blockBraidOpenR S' R S R') (blockBraidBack S' R S R')) := by
    rw [← blockBraiding_openLeft_eq_openRight S' R S R']
    ext
    simp
  refine (n1_pasting _ _ _ _ (braidNat (𝟙 (S' ⊗ R)) (braid R' S)) (braidNat (braid S' R) (𝟙 (S ⊗ R')))
    (blockUnitMerge (braid R' S) (braid S' R)) (unitBlockMerge (braid S' R) (braid R' S))
    (braidNat (braid S' R) (braid R' S)) (braidNat_unitBlockMerge_hom (braid S' R) (braid R' S))
    _ hD
    _ (blockBraidSlideSndOpen_eq_path S' R R' S)
    _ (blockBraidSlideFstOpen_eq_path S' R S R')).trans ?_
  ext
  simp only [cyclicShiftMirrorN1Path, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
