import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms

/-!
# Region 4a of the MIRROR mate identity: the half-mate `Λᵐ_L` in opened form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (the mate identity `cyclicShiftMirrorBraid_swap_eq_vmate`,
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate`; G1 hand BB, 2026-11-17): the TRANSCRIPTION of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region4a` (landing 20261117T212358-G1-1191929, md5 a27438d1) through the mirror
dictionary of `def_shadow_functor_either_side` (`CyclicShiftBraidingMirror.lean` header l. 12-21; the cell table `lean/.sandbox/G1/direct_plans/BB/cs/DICTIONARY.md`).
Letters `Zᵐ = S' ⊗ R`, `Qᵐ = R' ⊗ S`, `Wᵐ = R ⊗ R'`; `fᵐ = b_{Zᵐ,Qᵐ}`, `f'ᵐ = b_{Qᵐ,Zᵐ}`; `Pᵐ = cyclicShiftMirror R R' S S' = a_{R',S,Zᵐ} ⊙ Pᵐ_rest` with
`Pᵐ_rest = b_{R',S⊗Zᵐ} ⊙ a_{S,Zᵐ,R'} ⊙ (S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',Wᵐ}`; `Θᵐ_L = cyclicShiftMirrorBraidL R R' S S' : fᵐ ⊙ Pᵐ ≅ Midᵐ`.

The dictionary, cell by cell (lower → mirror): `Z, Q ↦ Zᵐ, Qᵐ`; `f' = b_{Z,Q} ↦ f'ᵐ = b_{Qᵐ,Zᵐ}`; `Θ_L ↦ Θᵐ_L` (its L1 is
`varSrcFirst (assocCounit Zᵐ R' S) (hexR Zᵐ R' S)`, the tail its L2–L5, `CyclicShiftBraidingMirror.lean` l. 99-132); `a_{S,R',Z} ↦ a•_{Zᵐ,R',S}`,
`a•_{Z,S,R'} ↦ a_{R',S,Zᵐ}`, `a_{Z,S,R'} ↦ a•_{R',S,Zᵐ}`; `hexS S R' Z ↦ hexR Zᵐ R' S`, `hexR Z S R' ↦ hexS R' S Zᵐ` (and `Src/Tgt` alike);
`(η^a_{S,R',Z})⁻¹ ↦ ε^a_{Zᵐ,R',S}`, `(ε^a_{Z,S,R'})⁻¹ ↦ η^a_{R',S,Zᵐ}`, `(η^a_{Z,S,R'})⁻¹ ↦ ε^a_{R',S,Zᵐ}`; `ν_{Z,Q} ↦ ν_{Qᵐ,Zᵐ}`; the kit identity
`syllepsis_hexR_counit_form Z S R' ↦ syllepsis_hexS_counit_form R' S Zᵐ` with `syllepsisHexRBundle/Strands ↦ syllepsisHexSBundle/Strands`;
the triangle identity of `a` at `(Z, S, R')` in CS's inverse-right form ↦ the LEFT triangle `assoc_left_triangle R' S Zᵐ`
(`η^a ▷ a ; a° ; a ◁ ε^a = l° ; r°⁻¹`): the mirror inserts `a_{R',S,Zᵐ} ⊙ a•_{R',S,Zᵐ}` by the unit and the Bundle closes `a• ⊙ a` by the counit.
Whiskering sides and the composition order are unchanged.

* `cyclicShiftMirrorBraidLTail`: the factors L2–L5 of `Θᵐ_L` as the `≪⊗≫`-chain they already form inside it (copied from
  `CyclicShiftBraidingMirror.lean` l. 106-132); `cyclicShiftMirrorBraidL_eq_tail : Θᵐ_L = Iso.refl _ ≪⊗≫ (L1ᵐ ≪⊗≫ Tailᵐ)` is `rfl`.
* `cyclicShiftMirrorKitL : f'ᵐ ⊙ (a•_{Zᵐ,R',S} ⊙ R_{Zᵐ,R',S}-target) ⊙ Pᵐ_rest ≅ Pᵐ`: the KIT-opened syllepsis — insert `a_{R',S,Zᵐ} ⊙ a•_{R',S,Zᵐ}` in
  front (`η^a_{R',S,Zᵐ}`), open `a•_{R',S,Zᵐ} ⊙ f'ᵐ ⊙ a•_{Zᵐ,R',S} = hexSSrc R' S Zᵐ` by `S_{R',S,Zᵐ}` into `hexSTgt R' S Zᵐ`, cancel
  `hexSTgt R' S Zᵐ ⊙ hexRTgt Zᵐ R' S` by the strand syllepses `syllepsisHexSStrands R' S Zᵐ` (G4's `Weak.SyllepsisCounitForms`), leaving
  `a_{R',S,Zᵐ} ⊙ Pᵐ_rest = Pᵐ`.
* `lambdaLMirror_eq` (REGION 4a, mirror): `Λᵐ_L := (varSrcFirst ν_{Qᵐ,Zᵐ} Θᵐ_L).symm = (f'ᵐ ◁ Tailᵐ⁻¹) ≪⊗≫ cyclicShiftMirrorKitL`.

**Proof.** CS's proof read through the dictionary, step for step (the kit identity `syllepsis_hexS_counit_form R' S Zᵐ` solved for `Strands`, the
Bundle as a `⊗≫`-word, `ext`, the tail cancelled by `congr 1`, then the eight-step calc: coherence, the left triangle of `a` at `(R', S, Zᵐ)`
read backwards, coherence isolating the interchange, `whisker_exchange`, coherence, the `hexS` hom/inv pair re-inserted, `whisker_exchange`,
coherence). NOT a transcription: nothing of substance — the only choice is the triangle identity's form (`assoc_left_triangle`, the mirror of
CS's `assocEquiv_right_triangle_inv`, as CS's dictionary announces); every other step is the atom-by-atom image of CS's text.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- The factors L2–L5 of `Θᵐ_L = cyclicShiftMirrorBraidL R R' S S'` as the `≪⊗≫`-chain they form inside it (`CyclicShiftBraidingMirror.lean`
l. 106-132, copied): from the L1ᵐ-opened word `(a•_{Zᵐ,R',S} ⊙ (b_{Zᵐ,R'} ⊗ S) ⊙ a_{R',Zᵐ,S} ⊙ (R' ⊗ b_{Zᵐ,S})) ⊙ (b_{R',S⊗Zᵐ} ⊙ a_{S,Zᵐ,R'}) ⊙
((S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',Wᵐ})` to `Midᵐ`. -/
def cyclicShiftMirrorBraidLTail (R R' S S' : B) :=
    -- L2
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (braid (S' ⊗ R) R' ⊗ₘ 𝟙 S) ≫ assoc R' (S' ⊗ R) S ≫
        (𝟙 R' ⊗ₘ braid (S' ⊗ R) S))
      (whiskerRightIso (varSrcFirst (assocCounit R' S (S' ⊗ R)) (hexR R' S (S' ⊗ R)))
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- L3: `S⁻¹`
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (braid (S' ⊗ R) R' ⊗ₘ 𝟙 S) ≫ assoc R' (S' ⊗ R) S)
      (whiskerRightIso (hexS R' (S' ⊗ R) S).symm
        (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫
          assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- L3: the two cancellations
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (braid (S' ⊗ R) R' ⊗ₘ 𝟙 S))
      (whiskerRightIso (assocUnit R' (S' ⊗ R) S).symm
        (braid (R' ⊗ (S' ⊗ R)) S ≫ assocInv S R' (S' ⊗ R) ≫ assoc S R' (S' ⊗ R) ≫
          (𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (braid (S' ⊗ R) R' ⊗ₘ 𝟙 S) ≫ braid (R' ⊗ (S' ⊗ R)) S)
      (whiskerRightIso (assocCounit S R' (S' ⊗ R))
        ((𝟙 S ⊗ₘ braid R' (S' ⊗ R)) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- L4
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (braid (S' ⊗ R) R' ⊗ₘ 𝟙 S))
      (whiskerRightIso (braidNat (braid R' (S' ⊗ R)) (𝟙 S)).symm
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    -- L5
    whiskerLeftIso (assocInv (S' ⊗ R) R' S)
      (whiskerRightIso (whiskerRightEquivCounit (syllepsis (S' ⊗ R) R') S)
        (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl (cyclicShiftMirrorMid R R' S S')

/-- `Θᵐ_L` is L1ᵐ followed by the tail, literally (`≪⊗≫` is right-associative). -/
theorem cyclicShiftMirrorBraidL_eq_tail (R R' S S' : B) :
    cyclicShiftMirrorBraidL R R' S S' =
      Iso.refl _ ≪⊗≫
        (whiskerRightIso (varSrcFirst (assocCounit (S' ⊗ R) R' S) (hexR (S' ⊗ R) R' S))
          (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
        cyclicShiftMirrorBraidLTail R R' S S') :=
  rfl

/-- The KIT-opened syllepsis of `f'ᵐ = b_{Qᵐ,Zᵐ}` against the L1ᵐ-opened word: insert `a_{R',S,Zᵐ} ⊙ a•_{R',S,Zᵐ}` in front by the unit of `a`, open
`a•_{R',S,Zᵐ} ⊙ b_{Qᵐ,Zᵐ} ⊙ a•_{Zᵐ,R',S} = hexSSrc R' S Zᵐ` by `S_{R',S,Zᵐ}`, cancel `hexSTgt R' S Zᵐ ⊙ hexRTgt Zᵐ R' S` by `syllepsisHexSStrands R' S Zᵐ`
(`ν_{R',Zᵐ} ⊗ S`, `ε^a`, `R' ⊗ ν_{S,Zᵐ}`), leaving `a_{R',S,Zᵐ} ⊙ Pᵐ_rest = Pᵐ`. The mirror of `cyclicShiftKitL`. -/
def cyclicShiftMirrorKitL (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫
        (assocInv (S' ⊗ R) R' S ≫ hexRTgt (S' ⊗ R) R' S) ≫
        (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≅
      cyclicShiftMirror R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit R' S (S' ⊗ R))
      (braid (R' ⊗ S) (S' ⊗ R) ≫ (assocInv (S' ⊗ R) R' S ≫ hexRTgt (S' ⊗ R) R' S) ≫
        (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R))
      (whiskerRightIso (hexS R' S (S' ⊗ R))
        (hexRTgt (S' ⊗ R) R' S ≫
          (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R))
      (whiskerRightIso (syllepsisHexSStrands R' S (S' ⊗ R))
        (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- REGION 4a (mirror): the half-mate `Λᵐ_L = (varSrcFirst ν_{Qᵐ,Zᵐ} Θᵐ_L).symm : f'ᵐ ⊙ Midᵐ ≅ Pᵐ` undoes L2–L5 of `Θᵐ_L` and is then the
kit-opened syllepsis. Proof: the module docstring (CS's `lambdaL_eq` through the dictionary; the kit identity `syllepsis_hexS_counit_form R' S Zᵐ`
solved for `Strands`, the left triangle of `a` at `(R', S, Zᵐ)`, coherence). -/
theorem lambdaLMirror_eq (R R' S S' : B) :
    (varSrcFirst (syllepsis (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorBraidL R R' S S')).symm =
      whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorBraidLTail R R' S S').symm ≪⊗≫
        cyclicShiftMirrorKitL R R' S S' := by
  have hk := syllepsis_hexS_counit_form R' S (S' ⊗ R)
  have hS : (syllepsisHexSStrands R' S (S' ⊗ R)).hom =
      hexSTgt R' S (S' ⊗ R) ◁ (hexR (S' ⊗ R) R' S).inv ≫ (hexS R' S (S' ⊗ R)).inv ▷ hexRSrc (S' ⊗ R) R' S ≫
        (syllepsisHexSBundle R' S (S' ⊗ R)).hom := by
    rw [← hk]; simp
  have htri := assoc_left_triangle R' S (S' ⊗ R)
  ext
  rw [cyclicShiftMirrorBraidL_eq_tail]
  simp only [Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Iso.refl_inv,
    bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp, varSrcFirst]
  congr 1
  have hBundle : (syllepsisHexSBundle R' S (S' ⊗ R)).hom = (𝟙 _ ⊗≫ (assocInv R' S (S' ⊗ R) ≫ braid (R' ⊗ S) (S' ⊗ R)) ◁ ((assocCounit (S' ⊗ R) R' S).hom ▷ (braid (S' ⊗ R) (R' ⊗ S) ≫ assoc R' S (S' ⊗ R))) ⊗≫ assocInv R' S (S' ⊗ R) ◁ ((syllepsis (R' ⊗ S) (S' ⊗ R)).hom ▷ assoc R' S (S' ⊗ R)) ⊗≫ (assocCounit R' S (S' ⊗ R)).hom ⊗≫ 𝟙 _) := by
    simp only [syllepsisHexSBundle, compCounit₂, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    bicategory
  simp only [cyclicShiftMirrorKitL, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, hS, hBundle]
  calc _ = 𝟙 _ ⊗≫ braid (R' ⊗ S) (S' ⊗ R) ◁ ((assocInv (S' ⊗ R) R' S ◁ (hexR (S' ⊗ R) R' S).inv) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ braid (R' ⊗ S) (S' ⊗ R) ◁ (((assocCounit (S' ⊗ R) R' S).hom ▷ (braid (S' ⊗ R) (R' ⊗ S) ≫ assoc R' S (S' ⊗ R))) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (syllepsis (R' ⊗ S) (S' ⊗ R)).hom ▷ (assoc R' S (S' ⊗ R) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ braid (R' ⊗ S) (S' ⊗ R) ◁ ((assocInv (S' ⊗ R) R' S ◁ (hexR (S' ⊗ R) R' S).inv) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ braid (R' ⊗ S) (S' ⊗ R) ◁ (((assocCounit (S' ⊗ R) R' S).hom ▷ (braid (S' ⊗ R) (R' ⊗ S) ≫ assoc R' S (S' ⊗ R))) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (syllepsis (R' ⊗ S) (S' ⊗ R)).hom ▷ (assoc R' S (S' ⊗ R) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (((assocUnit R' S (S' ⊗ R)).hom ▷ assoc R' S (S' ⊗ R) ≫ (α_ (assoc R' S (S' ⊗ R)) (assocInv R' S (S' ⊗ R)) (assoc R' S (S' ⊗ R))).hom ≫ assoc R' S (S' ⊗ R) ◁ (assocCounit R' S (S' ⊗ R)).hom) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ 𝟙 _ := by
        rw [htri]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 ((R' ⊗ S) ⊗ (S' ⊗ R)) ◁ (braid (R' ⊗ S) (S' ⊗ R) ◁ ((assocInv (S' ⊗ R) R' S ◁ (hexR (S' ⊗ R) R' S).inv) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≫ braid (R' ⊗ S) (S' ⊗ R) ◁ ((α_ (assocInv (S' ⊗ R) R' S) (assoc (S' ⊗ R) R' S) (braid (S' ⊗ R) (R' ⊗ S) ≫ assoc R' S (S' ⊗ R))).inv ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≫ braid (R' ⊗ S) (S' ⊗ R) ◁ (((assocCounit (S' ⊗ R) R' S).hom ▷ (braid (S' ⊗ R) (R' ⊗ S) ≫ assoc R' S (S' ⊗ R))) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≫ braid (R' ⊗ S) (S' ⊗ R) ◁ ((λ_ (braid (S' ⊗ R) (R' ⊗ S) ≫ assoc R' S (S' ⊗ R))).hom ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≫ braid (R' ⊗ S) (S' ⊗ R) ◁ (α_ (braid (S' ⊗ R) (R' ⊗ S)) (assoc R' S (S' ⊗ R)) (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))).hom ≫ (α_ (braid (R' ⊗ S) (S' ⊗ R)) (braid (S' ⊗ R) (R' ⊗ S)) (assoc R' S (S' ⊗ R) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))).inv ≫ (syllepsis (R' ⊗ S) (S' ⊗ R)).hom ▷ (assoc R' S (S' ⊗ R) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≫ (λ_ (assoc R' S (S' ⊗ R) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))).hom) ≫ (assocUnit R' S (S' ⊗ R)).hom ▷ (assoc R' S (S' ⊗ R) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((assocCounit R' S (S' ⊗ R)).hom ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocUnit R' S (S' ⊗ R)).hom ▷ (braid (R' ⊗ S) (S' ⊗ R) ≫ (assocInv (S' ⊗ R) R' S ≫ hexRTgt (S' ⊗ R) R' S) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≫ (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R)) ◁ (braid (R' ⊗ S) (S' ⊗ R) ◁ ((assocInv (S' ⊗ R) R' S ◁ (hexR (S' ⊗ R) R' S).inv) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≫ braid (R' ⊗ S) (S' ⊗ R) ◁ ((α_ (assocInv (S' ⊗ R) R' S) (assoc (S' ⊗ R) R' S) (braid (S' ⊗ R) (R' ⊗ S) ≫ assoc R' S (S' ⊗ R))).inv ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≫ braid (R' ⊗ S) (S' ⊗ R) ◁ (((assocCounit (S' ⊗ R) R' S).hom ▷ (braid (S' ⊗ R) (R' ⊗ S) ≫ assoc R' S (S' ⊗ R))) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≫ braid (R' ⊗ S) (S' ⊗ R) ◁ ((λ_ (braid (S' ⊗ R) (R' ⊗ S) ≫ assoc R' S (S' ⊗ R))).hom ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≫ braid (R' ⊗ S) (S' ⊗ R) ◁ (α_ (braid (S' ⊗ R) (R' ⊗ S)) (assoc R' S (S' ⊗ R)) (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))).hom ≫ (α_ (braid (R' ⊗ S) (S' ⊗ R)) (braid (S' ⊗ R) (R' ⊗ S)) (assoc R' S (S' ⊗ R) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))).inv ≫ (syllepsis (R' ⊗ S) (S' ⊗ R)).hom ▷ (assoc R' S (S' ⊗ R) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≫ (λ_ (assoc R' S (S' ⊗ R) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))).hom)) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((assocCounit R' S (S' ⊗ R)).hom ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocUnit R' S (S' ⊗ R)).hom ▷ (braid (R' ⊗ S) (S' ⊗ R) ≫ (assocInv (S' ⊗ R) R' S ≫ hexRTgt (S' ⊗ R) R' S) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((hexSSrc R' S (S' ⊗ R) ◁ (hexR (S' ⊗ R) R' S).inv) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assoc R' S (S' ⊗ R) ◁ (((assocInv R' S (S' ⊗ R) ≫ braid (R' ⊗ S) (S' ⊗ R)) ◁ ((assocCounit (S' ⊗ R) R' S).hom ▷ (braid (S' ⊗ R) (R' ⊗ S) ≫ assoc R' S (S' ⊗ R)))) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((assocInv R' S (S' ⊗ R) ◁ ((syllepsis (R' ⊗ S) (S' ⊗ R)).hom ▷ assoc R' S (S' ⊗ R))) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((assocCounit R' S (S' ⊗ R)).hom ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit R' S (S' ⊗ R)).hom ▷ (braid (R' ⊗ S) (S' ⊗ R) ≫ (assocInv (S' ⊗ R) R' S ≫ hexRTgt (S' ⊗ R) R' S) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assoc R' S (S' ⊗ R) ◁ (((hexSSrc R' S (S' ⊗ R) ◁ (hexR (S' ⊗ R) R' S).inv ≫ (hexS R' S (S' ⊗ R)).hom ▷ hexRSrc (S' ⊗ R) R' S) ≫ (hexS R' S (S' ⊗ R)).inv ▷ hexRSrc (S' ⊗ R) R' S) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assoc R' S (S' ⊗ R) ◁ (((assocInv R' S (S' ⊗ R) ≫ braid (R' ⊗ S) (S' ⊗ R)) ◁ ((assocCounit (S' ⊗ R) R' S).hom ▷ (braid (S' ⊗ R) (R' ⊗ S) ≫ assoc R' S (S' ⊗ R)))) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((assocInv R' S (S' ⊗ R) ◁ ((syllepsis (R' ⊗ S) (S' ⊗ R)).hom ▷ assoc R' S (S' ⊗ R))) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((assocCounit R' S (S' ⊗ R)).hom ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ 𝟙 _ := by
        simp only [Category.assoc, hom_inv_whiskerRight, Category.comp_id]
    _ = 𝟙 _ ⊗≫ (assocUnit R' S (S' ⊗ R)).hom ▷ (braid (R' ⊗ S) (S' ⊗ R) ≫ (assocInv (S' ⊗ R) R' S ≫ hexRTgt (S' ⊗ R) R' S) ≫ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((((hexS R' S (S' ⊗ R)).hom ▷ hexRTgt (S' ⊗ R) R' S ≫ hexSTgt R' S (S' ⊗ R) ◁ (hexR (S' ⊗ R) R' S).inv) ≫ (hexS R' S (S' ⊗ R)).inv ▷ hexRSrc (S' ⊗ R) R' S) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assoc R' S (S' ⊗ R) ◁ (((assocInv R' S (S' ⊗ R) ≫ braid (R' ⊗ S) (S' ⊗ R)) ◁ ((assocCounit (S' ⊗ R) R' S).hom ▷ (braid (S' ⊗ R) (R' ⊗ S) ≫ assoc R' S (S' ⊗ R)))) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((assocInv R' S (S' ⊗ R) ◁ ((syllepsis (R' ⊗ S) (S' ⊗ R)).hom ▷ assoc R' S (S' ⊗ R))) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((assocCounit R' S (S' ⊗ R)).hom ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end BraidedMonoidalBicategory

end Cattrace
