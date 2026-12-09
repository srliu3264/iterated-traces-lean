import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor

/-!
# The cell `Θ` is a modification: the naturality of `cyclicShiftBraid` in its four slots

DAG node `lem_cyclic_shift_braid_naturality` (stage 3, PROVED, no `sorry`; G1 hand S15). The agent's lemma
behind Figure 6.14 of Campbell–Ponto (`literature/iterated_traces-src/iterated_traces.tex` line 1111, "all regions commute
by the naturality of the monoidal symmetry map"): quasistrictly `Θ` was a cast (`isCast_cyclicShiftBraid`) and its
naturality was free; over the fully weak classes (`coord/changes/weak_classes.md`, design (P)) the weak swaps-compose
residue twins carry `Θ` at a 0-cell block past the opening cells that change that block by a 1-cell, which is exactly
this axiom at that 1-cell (users: `lem_shadow_three_block_swaps_compose_lower_weak`, its transports (A), (B) —
`lem_three_block_swaps_transport_bot` / `_top` — through the two one-slot corollaries below).

## The words and the cells

Over `[SyllepticMonoidalBicategoryStructWeak B]` (the binder of `cyclicShiftBraid` itself: the braided structure and the
two syllepsis components `ν_{R',R⊗S'}`, `ν_{R'⊗R,S'}` are all that `Θ` is made of; no symmetry axiom enters the statement or
the planned proof — the users, over `[SymmetricMonoidalBicategoryWeak B]`, read it through the class hierarchy), for
0-cells `R R' S S'`:

* `P_{R,S} = cyclicShift R R' S S' : (R ⊗ S') ⊗ (S ⊗ R') → (R' ⊗ R) ⊗ (S' ⊗ S)`
  `= a•_{R⊗S',S,R'} ⊙ b_{(R⊗S')⊗S,R'} ⊙ a•_{R',R⊗S',S} ⊙ (a•_{R',R,S'} ⊗ U_S) ⊙ a_{R'⊗R,S',S}` (the last factor `R'` carried to the
  front; `def_shadow_rearrangement_either_side_lower` (N));
* `Θ_{R,S} = cyclicShiftBraid R R' S S' : W_src ≅ W_tgt` with the two coherence words
  `W_src(R,R',S,S') = b_{S⊗R',R⊗S'} ⊙ P_{R,S}` and `W_tgt(R,R',S,S') = P_{S,R} ⊙ b_{S'⊗S,R'⊗R}`, both
  `(S ⊗ R') ⊗ (R ⊗ S') → (R' ⊗ R) ⊗ (S' ⊗ S)` (`lem_cyclic_shift_braiding_compat`; `Θ = Θ_L ; Θ_R⁻¹`, sixteen factors:
  the hexagon modifications `S_{S,R',Z}`, `S_{Z,S,R'}`, `R_{S,Z,R'}`, `S_{S,W,S'}`, `S_{S',S,W}`, `R_{S,S',W}`, the pentagonators
  `cyclicShiftPentR0`, `cyclicShiftPentR3`, `cyclicShiftHexR4`, the unit and counit of `a`, the pseudonaturality of `b` at
  `a`, `a•`, and `ν` twice).

For 1-cells `f : R ⟶ R₁`, `f' : R' ⟶ R₁'`, `g : S ⟶ S₁`, `g' : S' ⟶ S₁'` the pseudonaturality 2-cells of the two words
(Mathlib's direction, `σ_f : F f ⊙ σ_Y ≅ σ_X ⊙ G f`) are the `compNat` pastings of their factors' cells
(`lem_strong_trans_naturality_composite` (1): the cell of a composite transformation is the pasting of its factors' cells;
the whiskered factor `a•_{R',R,S'} ⊗ U_S` through `whiskerNatRight`, `def_pseudonatural_transformation_whisker`):

* `cyclicShiftNat f f' g g' : ((f ⊗ g') ⊗ (g ⊗ f')) ⊙ P_{R₁,S₁} ≅ P_{R,S} ⊙ ((f' ⊗ f) ⊗ (g' ⊗ g))` — `assocInvNat`, `braidNat`,
  `assocInvNat`, `whiskerNatRight (assocInvNat …) g`, `assocNat` along the five factors of `P`;
* `cyclicShiftSrcNat f f' g g' = compNat (braidNat (g ⊗ f') (f ⊗ g')) (cyclicShiftNat f f' g g')` (the cell of `W_src`);
* `cyclicShiftTgtNat f f' g g' = compNat (cyclicShiftNat g g' f f') (braidNat (g' ⊗ g) (f' ⊗ f))` (the cell of `W_tgt`).

## The claim

`cyclicShiftBraid_naturality`: `((g ⊗ f') ⊗ (f ⊗ g')) ◁ Θ_{R₁,S₁} ≫ (cyclicShiftTgtNat f f' g g').hom =
(cyclicShiftSrcNat f f' g g').hom ≫ Θ_{R,S} ▷ ((f' ⊗ f) ⊗ (g' ⊗ g))` — the modification axiom at the 1-cell `(f, f', g, g')`
of `B⁴` (Mathlib's `Modification.naturality`; the library's `IsModif` of `Cattrace.Bicategory.ComponentModification`:
`cyclicShiftBraid_isModif`). Equivalently `Θ` is the component family of an invertible modification between the composite
pseudonatural transformations `W_src`, `W_tgt : ((R,R',S,S') ↦ (S ⊗ R') ⊗ (R ⊗ S')) ⇒ ((R,R',S,S') ↦ (R' ⊗ R) ⊗ (S' ⊗ S))`.

Edge tests (the node's). All four letters identities: both sides are `Θ_{R,S}` conjugated by the cells of the words at
identity letters — genuine over weak B (`braidNat (𝟙) (𝟙)`, `assocNat (𝟙) (𝟙) (𝟙)` were QS.2 casts quasistrictly), and the
equation holds by the naturality of those unit cells — consistent, not vacuous. `R = S`, `R' = S'`: `W_src` and `W_tgt` are
still different coherence 1-cells and the claim is still a statement about `Θ` (not an identity).

## The two one-slot corollaries (the transports' citations)

The axiom at a one-slot letter, `(f, 𝟙, 𝟙, 𝟙)` for the slot of the first block's 0-cell and `(𝟙, 𝟙, f, 𝟙)` for the
second block's, after the UNIT-CONSTRAINT BOOKKEEPING: at identity letters the cells of the words are unit constraints
(`ι`, `tensorIdLeft`, `tensorIdRight`) and the unitors of `⊙`, which cancel against the unit-constraint cells that the
opening cells `strandShiftFirst` / `strandShiftSecond` of `Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells` (namespace `Cattrace.ShadowDatum`)
(the pseudonaturality of `P` in ONE strand, (w4)/(w5) of `def_shadow_three_block_necklace_lower`) already contain; so the
one-slot cells of `W_src`, `W_tgt` are `compNat`s of `braidNat` at the one-slot letter with `strandShiftFirst` /
`strandShiftSecond`:

* `cyclicShiftBraid_naturality_slotFirst (X X' Y Y' Z) (f : Z ⟶ X)` — `Θ_{X,Y}` at the slot `X` (the lower twin's (A):
  `Θ_{R,S}` at `φ_P : V → R`, the cells `strandShiftFirst R R' S S' V φ_P` / `strandShiftSecond S S' R R' V φ_P`;
  quasistrictly `stbs_lowB_ctx`);
* `cyclicShiftBraid_naturality_slotSecond (X X' Y Y' Z) (f : Z ⟶ Y)` — `Θ_{X,Y}` at the slot `Y` (the lower twin's (B):
  `Θ_{R,P}` at `φ_S : W → P`, the cells `strandShiftSecond R R' P P' W φ_S` / `strandShiftFirst P P' R R' W φ_S`;
  quasistrictly `stbs_lowA_ctx`, `stbs_upA_theta`).

Both are PROVED from the axiom at the one-slot letter `(f, 𝟙, 𝟙, 𝟙)` resp. `(𝟙, 𝟙, f, 𝟙)` (`cyclicShiftBraid_isModif`),
transported along the unit-constraint letter isomorphisms (`IsModif.conjLetters`): `strandShiftFirst_eq` and
`strandShiftSecond_eq` identify the opening cells with the axiom's one-slot cells `cyclicShiftNat` conjugated by `ι`
(section `Bookkeeping` below), and `braidNat_unitLeft` / `braidNat_unitRight` do the same for the braiding at a compound
unit letter.

## Proof (the node's steps 1-6, carried out below)

1. THE FACTORS: `Θ = cyclicShiftBraidL ≪≫ (cyclicShiftBraidR).symm`, each a `≪⊗≫`-glued composite of whiskered cells.
2. EACH FACTOR IS A MODIFICATION between the transformations of its boundary words, by the library's `IsModif` facts:
   `hexR_isModif`, `hexS_isModif`, `hexRVar₁_isModif`, `hexSVar₁_isModif` (and the (V1)-(V4) variations,
   `lem_variation_of_modification`), the pentagonator's naturality through `pentRev` / `pentVar`, `assocUnit_isModif`,
   `assocCounit_isModif`, `braidNat_interchange`, `whiskerLeftEquivCounit_isModif` of `syllepsis_isModif`
   (`Cattrace.Bicategory.Monoidal.ModificationAxioms`, `BraidingNaturalityTensorFactor`, `ThreeBlockBraiding`).
   The `IsModif` facts of the three multiply-varied cells `cyclicShiftPentR0`, `cyclicShiftPentR3`, `cyclicShiftHexR4`
   (missing in the library, G4's review) are `cyclicShiftPentR0_isModif`, `cyclicShiftPentR3_isModif`,
   `cyclicShiftHexR4_isModif` below, by the inlined (V1)-(V4) chains of `lem_variation_of_modification` (the generic
   `IsModif.varSrcFirst/…` lemmas live only in the parked `SlotUnitForms.Modif`), with the new brick
   `whiskerLeftEquivUnit_isModif_letter` for the unit of a whiskered equivalence at a varying letter.
3. CLOSURE: `IsModif.whiskerLeft`, `IsModif.whiskerRight`, `IsModif.bicategoricalIsoComp`, inverse and vertical composition.
4. ASSEMBLY as `threeBlockXi'_naturality` (`ThreeBlockBraiding`): `cyclicShiftBraidL_isModif` (eight factors) and
   `cyclicShiftBraidR_isModif` (twelve factors), whiskered into place and glued, the junctions closed by `bicategory`;
   `cyclicShiftBraid_naturality` is their composite through `Mid` (`cyclicShiftMidNat`).
5. The one-slot instances the residue twins use. 6. The two corollaries by the unit-constraint bookkeeping (section
   `Bookkeeping`).
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

section Words

variable {R R₁ R' R₁' S S₁ S' S₁' : B} (f : R ⟶ R₁) (f' : R' ⟶ R₁') (g : S ⟶ S₁) (g' : S' ⟶ S₁')

/-- The pseudonaturality 2-cell of the cyclic shift `P_{R,S} = cyclicShift R R' S S'` at the 1-cell `(f, f', g, g')` of
`B⁴`: `((f ⊗ g') ⊗ (g ⊗ f')) ⊙ P_{R₁,S₁} ≅ P_{R,S} ⊙ ((f' ⊗ f) ⊗ (g' ⊗ g))`, the `compNat` pasting of the cells of its five
factors `a•`, `b`, `a•`, `a• ⊗ U`, `a` (`lem_strong_trans_naturality_composite` (1); the whiskered factor by
`whiskerNatRight`). -/
def cyclicShiftNat :
    ((f ⊗ₘ g') ⊗ₘ (g ⊗ₘ f')) ≫ cyclicShift R₁ R₁' S₁ S₁' ≅ cyclicShift R R' S S' ≫ ((f' ⊗ₘ f) ⊗ₘ (g' ⊗ₘ g)) :=
  compNat (assocInvNat (f ⊗ₘ g') g f')
    (compNat (braidNat ((f ⊗ₘ g') ⊗ₘ g) f')
      (compNat (assocInvNat f' (f ⊗ₘ g') g)
        (compNat (whiskerNatRight (assocInvNat f' f g') g) (assocNat (f' ⊗ₘ f) g' g))))

/-- The pseudonaturality 2-cell of the source word `W_src(R,R',S,S') = b_{S⊗R',R⊗S'} ⊙ P_{R,S}` of `Θ` at `(f, f', g, g')`:
`((g ⊗ f') ⊗ (f ⊗ g')) ⊙ W_src(R₁,…) ≅ W_src(R,…) ⊙ ((f' ⊗ f) ⊗ (g' ⊗ g))`. -/
def cyclicShiftSrcNat :
    ((g ⊗ₘ f') ⊗ₘ (f ⊗ₘ g')) ≫ (braid (S₁ ⊗ R₁') (R₁ ⊗ S₁') ≫ cyclicShift R₁ R₁' S₁ S₁') ≅
      (braid (S ⊗ R') (R ⊗ S') ≫ cyclicShift R R' S S') ≫ ((f' ⊗ₘ f) ⊗ₘ (g' ⊗ₘ g)) :=
  compNat (braidNat (g ⊗ₘ f') (f ⊗ₘ g')) (cyclicShiftNat f f' g g')

/-- The pseudonaturality 2-cell of the target word `W_tgt(R,R',S,S') = P_{S,R} ⊙ b_{S'⊗S,R'⊗R}` of `Θ` at `(f, f', g, g')`:
`((g ⊗ f') ⊗ (f ⊗ g')) ⊙ W_tgt(R₁,…) ≅ W_tgt(R,…) ⊙ ((f' ⊗ f) ⊗ (g' ⊗ g))`. -/
def cyclicShiftTgtNat :
    ((g ⊗ₘ f') ⊗ₘ (f ⊗ₘ g')) ≫ (cyclicShift S₁ S₁' R₁ R₁' ≫ braid (S₁' ⊗ S₁) (R₁' ⊗ R₁)) ≅
      (cyclicShift S S' R R' ≫ braid (S' ⊗ S) (R' ⊗ R)) ≫ ((f' ⊗ₘ f) ⊗ₘ (g' ⊗ₘ g)) :=
  compNat (cyclicShiftNat g g' f f') (braidNat (g' ⊗ₘ g) (f' ⊗ₘ f))

/-- The pseudonaturality 2-cell of the middle word `Mid = cyclicShiftMid R R' S S'` of `Θ = Θ_L ; Θ_R⁻¹` at `(f, f', g, g')`:
`((g ⊗ f') ⊗ (f ⊗ g')) ⊙ Mid(R₁,…) ≅ Mid(R,…) ⊙ ((f' ⊗ f) ⊗ (g' ⊗ g))`, the `compNat` pasting of the cells of its four factors
`a`, `b`, `a• ⊗ U`, `a`. -/
def cyclicShiftMidNat :
    ((g ⊗ₘ f') ⊗ₘ (f ⊗ₘ g')) ≫ cyclicShiftMid R₁ R₁' S₁ S₁' ≅ cyclicShiftMid R R' S S' ≫ ((f' ⊗ₘ f) ⊗ₘ (g' ⊗ₘ g)) :=
  compNat (assocNat g f' (f ⊗ₘ g'))
    (compNat (braidNat g (f' ⊗ₘ (f ⊗ₘ g')))
      (compNat (whiskerNatRight (assocInvNat f' f g') g) (assocNat (f' ⊗ₘ f) g' g)))

/-- `Θ_L = cyclicShiftBraidL` is a modification `W_src ⇛ Mid` (proof plan 1-4 for the eight factors of `Θ_L`: `S'_1` twice
(`hexSVarFirst_isModif`), `R⁻¹` (`hexR_isModif`), the counit and the inverse unit of `a` (`assocCounit_isModif`,
`assocUnit_isModif`), the interchanger of `b` with `b_{(z,f')}` (`braidNat_interchange`) and the whiskered syllepsis
(`whiskerLeftEquivCounit_isModif` of `syllepsis_naturality`), whiskered into place and glued by `IsModif.bicategoricalIsoComp`,
the junctions closed by `bicategory`). -/
theorem cyclicShiftBraidL_isModif :
    IsModif (cyclicShiftSrcNat f f' g g') (cyclicShiftMidNat f f' g g')
      (cyclicShiftBraidL R₁ R₁' S₁ S₁').hom (cyclicShiftBraidL R R' S S').hom := by
  have hb := braidNat_interchange (ρ_ g ≪≫ (λ_ g).symm) (braidNat (f ⊗ₘ g') f')
  rw [← whiskerNatLeft_eq_postNat, ← whiskerNatRight_eq_postNat] at hb
  have hν : IsModif (compNat (braidNat f' (f ⊗ₘ g')) (braidNat (f ⊗ₘ g') f')) (idNat (f' ⊗ₘ (f ⊗ₘ g')))
      (syllepsis R₁' (R₁ ⊗ S₁')).hom (syllepsis R' (R ⊗ S')).hom :=
    SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality f' (f ⊗ₘ g')
  unfold cyclicShiftBraidL cyclicShiftSrcNat cyclicShiftNat cyclicShiftMidNat
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
    -- L1
    ((hexSVarFirst_isModif g f' (f ⊗ₘ g')).whiskerRight
      (compNat (braidNat ((f ⊗ₘ g') ⊗ₘ g) f') (compNat (assocInvNat f' (f ⊗ₘ g') g)
        (compNat (whiskerNatRight (assocInvNat f' f g') g) (assocNat (f' ⊗ₘ f) g' g))))) ?_
    (IsModif.bicategoricalIsoComp
    -- L2
    (((hexSVarFirst_isModif (f ⊗ₘ g') g f').whiskerRight
      (compNat (whiskerNatRight (assocInvNat f' f g') g) (assocNat (f' ⊗ₘ f) g' g))).whiskerLeft
      (compNat (assocNat g f' (f ⊗ₘ g')) (hexSTgtNat g f' (f ⊗ₘ g')))) ?_
    (IsModif.bicategoricalIsoComp
    -- L3: `R⁻¹`
    (((hexR_isModif g (f ⊗ₘ g') f').symm.whiskerRight
      (compNat (assocInvNat (f ⊗ₘ g') f' g) (compNat (whiskerNatRight (braidNat (f ⊗ₘ g') f') g)
        (compNat (whiskerNatRight (assocInvNat f' f g') g) (assocNat (f' ⊗ₘ f) g' g))))).whiskerLeft
      (compNat (assocNat g f' (f ⊗ₘ g')) (compNat (whiskerNatLeft g (braidNat f' (f ⊗ₘ g')))
        (assocInvNat g (f ⊗ₘ g') f')))) ?_
    (IsModif.bicategoricalIsoComp
    -- L3: the counit of `a`
    (((assocCounit_isModif g (f ⊗ₘ g') f').whiskerRight
      (compNat (braidNat g ((f ⊗ₘ g') ⊗ₘ f')) (compNat (assocNat (f ⊗ₘ g') f' g)
        (compNat (assocInvNat (f ⊗ₘ g') f' g) (compNat (whiskerNatRight (braidNat (f ⊗ₘ g') f') g)
          (compNat (whiskerNatRight (assocInvNat f' f g') g) (assocNat (f' ⊗ₘ f) g' g))))))).whiskerLeft
      (compNat (assocNat g f' (f ⊗ₘ g')) (whiskerNatLeft g (braidNat f' (f ⊗ₘ g'))))) ?_
    (IsModif.bicategoricalIsoComp
    -- L3: the inverse unit of `a`
    (((assocUnit_isModif (f ⊗ₘ g') f' g).symm.whiskerRight
      (compNat (whiskerNatRight (braidNat (f ⊗ₘ g') f') g)
        (compNat (whiskerNatRight (assocInvNat f' f g') g) (assocNat (f' ⊗ₘ f) g' g)))).whiskerLeft
      (compNat (assocNat g f' (f ⊗ₘ g')) (compNat (whiskerNatLeft g (braidNat f' (f ⊗ₘ g')))
        (braidNat g ((f ⊗ₘ g') ⊗ₘ f'))))) ?_
    (IsModif.bicategoricalIsoComp
    -- L4
    ((hb.symm.whiskerRight (compNat (whiskerNatRight (assocInvNat f' f g') g) (assocNat (f' ⊗ₘ f) g' g))).whiskerLeft
      (compNat (assocNat g f' (f ⊗ₘ g')) (whiskerNatLeft g (braidNat f' (f ⊗ₘ g'))))) ?_
    (IsModif.bicategoricalIsoComp
    -- L5
    (((whiskerLeftEquivCounit_isModif hν g).whiskerRight
      (compNat (braidNat g (f' ⊗ₘ (f ⊗ₘ g'))) (compNat (whiskerNatRight (assocInvNat f' f g') g)
        (assocNat (f' ⊗ₘ f) g' g)))).whiskerLeft (assocNat g f' (f ⊗ₘ g'))) ?_
    (IsModif.id _))))))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, hexSTgtNat, hexRSrcNat, hexRTgtNat]
    bicategory

/-- The unit `whiskerLeftEquivUnit W η : 𝟙 (W ⊗ Y) ≅ (U_W ⊗ s) ⊙ (U_W ⊗ s')` of the whiskered adjoint equivalence satisfies the
modification axiom at a VARYING letter `w : W ⟶ W'` in the whiskering slot (and `g₀ : Y ⟶ Y'` in the other): from `idNat (w ⊗ g₀)`
to `compNat (whiskerNatLeft w n) (whiskerNatLeft w n')`, as soon as the unit `η` satisfies it from `idNat g₀` to `compNat n n'`.
It generalizes `whiskerLeftEquivUnit_isModif` of `Cattrace.Bicategory.Monoidal.ModificationAxioms`, stated there at the identity
letter `𝟙 W` only; its natural home is that module (G1's), to be moved there in a later proofs-only re-land. Proof: the four
factors of `whiskerLeftEquivUnit` are the inverse unit constraint of `⊗`, `⊗.map₂` of the product squares `(idNat w, η)` and
`((λ_ (𝟙 W))⁻¹, 𝟙)`, and the composition constraint of `⊗` (`IsModif.mapId`, `IsModif.map₂`, `IsModif.mapComp`), as for
`whiskerLeftEquivCounit_isModif`. -/
theorem whiskerLeftEquivUnit_isModif_letter {W W' Y Y' Z Z' : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} {s₁ : Y' ⟶ Z'}
    {s₁' : Z' ⟶ Y'} {η : 𝟙 Y ≅ s ≫ s'} {η₁ : 𝟙 Y' ≅ s₁ ≫ s₁'} {g₀ : Y ⟶ Y'} {k : Z ⟶ Z'} {n : g₀ ≫ s₁ ≅ s ≫ k}
    {n' : k ≫ s₁' ≅ s' ≫ g₀} (h : IsModif (idNat g₀) (compNat n n') η₁.hom η.hom) (w : W ⟶ W') :
    IsModif (idNat (w ⊗ₘ g₀)) (compNat (whiskerNatLeft w n) (whiskerNatLeft w n'))
      (whiskerLeftEquivUnit W' η₁).hom (whiskerLeftEquivUnit W η).hom := by
  have h1 := (IsModif.mapId (tensorFun B) (w ×ₘ g₀)).symm
  have h2 : IsModif (x := w ×ₘ g₀) (s := 𝟙 W' ×ₘ 𝟙 Y') (s' := 𝟙 W' ×ₘ (s₁ ≫ s₁'))
      (t := 𝟙 W ×ₘ 𝟙 Y) (t' := 𝟙 W ×ₘ (s ≫ s')) (y := w ×ₘ g₀)
      (idNat (w ×ₘ g₀)) (Iso.prod (idNat w) (compNat n n'))
      (𝟙 (𝟙 W') ×ₘ η₁.hom) (𝟙 (𝟙 W) ×ₘ η.hom) := by
    unfold IsModif
    refine Prod.ext ?_ ?_
    · show (w ◁ 𝟙 (𝟙 W')) ≫ (idNat w).hom = (idNat w).hom ≫ 𝟙 (𝟙 W) ▷ w
      simp
    · exact h.eq
  have h3 : IsModif (x := w ×ₘ g₀) (s := 𝟙 W' ×ₘ (s₁ ≫ s₁')) (s' := (𝟙 W' ×ₘ s₁) ≫ (𝟙 W' ×ₘ s₁'))
      (t := 𝟙 W ×ₘ (s ≫ s')) (t' := (𝟙 W ×ₘ s) ≫ (𝟙 W ×ₘ s')) (y := w ×ₘ g₀)
      (Iso.prod (idNat w) (compNat n n'))
      (compNat (Iso.prod (idNat w) n : (w ×ₘ g₀) ≫ (𝟙 W' ×ₘ s₁) ≅ (𝟙 W ×ₘ s) ≫ (w ×ₘ k))
        (Iso.prod (idNat w) n' : (w ×ₘ k) ≫ (𝟙 W' ×ₘ s₁') ≅ (𝟙 W ×ₘ s') ≫ (w ×ₘ g₀)))
      ((λ_ (𝟙 W')).inv ×ₘ 𝟙 (s₁ ≫ s₁')) ((λ_ (𝟙 W)).inv ×ₘ 𝟙 (s ≫ s')) := by
    unfold IsModif
    refine Prod.ext ?_ ?_
    · exact (IsModif.leftUnitor_inv (idNat w)).eq
    · show (g₀ ◁ 𝟙 (s₁ ≫ s₁')) ≫ (compNat n n').hom = (compNat n n').hom ≫ 𝟙 (s ≫ s') ▷ g₀
      simp
  have h4 := IsModif.mapComp (tensorFun B)
    (Iso.prod (idNat w) n : (w ×ₘ g₀) ≫ (𝟙 W' ×ₘ s₁) ≅ (𝟙 W ×ₘ s) ≫ (w ×ₘ k))
    (Iso.prod (idNat w) n' : (w ×ₘ k) ≫ (𝟙 W' ×ₘ s₁') ≅ (𝟙 W ×ₘ s') ≫ (w ×ₘ g₀))
  have H := h1.comp ((h2.map₂ (tensorFun B)).comp ((h3.map₂ (tensorFun B)).comp h4))
  have e : ∀ (W : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s'),
      (whiskerLeftEquivUnit W η).hom =
        ((tensorFun B).mapId (W, Y)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η.hom) ≫
          (tensorFun B).map₂ ((λ_ (𝟙 W)).inv ×ₘ 𝟙 (s ≫ s')) ≫
          ((tensorFun B).mapComp (𝟙 W ×ₘ s) (𝟙 W ×ₘ s')).hom := by
    intros
    simp only [whiskerLeftEquivUnit, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [e, e]
  exact H

/-- `cyclicShiftPentR0` (the pentagonator `π_{S',S,R',R}` varied by (V1) along `a_{S',S,R'} ⊗ R`, (V1) along `a_{S',Q,R}` and
(V4) along `a_{S',S,W}`) is a modification between the transformations of its two words, at `(f, f', g, g')`: from the cell
of `(U_{S'} ⊗ a_{S,R',R}) ⊙ a•_{S',S,W}` to the cell of `a•_{S',Q,R} ⊙ (a•_{S',S,R'} ⊗ R) ⊙ a_{S'⊗S,R',R}` (plan step 2, a missing
`IsModif` fact; `pentagonator_isModif` carried through the three variations by the inlined (V1)/(V4) chains of
`lem_variation_of_modification`, with `whiskerRightEquivCounit_isModif`, `assocCounit_isModif`, `assocUnit_isModif`). -/
theorem cyclicShiftPentR0_isModif :
    IsModif (compNat (whiskerNatLeft g' (assocNat g f' f)) (assocInvNat g' g (f' ⊗ₘ f)))
      (compNat (assocInvNat g' (g ⊗ₘ f') f)
        (compNat (whiskerNatRight (assocInvNat g' g f') f) (assocNat (g' ⊗ₘ g) f' f)))
      (cyclicShiftPentR0 R₁ R₁' S₁ S₁').hom (cyclicShiftPentR0 R R' S S').hom := by
  have hπ := pentagonator_isModif g' g f' f
  unfold pentSrcNat pentTgtNat at hπ
  -- (V1) along `a_{S',S,R'} ⊗ R`
  have hb : IsModif (compNat (assocNat g' (g ⊗ₘ f') f) (whiskerNatLeft g' (assocNat g f' f)))
      (compNat (whiskerNatRight (assocInvNat g' g f') f)
        (compNat (assocNat (g' ⊗ₘ g) f' f) (assocNat g' g (f' ⊗ₘ f))))
      (varSrcFirst (whiskerRightEquivCounit (assocCounit S₁' S₁ R₁') R₁) (pentagonator S₁' S₁ R₁' R₁)).hom
      (varSrcFirst (whiskerRightEquivCounit (assocCounit S' S R') R) (pentagonator S' S R' R)).hom := by
    unfold varSrcFirst
    exact (IsModif.leftUnitor_inv _).comp
      (((whiskerRightEquivCounit_isModif (assocCounit_isModif g' g f') f).symm.whiskerRight _).comp
        ((IsModif.associator _ _ _).comp (hπ.whiskerLeft _)))
  -- (V1) along `a_{S',Q,R}`
  have hc : IsModif (whiskerNatLeft g' (assocNat g f' f))
      (compNat (assocInvNat g' (g ⊗ₘ f') f) (compNat (whiskerNatRight (assocInvNat g' g f') f)
        (compNat (assocNat (g' ⊗ₘ g) f' f) (assocNat g' g (f' ⊗ₘ f)))))
      (varSrcFirst (assocCounit S₁' (S₁ ⊗ R₁') R₁)
        (varSrcFirst (whiskerRightEquivCounit (assocCounit S₁' S₁ R₁') R₁) (pentagonator S₁' S₁ R₁' R₁))).hom
      (varSrcFirst (assocCounit S' (S ⊗ R') R)
        (varSrcFirst (whiskerRightEquivCounit (assocCounit S' S R') R) (pentagonator S' S R' R))).hom := by
    unfold varSrcFirst
    exact (IsModif.leftUnitor_inv _).comp (((assocCounit_isModif g' (g ⊗ₘ f') f).symm.whiskerRight _).comp
      ((IsModif.associator _ _ _).comp (hb.whiskerLeft _)))
  -- the rebracketing `≪⊗≫ Iso.refl`
  have hd : IsModif (whiskerNatLeft g' (assocNat g f' f))
      (compNat (compNat (assocInvNat g' (g ⊗ₘ f') f)
        (compNat (whiskerNatRight (assocInvNat g' g f') f) (assocNat (g' ⊗ₘ g) f' f))) (assocNat g' g (f' ⊗ₘ f)))
      (varSrcFirst (assocCounit S₁' (S₁ ⊗ R₁') R₁)
        (varSrcFirst (whiskerRightEquivCounit (assocCounit S₁' S₁ R₁') R₁) (pentagonator S₁' S₁ R₁' R₁)) ≪⊗≫
        Iso.refl ((assocInv S₁' (S₁ ⊗ R₁') R₁ ≫ (assocInv S₁' S₁ R₁' ⊗ₘ 𝟙 R₁) ≫ assoc (S₁' ⊗ S₁) R₁' R₁) ≫
          assoc S₁' S₁ (R₁' ⊗ R₁))).hom
      (varSrcFirst (assocCounit S' (S ⊗ R') R)
        (varSrcFirst (whiskerRightEquivCounit (assocCounit S' S R') R) (pentagonator S' S R' R)) ≪⊗≫
        Iso.refl ((assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≫
          assoc S' S (R' ⊗ R))).hom := by
    refine IsModif.bicategoricalIsoComp hc ?_ (IsModif.id _)
    unfold IsModif
    simp only [compNat_hom]
    bicategory
  -- (V4) along `a_{S',S,W}`
  unfold cyclicShiftPentR0 varTgtLast
  exact (hd.whiskerRight _).comp ((IsModif.associator _ _ _).comp
    (((assocUnit_isModif g' g (f' ⊗ₘ f)).symm.whiskerLeft _).comp (IsModif.rightUnitor _)))

/-- `cyclicShiftPentR3` (the pentagonator `π_{S,R',R,S'}` varied by (V2) along `a_{Q,R,S'}` and (V3) along `S ⊗ a_{R',R,S'}`) is a
modification at `(f, f', g, g')`: from the cell of `a•_{Q,R,S'} ⊙ (a_{S,R',R} ⊗ S') ⊙ a_{S,W,S'}` to the cell of
`a_{S,R',Z} ⊙ (U_S ⊗ a•_{R',R,S'})` (plan step 2, a missing `IsModif` fact; `pentagonator_isModif` through (V2) with
`assocCounit_isModif` and (V3) with `whiskerLeftEquivUnit_isModif_letter` of `assocUnit_isModif`). -/
theorem cyclicShiftPentR3_isModif :
    IsModif (compNat (assocInvNat (g ⊗ₘ f') f g')
        (compNat (whiskerNatRight (assocNat g f' f) g') (assocNat g (f' ⊗ₘ f) g')))
      (compNat (assocNat g f' (f ⊗ₘ g')) (whiskerNatLeft g (assocInvNat f' f g')))
      (cyclicShiftPentR3 R₁ R₁' S₁ S₁').hom (cyclicShiftPentR3 R R' S S').hom := by
  have hπ := pentagonator_isModif g f' f g'
  unfold pentSrcNat pentTgtNat at hπ
  -- (V2) along `a_{Q,R,S'}`
  have ha : IsModif (compNat (assocInvNat (g ⊗ₘ f') f g')
        (compNat (whiskerNatRight (assocNat g f' f) g')
          (compNat (assocNat g (f' ⊗ₘ f) g') (whiskerNatLeft g (assocNat f' f g')))))
      (assocNat g f' (f ⊗ₘ g'))
      (varTgtFirst (assocCounit (S₁ ⊗ R₁') R₁ S₁') (pentagonator S₁ R₁' R₁ S₁')).hom
      (varTgtFirst (assocCounit (S ⊗ R') R S') (pentagonator S R' R S')).hom := by
    unfold varTgtFirst
    exact (hπ.whiskerLeft _).comp ((IsModif.associator_inv _ _ _).comp
      (((assocCounit_isModif (g ⊗ₘ f') f g').whiskerRight _).comp (IsModif.leftUnitor _)))
  -- the rebracketing `Iso.refl ≪⊗≫`
  have hb : IsModif (compNat (compNat (assocInvNat (g ⊗ₘ f') f g')
        (compNat (whiskerNatRight (assocNat g f' f) g') (assocNat g (f' ⊗ₘ f) g')))
        (whiskerNatLeft g (assocNat f' f g')))
      (assocNat g f' (f ⊗ₘ g'))
      (Iso.refl ((assocInv (S₁ ⊗ R₁') R₁ S₁' ≫ (assoc S₁ R₁' R₁ ⊗ₘ 𝟙 S₁') ≫ assoc S₁ (R₁' ⊗ R₁) S₁') ≫
          (𝟙 S₁ ⊗ₘ assoc R₁' R₁ S₁')) ≪⊗≫
        varTgtFirst (assocCounit (S₁ ⊗ R₁') R₁ S₁') (pentagonator S₁ R₁' R₁ S₁')).hom
      (Iso.refl ((assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S') ≫
          (𝟙 S ⊗ₘ assoc R' R S')) ≪⊗≫
        varTgtFirst (assocCounit (S ⊗ R') R S') (pentagonator S R' R S')).hom := by
    refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ ha
    unfold IsModif
    simp only [compNat_hom]
    bicategory
  -- (V3) along `U_S ⊗ a_{R',R,S'}`
  unfold cyclicShiftPentR3 varSrcLast
  exact (IsModif.rightUnitor_inv _).comp
    (((whiskerLeftEquivUnit_isModif_letter (assocUnit_isModif f' f g') g).whiskerLeft _).comp
      ((IsModif.associator_inv _ _ _).comp (hb.whiskerRight _)))

/-- `cyclicShiftHexR4` (the hexagon `S_{S',S,W}` varied by (V1) along `a•_{S',S,W}` and (V3) along `a•_{W,S',S}`) is a modification
at `(f, f', g, g')`: from `b_{(g'⊗g, w)}` to the cell of `a_{S',S,W} ⊙ (S' ⊗ b_{S,W}) ⊙ a•_{S',W,S} ⊙ (b_{S',W} ⊗ S) ⊙ a_{W,S',S}`
(plan step 2, a missing `IsModif` fact; `hexSVarFirst_isModif` through (V3) with `assocCounit_isModif`). -/
theorem cyclicShiftHexR4_isModif :
    IsModif (braidNat (g' ⊗ₘ g) (f' ⊗ₘ f))
      (compNat (compNat (assocNat g' g (f' ⊗ₘ f)) (hexSTgtNat g' g (f' ⊗ₘ f))) (assocNat (f' ⊗ₘ f) g' g))
      (cyclicShiftHexR4 R₁ R₁' S₁ S₁').hom (cyclicShiftHexR4 R R' S S').hom := by
  unfold cyclicShiftHexR4 varSrcLast
  exact (IsModif.rightUnitor_inv _).comp (((assocCounit_isModif (f' ⊗ₘ f) g' g).symm.whiskerLeft _).comp
    ((IsModif.associator_inv _ _ _).comp ((hexSVarFirst_isModif g' g (f' ⊗ₘ f)).whiskerRight _)))

/-- `Θ_R = cyclicShiftBraidR` is a modification `W_tgt ⇛ Mid` (plan 1-4 for the twelve factors of `Θ_R`: `cyclicShiftPentR0⁻¹`,
the interchanger of `b` with `a_{(g,f',f)}`, `S'_1`, `cyclicShiftPentR3`, `cyclicShiftHexR4`, `R⁻¹`, the counit and inverse unit of
`a`, the interchanger of `b` with `b_{(g',w)}`, the whiskered syllepsis `ν_{W,S'}` and the interchanger of `b` with `a•_{(f',f,g')}`,
whiskered into place and glued by `IsModif.bicategoricalIsoComp`). -/
theorem cyclicShiftBraidR_isModif :
    IsModif (cyclicShiftTgtNat f f' g g') (cyclicShiftMidNat f f' g g')
      (cyclicShiftBraidR R₁ R₁' S₁ S₁').hom (cyclicShiftBraidR R R' S S').hom := by
  have hb1 := braidNat_interchange (assocNat g f' f) (ρ_ g' ≪≫ (λ_ g').symm)
  rw [← whiskerNatRight_eq_postNat, ← whiskerNatLeft_eq_postNat] at hb1
  have hb6 := braidNat_interchange (ρ_ g ≪≫ (λ_ g).symm) (braidNat g' (f' ⊗ₘ f))
  rw [← whiskerNatLeft_eq_postNat, ← whiskerNatRight_eq_postNat] at hb6
  have hb8 := braidNat_interchange (ρ_ g ≪≫ (λ_ g).symm) (assocInvNat f' f g')
  rw [← whiskerNatLeft_eq_postNat, ← whiskerNatRight_eq_postNat] at hb8
  have hν : IsModif (compNat (braidNat (f' ⊗ₘ f) g') (braidNat g' (f' ⊗ₘ f))) (idNat ((f' ⊗ₘ f) ⊗ₘ g'))
      (syllepsis (R₁' ⊗ R₁) S₁').hom (syllepsis (R' ⊗ R) S').hom :=
    SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality (f' ⊗ₘ f) g'
  unfold cyclicShiftBraidR cyclicShiftTgtNat cyclicShiftNat cyclicShiftMidNat
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
    -- R0
    (((cyclicShiftPentR0_isModif f f' g g').symm.whiskerRight (braidNat (g' ⊗ₘ g) (f' ⊗ₘ f))).whiskerLeft
      (compNat (assocInvNat (g ⊗ₘ f') f g') (braidNat ((g ⊗ₘ f') ⊗ₘ f) g'))) ?_
    (IsModif.bicategoricalIsoComp
    -- R1
    ((hb1.symm.whiskerRight (compNat (assocInvNat g' g (f' ⊗ₘ f)) (braidNat (g' ⊗ₘ g) (f' ⊗ₘ f)))).whiskerLeft
      (assocInvNat (g ⊗ₘ f') f g')) ?_
    (IsModif.bicategoricalIsoComp
    -- R2
    (((hexSVarFirst_isModif g (f' ⊗ₘ f) g').whiskerRight (braidNat (g' ⊗ₘ g) (f' ⊗ₘ f))).whiskerLeft
      (compNat (assocInvNat (g ⊗ₘ f') f g') (whiskerNatRight (assocNat g f' f) g'))) ?_
    (IsModif.bicategoricalIsoComp
    -- R3
    ((cyclicShiftPentR3_isModif f f' g g').whiskerRight
      (compNat (whiskerNatLeft g (braidNat (f' ⊗ₘ f) g')) (compNat (assocInvNat g g' (f' ⊗ₘ f))
        (compNat (whiskerNatRight (braidNat g g') (f' ⊗ₘ f)) (braidNat (g' ⊗ₘ g) (f' ⊗ₘ f)))))) ?_
    (IsModif.bicategoricalIsoComp
    -- R4
    ((cyclicShiftHexR4_isModif f f' g g').whiskerLeft
      (compNat (assocNat g f' (f ⊗ₘ g')) (compNat (whiskerNatLeft g (assocInvNat f' f g'))
        (compNat (whiskerNatLeft g (braidNat (f' ⊗ₘ f) g')) (compNat (assocInvNat g g' (f' ⊗ₘ f))
          (whiskerNatRight (braidNat g g') (f' ⊗ₘ f))))))) ?_
    (IsModif.bicategoricalIsoComp
    -- R5: `R⁻¹`
    (((hexR_isModif g g' (f' ⊗ₘ f)).symm.whiskerRight
      (compNat (assocInvNat g' (f' ⊗ₘ f) g) (compNat (whiskerNatRight (braidNat g' (f' ⊗ₘ f)) g)
        (assocNat (f' ⊗ₘ f) g' g)))).whiskerLeft
      (compNat (assocNat g f' (f ⊗ₘ g')) (compNat (whiskerNatLeft g (assocInvNat f' f g'))
        (compNat (whiskerNatLeft g (braidNat (f' ⊗ₘ f) g')) (assocInvNat g g' (f' ⊗ₘ f)))))) ?_
    (IsModif.bicategoricalIsoComp
    -- R5: the counit of `a`
    (((assocCounit_isModif g g' (f' ⊗ₘ f)).whiskerRight
      (compNat (braidNat g (g' ⊗ₘ (f' ⊗ₘ f))) (compNat (assocNat g' (f' ⊗ₘ f) g)
        (compNat (assocInvNat g' (f' ⊗ₘ f) g) (compNat (whiskerNatRight (braidNat g' (f' ⊗ₘ f)) g)
          (assocNat (f' ⊗ₘ f) g' g)))))).whiskerLeft
      (compNat (assocNat g f' (f ⊗ₘ g')) (compNat (whiskerNatLeft g (assocInvNat f' f g'))
        (whiskerNatLeft g (braidNat (f' ⊗ₘ f) g'))))) ?_
    (IsModif.bicategoricalIsoComp
    -- R5: the inverse unit of `a`
    (((assocUnit_isModif g' (f' ⊗ₘ f) g).symm.whiskerRight
      (compNat (whiskerNatRight (braidNat g' (f' ⊗ₘ f)) g) (assocNat (f' ⊗ₘ f) g' g))).whiskerLeft
      (compNat (assocNat g f' (f ⊗ₘ g')) (compNat (whiskerNatLeft g (assocInvNat f' f g'))
        (compNat (whiskerNatLeft g (braidNat (f' ⊗ₘ f) g')) (braidNat g (g' ⊗ₘ (f' ⊗ₘ f))))))) ?_
    (IsModif.bicategoricalIsoComp
    -- R6
    ((hb6.symm.whiskerRight (assocNat (f' ⊗ₘ f) g' g)).whiskerLeft
      (compNat (assocNat g f' (f ⊗ₘ g')) (compNat (whiskerNatLeft g (assocInvNat f' f g'))
        (whiskerNatLeft g (braidNat (f' ⊗ₘ f) g'))))) ?_
    (IsModif.bicategoricalIsoComp
    -- R7
    (((whiskerLeftEquivCounit_isModif hν g).whiskerRight
      (compNat (braidNat g ((f' ⊗ₘ f) ⊗ₘ g')) (assocNat (f' ⊗ₘ f) g' g))).whiskerLeft
      (compNat (assocNat g f' (f ⊗ₘ g')) (whiskerNatLeft g (assocInvNat f' f g')))) ?_
    (IsModif.bicategoricalIsoComp
    -- R8
    ((hb8.whiskerRight (assocNat (f' ⊗ₘ f) g' g)).whiskerLeft (assocNat g f' (f ⊗ₘ g'))) ?_
    (IsModif.id _))))))))))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, hexSTgtNat, hexRSrcNat, hexRTgtNat]
    bicategory

/-- **The modification axiom of `Θ`** (DAG node `lem_cyclic_shift_braid_naturality`, CLAIM): at the 1-cell `(f, f', g, g')`
of `B⁴`, `Θ_{R₁,S₁}` whiskered by the source letter and followed by the cell of `W_tgt` equals the cell of `W_src` followed
by `Θ_{R,S}` whiskered by the target letter — `Θ` is the component family of an invertible modification `W_src ⇛ W_tgt`
(Mathlib's `Modification.naturality`). Proof: `Θ = Θ_L ; Θ_R⁻¹` with `cyclicShiftBraidL_isModif`, `cyclicShiftBraidR_isModif`. -/
theorem cyclicShiftBraid_naturality :
    ((g ⊗ₘ f') ⊗ₘ (f ⊗ₘ g')) ◁ (cyclicShiftBraid R₁ R₁' S₁ S₁').hom ≫ (cyclicShiftTgtNat f f' g g').hom =
      (cyclicShiftSrcNat f f' g g').hom ≫ (cyclicShiftBraid R R' S S').hom ▷ ((f' ⊗ₘ f) ⊗ₘ (g' ⊗ₘ g)) := by
  have H : IsModif (cyclicShiftSrcNat f f' g g') (cyclicShiftTgtNat f f' g g')
      (cyclicShiftBraid R₁ R₁' S₁ S₁').hom (cyclicShiftBraid R R' S S').hom := by
    unfold cyclicShiftBraid
    exact (cyclicShiftBraidL_isModif f f' g g').comp (cyclicShiftBraidR_isModif f f' g g').symm
  exact H

/-- The claim in the library's `IsModif` form (`Cattrace.Bicategory.ComponentModification`): the same equation, as the
proof-side calculus states it. -/
theorem cyclicShiftBraid_isModif :
    IsModif (cyclicShiftSrcNat f f' g g') (cyclicShiftTgtNat f f' g g')
      (cyclicShiftBraid R₁ R₁' S₁ S₁').hom (cyclicShiftBraid R R' S S').hom :=
  cyclicShiftBraid_naturality f f' g g'

end Words

section Bookkeeping

/-! The unit-constraint bookkeeping behind the one-slot corollaries: the corollaries' squares are built from the opening cells
`strandShiftFirst` / `strandShiftSecond` (`Cattrace.ShadowDatum`), whose letters carry the unit 1-cells of the compound blocks
(`𝟙 (Y ⊗ X')`), while the axiom's squares carry the split letters (`𝟙 Y ⊗ 𝟙 X'`); the two differ by the unit constraints `ι` of `⊗`
(`tensorIdLeft`, `tensorIdRight`) at the ends of the words, which the generic lemmas below move through the squares. -/

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- Conjugating both squares of an `IsModif` by the same letter 2-isomorphisms (`u` at the source letter, `v` at the target
letter) preserves the axiom (the letters pass `θ`, `θ'` by `whisker_exchange`). -/
theorem IsModif.conjLetters {P Q R S : C} {x x' : P ⟶ Q} {y y' : S ⟶ R} (u : x' ≅ x) (v : y ≅ y')
    {s s' : Q ⟶ R} {t t' : P ⟶ S} {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'}
    (h : IsModif n n' θ θ') :
    IsModif (whiskerRightIso u s ≪≫ n ≪≫ whiskerLeftIso t v) (whiskerRightIso u s' ≪≫ n' ≪≫ whiskerLeftIso t' v)
      θ θ' := by
  unfold IsModif at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [whisker_exchange_assoc, reassoc_of% h]
  simp only [Category.assoc, whisker_exchange]

/-- `compNat` of two conjugated squares whose inner letter isomorphisms cancel is the conjugated `compNat`. -/
theorem compNat_conjLetters {P Q R S T U : C} {x x' : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T}
    {y₁ y₁' : T ⟶ R} {t₂ : T ⟶ U} {y y' : U ⟶ S} (u : x' ≅ x) (w : y₁ ≅ y₁') (v : y ≅ y')
    (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    compNat (whiskerRightIso u s₁ ≪≫ n₁ ≪≫ whiskerLeftIso t₁ w)
        (whiskerRightIso w.symm s₂ ≪≫ n₂ ≪≫ whiskerLeftIso t₂ v) =
      whiskerRightIso u (s₁ ≫ s₂) ≪≫ compNat n₁ n₂ ≪≫ whiskerLeftIso (t₁ ≫ t₂) v := by
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.hom_inv_id,
    id_whiskerRight, whiskerLeft_id, Category.id_comp]
  bicategory

/-- A pseudofunctor carries a square conjugated by letter isomorphisms to the carried square conjugated by the carried
letters (`map₂_whisker_right`, `map₂_whisker_left`, `map₂_comp`). -/
theorem postNat_conjLetters {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]
    (H : C ⥤ᵖ D) {P Q R S : C} {a a' : P ⟶ Q} {b b' : S ⟶ R} (u : a' ≅ a) (v : b ≅ b') {g' : Q ⟶ R} {g : P ⟶ S}
    (m : a ≫ g' ≅ g ≫ b) :
    postNat H (whiskerRightIso u g' ≪≫ m ≪≫ whiskerLeftIso g v) =
      whiskerRightIso (H.map₂Iso u) (H.map g') ≪≫ postNat H m ≪≫ whiskerLeftIso (H.map g) (H.map₂Iso v) := by
  ext
  simp only [postNat_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_left, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end Generic

/-- `⊗.map₂` of a composite letter iso paired with `𝟙 f` is the composite of the two `⊗.map₂`'s. -/
theorem map₂Iso_prod_trans_refl {P Q : B} {a b c : P ⟶ Q} (A : a ≅ b) (A' : b ≅ c) {R S : B} (f : R ⟶ S) :
    (tensorFun B).map₂Iso (Iso.prod (A ≪≫ A') (Iso.refl f) : (a ×ₘ f) ≅ (c ×ₘ f)) =
      (tensorFun B).map₂Iso (Iso.prod A (Iso.refl f) : (a ×ₘ f) ≅ (b ×ₘ f)) ≪≫
        (tensorFun B).map₂Iso (Iso.prod A' (Iso.refl f) : (b ×ₘ f) ≅ (c ×ₘ f)) := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (Category.comp_id _).symm

/-- The naturality cell of `a•` at the identity letter `(U_X, U_Y, U_Z)` is the unit-constraint swap: the unit constraints of the
composite pseudofunctors `⊗ ∘ (1 × ⊗)` and `⊗ ∘ (⊗ × 1)` at `(X, Y, Z)`, the unitors of `⊙`
(`StrongTrans.naturality_id` of `(assocEquiv B).inv`, the composite unit constraints by `Pseudofunctor.comp_mapId`). -/
theorem assocInvNat_id_id_id_eq (X Y Z : B) :
    assocInvNat (𝟙 X) (𝟙 Y) (𝟙 Z) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) ((tensorFun B).mapId (Y, Z))) ≪≫
          (tensorFun B).mapId (X, Y ⊗ Z)) (assocInv X Y Z) ≪≫
        (λ_ (assocInv X Y Z) ≪≫ (ρ_ (assocInv X Y Z)).symm) ≪≫
        whiskerLeftIso (assocInv X Y Z) (tensorIdLeft X Y (𝟙 Z) ≪≫ (tensorFun B).mapId (X ⊗ Y, Z)).symm := by
  have h := (assocEquiv B).inv.naturality_id (X, Y, Z)
  simp only [Pseudofunctor.comp_mapId] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapId (X, Y, Z)) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp] at h
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [← cancel_mono (assocInv X Y Z ◁ (tensorIdLeft X Y (𝟙 Z) ≪≫ (tensorFun B).mapId (X ⊗ Y, Z)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact h

/-- `b_{(U_{A⊗A'}, k)}` from `b_{(U_A ⊗ U_{A'}, k)}`: the unit constraint `ι_{A,A'}` moved through the braiding's naturality
cell (`braidNat_natural` at the 2-cell `(ι, 𝟙 k)`). -/
theorem braidNat_unitLeft {A A' K K' : B} (k : K ⟶ K') :
    braidNat (𝟙 (A ⊗ A')) k =
      whiskerRightIso (tensorIdLeft A A' k).symm (braid (A ⊗ A') K') ≪≫ braidNat (𝟙 A ⊗ₘ 𝟙 A') k ≪≫
        whiskerLeftIso (braid (A ⊗ A') K) (tensorIdRight k A A') := by
  have h := braidNat_natural ((tensorFun B).mapId (A, A')).hom (𝟙 k)
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← cancel_epi ((tensorIdLeft A A' k).hom ▷ braid (A ⊗ A') K'), hom_inv_whiskerRight_assoc]
  simpa [tensorIdLeft, tensorIdRight] using h

/-- `b_{(k, U_{A⊗A'})}` from `b_{(k, U_A ⊗ U_{A'})}` (`braidNat_natural` at `(𝟙 k, ι)`). -/
theorem braidNat_unitRight {A A' K K' : B} (k : K ⟶ K') :
    braidNat k (𝟙 (A ⊗ A')) =
      whiskerRightIso (tensorIdRight k A A').symm (braid K' (A ⊗ A')) ≪≫ braidNat k (𝟙 A ⊗ₘ 𝟙 A') ≪≫
        whiskerLeftIso (braid K (A ⊗ A')) (tensorIdLeft A A' k) := by
  have h := braidNat_natural (𝟙 k) ((tensorFun B).mapId (A, A')).hom
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← cancel_epi ((tensorIdRight k A A').hom ▷ braid K' (A ⊗ A')), hom_inv_whiskerRight_assoc]
  simpa [tensorIdLeft, tensorIdRight] using h

/-- The opening cell `strandShiftFirst X X' Y Y' Z f` (the pseudonaturality of `P_{X,Y}` in the strand of its first block) is
the cell `cyclicShiftNat f (𝟙 X') (𝟙 Y) (𝟙 Y')` of the axiom's words at the one-slot letter, conjugated by the unit constraints
`ι` at the two ends (`tensorIdRight`); the fourth factor's cell is `whiskerNatRight` at the identity letter `𝟙 Y`
(`postNat_tensorRight`). -/
theorem strandShiftFirst_eq (X X' Y Y' Z : B) (f : Z ⟶ X) :
    ShadowDatum.strandShiftFirst X X' Y Y' Z f =
      whiskerRightIso (tensorIdRight (f ⊗ₘ 𝟙 Y') Y X').symm (cyclicShift X X' Y Y') ≪≫
        cyclicShiftNat f (𝟙 X') (𝟙 Y) (𝟙 Y') ≪≫
        whiskerLeftIso (cyclicShift Z X' Y Y') (tensorIdRight (𝟙 X' ⊗ₘ f) Y' Y) := by
  have h4 : (tensorRightComp (𝟙 X' ⊗ₘ (f ⊗ₘ 𝟙 Y')) (assocInv X' X Y') Y ≪≫
      (tensorFun B).map₂Iso (Iso.prod (assocInvNat (𝟙 X') f (𝟙 Y')) (Iso.refl (𝟙 Y))) ≪≫
      (tensorRightComp (assocInv X' Z Y') ((𝟙 X' ⊗ₘ f) ⊗ₘ 𝟙 Y') Y).symm) =
      whiskerNatRight (assocInvNat (𝟙 X') f (𝟙 Y')) (𝟙 Y) := by
    rw [← postNat_tensorRight]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, postNat_hom, tensorRight_mapComp_eq, Iso.symm_inv, tensorRight_map₂,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    rfl
  unfold ShadowDatum.strandShiftFirst cyclicShiftNat
  rw [h4]
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, bicategoricalIsoComp,
    Iso.refl_hom]
  bicategory

/-! The five factors of `strandShiftSecond X X' Y Y' Z f` against the five factors of `cyclicShiftNat (𝟙 X) (𝟙 X') f (𝟙 Y')`:
each is the other conjugated by the unit constraints of `⊗` at the compound block `X ⊗ Y'` (the 2-cell `ι = ⊗_{(X,Y')}`),
by the naturality of the factor's pseudonaturality cell in 2-cells (`braidNat_natural`, `StrongTrans.naturality_naturality`
of `a`, `a•`). -/

section SecondSlot

variable (X X' Y Y' Z : B) (f : Z ⟶ Y)

/-- Factor 1: `a•_{(U_{X⊗Y'}, f, U_{X'})}` from `a•_{(U_X ⊗ U_{Y'}, f, U_{X'})}`. -/
theorem strandShiftSecond_factor1 :
    assocInvNat (𝟙 (X ⊗ Y')) f (𝟙 X') =
      whiskerRightIso (tensorIdLeft X Y' (f ⊗ₘ 𝟙 X')).symm (assocInv (X ⊗ Y') Y X') ≪≫
        assocInvNat (𝟙 X ⊗ₘ 𝟙 Y') f (𝟙 X') ≪≫
        whiskerLeftIso (assocInv (X ⊗ Y') Z X')
          ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X Y' f) (Iso.refl (𝟙 X')))) := by
  have h : (tensorFun B).map₂ (((tensorFun B).mapId (X, Y')).hom ×ₘ (tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 (𝟙 X'))) ▷
        assocInv (X ⊗ Y') Y X' ≫ (assocInvNat (𝟙 (X ⊗ Y')) f (𝟙 X')).hom =
      (assocInvNat (𝟙 X ⊗ₘ 𝟙 Y') f (𝟙 X')).hom ≫ assocInv (X ⊗ Y') Z X' ◁
        (tensorFun B).map₂ ((tensorFun B).map₂ (((tensorFun B).mapId (X, Y')).hom ×ₘ 𝟙 f) ×ₘ 𝟙 (𝟙 X')) :=
    (assocEquiv B).inv.naturality_naturality (a := (X ⊗ Y', Z, X')) (b := (X ⊗ Y', Y, X'))
      (f := (𝟙 X ⊗ₘ 𝟙 Y') ×ₘ (f ×ₘ 𝟙 X')) (g := 𝟙 (X ⊗ Y') ×ₘ (f ×ₘ 𝟙 X'))
      (((tensorFun B).mapId (X, Y')).hom ×ₘ (𝟙 f ×ₘ 𝟙 (𝟙 X')))
  have e : (tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 (𝟙 X')) = 𝟙 (f ⊗ₘ 𝟙 X') := (tensorFun B).map₂_id _
  rw [e] at h
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← cancel_epi ((tensorIdLeft X Y' (f ⊗ₘ 𝟙 X')).hom ▷ assocInv (X ⊗ Y') Y X'), hom_inv_whiskerRight_assoc]
  simpa [tensorIdLeft] using h

/-- Factor 2: `b_{(U_{X⊗Y'} ⊗ f, U_{X'})}` from `b_{((U_X ⊗ U_{Y'}) ⊗ f, U_{X'})}`. -/
theorem strandShiftSecond_factor2 :
    braidNat (𝟙 (X ⊗ Y') ⊗ₘ f) (𝟙 X') =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X Y' f) (Iso.refl (𝟙 X')))).symm
          (braid ((X ⊗ Y') ⊗ Y) X') ≪≫
        braidNat ((𝟙 X ⊗ₘ 𝟙 Y') ⊗ₘ f) (𝟙 X') ≪≫
        whiskerLeftIso (braid ((X ⊗ Y') ⊗ Z) X')
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X')) (tensorIdLeft X Y' f))) := by
  have h := braidNat_natural (tensorIdLeft X Y' f).hom (𝟙 (𝟙 X'))
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← cancel_epi (((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X Y' f) (Iso.refl (𝟙 X')))).hom ▷
    braid ((X ⊗ Y') ⊗ Y) X'), hom_inv_whiskerRight_assoc]
  simpa using h

/-- Factor 3 (with the unit constraint `ι₁` that `strandShiftSecond` attaches to it): `a•_{(U_{X'}, U_{X⊗Y'}, f)} ; (a• ◁ ι₁)`
from `a•_{(U_{X'}, U_X ⊗ U_{Y'}, f)}`, the end letter converted to the fully compound `U_{X'⊗(X⊗Y')} ⊗ f`. -/
theorem strandShiftSecond_factor3 :
    assocInvNat (𝟙 X') (𝟙 (X ⊗ Y')) f ≪≫
        whiskerLeftIso (assocInv X' (X ⊗ Y') Z) (tensorIdLeft X' (X ⊗ Y') f) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X')) (tensorIdLeft X Y' f))).symm
          (assocInv X' (X ⊗ Y') Y) ≪≫
        assocInvNat (𝟙 X') (𝟙 X ⊗ₘ 𝟙 Y') f ≪≫
        whiskerLeftIso (assocInv X' (X ⊗ Y') Z)
          ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso
              (Iso.prod (Iso.refl (𝟙 X')) ((tensorFun B).mapId (X, Y'))) ≪≫ (tensorFun B).mapId (X', X ⊗ Y'))
            (Iso.refl f))) := by
  rw [map₂Iso_prod_trans_refl]
  have h : (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (tensorFun B).map₂ (((tensorFun B).mapId (X, Y')).hom ×ₘ 𝟙 f)) ▷
        assocInv X' (X ⊗ Y') Y ≫ (assocInvNat (𝟙 X') (𝟙 (X ⊗ Y')) f).hom =
      (assocInvNat (𝟙 X') (𝟙 X ⊗ₘ 𝟙 Y') f).hom ≫ assocInv X' (X ⊗ Y') Z ◁
        (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ ((tensorFun B).mapId (X, Y')).hom) ×ₘ 𝟙 f) :=
    (assocEquiv B).inv.naturality_naturality (a := (X', X ⊗ Y', Z)) (b := (X', X ⊗ Y', Y))
      (f := 𝟙 X' ×ₘ ((𝟙 X ⊗ₘ 𝟙 Y') ×ₘ f)) (g := 𝟙 X' ×ₘ (𝟙 (X ⊗ Y') ×ₘ f))
      (𝟙 (𝟙 X') ×ₘ (((tensorFun B).mapId (X, Y')).hom ×ₘ 𝟙 f))
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeft_comp,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← cancel_epi (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X')) (tensorIdLeft X Y' f))).hom ▷
    assocInv X' (X ⊗ Y') Y), hom_inv_whiskerRight_assoc, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun z => z ≫ assocInv X' (X ⊗ Y') Z ◁ (tensorIdLeft X' (X ⊗ Y') f).hom) h

/-- Factor 5: `a_{(U_{X'⊗X}, U_{Y'}, f)}` from `a_{(U_{X'} ⊗ U_X, U_{Y'}, f)}`. -/
theorem strandShiftSecond_factor5 :
    assocNat (𝟙 (X' ⊗ X)) (𝟙 Y') f =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X' X (𝟙 Y')) (Iso.refl f))).symm
          (assoc (X' ⊗ X) Y' Y) ≪≫
        assocNat (𝟙 X' ⊗ₘ 𝟙 X) (𝟙 Y') f ≪≫
        whiskerLeftIso (assoc (X' ⊗ X) Y' Z) (tensorIdLeft X' X (𝟙 Y' ⊗ₘ f)) := by
  have h : (tensorFun B).map₂ ((tensorFun B).map₂ (((tensorFun B).mapId (X', X)).hom ×ₘ 𝟙 (𝟙 Y')) ×ₘ 𝟙 f) ▷
        assoc (X' ⊗ X) Y' Y ≫ (assocNat (𝟙 (X' ⊗ X)) (𝟙 Y') f).hom =
      (assocNat (𝟙 X' ⊗ₘ 𝟙 X) (𝟙 Y') f).hom ≫ assoc (X' ⊗ X) Y' Z ◁
        (tensorFun B).map₂ (((tensorFun B).mapId (X', X)).hom ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ 𝟙 f)) :=
    (assocEquiv B).hom.naturality_naturality (a := (X' ⊗ X, Y', Z)) (b := (X' ⊗ X, Y', Y))
      (f := (𝟙 X' ⊗ₘ 𝟙 X) ×ₘ (𝟙 Y' ×ₘ f)) (g := 𝟙 (X' ⊗ X) ×ₘ (𝟙 Y' ×ₘ f))
      (((tensorFun B).mapId (X', X)).hom ×ₘ (𝟙 (𝟙 Y') ×ₘ 𝟙 f))
  have e : (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ 𝟙 f) = 𝟙 (𝟙 Y' ⊗ₘ f) := (tensorFun B).map₂_id _
  rw [e] at h
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← cancel_epi (((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X' X (𝟙 Y')) (Iso.refl f))).hom ▷
    assoc (X' ⊗ X) Y' Y), hom_inv_whiskerRight_assoc]
  simpa [tensorIdLeft] using h

/-- Factor 4: the interchanger `blockInterchange a•_{X',X,Y'} f` of `strandShiftSecond` from the cell `whiskerNatRight` of `a•`'s
naturality at the identity letter `(U_{X'}, U_X, U_{Y'})`: that naturality cell is the unit-constraint swap
(`assocInvNat_id_id_id_eq`), `⊗` carries the swap's letters to the ends (`postNat_conjLetters`), and the middle is the interchanger
(`blockInterchange` as `postNat ⊗ (λ ≪≫ ρ⁻¹, ρ ≪≫ λ⁻¹)`). -/
theorem strandShiftSecond_factor4 :
    blockInterchange (assocInv X' X Y') f =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso
            (Iso.prod (Iso.refl (𝟙 X')) ((tensorFun B).mapId (X, Y'))) ≪≫ (tensorFun B).mapId (X', X ⊗ Y'))
          (Iso.refl f))).symm (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≪≫
        whiskerNatRight (assocInvNat (𝟙 X') (𝟙 X) (𝟙 Y')) f ≪≫
        whiskerLeftIso (assocInv X' X Y' ⊗ₘ 𝟙 Z)
          ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X' X (𝟙 Y') ≪≫ (tensorFun B).mapId (X' ⊗ X, Y'))
            (Iso.refl f))) := by
  have hBI : blockInterchange (assocInv X' X Y') f =
      postNat (tensorFun B) (Iso.prod (λ_ (assocInv X' X Y') ≪≫ (ρ_ (assocInv X' X Y')).symm)
        (ρ_ f ≪≫ (λ_ f).symm)) := by
    ext
    simp only [blockInterchange, unitBlockMerge, blockUnitMerge, postNat, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
    rw [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
  have hW : whiskerNatRight (assocInvNat (𝟙 X') (𝟙 X) (𝟙 Y')) f =
      postNat (tensorFun B) (Iso.prod (assocInvNat (𝟙 X') (𝟙 X) (𝟙 Y')) (ρ_ f ≪≫ (λ_ f).symm)) :=
    whiskerNatRight_eq_postNat _ _
  have hP : Iso.prod (assocInvNat (𝟙 X') (𝟙 X) (𝟙 Y')) (ρ_ f ≪≫ (λ_ f).symm) =
      whiskerRightIso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X')) ((tensorFun B).mapId (X, Y'))) ≪≫
          (tensorFun B).mapId (X', X ⊗ Y')) (Iso.refl f)) (assocInv X' X Y' ×ₘ 𝟙 Y) ≪≫
        Iso.prod (λ_ (assocInv X' X Y') ≪≫ (ρ_ (assocInv X' X Y')).symm) (ρ_ f ≪≫ (λ_ f).symm) ≪≫
        whiskerLeftIso (assocInv X' X Y' ×ₘ 𝟙 Z)
          (Iso.prod (tensorIdLeft X' X (𝟙 Y') ≪≫ (tensorFun B).mapId (X' ⊗ X, Y')) (Iso.refl f)).symm := by
    rw [assocInvNat_id_id_id_eq]
    apply Iso.ext
    refine Prod.ext rfl ?_
    show (ρ_ f ≪≫ (λ_ f).symm).hom = 𝟙 f ▷ 𝟙 Y ≫ (ρ_ f ≪≫ (λ_ f).symm).hom ≫ 𝟙 Z ◁ 𝟙 f
    simp
  rw [hBI, hW, hP, postNat_conjLetters]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Category.assoc]
  rw [← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id, id_whiskerRight,
    Category.id_comp, ← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id,
    PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]

/-- Factor 5 with the inverse unit constraint `ι₂⁻¹` that `strandShiftSecond` attaches before it: the leading letter iso is
`⊗.map₂ (κG, 𝟙 f)⁻¹` with `κG = ι_{X',X} ⊗ U ≪≫ ι_{X'⊗X,Y'}` the unit constraint of `⊗ ∘ (⊗ × 1)`. -/
theorem strandShiftSecond_factor5' :
    whiskerRightIso (tensorIdLeft (X' ⊗ X) Y' f).symm (assoc (X' ⊗ X) Y' Y) ≪≫
        assocNat (𝟙 (X' ⊗ X)) (𝟙 Y') f =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X' X (𝟙 Y') ≪≫ (tensorFun B).mapId (X' ⊗ X, Y'))
          (Iso.refl f))).symm (assoc (X' ⊗ X) Y' Y) ≪≫
        assocNat (𝟙 X' ⊗ₘ 𝟙 X) (𝟙 Y') f ≪≫
        whiskerLeftIso (assoc (X' ⊗ X) Y' Z) (tensorIdLeft X' X (𝟙 Y' ⊗ₘ f)) := by
  rw [strandShiftSecond_factor5, map₂Iso_prod_trans_refl]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
    Category.assoc]
  rfl

/-- `strandShiftSecond` as the `compNat` chain of its five factors (the `≪⊗≫` glue of the definition and the `compNat` glue
differ by coherence only). -/
theorem strandShiftSecond_eq_compNat :
    ShadowDatum.strandShiftSecond X X' Y Y' Z f =
      compNat (assocInvNat (𝟙 (X ⊗ Y')) f (𝟙 X'))
        (compNat (braidNat (𝟙 (X ⊗ Y') ⊗ₘ f) (𝟙 X'))
          (compNat (assocInvNat (𝟙 X') (𝟙 (X ⊗ Y')) f ≪≫
              whiskerLeftIso (assocInv X' (X ⊗ Y') Z) (tensorIdLeft X' (X ⊗ Y') f))
            (compNat (blockInterchange (assocInv X' X Y') f)
              (whiskerRightIso (tensorIdLeft (X' ⊗ X) Y' f).symm (assoc (X' ⊗ X) Y' Y) ≪≫
                assocNat (𝟙 (X' ⊗ X)) (𝟙 Y') f)))) := by
  unfold ShadowDatum.strandShiftSecond
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, bicategoricalIsoComp,
    Iso.refl_hom]
  bicategory

/-- The opening cell `strandShiftSecond X X' Y Y' Z f` (the pseudonaturality of `P_{X,Y}` in the strand of its second block) is
the cell `cyclicShiftNat (𝟙 X) (𝟙 X') f (𝟙 Y')` of the axiom's words at the one-slot letter, conjugated by the unit constraints
`ι_{X,Y'}` (`tensorIdLeft`) at the two ends — the five factors converted one by one (`strandShiftSecond_factor1-5`), the inner
letter isomorphisms cancelling (`compNat_conjLetters`). -/
theorem strandShiftSecond_eq :
    ShadowDatum.strandShiftSecond X X' Y Y' Z f =
      whiskerRightIso (tensorIdLeft X Y' (f ⊗ₘ 𝟙 X')).symm (cyclicShift X X' Y Y') ≪≫
        cyclicShiftNat (𝟙 X) (𝟙 X') f (𝟙 Y') ≪≫
        whiskerLeftIso (cyclicShift X X' Z Y') (tensorIdLeft X' X (𝟙 Y' ⊗ₘ f)) := by
  rw [strandShiftSecond_eq_compNat, strandShiftSecond_factor1, strandShiftSecond_factor2, strandShiftSecond_factor3,
    strandShiftSecond_factor4, strandShiftSecond_factor5', compNat_conjLetters, compNat_conjLetters,
    compNat_conjLetters, compNat_conjLetters]
  rfl

end SecondSlot

end Bookkeeping

section OneSlot

variable (X X' Y Y' Z : B)

/-- **One-slot corollary, the first block's 0-cell** (`lem_cyclic_shift_braid_naturality`, step 6; the lower twin's
transport (A): `Θ_{R,S}` at `φ_P : V → R`). For `f : Z ⟶ X`: `Θ_{X,Y}` whiskered by the source letter `U_{Y⊗X'} ⊗ (f ⊗ U_{Y'})`
and followed by the one-slot cell of `W_tgt` — `strandShiftSecond Y Y' X X' Z f` (the shift `P_{Y,X}` in the strand `X`)
pasted with `braidNat` at `(U_{Y'⊗Y}, U_{X'} ⊗ f)` — equals the one-slot cell of `W_src` — `braidNat` at
`(U_{Y⊗X'}, f ⊗ U_{Y'})` pasted with `strandShiftFirst X X' Y Y' Z f` — followed by `Θ_{Z,Y}` whiskered by the target letter
`(U_{X'} ⊗ f) ⊗ U_{Y'⊗Y}`. The axiom at the letter `(f, 𝟙, 𝟙, 𝟙)` with the unit-constraint bookkeeping done:
`cyclicShiftBraid_isModif f 𝟙 𝟙 𝟙` transported along `ι_{Y,X'}`, `ι_{Y',Y}` by `IsModif.conjLetters`, the squares identified by
`braidNat_unitLeft`, `strandShiftFirst_eq`, `strandShiftSecond_eq`, `compNat_conjLetters`. -/
theorem cyclicShiftBraid_naturality_slotFirst (f : Z ⟶ X) :
    (𝟙 (Y ⊗ X') ⊗ₘ (f ⊗ₘ 𝟙 Y')) ◁ (cyclicShiftBraid X X' Y Y').hom ≫
        (compNat (ShadowDatum.strandShiftSecond Y Y' X X' Z f) (braidNat (𝟙 (Y' ⊗ Y)) (𝟙 X' ⊗ₘ f))).hom =
      (compNat (braidNat (𝟙 (Y ⊗ X')) (f ⊗ₘ 𝟙 Y')) (ShadowDatum.strandShiftFirst X X' Y Y' Z f)).hom ≫
        (cyclicShiftBraid Z X' Y Y').hom ▷ ((𝟙 X' ⊗ₘ f) ⊗ₘ 𝟙 (Y' ⊗ Y)) := by
  have h := cyclicShiftBraid_isModif f (𝟙 X') (𝟙 Y) (𝟙 Y')
  have e1 : compNat (braidNat (𝟙 (Y ⊗ X')) (f ⊗ₘ 𝟙 Y')) (ShadowDatum.strandShiftFirst X X' Y Y' Z f) =
      whiskerRightIso (tensorIdLeft Y X' (f ⊗ₘ 𝟙 Y')).symm _ ≪≫ cyclicShiftSrcNat f (𝟙 X') (𝟙 Y) (𝟙 Y') ≪≫
        whiskerLeftIso _ (tensorIdRight (𝟙 X' ⊗ₘ f) Y' Y) := by
    rw [braidNat_unitLeft, strandShiftFirst_eq, compNat_conjLetters]; rfl
  have e2 : compNat (ShadowDatum.strandShiftSecond Y Y' X X' Z f) (braidNat (𝟙 (Y' ⊗ Y)) (𝟙 X' ⊗ₘ f)) =
      whiskerRightIso (tensorIdLeft Y X' (f ⊗ₘ 𝟙 Y')).symm _ ≪≫ cyclicShiftTgtNat f (𝟙 X') (𝟙 Y) (𝟙 Y') ≪≫
        whiskerLeftIso _ (tensorIdRight (𝟙 X' ⊗ₘ f) Y' Y) := by
    rw [strandShiftSecond_eq, braidNat_unitLeft, compNat_conjLetters]; rfl
  have H := IsModif.conjLetters (tensorIdLeft Y X' (f ⊗ₘ 𝟙 Y')).symm (tensorIdRight (𝟙 X' ⊗ₘ f) Y' Y) h
  rw [← e1, ← e2] at H
  exact H

/-- **One-slot corollary, the second block's 0-cell** (`lem_cyclic_shift_braid_naturality`, step 6; the lower twin's
transport (B): `Θ_{R,P}` at `φ_S : W → P`). For `f : Z ⟶ Y`: `Θ_{X,Y}` whiskered by the source letter `(f ⊗ U_{X'}) ⊗ U_{X⊗Y'}`
and followed by the one-slot cell of `W_tgt` — `strandShiftFirst Y Y' X X' Z f` (the shift `P_{Y,X}` in the strand `Y`)
pasted with `braidNat` at `(U_{Y'} ⊗ f, U_{X'⊗X})` — equals the one-slot cell of `W_src` — `braidNat` at
`(f ⊗ U_{X'}, U_{X⊗Y'})` pasted with `strandShiftSecond X X' Y Y' Z f` — followed by `Θ_{X,Z}` whiskered by the target letter
`U_{X'⊗X} ⊗ (U_{Y'} ⊗ f)`. The axiom at the letter `(𝟙, 𝟙, f, 𝟙)` with the bookkeeping done:
`cyclicShiftBraid_isModif 𝟙 𝟙 f 𝟙` transported along `ι_{X,Y'}`, `ι_{X',X}` by `IsModif.conjLetters`, the squares identified by
`braidNat_unitRight`, `strandShiftSecond_eq`, `strandShiftFirst_eq`, `compNat_conjLetters`. -/
theorem cyclicShiftBraid_naturality_slotSecond (f : Z ⟶ Y) :
    ((f ⊗ₘ 𝟙 X') ⊗ₘ 𝟙 (X ⊗ Y')) ◁ (cyclicShiftBraid X X' Y Y').hom ≫
        (compNat (ShadowDatum.strandShiftFirst Y Y' X X' Z f) (braidNat (𝟙 Y' ⊗ₘ f) (𝟙 (X' ⊗ X)))).hom =
      (compNat (braidNat (f ⊗ₘ 𝟙 X') (𝟙 (X ⊗ Y'))) (ShadowDatum.strandShiftSecond X X' Y Y' Z f)).hom ≫
        (cyclicShiftBraid X X' Z Y').hom ▷ (𝟙 (X' ⊗ X) ⊗ₘ (𝟙 Y' ⊗ₘ f)) := by
  have h := cyclicShiftBraid_isModif (𝟙 X) (𝟙 X') f (𝟙 Y')
  have e1 : compNat (braidNat (f ⊗ₘ 𝟙 X') (𝟙 (X ⊗ Y'))) (ShadowDatum.strandShiftSecond X X' Y Y' Z f) =
      whiskerRightIso (tensorIdRight (f ⊗ₘ 𝟙 X') X Y').symm _ ≪≫ cyclicShiftSrcNat (𝟙 X) (𝟙 X') f (𝟙 Y') ≪≫
        whiskerLeftIso _ (tensorIdLeft X' X (𝟙 Y' ⊗ₘ f)) := by
    rw [braidNat_unitRight, strandShiftSecond_eq, compNat_conjLetters]; rfl
  have e2 : compNat (ShadowDatum.strandShiftFirst Y Y' X X' Z f) (braidNat (𝟙 Y' ⊗ₘ f) (𝟙 (X' ⊗ X))) =
      whiskerRightIso (tensorIdRight (f ⊗ₘ 𝟙 X') X Y').symm _ ≪≫ cyclicShiftTgtNat (𝟙 X) (𝟙 X') f (𝟙 Y') ≪≫
        whiskerLeftIso _ (tensorIdLeft X' X (𝟙 Y' ⊗ₘ f)) := by
    rw [strandShiftFirst_eq, braidNat_unitRight, compNat_conjLetters]; rfl
  have H := IsModif.conjLetters (tensorIdRight (f ⊗ₘ 𝟙 X') X Y').symm (tensorIdLeft X' X (𝟙 Y' ⊗ₘ f)) h
  rw [← e1, ← e2] at H
  exact H

end OneSlot

end Cattrace.BraidedMonoidalBicategory
