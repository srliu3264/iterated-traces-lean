import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCellsUpper
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidNaturality

/-!
# The cell `Θ^{mir}` is a modification: the naturality of `cyclicShiftMirrorBraid` in its four slots

DAG node `lem_cyclic_shift_mirror_braid_naturality` (stage 3, PROVED, no `sorry`; G1 hand S15), the mirror of
`lem_cyclic_shift_braid_naturality` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidNaturality`) under the dictionary
of `def_shadow_functor_either_side` (tensor factors reversed, `a ↔ a•`, `b_{X,Y} ↔ b_{Y,X}`, `R ↔ S`, `ν_{X,Y} ↔ ν_{Y,X}`),
declaration for declaration. Quasistrictly `Θ^{mir}` was a cast (`isCast_cyclicShiftMirrorBraid`); over the fully weak
classes the upper swaps-compose residue twin carries `Θ^{mir}` at a 0-cell block past the opening cells that change that
block by a 1-cell, which is this axiom at that 1-cell (user: `lem_shadow_three_block_swaps_compose_upper_weak`, its
transports (A°), (B°) — `lem_three_block_swaps_transport_bot_upper` / `_top_upper` — through the two one-slot corollaries).

## The words and the cells

Over `[SyllepticMonoidalBicategoryStructWeak B]` (the binder of `cyclicShiftMirrorBraid`; the users, over
`[SymmetricMonoidalBicategoryWeak B]`, read it through the class hierarchy), for 0-cells `R R' S S'`:

* `P^{mir}_{R,S} = cyclicShiftMirror R R' S S' : (R' ⊗ S) ⊗ (S' ⊗ R) → (S ⊗ S') ⊗ (R ⊗ R')`
  `= a_{R',S,S'⊗R} ⊙ b_{R',S⊗(S'⊗R)} ⊙ a_{S,S'⊗R,R'} ⊙ (U_S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',R⊗R'}` (the first factor `R'` carried to the
  back; `def_shadow_rearrangement_either_side_upper` (N°));
* `Θ^{mir}_{R,S} = cyclicShiftMirrorBraid R R' S S' : W^m_src ≅ W^m_tgt` with `W^m_src(R,R',S,S') = b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S}`
  and `W^m_tgt(R,R',S,S') = P^{mir}_{S,R} ⊙ b_{R⊗R',S⊗S'}`, both `(S' ⊗ R) ⊗ (R' ⊗ S) → (S ⊗ S') ⊗ (R ⊗ R')`
  (`lem_cyclic_shift_braiding_compat_mirror`; `Θ^{mir} = Θ^m_L ; (Θ^m_R)⁻¹`, sixteen factors: the hexagon modifications
  `R_{Z^m,R',S}`, `R_{R',S,Z^m}`, `S_{R',Z^m,S}`, `R_{S',W^m,S}`, `R_{W^m,S,S'}`, `S_{W^m,S',S}`, the reversed pentagonators
  `cyclicShiftMirrorPentR0`, `cyclicShiftMirrorPentR3`, `cyclicShiftMirrorHexR4`, the unit and counit of `a`, the
  pseudonaturality of `b` at `a`, `a•`, and `ν_{S'⊗R,R'}`, `ν_{S',R⊗R'}`).

For 1-cells `f : R ⟶ R₁`, `f' : R' ⟶ R₁'`, `g : S ⟶ S₁`, `g' : S' ⟶ S₁'` the pseudonaturality 2-cells of the two words are the
`compNat` pastings of their factors' cells (`lem_strong_trans_naturality_composite` (1); the whiskered factor
`U_S ⊗ a_{S',R,R'}` through `whiskerNatLeft`, `def_pseudonatural_transformation_whisker`):

* `cyclicShiftMirrorNat f f' g g' : ((f' ⊗ g) ⊗ (g' ⊗ f)) ⊙ P^{mir}_{R₁,S₁} ≅ P^{mir}_{R,S} ⊙ ((g ⊗ g') ⊗ (f ⊗ f'))` — `assocNat`,
  `braidNat`, `assocNat`, `whiskerNatLeft g (assocNat …)`, `assocInvNat` along the five factors of `P^{mir}`;
* `cyclicShiftMirrorSrcNat f f' g g' = compNat (braidNat (g' ⊗ f) (f' ⊗ g)) (cyclicShiftMirrorNat f f' g g')` (`W^m_src`);
* `cyclicShiftMirrorTgtNat f f' g g' = compNat (cyclicShiftMirrorNat g g' f f') (braidNat (f ⊗ f') (g ⊗ g'))` (`W^m_tgt`).

## The claim

`cyclicShiftMirrorBraid_naturality`: `((g' ⊗ f) ⊗ (f' ⊗ g)) ◁ Θ^{mir}_{R₁,S₁} ≫ (cyclicShiftMirrorTgtNat f f' g g').hom =
(cyclicShiftMirrorSrcNat f f' g g').hom ≫ Θ^{mir}_{R,S} ▷ ((g ⊗ g') ⊗ (f ⊗ f'))` — the modification axiom at the 1-cell
`(f, f', g, g')` of `B⁴` (`IsModif` form: `cyclicShiftMirrorBraid_isModif`). Edge tests as on the lower side: all letters
identities — both sides `Θ^{mir}` conjugated by the (genuine) unit cells, consistent; `R = S`, `R' = S'` — the words still differ.

## The two one-slot corollaries (the transports' citations)

With the opening cells `strandShiftFirstMirror` / `strandShiftSecondMirror` of
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCellsUpper` (namespace `Cattrace.ShadowDatum`; the pseudonaturality of `P^{mir}` in ONE strand, (w4°)/(w5°)
of `def_shadow_three_block_necklace_upper`), after the unit-constraint bookkeeping:

* `cyclicShiftMirrorBraid_naturality_slotFirst (X X' Y Y' Z) (f : Z ⟶ X)` — `Θ^{mir}_{X,Y}` at the slot `X` (the upper twin's
  (A°): `Θ^{mir}_{R,S}` at `φ_P = blockCloseMirror dP R : V → R`, the cells `strandShiftFirstMirror R R' S S' V φ_P` /
  `strandShiftSecondMirror S S' R R' V φ_P`; quasistrictly `stbsm_B_j`'s two cast facts, `G1TransportBotMirror` l. 149-150);
* `cyclicShiftMirrorBraid_naturality_slotSecond (X X' Y Y' Z) (f : Z ⟶ Y)` — `Θ^{mir}_{X,Y}` at the slot `Y` (the upper twin's
  (B°): `Θ^{mir}_{R,P}` at `φ_S = blockCloseMirror dS P : W → P`, the cells `strandShiftSecondMirror R R' P P' W φ_S` /
  `strandShiftFirstMirror P P' R R' W φ_S`; quasistrictly `stbsm_lowT_ctx`, `stbsm_upT_theta`).

The letters live on the source object `(Y' ⊗ X) ⊗ (X' ⊗ Y)` of `W^m_src` — `(U_{Y'} ⊗ f) ⊗ U_{X'⊗Y}` for the slot `X`,
`U_{Y'⊗X} ⊗ (U_{X'} ⊗ f)` for the slot `Y` — and on its target `(Y ⊗ Y') ⊗ (X ⊗ X')` (the node's lean_proposal wrote the
slot letters on the object after the braid; the types fix them as here). Both are PROVED from the axiom at the one-slot letter
transported along the unit-constraint letter isomorphisms (`IsModif.conjLetters` of the lower module), with
`strandShiftFirstMirror_eq`, `strandShiftSecondMirror_eq` and `braidNat_unitLeft/Right` identifying the squares (section
`Bookkeeping`).

## Proof

The mirror transcription of the lower module's proof, declaration for declaration: `cyclicShiftMirrorBraidL_isModif` (eight
factors: `hexRVarFirst_isModif` twice, `hexS⁻¹`, the inverse unit and the counit of `a`, `braidNat_interchange`,
`whiskerRightEquivCounit_isModif` of `syllepsis_naturality`), `cyclicShiftMirrorBraidR_isModif` (twelve factors, with the
composite factors' facts `cyclicShiftMirrorPentR0_isModif`, `cyclicShiftMirrorPentR3_isModif`, `cyclicShiftMirrorHexR4_isModif`,
the first two through `pentRev_isModif'` — the reversed pentagonator's modification axiom by the inlined `fullMate`,
`compCounit₂`, `compUnit₂` chains — and `whiskerLeftEquivUnit_isModif_letter` of the lower module), composed through
`Mid^m` (`cyclicShiftMirrorMidNat`); the corollaries by the mirrored unit-constraint bookkeeping.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

section Words

variable {R R₁ R' R₁' S S₁ S' S₁' : B} (f : R ⟶ R₁) (f' : R' ⟶ R₁') (g : S ⟶ S₁) (g' : S' ⟶ S₁')

/-- The pseudonaturality 2-cell of the mirrored cyclic shift `P^{mir}_{R,S} = cyclicShiftMirror R R' S S'` at the 1-cell
`(f, f', g, g')` of `B⁴`: `((f' ⊗ g) ⊗ (g' ⊗ f)) ⊙ P^{mir}_{R₁,S₁} ≅ P^{mir}_{R,S} ⊙ ((g ⊗ g') ⊗ (f ⊗ f'))`, the `compNat` pasting of
the cells of its five factors `a`, `b`, `a`, `U ⊗ a`, `a•` (the whiskered factor by `whiskerNatLeft`). Mirror of
`cyclicShiftNat`. -/
def cyclicShiftMirrorNat :
    ((f' ⊗ₘ g) ⊗ₘ (g' ⊗ₘ f)) ≫ cyclicShiftMirror R₁ R₁' S₁ S₁' ≅ cyclicShiftMirror R R' S S' ≫ ((g ⊗ₘ g') ⊗ₘ (f ⊗ₘ f')) :=
  compNat (assocNat f' g (g' ⊗ₘ f))
    (compNat (braidNat f' (g ⊗ₘ (g' ⊗ₘ f)))
      (compNat (assocNat g (g' ⊗ₘ f) f')
        (compNat (whiskerNatLeft g (assocNat g' f f')) (assocInvNat g g' (f ⊗ₘ f')))))

/-- The pseudonaturality 2-cell of the source word `W^m_src(R,R',S,S') = b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S}` of `Θ^{mir}` at
`(f, f', g, g')`. Mirror of `cyclicShiftSrcNat`. -/
def cyclicShiftMirrorSrcNat :
    ((g' ⊗ₘ f) ⊗ₘ (f' ⊗ₘ g)) ≫ (braid (S₁' ⊗ R₁) (R₁' ⊗ S₁) ≫ cyclicShiftMirror R₁ R₁' S₁ S₁') ≅
      (braid (S' ⊗ R) (R' ⊗ S) ≫ cyclicShiftMirror R R' S S') ≫ ((g ⊗ₘ g') ⊗ₘ (f ⊗ₘ f')) :=
  compNat (braidNat (g' ⊗ₘ f) (f' ⊗ₘ g)) (cyclicShiftMirrorNat f f' g g')

/-- The pseudonaturality 2-cell of the target word `W^m_tgt(R,R',S,S') = P^{mir}_{S,R} ⊙ b_{R⊗R',S⊗S'}` of `Θ^{mir}` at
`(f, f', g, g')`. Mirror of `cyclicShiftTgtNat`. -/
def cyclicShiftMirrorTgtNat :
    ((g' ⊗ₘ f) ⊗ₘ (f' ⊗ₘ g)) ≫ (cyclicShiftMirror S₁ S₁' R₁ R₁' ≫ braid (R₁ ⊗ R₁') (S₁ ⊗ S₁')) ≅
      (cyclicShiftMirror S S' R R' ≫ braid (R ⊗ R') (S ⊗ S')) ≫ ((g ⊗ₘ g') ⊗ₘ (f ⊗ₘ f')) :=
  compNat (cyclicShiftMirrorNat g g' f f') (braidNat (f ⊗ₘ f') (g ⊗ₘ g'))

/-- The pseudonaturality 2-cell of the middle word `Mid^m = cyclicShiftMirrorMid R R' S S'` of `Θ^{mir} = Θ^m_L ; (Θ^m_R)⁻¹` at
`(f, f', g, g')`: the `compNat` pasting of the cells of its four factors `a•`, `b`, `U ⊗ a`, `a•`. Mirror of `cyclicShiftMidNat`. -/
def cyclicShiftMirrorMidNat :
    ((g' ⊗ₘ f) ⊗ₘ (f' ⊗ₘ g)) ≫ cyclicShiftMirrorMid R₁ R₁' S₁ S₁' ≅
      cyclicShiftMirrorMid R R' S S' ≫ ((g ⊗ₘ g') ⊗ₘ (f ⊗ₘ f')) :=
  compNat (assocInvNat (g' ⊗ₘ f) f' g)
    (compNat (braidNat ((g' ⊗ₘ f) ⊗ₘ f') g)
      (compNat (whiskerNatLeft g (assocNat g' f f')) (assocInvNat g g' (f ⊗ₘ f'))))

/-- `Θ^m_L = cyclicShiftMirrorBraidL` is a modification `W^m_src ⇛ Mid^m` (the mirror of `cyclicShiftBraidL_isModif`: `R'_1` twice
(`hexRVarFirst_isModif`), `S⁻¹`, the inverse unit and the counit of `a`, the interchanger of `b` with `b_{(f',z)}`, the whiskered
syllepsis `ν_{Z^m,R'}` (`whiskerRightEquivCounit_isModif`), glued by `IsModif.bicategoricalIsoComp`). -/
theorem cyclicShiftMirrorBraidL_isModif :
    IsModif (cyclicShiftMirrorSrcNat f f' g g') (cyclicShiftMirrorMidNat f f' g g')
      (cyclicShiftMirrorBraidL R₁ R₁' S₁ S₁').hom (cyclicShiftMirrorBraidL R R' S S').hom := by
  have hb := braidNat_interchange (braidNat f' (g' ⊗ₘ f)) (ρ_ g ≪≫ (λ_ g).symm)
  rw [← whiskerNatRight_eq_postNat, ← whiskerNatLeft_eq_postNat] at hb
  have hν : IsModif (compNat (braidNat (g' ⊗ₘ f) f') (braidNat f' (g' ⊗ₘ f))) (idNat ((g' ⊗ₘ f) ⊗ₘ f'))
      (syllepsis (S₁' ⊗ R₁) R₁').hom (syllepsis (S' ⊗ R) R').hom :=
    SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality (g' ⊗ₘ f) f'
  unfold cyclicShiftMirrorBraidL cyclicShiftMirrorSrcNat cyclicShiftMirrorNat cyclicShiftMirrorMidNat
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
    -- L1
    ((hexRVarFirst_isModif (g' ⊗ₘ f) f' g).whiskerRight
      (compNat (braidNat f' (g ⊗ₘ (g' ⊗ₘ f))) (compNat (assocNat g (g' ⊗ₘ f) f')
        (compNat (whiskerNatLeft g (assocNat g' f f')) (assocInvNat g g' (f ⊗ₘ f')))))) ?_
    (IsModif.bicategoricalIsoComp
    -- L2
    (((hexRVarFirst_isModif f' g (g' ⊗ₘ f)).whiskerRight
      (compNat (whiskerNatLeft g (assocNat g' f f')) (assocInvNat g g' (f ⊗ₘ f')))).whiskerLeft
      (compNat (assocInvNat (g' ⊗ₘ f) f' g) (hexRTgtNat (g' ⊗ₘ f) f' g))) ?_
    (IsModif.bicategoricalIsoComp
    -- L3: `S⁻¹`
    (((hexS_isModif f' (g' ⊗ₘ f) g).symm.whiskerRight
      (compNat (assocNat g f' (g' ⊗ₘ f)) (compNat (whiskerNatLeft g (braidNat f' (g' ⊗ₘ f)))
        (compNat (whiskerNatLeft g (assocNat g' f f')) (assocInvNat g g' (f ⊗ₘ f')))))).whiskerLeft
      (compNat (assocInvNat (g' ⊗ₘ f) f' g) (compNat (whiskerNatRight (braidNat (g' ⊗ₘ f) f') g)
        (assocNat f' (g' ⊗ₘ f) g)))) ?_
    (IsModif.bicategoricalIsoComp
    -- L3: the inverse unit of `a`
    (((assocUnit_isModif f' (g' ⊗ₘ f) g).symm.whiskerRight
      (compNat (braidNat (f' ⊗ₘ (g' ⊗ₘ f)) g) (compNat (assocInvNat g f' (g' ⊗ₘ f))
        (compNat (assocNat g f' (g' ⊗ₘ f)) (compNat (whiskerNatLeft g (braidNat f' (g' ⊗ₘ f)))
          (compNat (whiskerNatLeft g (assocNat g' f f')) (assocInvNat g g' (f ⊗ₘ f')))))))).whiskerLeft
      (compNat (assocInvNat (g' ⊗ₘ f) f' g) (whiskerNatRight (braidNat (g' ⊗ₘ f) f') g))) ?_
    (IsModif.bicategoricalIsoComp
    -- L3: the counit of `a`
    (((assocCounit_isModif g f' (g' ⊗ₘ f)).whiskerRight
      (compNat (whiskerNatLeft g (braidNat f' (g' ⊗ₘ f)))
        (compNat (whiskerNatLeft g (assocNat g' f f')) (assocInvNat g g' (f ⊗ₘ f'))))).whiskerLeft
      (compNat (assocInvNat (g' ⊗ₘ f) f' g) (compNat (whiskerNatRight (braidNat (g' ⊗ₘ f) f') g)
        (braidNat (f' ⊗ₘ (g' ⊗ₘ f)) g)))) ?_
    (IsModif.bicategoricalIsoComp
    -- L4
    ((hb.symm.whiskerRight (compNat (whiskerNatLeft g (assocNat g' f f')) (assocInvNat g g' (f ⊗ₘ f')))).whiskerLeft
      (compNat (assocInvNat (g' ⊗ₘ f) f' g) (whiskerNatRight (braidNat (g' ⊗ₘ f) f') g))) ?_
    (IsModif.bicategoricalIsoComp
    -- L5
    (((whiskerRightEquivCounit_isModif hν g).whiskerRight
      (compNat (braidNat ((g' ⊗ₘ f) ⊗ₘ f') g) (compNat (whiskerNatLeft g (assocNat g' f f'))
        (assocInvNat g g' (f ⊗ₘ f'))))).whiskerLeft (assocInvNat (g' ⊗ₘ f) f' g)) ?_
    (IsModif.id _))))))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, hexRTgtNat, hexSSrcNat, hexSTgtNat]
    bicategory

/-- The reversed pentagonator `pentRev X Y Z W` is a modification at `(f, g, h, k)`: from the cell of its source word
`(U_X ⊗ a•) ⊙ a• ⊙ (a• ⊗ U_W)` to the cell of its target `a• ⊙ a•` (`pentagonator_isModif` carried through the full reversal
`fullMate` with the composite counit and unit, the (V1)-(V4)/`fullMate`/`compUnit₂`/`compCounit₂` chains of
`lem_variation_of_modification` inlined — their generic forms live only in the parked `SlotUnitForms.Modif`). -/
theorem pentRev_isModif' {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    IsModif (compNat (whiskerNatLeft f (assocInvNat g h k))
        (compNat (assocInvNat f (g ⊗ₘ h) k) (whiskerNatRight (assocInvNat f g h) k)))
      (compNat (assocInvNat f g (h ⊗ₘ k)) (assocInvNat (f ⊗ₘ g) h k))
      (pentRev X' Y' Z' W').hom (pentRev X Y Z W).hom := by
  -- the composite counit of the source word, `compCounit₂ ε₁ (compCounit₂ ε₂ ε₃)`
  have hε₂₃ : IsModif (compNat (compNat (whiskerNatLeft f (assocInvNat g h k)) (assocInvNat f (g ⊗ₘ h) k))
        (compNat (assocNat f (g ⊗ₘ h) k) (whiskerNatLeft f (assocNat g h k))))
      (idNat (f ⊗ₘ (g ⊗ₘ (h ⊗ₘ k))))
      (compCounit₂ (assocCounit X' (Y' ⊗ Z') W') (whiskerLeftEquivCounit X' (assocCounit Y' Z' W'))).hom
      (compCounit₂ (assocCounit X (Y ⊗ Z) W) (whiskerLeftEquivCounit X (assocCounit Y Z W))).hom := by
    unfold compCounit₂
    exact (IsModif.associator _ _ _).comp ((((IsModif.associator_inv _ _ _).comp
      (((assocCounit_isModif f (g ⊗ₘ h) k).whiskerRight _).comp (IsModif.leftUnitor _))).whiskerLeft _).comp
      (whiskerLeftEquivCounit_isModif (assocCounit_isModif g h k) f))
  have hε : IsModif (compNat (compNat (compNat (whiskerNatLeft f (assocInvNat g h k)) (assocInvNat f (g ⊗ₘ h) k))
          (whiskerNatRight (assocInvNat f g h) k))
        (compNat (whiskerNatRight (assocNat f g h) k) (compNat (assocNat f (g ⊗ₘ h) k) (whiskerNatLeft f (assocNat g h k)))))
      (idNat (f ⊗ₘ (g ⊗ₘ (h ⊗ₘ k))))
      (compCounit₂ (whiskerRightEquivCounit (assocCounit X' Y' Z') W')
        (compCounit₂ (assocCounit X' (Y' ⊗ Z') W') (whiskerLeftEquivCounit X' (assocCounit Y' Z' W')))).hom
      (compCounit₂ (whiskerRightEquivCounit (assocCounit X Y Z) W)
        (compCounit₂ (assocCounit X (Y ⊗ Z) W) (whiskerLeftEquivCounit X (assocCounit Y Z W)))).hom := by
    unfold compCounit₂
    exact (IsModif.associator _ _ _).comp ((((IsModif.associator_inv _ _ _).comp
      (((whiskerRightEquivCounit_isModif (assocCounit_isModif f g h) k).whiskerRight _).comp
        (IsModif.leftUnitor _))).whiskerLeft _).comp hε₂₃)
  -- the composite unit of the target word, `compUnit₂ η₁ η₂`
  have hη : IsModif (idNat (((f ⊗ₘ g) ⊗ₘ h) ⊗ₘ k))
      (compNat (compNat (assocNat (f ⊗ₘ g) h k) (assocNat f g (h ⊗ₘ k)))
        (compNat (assocInvNat f g (h ⊗ₘ k)) (assocInvNat (f ⊗ₘ g) h k)))
      (compUnit₂ (assocUnit (X' ⊗ Y') Z' W') (assocUnit X' Y' (Z' ⊗ W'))).hom
      (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))).hom := by
    unfold compUnit₂
    exact (assocUnit_isModif (f ⊗ₘ g) h k).comp ((((IsModif.leftUnitor_inv _).comp
      (((assocUnit_isModif f g (h ⊗ₘ k)).whiskerRight _).comp (IsModif.associator _ _ _))).whiskerLeft _).comp
      (IsModif.associator_inv _ _ _))
  have hΓ := pentagonator_isModif f g h k
  unfold pentSrcNat pentTgtNat at hΓ
  unfold pentRev fullMate
  exact (IsModif.associator_inv _ _ _).comp ((IsModif.rightUnitor_inv _).comp ((hη.whiskerLeft _).comp
    ((IsModif.associator_inv _ _ _).comp (((hΓ.symm.whiskerLeft _).whiskerRight _).comp
      ((hε.whiskerRight _).comp (IsModif.leftUnitor _))))))

/-- `cyclicShiftMirrorPentR0` (the reversed pentagonator `π•_{R,R',S,S'}` varied by (V1) along `U_R ⊗ a•_{R',S,S'}`, (V1) along
`a•_{R,Q^m,S'}` and (V4) along `a•_{W^m,S,S'}`) is a modification at `(f, f', g, g')`: from the cell of `(a•_{R,R',S} ⊗ U_{S'}) ⊙ a_{W^m,S,S'}`
to the cell of `a_{R,Q^m,S'} ⊙ (U_R ⊗ a_{R',S,S'}) ⊙ a•_{R,R',S⊗S'}` (mirror of `cyclicShiftPentR0_isModif`; the (V1) along the whiskered
`a•` through `whiskerLeftEquivUnit_isModif_letter`). -/
theorem cyclicShiftMirrorPentR0_isModif :
    IsModif (compNat (whiskerNatRight (assocInvNat f f' g) g') (assocNat (f ⊗ₘ f') g g'))
      (compNat (assocNat f (f' ⊗ₘ g) g')
        (compNat (whiskerNatLeft f (assocNat f' g g')) (assocInvNat f f' (g ⊗ₘ g'))))
      (cyclicShiftMirrorPentR0 R₁ R₁' S₁ S₁').hom (cyclicShiftMirrorPentR0 R R' S S').hom := by
  have hπ := pentRev_isModif' f f' g g'
  -- (V1) along `U_R ⊗ a•_{R',S,S'}`
  have hb : IsModif (compNat (assocInvNat f (f' ⊗ₘ g) g') (whiskerNatRight (assocInvNat f f' g) g'))
      (compNat (whiskerNatLeft f (assocNat f' g g')) (compNat (assocInvNat f f' (g ⊗ₘ g')) (assocInvNat (f ⊗ₘ f') g g')))
      (varSrcFirst (whiskerLeftEquivUnit R₁ (assocUnit R₁' S₁ S₁')).symm (pentRev R₁ R₁' S₁ S₁')).hom
      (varSrcFirst (whiskerLeftEquivUnit R (assocUnit R' S S')).symm (pentRev R R' S S')).hom := by
    unfold varSrcFirst
    exact (IsModif.leftUnitor_inv _).comp
      ((((whiskerLeftEquivUnit_isModif_letter (assocUnit_isModif f' g g') f).symm).symm.whiskerRight _).comp
        ((IsModif.associator _ _ _).comp (hπ.whiskerLeft _)))
  -- (V1) along `a•_{R,Q^m,S'}`
  have hc : IsModif (whiskerNatRight (assocInvNat f f' g) g')
      (compNat (assocNat f (f' ⊗ₘ g) g') (compNat (whiskerNatLeft f (assocNat f' g g'))
        (compNat (assocInvNat f f' (g ⊗ₘ g')) (assocInvNat (f ⊗ₘ f') g g'))))
      (varSrcFirst (assocUnit R₁ (R₁' ⊗ S₁) S₁').symm
        (varSrcFirst (whiskerLeftEquivUnit R₁ (assocUnit R₁' S₁ S₁')).symm (pentRev R₁ R₁' S₁ S₁'))).hom
      (varSrcFirst (assocUnit R (R' ⊗ S) S').symm
        (varSrcFirst (whiskerLeftEquivUnit R (assocUnit R' S S')).symm (pentRev R R' S S'))).hom := by
    unfold varSrcFirst
    exact (IsModif.leftUnitor_inv _).comp ((((assocUnit_isModif f (f' ⊗ₘ g) g').symm).symm.whiskerRight _).comp
      ((IsModif.associator _ _ _).comp (hb.whiskerLeft _)))
  -- the rebracketing `≪⊗≫ Iso.refl`
  have hd : IsModif (whiskerNatRight (assocInvNat f f' g) g')
      (compNat (compNat (assocNat f (f' ⊗ₘ g) g')
        (compNat (whiskerNatLeft f (assocNat f' g g')) (assocInvNat f f' (g ⊗ₘ g')))) (assocInvNat (f ⊗ₘ f') g g'))
      (varSrcFirst (assocUnit R₁ (R₁' ⊗ S₁) S₁').symm
        (varSrcFirst (whiskerLeftEquivUnit R₁ (assocUnit R₁' S₁ S₁')).symm (pentRev R₁ R₁' S₁ S₁')) ≪⊗≫
        Iso.refl ((assoc R₁ (R₁' ⊗ S₁) S₁' ≫ (𝟙 R₁ ⊗ₘ assoc R₁' S₁ S₁') ≫ assocInv R₁ R₁' (S₁ ⊗ S₁')) ≫
          assocInv (R₁ ⊗ R₁') S₁ S₁')).hom
      (varSrcFirst (assocUnit R (R' ⊗ S) S').symm
        (varSrcFirst (whiskerLeftEquivUnit R (assocUnit R' S S')).symm (pentRev R R' S S')) ≪⊗≫
        Iso.refl ((assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≫
          assocInv (R ⊗ R') S S')).hom := by
    refine IsModif.bicategoricalIsoComp hc ?_ (IsModif.id _)
    unfold IsModif
    simp only [compNat_hom]
    bicategory
  -- (V4) along `a•_{W^m,S,S'}`
  unfold cyclicShiftMirrorPentR0 varTgtLast
  exact (hd.whiskerRight _).comp ((IsModif.associator _ _ _).comp
    ((((assocCounit_isModif (f ⊗ₘ f') g g').symm).symm.whiskerLeft _).comp (IsModif.rightUnitor _)))

/-- `cyclicShiftMirrorPentR3` (the reversed pentagonator `π•_{S',R,R',S}` varied by (V2) along `a•_{S',R,Q^m}` and (V3) along
`a•_{S',R,R'} ⊗ U_S`) is a modification at `(f, f', g, g')`: from the cell of `a_{S',R,Q^m} ⊙ (U_{S'} ⊗ a•_{R,R',S}) ⊙ a•_{S',W^m,S}` to the
cell of `a•_{Z^m,R',S} ⊙ (a_{S',R,R'} ⊗ U_S)` (mirror of `cyclicShiftPentR3_isModif`; the (V3) along the whiskered `a•` through
`whiskerRightEquivCounit_isModif`). -/
theorem cyclicShiftMirrorPentR3_isModif :
    IsModif (compNat (assocNat g' f (f' ⊗ₘ g))
        (compNat (whiskerNatLeft g' (assocInvNat f f' g)) (assocInvNat g' (f ⊗ₘ f') g)))
      (compNat (assocInvNat (g' ⊗ₘ f) f' g) (whiskerNatRight (assocNat g' f f') g))
      (cyclicShiftMirrorPentR3 R₁ R₁' S₁ S₁').hom (cyclicShiftMirrorPentR3 R R' S S').hom := by
  have hπ := pentRev_isModif' g' f f' g
  -- (V2) along `a•_{S',R,Q^m}`
  have ha : IsModif (compNat (assocNat g' f (f' ⊗ₘ g))
        (compNat (whiskerNatLeft g' (assocInvNat f f' g))
          (compNat (assocInvNat g' (f ⊗ₘ f') g) (whiskerNatRight (assocInvNat g' f f') g))))
      (assocInvNat (g' ⊗ₘ f) f' g)
      (varTgtFirst (assocUnit S₁' R₁ (R₁' ⊗ S₁)).symm (pentRev S₁' R₁ R₁' S₁)).hom
      (varTgtFirst (assocUnit S' R (R' ⊗ S)).symm (pentRev S' R R' S)).hom := by
    unfold varTgtFirst
    exact (hπ.whiskerLeft _).comp ((IsModif.associator_inv _ _ _).comp
      ((((assocUnit_isModif g' f (f' ⊗ₘ g)).symm).whiskerRight _).comp (IsModif.leftUnitor _)))
  -- the rebracketing `Iso.refl ≪⊗≫`
  have hb : IsModif (compNat (compNat (assocNat g' f (f' ⊗ₘ g))
        (compNat (whiskerNatLeft g' (assocInvNat f f' g)) (assocInvNat g' (f ⊗ₘ f') g)))
        (whiskerNatRight (assocInvNat g' f f') g))
      (assocInvNat (g' ⊗ₘ f) f' g)
      (Iso.refl ((assoc S₁' R₁ (R₁' ⊗ S₁) ≫ (𝟙 S₁' ⊗ₘ assocInv R₁ R₁' S₁) ≫ assocInv S₁' (R₁ ⊗ R₁') S₁) ≫
          (assocInv S₁' R₁ R₁' ⊗ₘ 𝟙 S₁)) ≪⊗≫
        varTgtFirst (assocUnit S₁' R₁ (R₁' ⊗ S₁)).symm (pentRev S₁' R₁ R₁' S₁)).hom
      (Iso.refl ((assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) ≫
          (assocInv S' R R' ⊗ₘ 𝟙 S)) ≪⊗≫
        varTgtFirst (assocUnit S' R (R' ⊗ S)).symm (pentRev S' R R' S)).hom := by
    refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ ha
    unfold IsModif
    simp only [compNat_hom]
    bicategory
  -- (V3) along `a•_{S',R,R'} ⊗ U_S`
  unfold cyclicShiftMirrorPentR3 varSrcLast
  exact (IsModif.rightUnitor_inv _).comp
    ((((whiskerRightEquivCounit_isModif (assocCounit_isModif g' f f') g).symm).whiskerLeft _).comp
      ((IsModif.associator_inv _ _ _).comp (hb.whiskerRight _)))

/-- `cyclicShiftMirrorHexR4` (the hexagon `R_{W^m,S,S'}` varied by (V1) along `a_{W^m,S,S'}` and (V3) along `a_{S,S',W^m}`) is a
modification at `(f, f', g, g')`: from `b_{(w, g⊗g')}` to the cell of `a•_{W^m,S,S'} ⊙ (b_{W^m,S} ⊗ U_{S'}) ⊙ a_{S,W^m,S'} ⊙ (U_S ⊗ b_{W^m,S'}) ⊙
a•_{S,S',W^m}` (mirror of `cyclicShiftHexR4_isModif`; `hexRVarFirst_isModif` through (V3) with `assocUnit_isModif`). -/
theorem cyclicShiftMirrorHexR4_isModif :
    IsModif (braidNat (f ⊗ₘ f') (g ⊗ₘ g'))
      (compNat (compNat (assocInvNat (f ⊗ₘ f') g g') (hexRTgtNat (f ⊗ₘ f') g g')) (assocInvNat g g' (f ⊗ₘ f')))
      (cyclicShiftMirrorHexR4 R₁ R₁' S₁ S₁').hom (cyclicShiftMirrorHexR4 R R' S S').hom := by
  unfold cyclicShiftMirrorHexR4 varSrcLast
  exact (IsModif.rightUnitor_inv _).comp (((assocUnit_isModif g g' (f ⊗ₘ f')).whiskerLeft _).comp
    ((IsModif.associator_inv _ _ _).comp ((hexRVarFirst_isModif (f ⊗ₘ f') g g').whiskerRight _)))

/-- `Θ^m_R = cyclicShiftMirrorBraidR` is a modification `W^m_tgt ⇛ Mid^m` (the mirror of `cyclicShiftBraidR_isModif`, twelve factors:
`cyclicShiftMirrorPentR0⁻¹`, the interchanger of `b` with `a•_{(f,f',g)}`, `R'_1`, `cyclicShiftMirrorPentR3`, `cyclicShiftMirrorHexR4`,
`S⁻¹`, the inverse unit and the counit of `a`, the interchanger of `b` with `b_{(w,g')}`, the whiskered syllepsis `ν_{S',W^m}` and the
interchanger of `b` with `a_{(g',f,f')}`). -/
theorem cyclicShiftMirrorBraidR_isModif :
    IsModif (cyclicShiftMirrorTgtNat f f' g g') (cyclicShiftMirrorMidNat f f' g g')
      (cyclicShiftMirrorBraidR R₁ R₁' S₁ S₁').hom (cyclicShiftMirrorBraidR R R' S S').hom := by
  have hb1 := braidNat_interchange (ρ_ g' ≪≫ (λ_ g').symm) (assocInvNat f f' g)
  rw [← whiskerNatLeft_eq_postNat, ← whiskerNatRight_eq_postNat] at hb1
  have hb6 := braidNat_interchange (braidNat (f ⊗ₘ f') g') (ρ_ g ≪≫ (λ_ g).symm)
  rw [← whiskerNatRight_eq_postNat, ← whiskerNatLeft_eq_postNat] at hb6
  have hb8 := braidNat_interchange (assocNat g' f f') (ρ_ g ≪≫ (λ_ g).symm)
  rw [← whiskerNatRight_eq_postNat, ← whiskerNatLeft_eq_postNat] at hb8
  have hν : IsModif (compNat (braidNat g' (f ⊗ₘ f')) (braidNat (f ⊗ₘ f') g')) (idNat (g' ⊗ₘ (f ⊗ₘ f')))
      (syllepsis S₁' (R₁ ⊗ R₁')).hom (syllepsis S' (R ⊗ R')).hom :=
    SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality g' (f ⊗ₘ f')
  unfold cyclicShiftMirrorBraidR cyclicShiftMirrorTgtNat cyclicShiftMirrorNat cyclicShiftMirrorMidNat
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
    -- R0
    (((cyclicShiftMirrorPentR0_isModif f f' g g').symm.whiskerRight (braidNat (f ⊗ₘ f') (g ⊗ₘ g'))).whiskerLeft
      (compNat (assocNat g' f (f' ⊗ₘ g)) (braidNat g' (f ⊗ₘ (f' ⊗ₘ g))))) ?_
    (IsModif.bicategoricalIsoComp
    -- R1
    ((hb1.symm.whiskerRight (compNat (assocNat (f ⊗ₘ f') g g') (braidNat (f ⊗ₘ f') (g ⊗ₘ g')))).whiskerLeft
      (assocNat g' f (f' ⊗ₘ g))) ?_
    (IsModif.bicategoricalIsoComp
    -- R2
    (((hexRVarFirst_isModif g' (f ⊗ₘ f') g).whiskerRight (braidNat (f ⊗ₘ f') (g ⊗ₘ g'))).whiskerLeft
      (compNat (assocNat g' f (f' ⊗ₘ g)) (whiskerNatLeft g' (assocInvNat f f' g)))) ?_
    (IsModif.bicategoricalIsoComp
    -- R3
    ((cyclicShiftMirrorPentR3_isModif f f' g g').whiskerRight
      (compNat (whiskerNatRight (braidNat g' (f ⊗ₘ f')) g) (compNat (assocNat (f ⊗ₘ f') g' g)
        (compNat (whiskerNatLeft (f ⊗ₘ f') (braidNat g' g)) (braidNat (f ⊗ₘ f') (g ⊗ₘ g')))))) ?_
    (IsModif.bicategoricalIsoComp
    -- R4
    ((cyclicShiftMirrorHexR4_isModif f f' g g').whiskerLeft
      (compNat (assocInvNat (g' ⊗ₘ f) f' g) (compNat (whiskerNatRight (assocNat g' f f') g)
        (compNat (whiskerNatRight (braidNat g' (f ⊗ₘ f')) g) (compNat (assocNat (f ⊗ₘ f') g' g)
          (whiskerNatLeft (f ⊗ₘ f') (braidNat g' g))))))) ?_
    (IsModif.bicategoricalIsoComp
    -- R5: `S⁻¹`
    (((hexS_isModif (f ⊗ₘ f') g' g).symm.whiskerRight
      (compNat (assocNat g (f ⊗ₘ f') g') (compNat (whiskerNatLeft g (braidNat (f ⊗ₘ f') g'))
        (assocInvNat g g' (f ⊗ₘ f'))))).whiskerLeft
      (compNat (assocInvNat (g' ⊗ₘ f) f' g) (compNat (whiskerNatRight (assocNat g' f f') g)
        (compNat (whiskerNatRight (braidNat g' (f ⊗ₘ f')) g) (assocNat (f ⊗ₘ f') g' g))))) ?_
    (IsModif.bicategoricalIsoComp
    -- R5: the inverse unit of `a`
    (((assocUnit_isModif (f ⊗ₘ f') g' g).symm.whiskerRight
      (compNat (braidNat ((f ⊗ₘ f') ⊗ₘ g') g) (compNat (assocInvNat g (f ⊗ₘ f') g')
        (compNat (assocNat g (f ⊗ₘ f') g') (compNat (whiskerNatLeft g (braidNat (f ⊗ₘ f') g'))
          (assocInvNat g g' (f ⊗ₘ f'))))))).whiskerLeft
      (compNat (assocInvNat (g' ⊗ₘ f) f' g) (compNat (whiskerNatRight (assocNat g' f f') g)
        (whiskerNatRight (braidNat g' (f ⊗ₘ f')) g)))) ?_
    (IsModif.bicategoricalIsoComp
    -- R5: the counit of `a`
    (((assocCounit_isModif g (f ⊗ₘ f') g').whiskerRight
      (compNat (whiskerNatLeft g (braidNat (f ⊗ₘ f') g')) (assocInvNat g g' (f ⊗ₘ f')))).whiskerLeft
      (compNat (assocInvNat (g' ⊗ₘ f) f' g) (compNat (whiskerNatRight (assocNat g' f f') g)
        (compNat (whiskerNatRight (braidNat g' (f ⊗ₘ f')) g) (braidNat ((f ⊗ₘ f') ⊗ₘ g') g))))) ?_
    (IsModif.bicategoricalIsoComp
    -- R6
    ((hb6.symm.whiskerRight (assocInvNat g g' (f ⊗ₘ f'))).whiskerLeft
      (compNat (assocInvNat (g' ⊗ₘ f) f' g) (compNat (whiskerNatRight (assocNat g' f f') g)
        (whiskerNatRight (braidNat g' (f ⊗ₘ f')) g)))) ?_
    (IsModif.bicategoricalIsoComp
    -- R7
    (((whiskerRightEquivCounit_isModif hν g).whiskerRight
      (compNat (braidNat (g' ⊗ₘ (f ⊗ₘ f')) g) (assocInvNat g g' (f ⊗ₘ f')))).whiskerLeft
      (compNat (assocInvNat (g' ⊗ₘ f) f' g) (whiskerNatRight (assocNat g' f f') g))) ?_
    (IsModif.bicategoricalIsoComp
    -- R8
    ((hb8.whiskerRight (assocInvNat g g' (f ⊗ₘ f'))).whiskerLeft (assocInvNat (g' ⊗ₘ f) f' g)) ?_
    (IsModif.id _))))))))))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, hexRTgtNat, hexSSrcNat, hexSTgtNat]
    bicategory

/-- **The modification axiom of `Θ^{mir}`** (DAG node `lem_cyclic_shift_mirror_braid_naturality`, CLAIM): at the 1-cell
`(f, f', g, g')` of `B⁴`, `Θ^{mir}_{R₁,S₁}` whiskered by the source letter and followed by the cell of `W^m_tgt` equals the cell
of `W^m_src` followed by `Θ^{mir}_{R,S}` whiskered by the target letter. Mirror of `cyclicShiftBraid_naturality`. Proof:
`Θ^{mir} = Θ^m_L ; (Θ^m_R)⁻¹` with `cyclicShiftMirrorBraidL_isModif`, `cyclicShiftMirrorBraidR_isModif`. -/
theorem cyclicShiftMirrorBraid_naturality :
    ((g' ⊗ₘ f) ⊗ₘ (f' ⊗ₘ g)) ◁ (cyclicShiftMirrorBraid R₁ R₁' S₁ S₁').hom ≫ (cyclicShiftMirrorTgtNat f f' g g').hom =
      (cyclicShiftMirrorSrcNat f f' g g').hom ≫
        (cyclicShiftMirrorBraid R R' S S').hom ▷ ((g ⊗ₘ g') ⊗ₘ (f ⊗ₘ f')) := by
  have H : IsModif (cyclicShiftMirrorSrcNat f f' g g') (cyclicShiftMirrorTgtNat f f' g g')
      (cyclicShiftMirrorBraid R₁ R₁' S₁ S₁').hom (cyclicShiftMirrorBraid R R' S S').hom := by
    unfold cyclicShiftMirrorBraid
    exact (cyclicShiftMirrorBraidL_isModif f f' g g').comp (cyclicShiftMirrorBraidR_isModif f f' g g').symm
  exact H

/-- The claim in the library's `IsModif` form. Mirror of `cyclicShiftBraid_isModif`. -/
theorem cyclicShiftMirrorBraid_isModif :
    IsModif (cyclicShiftMirrorSrcNat f f' g g') (cyclicShiftMirrorTgtNat f f' g g')
      (cyclicShiftMirrorBraid R₁ R₁' S₁ S₁').hom (cyclicShiftMirrorBraid R R' S S').hom :=
  cyclicShiftMirrorBraid_naturality f f' g g'

end Words

section Bookkeeping

/-! The unit-constraint bookkeeping behind the mirror one-slot corollaries (the mirror of the lower module's section
`Bookkeeping`, with `tensorIdRight` for `tensorIdLeft`, `a` for `a•` and the interchanger's slots exchanged); the generic bricks
`IsModif.conjLetters`, `compNat_conjLetters`, `postNat_conjLetters`, `braidNat_unitLeft/Right` are those of
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidNaturality`. -/

/-- `⊗.map₂` of `𝟙 f` paired with a composite letter iso is the composite of the two `⊗.map₂`'s (the mirror of
`map₂Iso_prod_trans_refl`). -/
theorem map₂Iso_refl_prod_trans {R S : B} (f : R ⟶ S) {P Q : B} {a b c : P ⟶ Q} (A : a ≅ b) (A' : b ≅ c) :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (A ≪≫ A') : (f ×ₘ a) ≅ (f ×ₘ c)) =
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) A : (f ×ₘ a) ≅ (f ×ₘ b)) ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) A' : (f ×ₘ b) ≅ (f ×ₘ c)) := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (Category.comp_id _).symm rfl

/-- The naturality cell of `a` at the identity letter `(U_X, U_Y, U_Z)` is the unit-constraint swap (the mirror of
`assocInvNat_id_id_id_eq`: `StrongTrans.naturality_id` of `(assocEquiv B).hom`). -/
theorem assocNat_id_id_id_eq (X Y Z : B) :
    assocNat (𝟙 X) (𝟙 Y) (𝟙 Z) =
      whiskerRightIso (tensorIdLeft X Y (𝟙 Z) ≪≫ (tensorFun B).mapId (X ⊗ Y, Z)) (assoc X Y Z) ≪≫
        (λ_ (assoc X Y Z) ≪≫ (ρ_ (assoc X Y Z)).symm) ≪≫
        whiskerLeftIso (assoc X Y Z) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) ((tensorFun B).mapId (Y, Z))) ≪≫
          (tensorFun B).mapId (X, Y ⊗ Z)).symm := by
  have h := (assocEquiv B).hom.naturality_id (X, Y, Z)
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
  rw [← cancel_mono (assoc X Y Z ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) ((tensorFun B).mapId (Y, Z))) ≪≫
    (tensorFun B).mapId (X, Y ⊗ Z)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact h

/-- The opening cell `strandShiftFirstMirror X X' Y Y' Z f` is the cell `cyclicShiftMirrorNat f (𝟙 X') (𝟙 Y) (𝟙 Y')` of the axiom's
words at the one-slot letter, conjugated by the unit constraints `ι` (`tensorIdLeft`) at the two ends; the fourth factor's cell is
`whiskerNatLeft` at the identity letter `𝟙 Y` (`postNat_tensorLeft`). Mirror of `strandShiftFirst_eq`. -/
theorem strandShiftFirstMirror_eq (X X' Y Y' Z : B) (f : Z ⟶ X) :
    ShadowDatum.strandShiftFirstMirror X X' Y Y' Z f =
      whiskerRightIso (tensorIdLeft X' Y (𝟙 Y' ⊗ₘ f)).symm (cyclicShiftMirror X X' Y Y') ≪≫
        cyclicShiftMirrorNat f (𝟙 X') (𝟙 Y) (𝟙 Y') ≪≫
        whiskerLeftIso (cyclicShiftMirror Z X' Y Y') (tensorIdLeft Y Y' (f ⊗ₘ 𝟙 X')) := by
  have h4 : (tensorLeftComp Y ((𝟙 Y' ⊗ₘ f) ⊗ₘ 𝟙 X') (assoc Y' X X') ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y)) (assocNat (𝟙 Y') f (𝟙 X'))) ≪≫
      (tensorLeftComp Y (assoc Y' Z X') (𝟙 Y' ⊗ₘ (f ⊗ₘ 𝟙 X'))).symm) =
      whiskerNatLeft (𝟙 Y) (assocNat (𝟙 Y') f (𝟙 X')) := by
    rw [← postNat_tensorLeft]
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, postNat_hom, tensorLeft_mapComp_eq, Iso.symm_inv, tensorLeft_map₂,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    rfl
  unfold ShadowDatum.strandShiftFirstMirror cyclicShiftMirrorNat
  rw [h4]
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, bicategoricalIsoComp,
    Iso.refl_hom]
  bicategory

section SecondSlotMirror

variable (X X' Y Y' Z : B) (f : Z ⟶ Y)

/-- Factor 1: `a_{(U_{X'}, f, U_{Y'⊗X})}` from `a_{(U_{X'}, f, U_{Y'} ⊗ U_X)}`. -/
theorem strandShiftSecondMirror_factor1 :
    assocNat (𝟙 X') f (𝟙 (Y' ⊗ X)) =
      whiskerRightIso (tensorIdRight (𝟙 X' ⊗ₘ f) Y' X).symm (assoc X' Y (Y' ⊗ X)) ≪≫
        assocNat (𝟙 X') f (𝟙 Y' ⊗ₘ 𝟙 X) ≪≫
        whiskerLeftIso (assoc X' Z (Y' ⊗ X))
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X')) (tensorIdRight f Y' X))) := by
  have h : (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ 𝟙 f) ×ₘ ((tensorFun B).mapId (Y', X)).hom) ▷
        assoc X' Y (Y' ⊗ X) ≫ (assocNat (𝟙 X') f (𝟙 (Y' ⊗ X))).hom =
      (assocNat (𝟙 X') f (𝟙 Y' ⊗ₘ 𝟙 X)).hom ≫ assoc X' Z (Y' ⊗ X) ◁
        (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ (tensorFun B).map₂ (𝟙 f ×ₘ ((tensorFun B).mapId (Y', X)).hom)) :=
    (assocEquiv B).hom.naturality_naturality (a := (X', Z, Y' ⊗ X)) (b := (X', Y, Y' ⊗ X))
      (f := 𝟙 X' ×ₘ (f ×ₘ (𝟙 Y' ⊗ₘ 𝟙 X))) (g := 𝟙 X' ×ₘ (f ×ₘ 𝟙 (Y' ⊗ X)))
      (𝟙 (𝟙 X') ×ₘ (𝟙 f ×ₘ ((tensorFun B).mapId (Y', X)).hom))
  have e : (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ 𝟙 f) = 𝟙 (𝟙 X' ⊗ₘ f) := (tensorFun B).map₂_id _
  rw [e] at h
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← cancel_epi ((tensorIdRight (𝟙 X' ⊗ₘ f) Y' X).hom ▷ assoc X' Y (Y' ⊗ X)), hom_inv_whiskerRight_assoc]
  simpa [tensorIdRight] using h

/-- Factor 2: `b_{(U_{X'}, f ⊗ U_{Y'⊗X})}` from `b_{(U_{X'}, f ⊗ (U_{Y'} ⊗ U_X))}`. -/
theorem strandShiftSecondMirror_factor2 :
    braidNat (𝟙 X') (f ⊗ₘ 𝟙 (Y' ⊗ X)) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X')) (tensorIdRight f Y' X))).symm
          (braid X' (Y ⊗ (Y' ⊗ X))) ≪≫
        braidNat (𝟙 X') (f ⊗ₘ (𝟙 Y' ⊗ₘ 𝟙 X)) ≪≫
        whiskerLeftIso (braid X' (Z ⊗ (Y' ⊗ X)))
          ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight f Y' X) (Iso.refl (𝟙 X')))) := by
  have h := braidNat_natural (𝟙 (𝟙 X')) (tensorIdRight f Y' X).hom
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← cancel_epi (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X')) (tensorIdRight f Y' X))).hom ▷
    braid X' (Y ⊗ (Y' ⊗ X))), hom_inv_whiskerRight_assoc]
  simpa using h

/-- Factor 3 (with the unit constraint `ι₁` that `strandShiftSecondMirror` attaches to it): `a_{(f, U_{Y'⊗X}, U_{X'})} ; (a ◁ ι₁)` from
`a_{(f, U_{Y'} ⊗ U_X, U_{X'})}`, the end letter converted to the fully compound `f ⊗ U_{(Y'⊗X)⊗X'}`. -/
theorem strandShiftSecondMirror_factor3 :
    assocNat f (𝟙 (Y' ⊗ X)) (𝟙 X') ≪≫
        whiskerLeftIso (assoc Z (Y' ⊗ X) X') (tensorIdRight f (Y' ⊗ X) X') =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight f Y' X) (Iso.refl (𝟙 X')))).symm
          (assoc Y (Y' ⊗ X) X') ≪≫
        assocNat f (𝟙 Y' ⊗ₘ 𝟙 X) (𝟙 X') ≪≫
        whiskerLeftIso (assoc Z (Y' ⊗ X) X')
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f)
            (tensorIdLeft Y' X (𝟙 X') ≪≫ (tensorFun B).mapId (Y' ⊗ X, X')))) := by
  rw [map₂Iso_refl_prod_trans]
  have h : (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 f ×ₘ ((tensorFun B).mapId (Y', X)).hom) ×ₘ 𝟙 (𝟙 X')) ▷
        assoc Y (Y' ⊗ X) X' ≫ (assocNat f (𝟙 (Y' ⊗ X)) (𝟙 X')).hom =
      (assocNat f (𝟙 Y' ⊗ₘ 𝟙 X) (𝟙 X')).hom ≫ assoc Z (Y' ⊗ X) X' ◁
        (tensorFun B).map₂ (𝟙 f ×ₘ (tensorFun B).map₂ (((tensorFun B).mapId (Y', X)).hom ×ₘ 𝟙 (𝟙 X'))) :=
    (assocEquiv B).hom.naturality_naturality (a := (Z, Y' ⊗ X, X')) (b := (Y, Y' ⊗ X, X'))
      (f := f ×ₘ ((𝟙 Y' ⊗ₘ 𝟙 X) ×ₘ 𝟙 X')) (g := f ×ₘ (𝟙 (Y' ⊗ X) ×ₘ 𝟙 X'))
      (𝟙 f ×ₘ (((tensorFun B).mapId (Y', X)).hom ×ₘ 𝟙 (𝟙 X')))
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeft_comp,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← cancel_epi (((tensorFun B).map₂Iso (Iso.prod (tensorIdRight f Y' X) (Iso.refl (𝟙 X')))).hom ▷
    assoc Y (Y' ⊗ X) X'), hom_inv_whiskerRight_assoc, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun z => z ≫ assoc Z (Y' ⊗ X) X' ◁ (tensorIdRight f (Y' ⊗ X) X').hom) h

/-- Factor 5: `a•_{(f, U_{Y'}, U_{X⊗X'})}` from `a•_{(f, U_{Y'}, U_X ⊗ U_{X'})}`. -/
theorem strandShiftSecondMirror_factor5 :
    assocInvNat f (𝟙 Y') (𝟙 (X ⊗ X')) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y')) ((tensorFun B).mapId (X, X')))))).symm
          (assocInv Y Y' (X ⊗ X')) ≪≫
        assocInvNat f (𝟙 Y') (𝟙 X ⊗ₘ 𝟙 X') ≪≫
        whiskerLeftIso (assocInv Z Y' (X ⊗ X')) (tensorIdRight (f ⊗ₘ 𝟙 Y') X X') := by
  have h : (tensorFun B).map₂ (𝟙 f ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y') ×ₘ ((tensorFun B).mapId (X, X')).hom)) ▷
        assocInv Y Y' (X ⊗ X') ≫ (assocInvNat f (𝟙 Y') (𝟙 (X ⊗ X'))).hom =
      (assocInvNat f (𝟙 Y') (𝟙 X ⊗ₘ 𝟙 X')).hom ≫ assocInv Z Y' (X ⊗ X') ◁
        (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 (𝟙 Y')) ×ₘ ((tensorFun B).mapId (X, X')).hom) :=
    (assocEquiv B).inv.naturality_naturality (a := (Z, Y', X ⊗ X')) (b := (Y, Y', X ⊗ X'))
      (f := f ×ₘ (𝟙 Y' ×ₘ (𝟙 X ⊗ₘ 𝟙 X'))) (g := f ×ₘ (𝟙 Y' ×ₘ 𝟙 (X ⊗ X')))
      (𝟙 f ×ₘ (𝟙 (𝟙 Y') ×ₘ ((tensorFun B).mapId (X, X')).hom))
  have e : (tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 (𝟙 Y')) = 𝟙 (f ⊗ₘ 𝟙 Y') := (tensorFun B).map₂_id _
  rw [e] at h
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← cancel_epi (((tensorFun B).map₂Iso (Iso.prod (Iso.refl f)
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y')) ((tensorFun B).mapId (X, X')))))).hom ▷
    assocInv Y Y' (X ⊗ X')), hom_inv_whiskerRight_assoc]
  simpa [tensorIdRight] using h

/-- Factor 4: the interchanger `(blockInterchange f a_{Y',X,X'})⁻¹` of `strandShiftSecondMirror` from `whiskerNatLeft` of `a`'s
naturality at the identity letter `(U_{Y'}, U_X, U_{X'})` (the mirror of `strandShiftSecond_factor4`: `assocNat_id_id_id_eq`,
`postNat_conjLetters`, `blockInterchange` as `postNat ⊗`). -/
theorem strandShiftSecondMirror_factor4 :
    (blockInterchange f (assoc Y' X X')).symm =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f)
          (tensorIdLeft Y' X (𝟙 X') ≪≫ (tensorFun B).mapId (Y' ⊗ X, X')))).symm (𝟙 Y ⊗ₘ assoc Y' X X') ≪≫
        whiskerNatLeft f (assocNat (𝟙 Y') (𝟙 X) (𝟙 X')) ≪≫
        whiskerLeftIso (𝟙 Z ⊗ₘ assoc Y' X X')
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f)
            ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y')) ((tensorFun B).mapId (X, X'))) ≪≫
              (tensorFun B).mapId (Y', X ⊗ X')))) := by
  have hBI : (blockInterchange f (assoc Y' X X')).symm =
      postNat (tensorFun B) (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ (assoc Y' X X') ≪≫ (ρ_ (assoc Y' X X')).symm)) := by
    ext
    simp only [blockInterchange, unitBlockMerge, blockUnitMerge, postNat, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
    rw [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
  have hW : whiskerNatLeft f (assocNat (𝟙 Y') (𝟙 X) (𝟙 X')) =
      postNat (tensorFun B) (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (assocNat (𝟙 Y') (𝟙 X) (𝟙 X'))) :=
    whiskerNatLeft_eq_postNat _ _
  have hP : Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (assocNat (𝟙 Y') (𝟙 X) (𝟙 X')) =
      whiskerRightIso (Iso.prod (Iso.refl f) (tensorIdLeft Y' X (𝟙 X') ≪≫ (tensorFun B).mapId (Y' ⊗ X, X')))
          (𝟙 Y ×ₘ assoc Y' X X') ≪≫
        Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ (assoc Y' X X') ≪≫ (ρ_ (assoc Y' X X')).symm) ≪≫
        whiskerLeftIso (𝟙 Z ×ₘ assoc Y' X X')
          (Iso.prod (Iso.refl f) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y')) ((tensorFun B).mapId (X, X'))) ≪≫
            (tensorFun B).mapId (Y', X ⊗ X'))).symm := by
    rw [assocNat_id_id_id_eq]
    apply Iso.ext
    refine Prod.ext ?_ rfl
    show (ρ_ f ≪≫ (λ_ f).symm).hom = 𝟙 f ▷ 𝟙 Y ≫ (ρ_ f ≪≫ (λ_ f).symm).hom ≫ 𝟙 Z ◁ 𝟙 f
    simp
  rw [hBI, hW, hP, postNat_conjLetters]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Category.assoc]
  rw [← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id, id_whiskerRight,
    Category.id_comp, ← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id,
    PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]

/-- Factor 5 with the inverse unit constraint `ι₂⁻¹` that `strandShiftSecondMirror` attaches before it. -/
theorem strandShiftSecondMirror_factor5' :
    whiskerRightIso (tensorIdRight f Y' (X ⊗ X')).symm (assocInv Y Y' (X ⊗ X')) ≪≫
        assocInvNat f (𝟙 Y') (𝟙 (X ⊗ X')) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y')) ((tensorFun B).mapId (X, X'))) ≪≫
            (tensorFun B).mapId (Y', X ⊗ X')))).symm (assocInv Y Y' (X ⊗ X')) ≪≫
        assocInvNat f (𝟙 Y') (𝟙 X ⊗ₘ 𝟙 X') ≪≫
        whiskerLeftIso (assocInv Z Y' (X ⊗ X')) (tensorIdRight (f ⊗ₘ 𝟙 Y') X X') := by
  rw [strandShiftSecondMirror_factor5, map₂Iso_refl_prod_trans]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
    Category.assoc]
  rfl

/-- `strandShiftSecondMirror` as the `compNat` chain of its five factors. -/
theorem strandShiftSecondMirror_eq_compNat :
    ShadowDatum.strandShiftSecondMirror X X' Y Y' Z f =
      compNat (assocNat (𝟙 X') f (𝟙 (Y' ⊗ X)))
        (compNat (braidNat (𝟙 X') (f ⊗ₘ 𝟙 (Y' ⊗ X)))
          (compNat (assocNat f (𝟙 (Y' ⊗ X)) (𝟙 X') ≪≫
              whiskerLeftIso (assoc Z (Y' ⊗ X) X') (tensorIdRight f (Y' ⊗ X) X'))
            (compNat (blockInterchange f (assoc Y' X X')).symm
              (whiskerRightIso (tensorIdRight f Y' (X ⊗ X')).symm (assocInv Y Y' (X ⊗ X')) ≪≫
                assocInvNat f (𝟙 Y') (𝟙 (X ⊗ X')))))) := by
  unfold ShadowDatum.strandShiftSecondMirror
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, bicategoricalIsoComp,
    Iso.refl_hom]
  bicategory

/-- The opening cell `strandShiftSecondMirror X X' Y Y' Z f` is the cell `cyclicShiftMirrorNat (𝟙 X) (𝟙 X') f (𝟙 Y')` of the axiom's
words at the one-slot letter, conjugated by the unit constraints `ι` (`tensorIdRight`) at the two ends. Mirror of
`strandShiftSecond_eq`. -/
theorem strandShiftSecondMirror_eq :
    ShadowDatum.strandShiftSecondMirror X X' Y Y' Z f =
      whiskerRightIso (tensorIdRight (𝟙 X' ⊗ₘ f) Y' X).symm (cyclicShiftMirror X X' Y Y') ≪≫
        cyclicShiftMirrorNat (𝟙 X) (𝟙 X') f (𝟙 Y') ≪≫
        whiskerLeftIso (cyclicShiftMirror X X' Z Y') (tensorIdRight (f ⊗ₘ 𝟙 Y') X X') := by
  rw [strandShiftSecondMirror_eq_compNat, strandShiftSecondMirror_factor1, strandShiftSecondMirror_factor2,
    strandShiftSecondMirror_factor3, strandShiftSecondMirror_factor4, strandShiftSecondMirror_factor5',
    compNat_conjLetters, compNat_conjLetters, compNat_conjLetters, compNat_conjLetters]
  rfl

end SecondSlotMirror

end Bookkeeping

section OneSlot

variable (X X' Y Y' Z : B)

/-- **One-slot corollary, the first block's 0-cell** (`lem_cyclic_shift_mirror_braid_naturality`, step 6; the upper twin's
transport (A°): `Θ^{mir}_{R,S}` at `φ_P : V → R`). For `f : Z ⟶ X`: `Θ^{mir}_{X,Y}` whiskered by the source letter
`(U_{Y'} ⊗ f) ⊗ U_{X'⊗Y}` and followed by the one-slot cell of `W^m_tgt` — `strandShiftSecondMirror Y Y' X X' Z f` (the shift
`P^{mir}_{Y,X}` in the strand `X`) pasted with `braidNat` at `(f ⊗ U_{X'}, U_{Y⊗Y'})` — equals the one-slot cell of `W^m_src` —
`braidNat` at `(U_{Y'} ⊗ f, U_{X'⊗Y})` pasted with `strandShiftFirstMirror X X' Y Y' Z f` — followed by `Θ^{mir}_{Z,Y}` whiskered
by the target letter `U_{Y⊗Y'} ⊗ (f ⊗ U_{X'})`. Mirror of `cyclicShiftBraid_naturality_slotFirst`: the axiom at
`(f, 𝟙, 𝟙, 𝟙)` transported along `ι_{X',Y}`, `ι_{Y,Y'}` (`IsModif.conjLetters`), the squares identified by `braidNat_unitRight`,
`strandShiftFirstMirror_eq`, `strandShiftSecondMirror_eq`, `compNat_conjLetters`. -/
theorem cyclicShiftMirrorBraid_naturality_slotFirst (f : Z ⟶ X) :
    ((𝟙 Y' ⊗ₘ f) ⊗ₘ 𝟙 (X' ⊗ Y)) ◁ (cyclicShiftMirrorBraid X X' Y Y').hom ≫
        (compNat (ShadowDatum.strandShiftSecondMirror Y Y' X X' Z f) (braidNat (f ⊗ₘ 𝟙 X') (𝟙 (Y ⊗ Y')))).hom =
      (compNat (braidNat (𝟙 Y' ⊗ₘ f) (𝟙 (X' ⊗ Y))) (ShadowDatum.strandShiftFirstMirror X X' Y Y' Z f)).hom ≫
        (cyclicShiftMirrorBraid Z X' Y Y').hom ▷ (𝟙 (Y ⊗ Y') ⊗ₘ (f ⊗ₘ 𝟙 X')) := by
  have h := cyclicShiftMirrorBraid_isModif f (𝟙 X') (𝟙 Y) (𝟙 Y')
  have e1 : compNat (braidNat (𝟙 Y' ⊗ₘ f) (𝟙 (X' ⊗ Y))) (ShadowDatum.strandShiftFirstMirror X X' Y Y' Z f) =
      whiskerRightIso (tensorIdRight (𝟙 Y' ⊗ₘ f) X' Y).symm _ ≪≫ cyclicShiftMirrorSrcNat f (𝟙 X') (𝟙 Y) (𝟙 Y') ≪≫
        whiskerLeftIso _ (tensorIdLeft Y Y' (f ⊗ₘ 𝟙 X')) := by
    rw [braidNat_unitRight, strandShiftFirstMirror_eq, compNat_conjLetters]; rfl
  have e2 : compNat (ShadowDatum.strandShiftSecondMirror Y Y' X X' Z f) (braidNat (f ⊗ₘ 𝟙 X') (𝟙 (Y ⊗ Y'))) =
      whiskerRightIso (tensorIdRight (𝟙 Y' ⊗ₘ f) X' Y).symm _ ≪≫ cyclicShiftMirrorTgtNat f (𝟙 X') (𝟙 Y) (𝟙 Y') ≪≫
        whiskerLeftIso _ (tensorIdLeft Y Y' (f ⊗ₘ 𝟙 X')) := by
    rw [strandShiftSecondMirror_eq, braidNat_unitRight, compNat_conjLetters]; rfl
  have H := IsModif.conjLetters (tensorIdRight (𝟙 Y' ⊗ₘ f) X' Y).symm (tensorIdLeft Y Y' (f ⊗ₘ 𝟙 X')) h
  rw [← e1, ← e2] at H
  exact H

/-- **One-slot corollary, the second block's 0-cell** (`lem_cyclic_shift_mirror_braid_naturality`, step 6; the upper twin's
transport (B°): `Θ^{mir}_{R,P}` at `φ_S : W → P`). For `f : Z ⟶ Y`: `Θ^{mir}_{X,Y}` whiskered by the source letter
`U_{Y'⊗X} ⊗ (U_{X'} ⊗ f)` and followed by the one-slot cell of `W^m_tgt` — `strandShiftFirstMirror Y Y' X X' Z f` (the shift
`P^{mir}_{Y,X}` in the strand `Y`) pasted with `braidNat` at `(U_{X⊗X'}, f ⊗ U_{Y'})` — equals the one-slot cell of `W^m_src` —
`braidNat` at `(U_{Y'⊗X}, U_{X'} ⊗ f)` pasted with `strandShiftSecondMirror X X' Y Y' Z f` — followed by `Θ^{mir}_{X,Z}` whiskered
by the target letter `(f ⊗ U_{Y'}) ⊗ U_{X⊗X'}`. Mirror of `cyclicShiftBraid_naturality_slotSecond`: the axiom at
`(𝟙, 𝟙, f, 𝟙)` transported along `ι_{Y',X}`, `ι_{X,X'}` (`IsModif.conjLetters`), the squares identified by `braidNat_unitLeft`,
`strandShiftSecondMirror_eq`, `strandShiftFirstMirror_eq`, `compNat_conjLetters`. -/
theorem cyclicShiftMirrorBraid_naturality_slotSecond (f : Z ⟶ Y) :
    (𝟙 (Y' ⊗ X) ⊗ₘ (𝟙 X' ⊗ₘ f)) ◁ (cyclicShiftMirrorBraid X X' Y Y').hom ≫
        (compNat (ShadowDatum.strandShiftFirstMirror Y Y' X X' Z f) (braidNat (𝟙 (X ⊗ X')) (f ⊗ₘ 𝟙 Y'))).hom =
      (compNat (braidNat (𝟙 (Y' ⊗ X)) (𝟙 X' ⊗ₘ f)) (ShadowDatum.strandShiftSecondMirror X X' Y Y' Z f)).hom ≫
        (cyclicShiftMirrorBraid X X' Z Y').hom ▷ ((f ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 (X ⊗ X')) := by
  have h := cyclicShiftMirrorBraid_isModif (𝟙 X) (𝟙 X') f (𝟙 Y')
  have e1 : compNat (braidNat (𝟙 (Y' ⊗ X)) (𝟙 X' ⊗ₘ f)) (ShadowDatum.strandShiftSecondMirror X X' Y Y' Z f) =
      whiskerRightIso (tensorIdLeft Y' X (𝟙 X' ⊗ₘ f)).symm _ ≪≫ cyclicShiftMirrorSrcNat (𝟙 X) (𝟙 X') f (𝟙 Y') ≪≫
        whiskerLeftIso _ (tensorIdRight (f ⊗ₘ 𝟙 Y') X X') := by
    rw [braidNat_unitLeft, strandShiftSecondMirror_eq, compNat_conjLetters]; rfl
  have e2 : compNat (ShadowDatum.strandShiftFirstMirror Y Y' X X' Z f) (braidNat (𝟙 (X ⊗ X')) (f ⊗ₘ 𝟙 Y')) =
      whiskerRightIso (tensorIdLeft Y' X (𝟙 X' ⊗ₘ f)).symm _ ≪≫ cyclicShiftMirrorTgtNat (𝟙 X) (𝟙 X') f (𝟙 Y') ≪≫
        whiskerLeftIso _ (tensorIdRight (f ⊗ₘ 𝟙 Y') X X') := by
    rw [strandShiftFirstMirror_eq, braidNat_unitLeft, compNat_conjLetters]; rfl
  have H := IsModif.conjLetters (tensorIdLeft Y' X (𝟙 X' ⊗ₘ f)).symm (tensorIdRight (f ⊗ₘ 𝟙 Y') X X') h
  rw [← e1, ← e2] at H
  exact H

end OneSlot

end Cattrace.BraidedMonoidalBicategory
