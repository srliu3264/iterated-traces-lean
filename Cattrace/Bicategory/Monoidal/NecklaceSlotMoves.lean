import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.Weak.NecklaceSinkMoves

/-!
# Slot moves of necklace words

Written by `dag/generators/three_fold_twisting/mk_slot_moves.py`. A *slot* is a 1-cell `Z : y₁ ⊗ y₂ → y₁ ⊗ y₂` on an
adjacent pair of strands of a right-bracketed stacking, placed as the canonical event `a•_{y₁,y₂,R} ⊙ (Z ⊗ U_R) ⊙ a_{y₁,y₂,R}`
(`Z` alone when the pair is the top of the stacking); the frames `𝔚_A(Z)`, `𝔚_B(Z)` of `lem_compare_3_shadows_pentagon`
(and its mirror) and the slot families `ρ_Z`, `σ_Z` of `lem_left_composite_eq_3_fold_twisting` steps 9-13 are words with
one slot. The two bricks here let the generic swap of the generator carry a slot past an event on the strands above it
(`slotPast`, the naturality of `a•`, `a` at `(U, U, G)` and the tensorator) and past a source inserted above the pair
when the pair is the top (`slotTopInsert`, the naturality of `R•`, the tensorator, the unit of `a`); a slot below an
event uses the event's own brick, and a slot on the passive bundle of a crossing is carried by `Word.transport`.
The third brick, `sinkAcrossCrossBottom₀`, is the sink move (B5) of `NecklaceSinkMoves` (`sinkAcrossCrossBottom`) when
nothing is stacked above the crossing (the crossing is `b_{z,r}` itself); the normalizations of the pentagon frames
(`lem_pentagon_braid_compat`) carry `E_6` across the top crossing `b` of `𝔚_A` with it.
The right pentagon's normalizations (`lem_pentagon_braid_compat_right`) add four bricks: `topPairUnnest` (a top pair
consumed above the strand `y` nested under `x`, un-nested onto the pair `x ⊗ y`, the mirror of `topInsertUnnest`),
`slotTopSinkPast` (a top pair consumed above the bare slot, exchanged with the slot), and the sink slides `slideUnderT` (the
pair at depth 1 under one strand, rest above; the mirror of `slideOverT`) and `slideOverTop` (the pair at the bottom under one
strand and nothing else; `slideOverT` with an empty rest).

IN-PLACE GENERALIZATION to the weak classes (the maintainer's ruling of 2026-11-12: a cast-free module is re-bound, not twinned; the G4 lead's decision
of 2026-11-17 on `lean/.sandbox/G4/f2_pentagon/PL/INTERFACE.md` Q4; candidate of the change record, SHEAF G4 hand PL): the library text (md5 bed63c21)
with the two section binders `MonoidalBicategory` → `MonoidalBicategoryWeak`, `SymmetricMonoidalBicategory` → `SymmetricMonoidalBicategoryWeak`, and in
`sinkAcrossCrossBottom₀` the §2 sink brick `sinkUnregroup` (quasistrict-bound) replaced by hand P6's `sinkUnregroup_weak`
(`Cattrace.Bicategory.Monoidal.Weak.NecklaceSinkMoves`, the same body over the weak class) — no other change: every brick here is built from the
pseudonaturality cells of `a`, `a•`, `R•`, `R`, `b`, the tensorator, the unit/counit of `a`, the syllepsis `ν` and the weak-bound `NecklaceMoves` bricks,
no quasistrict field. The quasistrict importers (the slot families, the pentagon modules) see the same terms through the class instances. Candidate written by
`lean/.sandbox/G4/f2_pentagon/PL/tools/gen_m1.py --inplace` (md5 37e5c2c4) on 2026-11-17T18:41:13Z; the `_weak`-twin text (`Weak/NecklaceSlotMoves`) is the fallback in scratch/.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section StructLevel
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `𝟙 ≅ L ⊙ L⁻¹` (the unit of the adjoint equivalence `L` at `R`; `lunitUnitIso` of `ThreeFoldTwistingMap`, repeated here so that the slot
bricks do not import it). -/
abbrev lunitUnitIso' (R : B) : 𝟙 (unitObj B ⊗ R) ≅ lunit R ≫ lunitInv R :=
  Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) R

end StructLevel

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- A slot `Z` on `(y₁, y₂)` and an event `G` on the strands `R` above it commute:
`(U ⊗ (U ⊗ G)) ⊙ (a• ⊙ (Z ⊗ U_{R'}) ⊙ a) ≅ (a• ⊙ (Z ⊗ U_R) ⊙ a) ⊙ (U ⊗ (U ⊗ G))` (the naturality of `a•` and `a` at
`(U, U, G)`, the unit constraint of `⊗`, `blockInterchange`). -/
def slotPast {y₁ y₂ R R' : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (G : R ⟶ R') :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) ≫ (assocInv y₁ y₂ R' ≫ (Z ⊗ₘ 𝟙 R') ≫ assoc y₁ y₂ R') ≅
      (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 y₁) (𝟙 y₂) G ≪≫ whiskerLeftIso (assocInv y₁ y₂ R) (tensorIdLeft y₁ y₂ G))
      ((Z ⊗ₘ 𝟙 R') ≫ assoc y₁ y₂ R') ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso (blockInterchange Z G) (assoc y₁ y₂ R')) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R) (whiskerLeftIso (Z ⊗ₘ 𝟙 R)
      (whiskerRightIso (tensorIdLeft y₁ y₂ G).symm (assoc y₁ y₂ R') ≪≫ assocNat (𝟙 y₁) (𝟙 y₂) G)) ≪⊗≫
    Iso.refl _

/-- A slot `Z` on the top pair `(y₁, y₂)` and a source `S` inserted above the pair commute:
`Z ⊙ (U_{y₁} ⊗ (R•_{y₂} ⊙ (U_{y₂} ⊗ S))) ≅ (U_{y₁} ⊗ (R•_{y₂} ⊙ (U_{y₂} ⊗ S))) ⊙ (a• ⊙ (Z ⊗ U_z) ⊙ a)` (`topInsertUnnest`,
the naturality of `R•` at `Z`, `blockInterchange`, the unit of `a`). -/
def slotTopInsert {y₁ y₂ z : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (S : unitObj B ⟶ z) :
    Z ≫ (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S))) ≅
      (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S))) ≫ (assocInv y₁ y₂ z ≫ (Z ⊗ₘ 𝟙 z) ≫ assoc y₁ y₂ z) :=
  whiskerLeftIso Z (topInsertUnnest y₁ y₂ S) ≪⊗≫
    whiskerRightIso (runitInvNaturality Z) ((𝟙 (y₁ ⊗ y₂) ⊗ₘ S) ≫ assoc y₁ y₂ z) ≪⊗≫
    whiskerLeftIso (runitInv (y₁ ⊗ y₂)) (whiskerRightIso (blockInterchange Z S).symm (assoc y₁ y₂ z)) ≪⊗≫
    whiskerLeftIso (runitInv (y₁ ⊗ y₂)) (whiskerLeftIso (𝟙 (y₁ ⊗ y₂) ⊗ₘ S)
      ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ z) ((Z ⊗ₘ 𝟙 z) ≫ assoc y₁ y₂ z))) ≪⊗≫
    whiskerRightIso (topInsertUnnest y₁ y₂ S).symm (assocInv y₁ y₂ z ≫ (Z ⊗ₘ 𝟙 z) ≫ assoc y₁ y₂ z)

/-- A top pair above the strand `y` consumed by `F`, nested under `x`, un-nested onto the pair `x ⊗ y`:
`U_x ⊗ ((U_y ⊗ F) ⊙ R_y) ≅ a•_{x,y,W} ⊙ (U_{x⊗y} ⊗ F) ⊙ R_{x⊗y}` (the mirror of `topInsertUnnest`: the tensorator, Stay's `ρ` for
`R` as `rightTwoUnitorAssocInv`, the naturality of `a•` at `(U, U, F)`, the unit constraint). -/
def topPairUnnest (x y : B) {W : B} (F : W ⟶ unitObj B) :
    𝟙 x ⊗ₘ ((𝟙 y ⊗ₘ F) ≫ runit y) ≅ assocInv x y W ≫ (𝟙 (x ⊗ y) ⊗ₘ F) ≫ runit (x ⊗ y) :=
  (tensorLeftComp x (𝟙 y ⊗ₘ F) (runit y)).symm ≪≫
    whiskerLeftIso (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ F)) (rightTwoUnitorAssocInv x y).symm ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 x) (𝟙 y) F) (runit (x ⊗ y)) ≪⊗≫
    whiskerLeftIso (assocInv x y W) (whiskerRightIso (tensorIdLeft x y F) (runit (x ⊗ y))) ≪⊗≫ Iso.refl _

/-- A top pair above the bare slot's pair consumed by `F`, then the slot `Z`: the slot first (under the pair's strands),
then the sink: `(U_{y₁} ⊗ ((U_{y₂} ⊗ F) ⊙ R)) ⊙ Z ≅ (a• ⊙ (Z ⊗ U_W) ⊙ a) ⊙ (U_{y₁} ⊗ ((U_{y₂} ⊗ F) ⊙ R))` (`topPairUnnest`,
the naturality of `R` at `Z`, `blockInterchange`, the unit of `a`). -/
def slotTopSinkPast {y₁ y₂ W : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (F : W ⟶ unitObj B) :
    (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ F) ≫ runit y₂)) ≫ Z ≅
      (assocInv y₁ y₂ W ≫ (Z ⊗ₘ 𝟙 W) ≫ assoc y₁ y₂ W) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ F) ≫ runit y₂)) :=
  whiskerRightIso (topPairUnnest y₁ y₂ F) Z ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ W) (whiskerLeftIso (𝟙 (y₁ ⊗ y₂) ⊗ₘ F) (runitNat Z).symm) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ W) (whiskerRightIso (blockInterchange Z F) (runit (y₁ ⊗ y₂))) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ W) (whiskerLeftIso (Z ⊗ₘ 𝟙 W)
      (whiskerRightIso (assocUnit y₁ y₂ W) ((𝟙 (y₁ ⊗ y₂) ⊗ₘ F) ≫ runit (y₁ ⊗ y₂)))) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ W ≫ (Z ⊗ₘ 𝟙 W) ≫ assoc y₁ y₂ W) (topPairUnnest y₁ y₂ F).symm ≪⊗≫ Iso.refl _

/-- A slot's 1-cell replaced by an isomorphic one (the isomorphism whiskered into the slot's canonical form). -/
def slotIso {y₁ y₂ : B} {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (e : Z ≅ Z') (R : B) :
    assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R ≅ assocInv y₁ y₂ R ≫ (Z' ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R :=
  whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 R)))) (assoc y₁ y₂ R))

/-- A slot whose 1-cell is a sink followed by a source on the pair, `F ⊙ S`, is the canonical sink `F` followed by the canonical
source `S` inserted at the pair's place (`tensorRightComp`, `lunitUnitIso`). -/
def slotSinkSrc {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) (R : B) :
    assocInv y₁ y₂ R ≫ ((F ≫ S) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R ≅
      (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≫ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) :=
  whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso (tensorRightComp F S R).symm (assoc y₁ y₂ R)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R) (whiskerLeftIso (F ⊗ₘ 𝟙 R)
      (whiskerRightIso (lunitUnitIso' R) ((S ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R))) ≪⊗≫ Iso.refl _

/-- A slot whose 1-cell is `U_{y₁} ⊗ f`, with the rest `R`, is the box `f` on the strand `y₂` (the naturality of `a•`, the counit of `a`). -/
def slotBoxUpper {y₁ y₂ : B} (f : y₂ ⟶ y₂) (R : B) :
    assocInv y₁ y₂ R ≫ ((𝟙 y₁ ⊗ₘ f) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R ≅ 𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocInvNat (𝟙 y₁) f (𝟙 R)).symm (assoc y₁ y₂ R) ≪⊗≫
    whiskerLeftIso (𝟙 y₁ ⊗ₘ (f ⊗ₘ 𝟙 R)) (assocCounit y₁ y₂ R) ≪⊗≫ Iso.refl _

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- (B5) with no rest above the crossing: a sink `F` on the two strands between `z` and `r`, firing before the crossing
`b_{z,r}`, fires after the crossing `⟦z ▷ (y₁ y₂ r)⟧ = b_{z, y₁ ⊗ (y₂ ⊗ r)} ⊙ a ⊙ (U ⊗ a)` instead (the pseudonaturality
of `b` at `(U_z, F)`'s block sink, `sinkUnregroup_weak`). -/
noncomputable def sinkAcrossCrossBottom₀ {y₁ y₂ : B} (z : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (r : B) :
    (𝟙 z ⊗ₘ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)) ≫ braid z r ≅
      (braid z (y₁ ⊗ (y₂ ⊗ r)) ≫ (assoc y₁ (y₂ ⊗ r) z ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r z))) ≫
        (assocInv y₁ y₂ (r ⊗ z) ≫ (F ⊗ₘ 𝟙 (r ⊗ z)) ≫ lunit (r ⊗ z)) :=
  braidNat (𝟙 z) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ≪⊗≫
    whiskerLeftIso (braid z (y₁ ⊗ (y₂ ⊗ r))) (sinkUnregroup_weak F r z) ≪⊗≫ Iso.refl _

/-- (B5) the pair at depth 1 slides under the one strand `Z` below it, rest `T` above: `U_Z ⊗ (a• ⊙ (F ⊗ U_T) ⊙ L_T) ≅
⟦Z ▷ (y₁ y₂)⟧ ⊙ (a• ⊙ (F ⊗ U_{Z⊗T}) ⊙ L_{Z⊗T})` (`sinkSlideDownT`, the unit of `a`; the mirror of `slideOverT`). -/
def slideUnderT {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z T : B) :
    𝟙 Z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T) ≅
      ((((𝟙 Z ⊗ₘ (assocInv y₁ y₂ T)) ≫ (assocInv Z (y₁ ⊗ y₂) T)) ≫ ((braid Z (y₁ ⊗ y₂)) ⊗ₘ 𝟙 T)) ≫ ((assoc (y₁ ⊗ y₂) Z T) ≫ (assoc y₁ y₂ (Z ⊗ T)))) ≫
        (assocInv y₁ y₂ (Z ⊗ T) ≫ (F ⊗ₘ 𝟙 (Z ⊗ T)) ≫ lunit (Z ⊗ T)) :=
  sinkSlideDownT F Z T ≪⊗≫
    whiskerLeftIso ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T)
      ((λ_ ((F ⊗ₘ 𝟙 (Z ⊗ T)) ≫ lunit (Z ⊗ T))).symm ≪≫
        whiskerRightIso (assocUnit y₁ y₂ (Z ⊗ T)) ((F ⊗ₘ 𝟙 (Z ⊗ T)) ≫ lunit (Z ⊗ T)) ≪≫ α_ _ _ _) ≪⊗≫ Iso.refl _

/-- (B5) the pair at the bottom slides over the one strand `Z` above it, nothing else above: `a• ⊙ (F ⊗ U_Z) ⊙ L_Z ≅
⟦(y₁ y₂) ▷ Z⟧ ⊙ (U_Z ⊗ F) ⊙ R_Z` (`sinkSlideUp`; `slideOverT` with an empty rest). -/
def slideOverTop {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z : B) :
    assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z ≅ ((assocInv y₁ y₂ Z) ≫ (braid (y₁ ⊗ y₂) Z)) ≫ ((𝟙 Z ⊗ₘ F) ≫ runit Z) :=
  whiskerLeftIso (assocInv y₁ y₂ Z) (sinkSlideUp F Z) ≪⊗≫ Iso.refl _

/-- A slot `Z` on the pair `(y₁, y₂)` standing just above a strand `z`, rest `T`, passes the crossing `⟦z ▷ (y₁ y₂)⟧`
of the pair with `z` (the (B5) move for a slot: the pseudonaturality of `b` at `(U_z, Z)`, the naturality of the
associators at `Z`). -/
noncomputable def slotAcrossCrossW {y₁ y₂ : B} (z : B) (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (T : B) :
    (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ≫ ((((𝟙 z ⊗ₘ (assocInv y₁ y₂ T)) ≫ (assocInv z (y₁ ⊗ y₂) T)) ≫ ((braid z (y₁ ⊗ y₂)) ⊗ₘ 𝟙 T)) ≫ ((assoc (y₁ ⊗ y₂) z T) ≫ (assoc y₁ y₂ (z ⊗ T)))) ≅
      ((((𝟙 z ⊗ₘ (assocInv y₁ y₂ T)) ≫ (assocInv z (y₁ ⊗ y₂) T)) ≫ ((braid z (y₁ ⊗ y₂)) ⊗ₘ 𝟙 T)) ≫ ((assoc (y₁ ⊗ y₂) z T) ≫ (assoc y₁ y₂ (z ⊗ T)))) ≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) :=
  whiskerRightIso (tensorLeftComp₃ z (assocInv y₁ y₂ T) (Z ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).symm ((((𝟙 z ⊗ₘ (assocInv y₁ y₂ T)) ≫ (assocInv z (y₁ ⊗ y₂) T)) ≫ ((braid z (y₁ ⊗ y₂)) ⊗ₘ 𝟙 T)) ≫ ((assoc (y₁ ⊗ y₂) z T) ≫ (assoc y₁ y₂ (z ⊗ T)))) ≪⊗≫
    whiskerLeftIso ((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 z ⊗ₘ (Z ⊗ₘ 𝟙 T)))
      (whiskerRightIso (whiskerLeftEquivUnit z (assocUnit y₁ y₂ T)).symm
        (assocInv z (y₁ ⊗ y₂) T ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) z T ≫ assoc y₁ y₂ (z ⊗ T)))) ≪⊗≫
    whiskerLeftIso (𝟙 z ⊗ₘ assocInv y₁ y₂ T)
      (whiskerRightIso (assocInvNat (𝟙 z) Z (𝟙 T))
        ((braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) z T ≫ assoc y₁ y₂ (z ⊗ T)))) ≪⊗≫
    whiskerLeftIso ((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T)
      (whiskerRightIso (tensorRightComp (𝟙 z ⊗ₘ Z) (braid z (y₁ ⊗ y₂)) T ≪≫ tensorRightIso₁₁ (braidNat (𝟙 z) Z) T ≪≫
          (tensorRightComp (braid z (y₁ ⊗ y₂)) (Z ⊗ₘ 𝟙 z) T).symm)
        (assoc (y₁ ⊗ y₂) z T ≫ assoc y₁ y₂ (z ⊗ T))) ≪⊗≫
    whiskerLeftIso (((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T) ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocNat Z (𝟙 z) (𝟙 T) ≪≫ whiskerLeftIso (assoc (y₁ ⊗ y₂) z T) (tensorIdRight Z z T))
        (assoc y₁ y₂ (z ⊗ T))) ≪⊗≫
    whiskerLeftIso ((((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T) ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫
        assoc (y₁ ⊗ y₂) z T)
      (whiskerRightIso ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ (z ⊗ T)) (Z ⊗ₘ 𝟙 (z ⊗ T)))
        (assoc y₁ y₂ (z ⊗ T))) ≪⊗≫
    Iso.refl _


/-- The conjugated slot: the crossing `⟦y₁ ▷ y₂⟧`, a slot `Z` on `(y₂, y₁)` and the crossing back `⟦y₂ ▷ y₁⟧`, all with the rest
`T`, are the slot `b_{y₁,y₂} ⊙ Z ⊙ b_{y₂,y₁}` on `(y₁, y₂)` (the associators cancel, `tensorRightComp₃`). -/
noncomputable def slotConj {y₁ y₂ : B} (Z : y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁) (T : B) :
    (((assocInv y₁ y₂ T) ≫ ((braid y₁ y₂) ⊗ₘ 𝟙 T)) ≫ (assoc y₂ y₁ T)) ≫ (assocInv y₂ y₁ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T) ≫ (((assocInv y₂ y₁ T) ≫ ((braid y₂ y₁) ⊗ₘ 𝟙 T)) ≫ (assoc y₁ y₂ T)) ≅
      assocInv y₁ y₂ T ≫ ((braid y₁ y₂ ≫ Z ≫ braid y₂ y₁) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocUnit y₂ y₁ T).symm
        ((Z ⊗ₘ 𝟙 T) ≫ (assoc y₂ y₁ T ≫ assocInv y₂ y₁ T) ≫ (braid y₂ y₁ ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T) ≫ (Z ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocUnit y₂ y₁ T).symm ((braid y₂ y₁ ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T)
      (whiskerRightIso (tensorRightComp₃ (braid y₁ y₂) Z (braid y₂ y₁) T) (assoc y₁ y₂ T)) ≪⊗≫
    Iso.refl _

/-- The conjugated slot `b ⊙ Z ⊙ b'` on `(y₁, y₂)` followed by the crossing `⟦y₁ ▷ y₂⟧` is the crossing followed by the slot `Z`
on `(y₂, y₁)`: the syllepsis `ν_{y₂,y₁}` cancels `b' ⊙ b`. -/
noncomputable def slotConjCancel {y₁ y₂ : B} (Z : y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁) (T : B) :
    (assocInv y₁ y₂ T ≫ ((braid y₁ y₂ ≫ Z ≫ braid y₂ y₁) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (((assocInv y₁ y₂ T) ≫ ((braid y₁ y₂) ⊗ₘ 𝟙 T)) ≫ (assoc y₂ y₁ T)) ≅
      (((assocInv y₁ y₂ T) ≫ ((braid y₁ y₂) ⊗ₘ 𝟙 T)) ≫ (assoc y₂ y₁ T)) ≫ (assocInv y₂ y₁ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T ≫ ((braid y₁ y₂ ≫ Z ≫ braid y₂ y₁) ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocUnit y₁ y₂ T).symm ((braid y₁ y₂ ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T)
      (whiskerRightIso (tensorRightComp (braid y₁ y₂ ≫ Z ≫ braid y₂ y₁) (braid y₁ y₂) T ≪≫
          tensorRightIso₁₁ (Iso.refl _ ≪⊗≫ whiskerLeftIso (braid y₁ y₂ ≫ Z) (syllepsis y₂ y₁) ≪⊗≫ Iso.refl _ :
            (braid y₁ y₂ ≫ Z ≫ braid y₂ y₁) ≫ braid y₁ y₂ ≅ braid y₁ y₂ ≫ Z) T ≪≫
          (tensorRightComp (braid y₁ y₂) Z T).symm)
        (assoc y₂ y₁ T)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocUnit y₂ y₁ T) ((Z ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T)) ≪⊗≫
    Iso.refl _

/-- A slot `Z` on `(y₁, y₂)`, a box `P` on `y₁` and a sink `F` on the pair, all with the rest `T`, fuse into the sink
`Z ⊙ (P ⊗ U) ⊙ F` on the pair (the associators and `tensorRightComp₃`). -/
noncomputable def slotBoxSinkFuse {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (P : y₁ ⟶ y₁) (F : y₁ ⊗ y₂ ⟶ unitObj B) (T : B) :
    (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (P ⊗ₘ 𝟙 (y₂ ⊗ T)) ≫
        (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T) ≅
      assocInv y₁ y₂ T ≫ ((Z ≫ (P ⊗ₘ 𝟙 y₂) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T))
      (whiskerLeftIso (assoc y₁ y₂ T)
        (whiskerRightIso (tensorIdRight P y₂ T).symm (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocNat P (𝟙 y₂) (𝟙 T)).symm (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocUnit y₁ y₂ T).symm ((F ⊗ₘ 𝟙 T) ≫ lunit T)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ T) (whiskerRightIso (tensorRightComp₃ Z (P ⊗ₘ 𝟙 y₂) F T) (lunit T)) ≪⊗≫
    Iso.refl _

/-- The cancelling pair of block crossings `⟦X ▷ Y⟧ ⊙ ⟦Y ▷ X⟧` with the rest `T`, `X`, `Y`, `T` read as single objects: the
associators cancel, `tensorRightComp`, the syllepsis `ν_{X,Y}`, the unit constraint of `⊗`, the counit of `a`. -/
noncomputable def blockSylPair (X Y T : B) :
    ((((assocInv X Y T) ≫ ((braid X Y) ⊗ₘ 𝟙 T)) ≫ (assoc Y X T)) ≫ (((assocInv Y X T) ≫ ((braid Y X) ⊗ₘ 𝟙 T)) ≫ (assoc X Y T))) ≅ 𝟙 (X ⊗ (Y ⊗ T)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv X Y T ≫ (braid X Y ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocUnit Y X T).symm ((braid Y X ⊗ₘ 𝟙 T) ≫ assoc X Y T)) ≪⊗≫
    whiskerLeftIso (assocInv X Y T)
      (whiskerRightIso (tensorRightComp (braid X Y) (braid Y X) T ≪≫
          (tensorFun B).map₂Iso (Iso.prod (syllepsis X Y) (Iso.refl (𝟙 T))) ≪≫ (tensorFun B).mapId (X ⊗ Y, T))
        (assoc X Y T)) ≪⊗≫
    assocCounit X Y T

end BraidedMonoidalBicategory

end Cattrace
