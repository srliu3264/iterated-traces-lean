import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TlCompPaste
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxOverTNest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry

/-!
# The top-sink pass: the flat pass of a sink of a top pair across a crossing of its base, its laws, and the generic
cancellation of two passes against a 2-cell of the crossings

G4's `hsNat_*_sinkPass` modules move a sink `U_{x₁} ⊗ (… ⊗ ((U_{x_k} ⊗ F) ⊙ R_{x_k}))` that sits at the top of a
right-nested spine across a crossing `E` of the strands it sits on. The engine's cell for such a pass is: un-nest the
sink onto its whole base `b = x₁ ⊗ (… ⊗ x_k)` (`topPairUnnest` along the spine, `UN : S ≅ Lin ⊙ flat b`), pass the flat
sink `flat b = (U_b ⊗ F) ⊙ R_b` across `E` (`flatPass F E`), re-bracket the carried block crossing `E ⊗ U_W` into the
carried word `Ê` (`rebr`), and re-nest. This file has

* `flatPass F E` and its laws: natural in `E` (`flatPass_isModif`), compositional (`flatPass_comp`, the composite of two
  flat passes is the flat pass of the composite with the tensorator `tensorRightComp` splitting the carried block), and
  trivial at the identity (`flatPass_id`);
* `topSinkPass UN UN' E r`, the engine's pass, and the generic laws of two consecutive passes: the second un-nesting
  cancels (`topSinkPass_compNat`), and a 2-cell `Θ : E₁ ⊙ E₂ ⟶ U_b` between the crossings commutes with the two passes
  against its carried form `Θ'` whenever `Θ'` is the conjugate of `Θ ⊗ U_W` by the re-bracketings
  (`topSinkPass_cancel`, `topSinkPass_create`): the shapes `hsNat_syllepsis_sinkPass_1/3/5` and the top shapes of the
  `hexSplit` family are instances.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

/-! ### Pastings of squares (any bicategory) -/

/-- Cancelling an isomorphism of the middle letter `w'` of a `squarePaste` from both squares. -/
theorem squarePaste_conj_mid {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w₀' w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (e : w₀' ≅ w') (σ : a ≫ w' ≅ w ≫ a')
    (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (whiskerLeftIso a e ≪≫ σ) (τ ≪≫ whiskerRightIso e.symm b') = squarePaste σ τ := by
  ext
  simp only [squarePaste, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, whiskerLeft_inv_hom, id_whiskerRight,
    Category.id_comp]

/-- A pasting of two squares carries two modifications to one: the exit 2-cell `θ₁` of the second square is the entry
2-cell of the first. -/
theorem IsModif.squarePaste' {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w w₁ : X ⟶ Y} {w' w₁' : X' ⟶ Y'} {w'' w₁'' : X'' ⟶ Y''} {σ : a ≫ w' ≅ w ≫ a'} {σ' : a ≫ w₁' ≅ w₁ ≫ a'}
    {τ : b ≫ w'' ≅ w' ≫ b'} {τ' : b ≫ w₁'' ≅ w₁' ≫ b'} {θ₁ : w' ⟶ w₁'} {θ₁' : w ⟶ w₁} {θ₂ : w'' ⟶ w₁''}
    (hσ : IsModif σ σ' θ₁ θ₁') (hτ : IsModif τ τ' θ₂ θ₁) :
    IsModif (squarePaste σ τ) (squarePaste σ' τ') θ₂ θ₁' := by
  unfold IsModif at *
  simp only [squarePaste_hom, Category.assoc]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hτ, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hσ, comp_whiskerRight_assoc,
    associator_naturality_left]

/-! ### The carried 2-cell in a context -/

/-- A 2-cell `η` in the context `A ◁ (− ▷ Po)`, whiskered right by `A`, is `A ◁ η` conjugated by the structural cells,
the middle `Po ⊙ A` removed by a 2-isomorphism `c` (`whisker_exchange`). -/
theorem topSink_mid_eq {P M : B} (A : P ⟶ M) {g g' : M ⟶ M} (η : g ⟶ g') (Po : M ⟶ P) (c : Po ≫ A ≅ 𝟙 M) :
    (A ◁ (η ▷ Po)) ▷ A =
      (α_ A (g ≫ Po) A).hom ≫ A ◁ (α_ g Po A).hom ≫ A ◁ (g ◁ c.hom) ≫ A ◁ (ρ_ g).hom ≫ A ◁ η ≫
        A ◁ (ρ_ g').inv ≫ A ◁ (g' ◁ c.inv) ≫ A ◁ (α_ g' Po A).inv ≫ (α_ A (g' ≫ Po) A).inv := by
  have h1 : g ◁ c.hom ≫ (ρ_ g).hom ≫ η ≫ (ρ_ g').inv ≫ g' ◁ c.inv = η ▷ (Po ≫ A) := by
    rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc, whiskerLeft_hom_inv,
      Category.comp_id]
  calc (A ◁ (η ▷ Po)) ▷ A
      = (α_ A (g ≫ Po) A).hom ≫ A ◁ ((α_ g Po A).hom ≫ η ▷ (Po ≫ A) ≫ (α_ g' Po A).inv) ≫
          (α_ A (g' ≫ Po) A).inv := by bicategory
    _ = _ := by rw [← h1]; simp only [whiskerLeft_comp, Category.assoc]


/-- **The carry law of a cancellation, raw form.** The square `A ◁ T⁻¹ ; compNat ρ₁ ρ₂` (the composite re-bracketing of
two passes) is a modification to the trivial square of `A` from `a₁ ≫ η₀ ≫ a₂ ≫ ι` to `b₁ ≫ A ◁ (η₀ ▷ Po) ≫ b₂`, given
that the structural parts agree on both sides (`hQ₁`, `hQ₂`: the bookkeeping cells before and after `η₀`); the middle
`Po ⊙ A` is removed by `c` (`topSink_mid_eq`). -/
theorem topSink_carry_core {P P' M M' : B} {A : P ⟶ M} {A' : P' ⟶ M'} {Po : M ⟶ P} {s₁ : M ⟶ M'} {s₂ : M' ⟶ M}
    {x s s' i : M ⟶ M} {t₁ : P ⟶ P'} {t₂ : P' ⟶ P} (T : s₁ ≫ s₂ ≅ x) (ρ₁ : A ≫ s₁ ≅ t₁ ≫ A') (ρ₂ : A' ≫ s₂ ≅ t₂ ≫ A)
    (η₀ : s ⟶ s') (a₁ : x ⟶ s) (a₂ : s' ⟶ i) (ι : i ⟶ 𝟙 M) (c : Po ≫ A ≅ 𝟙 M) (b₁ : t₁ ≫ t₂ ⟶ A ≫ (s ≫ Po))
    (b₂ : A ≫ (s' ≫ Po) ⟶ 𝟙 P)
    (hQ₁ : A ◁ T.inv ≫ (α_ A s₁ s₂).inv ≫ ρ₁.hom ▷ s₂ ≫ (α_ t₁ A' s₂).hom ≫ t₁ ◁ ρ₂.hom ≫ (α_ t₁ t₂ A).inv ≫
        b₁ ▷ A ≫ (α_ A (s ≫ Po) A).hom ≫ A ◁ (α_ s Po A).hom ≫ A ◁ (s ◁ c.hom) ≫ A ◁ (ρ_ s).hom =
      A ◁ a₁)
    (hQ₂ : A ◁ (ρ_ s').inv ≫ A ◁ (s' ◁ c.inv) ≫ A ◁ (α_ s' Po A).inv ≫ (α_ A (s' ≫ Po) A).inv ≫ b₂ ▷ A =
      A ◁ a₂ ≫ A ◁ ι ≫ (ρ_ A).hom ≫ (λ_ A).inv) :
    IsModif (whiskerLeftIso A T.symm ≪≫ compNat ρ₁ ρ₂) (ρ_ A ≪≫ (λ_ A).symm) (a₁ ≫ η₀ ≫ a₂ ≫ ι)
      (b₁ ≫ (A ◁ (η₀ ▷ Po)) ≫ b₂) := by
  unfold IsModif
  simp only [Iso.trans_hom, Iso.symm_hom, compNat_hom, whiskerLeftIso_hom, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [topSink_mid_eq A η₀ Po c]
  simp only [Category.assoc]
  rw [reassoc_of% hQ₁, hQ₂]

end Generic

section Mono

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

/-! ### The flat pass and its laws -/

/-- The flat top-sink pass: the sink `(U_b ⊗ F) ⊙ R_b` of the top pair `W` on the base `b` passes a 1-cell `E` on the
base, the `W`-block `E ⊗ U_W` emerging before it: the pasting of `blockInterchange E F` (the sink's `U_b ⊗ F` past the
block `E ⊗ U_I`) and the naturality of `R` at `E`. -/
def flatPass {b b' W : B} (F : W ⟶ unitObj B) (E : b ⟶ b') :
    ((𝟙 b ⊗ₘ F) ≫ runit b) ≫ E ≅ (E ⊗ₘ 𝟙 W) ≫ ((𝟙 b' ⊗ₘ F) ≫ runit b') :=
  squarePaste (blockInterchange E F) (runitNat E).symm

/-- `flatPass` as the chain G4's cells write. -/
theorem flatPass_eq {b b' W : B} (F : W ⟶ unitObj B) (E : b ⟶ b') :
    flatPass F E =
      α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 b ⊗ₘ F) (runitNat E).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (blockInterchange E F) (runit b') ≪≫ α_ _ _ _ :=
  rfl

/-- **The flat pass is natural in the crossing**: a 2-cell `θ : E ⟶ E'` passes the flat sink as `θ ⊗ U_W`
(`runitNat_natural`, `blockInterchange_natural_left`). -/
theorem flatPass_isModif {b b' W : B} (F : W ⟶ unitObj B) {E E' : b ⟶ b'} (θ : E ⟶ E') :
    IsModif (flatPass F E) (flatPass F E') θ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W))) := by
  have hR : runit b ◁ θ ≫ (runitNat E').inv =
      (runitNat E).inv ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit b' := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← runitNat_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hB := blockInterchange_natural_left θ F
  unfold IsModif flatPass
  rw [squarePaste_hom, squarePaste_hom]
  simp only [Iso.symm_hom, Category.assoc]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hR, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hB, comp_whiskerRight_assoc,
    associator_naturality_left]

/-- **The flat pass is compositional**: two consecutive flat passes across `E₁`, `E₂` are the flat pass across
`E₁ ⊙ E₂` followed by the tensorator splitting the carried block `(E₁ ⊙ E₂) ⊗ U_W` into `(E₁ ⊗ U_W) ⊙ (E₂ ⊗ U_W)`
(`blockInterchange_comp_left`, `runitNat_comp`). -/
theorem flatPass_comp {b b' b'' W : B} (F : W ⟶ unitObj B) (E₁ : b ⟶ b') (E₂ : b' ⟶ b'') :
    compNat (flatPass F E₁) (flatPass F E₂) =
      flatPass F (E₁ ≫ E₂) ≪≫ whiskerRightIso (tensorRightComp E₁ E₂ W).symm ((𝟙 b'' ⊗ₘ F) ≫ runit b'') := by
  unfold flatPass
  rw [compNat_squarePaste]
  have hσ : compNat (blockInterchange E₁ F) (blockInterchange E₂ F) =
      whiskerLeftIso (𝟙 b ⊗ₘ F) (tensorRightComp E₁ E₂ (unitObj B)) ≪≫ blockInterchange (E₁ ≫ E₂) F ≪≫
        whiskerRightIso (tensorRightComp E₁ E₂ W).symm (𝟙 b'' ⊗ₘ F) := by
    rw [blockInterchange_comp_left]
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
      whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight, Category.comp_id]
  have hτ : compNat (runitNat E₁).symm (runitNat E₂).symm =
      (runitNat (E₁ ≫ E₂)).symm ≪≫ whiskerRightIso (tensorRightComp E₁ E₂ (unitObj B)).symm (runit b'') := by
    rw [runitNat_comp, squarePaste_eq_compNat_symm]
    ext
    simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, Category.assoc, hom_inv_whiskerRight, Category.comp_id]
  have hw : squarePaste ((whiskerLeftIso (𝟙 b ⊗ₘ F) (tensorRightComp E₁ E₂ (unitObj B)) ≪≫ blockInterchange (E₁ ≫ E₂) F) ≪≫
        whiskerRightIso (tensorRightComp E₁ E₂ W).symm (𝟙 b'' ⊗ₘ F))
      ((runitNat (E₁ ≫ E₂)).symm ≪≫ whiskerRightIso (tensorRightComp E₁ E₂ (unitObj B)).symm (runit b'')) =
      squarePaste (whiskerLeftIso (𝟙 b ⊗ₘ F) (tensorRightComp E₁ E₂ (unitObj B)) ≪≫ blockInterchange (E₁ ≫ E₂) F)
        ((runitNat (E₁ ≫ E₂)).symm ≪≫ whiskerRightIso (tensorRightComp E₁ E₂ (unitObj B)).symm (runit b'')) ≪≫
        whiskerRightIso (tensorRightComp E₁ E₂ W).symm ((𝟙 b'' ⊗ₘ F) ≫ runit b'') := by
    ext
    simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
      Category.assoc]
    rw [associator_naturality_left]
  rw [hσ, hτ, ← Iso.trans_assoc, hw, squarePaste_conj_mid]


/-- **The flat pass across the identity is trivial**: the unitors, with the unit constraint `ι_{b,W}` opening the carried
block `U_b ⊗ U_W` (`runitNat_id`, `blockInterchange_id_left_eq`). -/
theorem flatPass_id {b W : B} (F : W ⟶ unitObj B) :
    flatPass F (𝟙 b) =
      (ρ_ ((𝟙 b ⊗ₘ F) ≫ runit b) ≪≫ (λ_ ((𝟙 b ⊗ₘ F) ≫ runit b)).symm) ≪≫
        whiskerRightIso (tensorIdIso b W).symm ((𝟙 b ⊗ₘ F) ≫ runit b) := by
  unfold flatPass
  rw [runitNat_id, blockInterchange_id_left_eq]
  ext
  simp only [squarePaste_hom, unitSwapIso, tensorIdIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.refl_hom, whiskerLeft_id, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  simp only [Category.id_comp]
  erw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, whiskerLeft_inv_hom, id_whiskerRight,
    Category.id_comp]
  bicategory

/-! ### The engine's top-sink pass -/

/-- **The top-sink pass**: the nested sink `S` un-nested onto its base `b` (`UN : S ≅ Lin ⊙ flat b`), the flat pass
across `E`, the carried block `Lin ⊙ (E ⊗ U_W)` re-bracketed into the carried crossing `Ê ⊙ Lin'` by `r`, and the sink
re-nested (`UN'`). Written as the chain of G4's `hsNat_*_sinkPass` cells. -/
def topSinkPass {P P' b b' W : B} {F : W ⟶ unitObj B} {S : P ⟶ b} {Lin : P ⟶ b ⊗ W} {S' : P' ⟶ b'} {Lin' : P' ⟶ b' ⊗ W}
    (UN : S ≅ Lin ≫ ((𝟙 b ⊗ₘ F) ≫ runit b)) (UN' : S' ≅ Lin' ≫ ((𝟙 b' ⊗ₘ F) ≫ runit b')) (E : b ⟶ b') {Ê : P ⟶ P'}
    (r : Lin ≫ (E ⊗ₘ 𝟙 W) ≅ Ê ≫ Lin') : S ≫ E ≅ Ê ≫ S' :=
  whiskerRightIso UN E ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso Lin (flatPass F E) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso r ((𝟙 b' ⊗ₘ F) ≫ runit b') ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso Ê UN'.symm

/-- The top-sink pass is the pasting of the re-bracketing `r` and the flat pass, conjugated by the un-nestings. -/
theorem topSinkPass_eq_squarePaste {P P' b b' W : B} {F : W ⟶ unitObj B} {S : P ⟶ b} {Lin : P ⟶ b ⊗ W} {S' : P' ⟶ b'}
    {Lin' : P' ⟶ b' ⊗ W} (UN : S ≅ Lin ≫ ((𝟙 b ⊗ₘ F) ≫ runit b)) (UN' : S' ≅ Lin' ≫ ((𝟙 b' ⊗ₘ F) ≫ runit b'))
    (E : b ⟶ b') {Ê : P ⟶ P'} (r : Lin ≫ (E ⊗ₘ 𝟙 W) ≅ Ê ≫ Lin') :
    topSinkPass UN UN' E r = whiskerRightIso UN E ≪≫ squarePaste r (flatPass F E) ≪≫ whiskerLeftIso Ê UN'.symm := by
  ext
  simp only [topSinkPass, squarePaste, Iso.trans_hom, Category.assoc]

/-- **Two consecutive top-sink passes compose**: the middle un-nesting cancels, the two flat passes merge
(`flatPass_comp`), and the carried re-bracketing is the composite of the two with the tensorator splitting the block
`(E₁ ⊙ E₂) ⊗ U_W` (`squarePaste_hcomp`). -/
theorem topSinkPass_compNat {P P' P'' b b' b'' W : B} {F : W ⟶ unitObj B} {S : P ⟶ b} {Lin : P ⟶ b ⊗ W}
    {S' : P' ⟶ b'} {Lin' : P' ⟶ b' ⊗ W} {S'' : P'' ⟶ b''} {Lin'' : P'' ⟶ b'' ⊗ W}
    (UN : S ≅ Lin ≫ ((𝟙 b ⊗ₘ F) ≫ runit b)) (UN' : S' ≅ Lin' ≫ ((𝟙 b' ⊗ₘ F) ≫ runit b'))
    (UN'' : S'' ≅ Lin'' ≫ ((𝟙 b'' ⊗ₘ F) ≫ runit b'')) (E₁ : b ⟶ b') (E₂ : b' ⟶ b'') {Ê₁ : P ⟶ P'} {Ê₂ : P' ⟶ P''}
    (r₁ : Lin ≫ (E₁ ⊗ₘ 𝟙 W) ≅ Ê₁ ≫ Lin') (r₂ : Lin' ≫ (E₂ ⊗ₘ 𝟙 W) ≅ Ê₂ ≫ Lin'') :
    compNat (topSinkPass UN UN' E₁ r₁) (topSinkPass UN' UN'' E₂ r₂) =
      topSinkPass UN UN'' (E₁ ≫ E₂) (whiskerLeftIso Lin (tensorRightComp E₁ E₂ W).symm ≪≫ compNat r₁ r₂) := by
  rw [topSinkPass_eq_squarePaste, topSinkPass_eq_squarePaste, topSinkPass_eq_squarePaste]
  have h := squarePaste_hcomp UN UN' UN'' r₁ (flatPass F E₁) r₂ (flatPass F E₂)
  have e : (compNat (whiskerRightIso UN E₁ ≪≫ squarePaste r₁ (flatPass F E₁) ≪≫ whiskerLeftIso Ê₁ UN'.symm)
      (whiskerRightIso UN' E₂ ≪≫ squarePaste r₂ (flatPass F E₂) ≪≫ whiskerLeftIso Ê₂ UN''.symm)) =
      (α_ S E₁ E₂).symm ≪≫
        whiskerRightIso (whiskerRightIso UN E₁ ≪≫ squarePaste r₁ (flatPass F E₁) ≪≫ whiskerLeftIso Ê₁ UN'.symm) E₂ ≪≫
        α_ Ê₁ S' E₂ ≪≫
        whiskerLeftIso Ê₁ (whiskerRightIso UN' E₂ ≪≫ squarePaste r₂ (flatPass F E₂) ≪≫ whiskerLeftIso Ê₂ UN''.symm) ≪≫
        (α_ Ê₁ Ê₂ S'').symm := rfl
  rw [e, h]
  change _ ≪≫ squarePaste (compNat r₁ r₂) (compNat (flatPass F E₁) (flatPass F E₂)) ≪≫ _ = _
  rw [flatPass_comp]
  have hc : compNat r₁ r₂ = whiskerLeftIso Lin (tensorRightComp E₁ E₂ W) ≪≫
      (whiskerLeftIso Lin (tensorRightComp E₁ E₂ W).symm ≪≫ compNat r₁ r₂) := by
    ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeft_hom_inv_assoc]
  conv_lhs => rw [hc]
  rw [squarePaste_conj_mid]


/-! ### Modifications between pastings, and the cancellation of two passes against a 2-cell of the crossings -/

/-- **The top-sink pass is natural in the crossing**: a 2-cell `θ : E ⟶ E'` whose carried form `θ' : Ê ⟶ Ê'` is
compatible with the two re-bracketings (`hr`: `r` carries `θ ⊗ U_W` to `θ'`) is a modification between the two passes
(`flatPass_isModif`, `IsModif.squarePaste'`). -/
theorem topSinkPass_natural {P P' b b' W : B} {F : W ⟶ unitObj B} {S : P ⟶ b} {Lin : P ⟶ b ⊗ W} {S' : P' ⟶ b'}
    {Lin' : P' ⟶ b' ⊗ W} (UN : S ≅ Lin ≫ ((𝟙 b ⊗ₘ F) ≫ runit b)) (UN' : S' ≅ Lin' ≫ ((𝟙 b' ⊗ₘ F) ≫ runit b'))
    {E E' : b ⟶ b'} (θ : E ⟶ E') {Ê Ê' : P ⟶ P'} (r : Lin ≫ (E ⊗ₘ 𝟙 W) ≅ Ê ≫ Lin') (r' : Lin ≫ (E' ⊗ₘ 𝟙 W) ≅ Ê' ≫ Lin')
    {θ' : Ê ⟶ Ê'} (hr : IsModif r r' ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W))) θ') :
    IsModif (topSinkPass UN UN' E r) (topSinkPass UN UN' E' r') θ θ' := by
  have h := ((IsModif.squarePaste' hr (flatPass_isModif F θ)).preWhisker UN).postWhisker UN'.symm
  simp only [Iso.trans_assoc] at h
  rw [topSinkPass_eq_squarePaste, topSinkPass_eq_squarePaste]
  exact h

/-- Along a 2-cell `Θ : E ⟶ U_b` the flat pass is a modification to the trivial square of the flat sink, the carried
2-cell `Θ ⊗ U_W` closed by the unit constraint `ι_{b,W}` (`flatPass_isModif`, `flatPass_id`). -/
theorem flatPass_isModif_unit {b W : B} (F : W ⟶ unitObj B) {E : b ⟶ b} (Θ : E ⟶ 𝟙 b) :
    IsModif (flatPass F E) (ρ_ ((𝟙 b ⊗ₘ F) ≫ runit b) ≪≫ (λ_ ((𝟙 b ⊗ₘ F) ≫ runit b)).symm) Θ
      ((tensorFun B).map₂ (Θ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorIdIso b W).hom) := by
  have h := flatPass_isModif F Θ
  rw [flatPass_id] at h
  unfold IsModif at h ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc] at h
  rw [← cancel_mono ((tensorIdIso b W).inv ▷ ((𝟙 b ⊗ₘ F) ≫ runit b))]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, comp_whiskerRight, hom_inv_whiskerRight, Category.comp_id]
  exact h

/-- The creation twin of `flatPass_isModif_unit`: along `Θ : U_b ⟶ E`. -/
theorem flatPass_isModif_unit' {b W : B} (F : W ⟶ unitObj B) {E : b ⟶ b} (Θ : 𝟙 b ⟶ E) :
    IsModif (ρ_ ((𝟙 b ⊗ₘ F) ≫ runit b) ≪≫ (λ_ ((𝟙 b ⊗ₘ F) ≫ runit b)).symm) (flatPass F E) Θ
      ((tensorIdIso b W).inv ≫ (tensorFun B).map₂ (Θ ×ₘ 𝟙 (𝟙 W))) := by
  have h := flatPass_isModif F Θ
  rw [flatPass_id] at h
  unfold IsModif at h ⊢
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc, comp_whiskerRight] using h

/-- **Two top-sink passes cancel against a 2-cell of the crossings**: for `Θ : E₁ ⊙ E₂ ⟶ U_b` whose carried form
`Θ' : Ê₁ ⊙ Ê₂ ⟶ U_P` satisfies the carry law `hΘ` (the composite re-bracketing carries `Θ ⊗ U_W`, closed by `ι_{b,W}`,
to `Θ'`), the pasting of the two passes is a modification to the trivial square of the nested sink `S`
(`topSinkPass_compNat`, `IsModif.squarePaste'`, `flatPass_isModif_unit`, `squarePaste_unit`). -/
theorem topSinkPass_cancel {P P' b b' W : B} {F : W ⟶ unitObj B} {S : P ⟶ b} {Lin : P ⟶ b ⊗ W} {S' : P' ⟶ b'}
    {Lin' : P' ⟶ b' ⊗ W} (UN : S ≅ Lin ≫ ((𝟙 b ⊗ₘ F) ≫ runit b)) (UN' : S' ≅ Lin' ≫ ((𝟙 b' ⊗ₘ F) ≫ runit b'))
    {E₁ : b ⟶ b'} {E₂ : b' ⟶ b} {Ê₁ : P ⟶ P'} {Ê₂ : P' ⟶ P} (r₁ : Lin ≫ (E₁ ⊗ₘ 𝟙 W) ≅ Ê₁ ≫ Lin')
    (r₂ : Lin' ≫ (E₂ ⊗ₘ 𝟙 W) ≅ Ê₂ ≫ Lin) {Θ : E₁ ≫ E₂ ⟶ 𝟙 b} {Θ' : Ê₁ ≫ Ê₂ ⟶ 𝟙 P}
    (hΘ : IsModif (whiskerLeftIso Lin (tensorRightComp E₁ E₂ W).symm ≪≫ compNat r₁ r₂) (ρ_ Lin ≪≫ (λ_ Lin).symm)
      ((tensorFun B).map₂ (Θ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorIdIso b W).hom) Θ') :
    IsModif (compNat (topSinkPass UN UN' E₁ r₁) (topSinkPass UN' UN E₂ r₂)) (ρ_ S ≪≫ (λ_ S).symm) Θ Θ' := by
  have h₂ := ((IsModif.squarePaste' hΘ (flatPass_isModif_unit F Θ)).preWhisker UN).postWhisker UN.symm
  simp only [Iso.trans_assoc] at h₂
  rw [squarePaste_unit] at h₂
  rw [topSinkPass_compNat, topSinkPass_eq_squarePaste]
  exact h₂

/-- **Two top-sink passes create against a 2-cell of the crossings** (the twin of `topSinkPass_cancel` for
`Θ : U_b ⟶ E₁ ⊙ E₂`). -/
theorem topSinkPass_create {P P' b b' W : B} {F : W ⟶ unitObj B} {S : P ⟶ b} {Lin : P ⟶ b ⊗ W} {S' : P' ⟶ b'}
    {Lin' : P' ⟶ b' ⊗ W} (UN : S ≅ Lin ≫ ((𝟙 b ⊗ₘ F) ≫ runit b)) (UN' : S' ≅ Lin' ≫ ((𝟙 b' ⊗ₘ F) ≫ runit b'))
    {E₁ : b ⟶ b'} {E₂ : b' ⟶ b} {Ê₁ : P ⟶ P'} {Ê₂ : P' ⟶ P} (r₁ : Lin ≫ (E₁ ⊗ₘ 𝟙 W) ≅ Ê₁ ≫ Lin')
    (r₂ : Lin' ≫ (E₂ ⊗ₘ 𝟙 W) ≅ Ê₂ ≫ Lin) {Θ : 𝟙 b ⟶ E₁ ≫ E₂} {Θ' : 𝟙 P ⟶ Ê₁ ≫ Ê₂}
    (hΘ : IsModif (ρ_ Lin ≪≫ (λ_ Lin).symm) (whiskerLeftIso Lin (tensorRightComp E₁ E₂ W).symm ≪≫ compNat r₁ r₂)
      ((tensorIdIso b W).inv ≫ (tensorFun B).map₂ (Θ ×ₘ 𝟙 (𝟙 W))) Θ') :
    IsModif (ρ_ S ≪≫ (λ_ S).symm) (compNat (topSinkPass UN UN' E₁ r₁) (topSinkPass UN' UN E₂ r₂)) Θ Θ' := by
  have h₂ := ((IsModif.squarePaste' hΘ (flatPass_isModif_unit' F Θ)).preWhisker UN).postWhisker UN.symm
  simp only [Iso.trans_assoc] at h₂
  rw [squarePaste_unit] at h₂
  rw [topSinkPass_compNat, topSinkPass_eq_squarePaste]
  exact h₂

/-! ### Nesting under `U_X ⊗ −` -/

/-- `compNat (tlComp₂₂ X C₁) (tlComp₂₂ X C₂)` is `tlComp₂₂ X (compNat C₁ C₂)` up to the tensorators of the composite
edges (`tlComp₂₂_compNat` as a modification). -/
theorem tlComp₂₂_compNat_isModif (X : B) {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T}
    {y₁ : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S} (C₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (C₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    IsModif (compNat (tlComp₂₂ X C₁) (tlComp₂₂ X C₂)) (tlComp₂₂ X (compNat C₁ C₂)) (tensorLeftComp X s₁ s₂).hom
      (tensorLeftComp X t₁ t₂).hom := by
  unfold IsModif
  rw [tlComp₂₂_compNat]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeft_hom_inv_assoc]

/-- `tlComp₂₂ X` of the trivial square of `x` is the trivial square of `U_X ⊗ x` up to the unit constraints
(`tlm_rightUnitor`, `tlm_leftUnitor_inv`). -/
theorem tlComp₂₂_idNat_isModif (X : B) {P Q : B} (x : P ⟶ Q) :
    IsModif (tlComp₂₂ X (ρ_ x ≪≫ (λ_ x).symm)) (ρ_ (𝟙 X ⊗ₘ x) ≪≫ (λ_ (𝟙 X ⊗ₘ x)).symm) (tensorIdIso X Q).hom
      (tensorIdIso X P).hom := by
  unfold IsModif
  simp only [tlComp₂₂, tlWhisk, tensorIdIso, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc]
  rw [← map₂_id_mkHom_comp, tlm_rightUnitor, tlm_leftUnitor_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight, Category.comp_id]

/-- **A cancellation of two passes nests under `U_X ⊗ −`**: the 2-cells are tensored with `U_{U_X}`, with the tensorator
of the composite crossings before and the unit constraint after (the shape of the generated depth-1 chains). -/
theorem topSinkPass_tl (X : B) {P Q R S : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ Q} {t₁ : P ⟶ S} {y₁ : S ⟶ R}
    {t₂ : S ⟶ P} {C₁ : x ≫ s₁ ≅ t₁ ≫ y₁} {C₂ : y₁ ≫ s₂ ≅ t₂ ≫ x} {θ : s₁ ≫ s₂ ⟶ 𝟙 Q} {θ' : t₁ ≫ t₂ ⟶ 𝟙 P}
    (h : IsModif (compNat C₁ C₂) (ρ_ x ≪≫ (λ_ x).symm) θ θ') :
    IsModif (compNat (tlComp₂₂ X C₁) (tlComp₂₂ X C₂)) (ρ_ (𝟙 X ⊗ₘ x) ≪≫ (λ_ (𝟙 X ⊗ₘ x)).symm)
      ((tensorLeftComp X s₁ s₂).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ≫ (tensorIdIso X Q).hom)
      ((tensorLeftComp X t₁ t₂).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ') ≫ (tensorIdIso X P).hom) := by
  have h₂ : IsModif (tlComp₂₂ X (compNat C₁ C₂)) (tlComp₂₂ X (ρ_ x ≪≫ (λ_ x).symm))
      ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ)) ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ')) := by
    rw [tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_eq_whiskerNatLeft]
    exact tlWhisk_isModif X h
  have := ((tlComp₂₂_compNat_isModif X C₁ C₂).comp h₂).comp (tlComp₂₂_idNat_isModif X x)
  simpa only [Category.assoc] using this

/-- **A creation of two passes nests under `U_X ⊗ −`** (the twin of `topSinkPass_tl`). -/
theorem topSinkPass_tl_create (X : B) {P Q R S : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ Q} {t₁ : P ⟶ S} {y₁ : S ⟶ R}
    {t₂ : S ⟶ P} {C₁ : x ≫ s₁ ≅ t₁ ≫ y₁} {C₂ : y₁ ≫ s₂ ≅ t₂ ≫ x} {θ : 𝟙 Q ⟶ s₁ ≫ s₂} {θ' : 𝟙 P ⟶ t₁ ≫ t₂}
    (h : IsModif (ρ_ x ≪≫ (λ_ x).symm) (compNat C₁ C₂) θ θ') :
    IsModif (ρ_ (𝟙 X ⊗ₘ x) ≪≫ (λ_ (𝟙 X ⊗ₘ x)).symm) (compNat (tlComp₂₂ X C₁) (tlComp₂₂ X C₂))
      ((tensorIdIso X Q).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ≫ (tensorLeftComp X s₁ s₂).inv)
      ((tensorIdIso X P).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ') ≫ (tensorLeftComp X t₁ t₂).inv) := by
  have h₂ : IsModif (tlComp₂₂ X (ρ_ x ≪≫ (λ_ x).symm)) (tlComp₂₂ X (compNat C₁ C₂))
      ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ)) ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ')) := by
    rw [tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_eq_whiskerNatLeft]
    exact tlWhisk_isModif X h
  have h₁ := IsModif.symm (θ := tensorLeftComp X s₁ s₂) (θ' := tensorLeftComp X t₁ t₂)
    (tlComp₂₂_compNat_isModif X C₁ C₂)
  have h₃ := IsModif.symm (θ := tensorIdIso X Q) (θ' := tensorIdIso X P) (tlComp₂₂_idNat_isModif X x)
  have := (h₃.comp h₂).comp h₁
  simpa only [Category.assoc] using this


end

end Mono

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Words

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **The composite re-bracketing of two top-sink passes is a bookkeeping cell**: the tensorator splitting the block
`(u ⊙ v) ⊗ U_O` followed by the `compNat` of the two re-bracketings is `rebr` (`rebr_eq_cell`, `Cell.eval_unique`). -/
theorem rebr_compNat_tensorRightComp {p p' p'' m m' m'' : Obj B} (O : Obj B) (L : Word p (m.tensor O))
    (L' : Word p' (m'.tensor O)) (L'' : Word p'' (m''.tensor O)) (u : Word m m') (v : Word m' m'') (uh : Word p p')
    (vh : Word p' p'') (h₁ : (L.comp (Word.whiskerR u O)).braids = (uh.comp L').braids)
    (h₂ : (L'.comp (Word.whiskerR v O)).braids = (vh.comp L'').braids)
    (h : (L.comp (Word.whiskerR (u.comp v) O)).braids = ((uh.comp vh).comp L'').braids) :
    whiskerLeftIso L.eval (tensorRightComp u.eval v.eval O.eval).symm ≪≫
        compNat (rebr (L.comp (Word.whiskerR u O)) (uh.comp L') h₁) (rebr (L'.comp (Word.whiskerR v O)) (vh.comp L'') h₂) =
      rebr (L.comp (Word.whiskerR (u.comp v) O)) ((uh.comp vh).comp L'') h := by
  rw [rebr_eq_cell (Cell.trans (Cell.compL L (Cell.symm (Cell.whiskerRComp u v O)))
    (Cell.trans (Cell.symm (Cell.compAssoc L (Word.whiskerR u O) (Word.whiskerR v O)))
    (Cell.trans (Cell.compR (threeFoldBraid_quasistrictBookkeeping _ _ h₁).some (Word.whiskerR v O))
    (Cell.trans (Cell.compAssoc uh L' (Word.whiskerR v O))
    (Cell.trans (Cell.compL uh (threeFoldBraid_quasistrictBookkeeping _ _ h₂).some)
    (Cell.symm (Cell.compAssoc uh vh L''))))))) h]
  ext
  simp only [Cell.eval, compNat]
  rfl

/-- **The depth-1 chain of a cancellation is the depth-0 chain nested**: the tensorator of the two crossings, `U_P ⊗ −`
of the transported cell `rebrConj (a₁ ⊙ a₂) U η`, and the unit constraint `ι_{P,m}` compose to the transported cell of
`U_P ⊗ η` between the nested words (the shape of G4's generated `T1`/`R1` chains under one strand). -/
theorem rebrConj_tl_chain {m m' : Obj B} (P : Obj B) {a₁ : Word m m'} {a₂ : Word m' m} {ws wt : Word m m}
    (η : ws.eval ≅ wt.eval)
    (h₁ : (a₁.comp a₂).braids = ws.braids) (h₂ : wt.braids = (Word.id m).braids)
    (h₁' : ((Word.whiskerL P a₁).comp (Word.whiskerL P a₂)).braids = (Word.whiskerL P ws).braids)
    (h₂' : (Word.whiskerL P wt).braids = (Word.id (P.tensor m)).braids) :
    (tensorLeftComp P.eval a₁.eval a₂.eval).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 P.eval) ×ₘ (rebrConj (a₁.comp a₂) (Word.id m) η h₁ h₂).hom) ≫
        (tensorIdIso P.eval m.eval).hom =
      (rebrConj ((Word.whiskerL P a₁).comp (Word.whiskerL P a₂)) (Word.id (P.tensor m)) (tlW P η) h₁' h₂').hom := by
  have hc : ((Word.whiskerL P a₁).comp (Word.whiskerL P a₂)).braids = (Word.whiskerL P (a₁.comp a₂)).braids := by
    simp only [Word.braids, Word.braidsAux]
  have hi : (Word.whiskerL P (Word.id m)).braids = (Word.id (P.tensor m)).braids := by
    simp only [Word.braids, Word.braidsAux]
  have key : rebr ((Word.whiskerL P a₁).comp (Word.whiskerL P a₂)) (Word.whiskerL P (a₁.comp a₂)) hc ≪≫
      tlW P (rebrConj (a₁.comp a₂) (Word.id m) η h₁ h₂) ≪≫
        rebr (Word.whiskerL P (Word.id m)) (Word.id (P.tensor m)) hi =
      rebrConj ((Word.whiskerL P a₁).comp (Word.whiskerL P a₂)) (Word.id (P.tensor m)) (tlW P η) h₁' h₂' := by
    rw [rebrConj_tlW, rebrConj_trans_rebr, rebr_trans_rebrConj]
  have h := congrArg Iso.hom key
  rw [rebr_eq_cell (Cell.whiskerLComp P a₁ a₂) hc, rebr_eq_cell (Cell.whiskerLId P m) hi] at h
  simp only [Cell.eval] at h
  exact h

/-- **The carry law of a cancellation, in word form.** With the base words `u`, `v` (the two crossings; `u ⊙ v` has the
braids of `ws`), their carried forms `uh`, `vh`, the linearizations `L`, `L'`, the re-nesting word `post` and a 2-cell
`η : ws ⟹ wt` with `wt` braid-free: the composite re-bracketing (`tensorRightComp` and the `compNat` of the two `rebr`s)
carries the transported cell `rebrConj (u ⊙ v) U η` tensored with `U_O` and closed by `ι`, to the transported cell of
`η ⊗ U_O` in the context `L ⊙ − ⊙ post` — the hypothesis `hΘ` of `topSinkPass_cancel` for the generated chains. Both
sides are a bookkeeping cell, `L ◁ (η ⊗ U_O)`, and a bookkeeping cell (`Cell.eval_unique`); the middle `post ⊙ L` is
removed by `topSink_mid_eq` (`topSink_carry_core`). -/
theorem topSink_carry_rebrConj {p p' m m' : Obj B} (O : Obj B) (L : Word p (m.tensor O)) (L' : Word p' (m'.tensor O))
    (u : Word m m') (v : Word m' m) (uh : Word p p') (vh : Word p' p) {ws wt : Word m m} (η : ws.eval ≅ wt.eval)
    (post : Word (m.tensor O) p)
    (h₁ : (L.comp (Word.whiskerR u O)).braids = (uh.comp L').braids)
    (h₂ : (L'.comp (Word.whiskerR v O)).braids = (vh.comp L).braids)
    (hx : (u.comp v).braids = ws.braids) (ht : wt.braids = (Word.id m).braids)
    (hx' : (uh.comp vh).braids = (L.comp ((Word.whiskerR ws O).comp post)).braids)
    (ht' : (L.comp ((Word.whiskerR wt O).comp post)).braids = (Word.id p).braids)
    (hc : (post.comp L).braids = (Word.id (m.tensor O)).braids) :
    IsModif (whiskerLeftIso L.eval (tensorRightComp u.eval v.eval O.eval).symm ≪≫
        compNat (rebr (L.comp (Word.whiskerR u O)) (uh.comp L') h₁) (rebr (L'.comp (Word.whiskerR v O)) (vh.comp L) h₂))
      (ρ_ L.eval ≪≫ (λ_ L.eval).symm)
      ((tensorFun B).map₂ ((rebrConj (u.comp v) (Word.id m) η hx ht).hom ×ₘ 𝟙 (𝟙 O.eval)) ≫
        (tensorIdIso m.eval O.eval).hom)
      (rebrConj (uh.comp vh) (Word.id p) (ctxIso L (trW η O) post) hx' ht').hom := by
  -- the transported cells, opened (`ι` as the formal cell `whiskerRId`, so that the words agree)
  have eθ : (trW (rebrConj (u.comp v) (Word.id m) η hx ht) O).hom ≫ (Cell.whiskerRId m O).eval.hom =
      (rebr (Word.whiskerR (u.comp v) O) (Word.whiskerR ws O) (braids_whiskerR hx O)).hom ≫ (trW η O).hom ≫
        (rebr (Word.whiskerR wt O) (Word.whiskerR (Word.id m) O) (braids_whiskerR ht O)).hom ≫
        (Cell.whiskerRId m O).eval.hom := by
    rw [rebrConj_trW, rebrConj_hom]; simp only [Category.assoc]
  have eθ' : (rebrConj (uh.comp vh) (Word.id p) (ctxIso L (trW η O) post) hx' ht').hom =
      (rebr (uh.comp vh) (L.comp ((Word.whiskerR ws O).comp post)) hx').hom ≫
        L.eval ◁ ((trW η O).hom ▷ post.eval) ≫ (rebr (L.comp ((Word.whiskerR wt O).comp post)) (Word.id p) ht').hom := by
    rw [rebrConj_hom]; rfl
  -- the bookkeeping before `η`: both sides are formal cells between the same words
  have hQ₁ : L.eval ◁ (tensorRightComp u.eval v.eval O.eval).inv ≫
        (α_ L.eval (u.eval ⊗ₘ 𝟙 O.eval) (v.eval ⊗ₘ 𝟙 O.eval)).inv ≫
        (rebr (L.comp (Word.whiskerR u O)) (uh.comp L') h₁).hom ▷ (v.eval ⊗ₘ 𝟙 O.eval) ≫
        (α_ uh.eval L'.eval (v.eval ⊗ₘ 𝟙 O.eval)).hom ≫
        uh.eval ◁ (rebr (L'.comp (Word.whiskerR v O)) (vh.comp L) h₂).hom ≫ (α_ uh.eval vh.eval L.eval).inv ≫
        (rebr (uh.comp vh) (L.comp ((Word.whiskerR ws O).comp post)) hx').hom ▷ L.eval ≫
        (α_ L.eval ((ws.eval ⊗ₘ 𝟙 O.eval) ≫ post.eval) L.eval).hom ≫
        L.eval ◁ (α_ (ws.eval ⊗ₘ 𝟙 O.eval) post.eval L.eval).hom ≫
        L.eval ◁ ((ws.eval ⊗ₘ 𝟙 O.eval) ◁ (rebr (post.comp L) (Word.id (m.tensor O)) hc).hom) ≫
        L.eval ◁ (ρ_ (ws.eval ⊗ₘ 𝟙 O.eval)).hom =
      L.eval ◁ (rebr (Word.whiskerR (u.comp v) O) (Word.whiskerR ws O) (braids_whiskerR hx O)).hom := by
    exact congrArg Iso.hom (Cell.eval_unique
      (Cell.trans (Cell.compL L (Cell.symm (Cell.whiskerRComp u v O))) (Cell.trans (Cell.symm (Cell.compAssoc L (Word.whiskerR u O) (Word.whiskerR v O))) (Cell.trans (Cell.compR (threeFoldBraid_quasistrictBookkeeping _ _ h₁).some (Word.whiskerR v O)) (Cell.trans (Cell.compAssoc uh L' (Word.whiskerR v O)) (Cell.trans (Cell.compL uh (threeFoldBraid_quasistrictBookkeeping _ _ h₂).some) (Cell.trans (Cell.symm (Cell.compAssoc uh vh L)) (Cell.trans (Cell.compR (threeFoldBraid_quasistrictBookkeeping _ _ hx').some L) (Cell.trans (Cell.compAssoc L ((Word.whiskerR ws O).comp post) L) (Cell.trans (Cell.compL L (Cell.compAssoc (Word.whiskerR ws O) post L)) (Cell.trans (Cell.compL L (Cell.compL (Word.whiskerR ws O) (threeFoldBraid_quasistrictBookkeeping _ _ hc).some)) (Cell.compL L (Cell.compId (Word.whiskerR ws O)))))))))))))
      (Cell.compL L (threeFoldBraid_quasistrictBookkeeping _ _ (braids_whiskerR hx O)).some))
  -- the bookkeeping after `η`
  have hQ₂ : L.eval ◁ (ρ_ (wt.eval ⊗ₘ 𝟙 O.eval)).inv ≫
        L.eval ◁ ((wt.eval ⊗ₘ 𝟙 O.eval) ◁ (rebr (post.comp L) (Word.id (m.tensor O)) hc).inv) ≫
        L.eval ◁ (α_ (wt.eval ⊗ₘ 𝟙 O.eval) post.eval L.eval).inv ≫
        (α_ L.eval ((wt.eval ⊗ₘ 𝟙 O.eval) ≫ post.eval) L.eval).inv ≫
        (rebr (L.comp ((Word.whiskerR wt O).comp post)) (Word.id p) ht').hom ▷ L.eval =
      L.eval ◁ (rebr (Word.whiskerR wt O) (Word.whiskerR (Word.id m) O) (braids_whiskerR ht O)).hom ≫
        L.eval ◁ (Cell.whiskerRId m O).eval.hom ≫ (ρ_ L.eval).hom ≫ (λ_ L.eval).inv := by
    have h := congrArg Iso.hom (Cell.eval_unique
      (Cell.trans (Cell.compL L (Cell.symm (Cell.compId (Word.whiskerR wt O)))) (Cell.trans (Cell.compL L (Cell.compL (Word.whiskerR wt O) (Cell.symm (threeFoldBraid_quasistrictBookkeeping _ _ hc).some))) (Cell.trans (Cell.compL L (Cell.symm (Cell.compAssoc (Word.whiskerR wt O) post L))) (Cell.trans (Cell.symm (Cell.compAssoc L ((Word.whiskerR wt O).comp post) L)) (Cell.compR (threeFoldBraid_quasistrictBookkeeping _ _ ht').some L)))))
      (Cell.trans (Cell.compL L (threeFoldBraid_quasistrictBookkeeping _ _ (braids_whiskerR ht O)).some) (Cell.trans (Cell.compL L (Cell.whiskerRId m O)) (Cell.trans (Cell.compId L) (Cell.symm (Cell.idComp L))))))
    simp only [Cell.eval] at h
    exact h
  have key := topSink_carry_core (tensorRightComp u.eval v.eval O.eval)
    (rebr (L.comp (Word.whiskerR u O)) (uh.comp L') h₁) (rebr (L'.comp (Word.whiskerR v O)) (vh.comp L) h₂)
    (trW η O).hom (rebr (Word.whiskerR (u.comp v) O) (Word.whiskerR ws O) (braids_whiskerR hx O)).hom
    (rebr (Word.whiskerR wt O) (Word.whiskerR (Word.id m) O) (braids_whiskerR ht O)).hom
    (Cell.whiskerRId m O).eval.hom (rebr (post.comp L) (Word.id (m.tensor O)) hc)
    (rebr (uh.comp vh) (L.comp ((Word.whiskerR ws O).comp post)) hx').hom
    (rebr (L.comp ((Word.whiskerR wt O).comp post)) (Word.id p) ht').hom hQ₁ hQ₂
  exact IsModif.congr_cell key eθ.symm eθ'.symm


/-- The creation twin of `rebrConj_tl_chain`: the depth-1 chain of a creation (`topSinkPass_tl_create`'s 2-cells) is
the transported cell of `U_P ⊗ ε` between the nested words. -/
theorem rebrConj_tl_chain_create {m m' : Obj B} (P : Obj B) {a₁ : Word m m'} {a₂ : Word m' m} {ws wt : Word m m}
    (ε : wt.eval ≅ ws.eval) (h₁ : (a₁.comp a₂).braids = ws.braids) (h₂ : wt.braids = (Word.id m).braids)
    (h₁' : ((Word.whiskerL P a₁).comp (Word.whiskerL P a₂)).braids = (Word.whiskerL P ws).braids)
    (h₂' : (Word.whiskerL P wt).braids = (Word.id (P.tensor m)).braids) :
    (tensorIdIso P.eval m.eval).inv ≫
        (tensorFun B).map₂ (𝟙 (𝟙 P.eval) ×ₘ (rebrConj (Word.id m) (a₁.comp a₂) ε h₂.symm h₁.symm).hom) ≫
        (tensorLeftComp P.eval a₁.eval a₂.eval).inv =
      (rebrConj (Word.id (P.tensor m)) ((Word.whiskerL P a₁).comp (Word.whiskerL P a₂)) (tlW P ε) h₂'.symm
        h₁'.symm).hom := by
  have hc : ((Word.whiskerL P a₁).comp (Word.whiskerL P a₂)).braids = (Word.whiskerL P (a₁.comp a₂)).braids := by
    simp only [Word.braids, Word.braidsAux]
  have hi : (Word.whiskerL P (Word.id m)).braids = (Word.id (P.tensor m)).braids := by
    simp only [Word.braids, Word.braidsAux]
  have key : rebr (Word.id (P.tensor m)) (Word.whiskerL P (Word.id m)) hi.symm ≪≫
      tlW P (rebrConj (Word.id m) (a₁.comp a₂) ε h₂.symm h₁.symm) ≪≫
        rebr (Word.whiskerL P (a₁.comp a₂)) ((Word.whiskerL P a₁).comp (Word.whiskerL P a₂)) hc.symm =
      rebrConj (Word.id (P.tensor m)) ((Word.whiskerL P a₁).comp (Word.whiskerL P a₂)) (tlW P ε) h₂'.symm h₁'.symm := by
    rw [rebrConj_tlW, rebrConj_trans_rebr, rebr_trans_rebrConj]
  have h := congrArg Iso.hom key
  rw [rebr_eq_cell (Cell.symm (Cell.whiskerLId P m)) hi.symm,
    rebr_eq_cell (Cell.symm (Cell.whiskerLComp P a₁ a₂)) hc.symm] at h
  simp only [Cell.eval] at h
  exact h

/-- **The carry law of a creation, in word form** (the twin of `topSink_carry_rebrConj` for a creation cell
`ε : wt ⟹ ws`, `wt` braid-free; the hypothesis `hΘ` of `topSinkPass_create` for the generated chains): from the
cancellation law at `ε⁻¹` by `IsModif.symm`. -/
theorem topSink_carry_rebrConj_create {p p' m m' : Obj B} (O : Obj B) (L : Word p (m.tensor O))
    (L' : Word p' (m'.tensor O)) (u : Word m m') (v : Word m' m) (uh : Word p p') (vh : Word p' p) {ws wt : Word m m}
    (ε : wt.eval ≅ ws.eval) (post : Word (m.tensor O) p)
    (h₁ : (L.comp (Word.whiskerR u O)).braids = (uh.comp L').braids)
    (h₂ : (L'.comp (Word.whiskerR v O)).braids = (vh.comp L).braids)
    (hx : (u.comp v).braids = ws.braids) (ht : wt.braids = (Word.id m).braids)
    (hx' : (uh.comp vh).braids = (L.comp ((Word.whiskerR ws O).comp post)).braids)
    (ht' : (L.comp ((Word.whiskerR wt O).comp post)).braids = (Word.id p).braids)
    (hc : (post.comp L).braids = (Word.id (m.tensor O)).braids) :
    IsModif (ρ_ L.eval ≪≫ (λ_ L.eval).symm)
      (whiskerLeftIso L.eval (tensorRightComp u.eval v.eval O.eval).symm ≪≫
        compNat (rebr (L.comp (Word.whiskerR u O)) (uh.comp L') h₁) (rebr (L'.comp (Word.whiskerR v O)) (vh.comp L) h₂))
      ((tensorIdIso m.eval O.eval).inv ≫
        (tensorFun B).map₂ ((rebrConj (Word.id m) (u.comp v) ε ht.symm hx.symm).hom ×ₘ 𝟙 (𝟙 O.eval)))
      (rebrConj (Word.id p) (uh.comp vh) (ctxIso L (trW ε O) post) ht'.symm hx'.symm).hom := by
  have h := topSink_carry_rebrConj O L L' u v uh vh ε.symm post h₁ h₂ hx ht hx' ht' hc
  have h' := IsModif.symm (θ := trW (rebrConj (u.comp v) (Word.id m) ε.symm hx ht) O ≪≫ tensorIdIso m.eval O.eval)
    (θ' := rebrConj (uh.comp vh) (Word.id p) (ctxIso L (trW ε.symm O) post) hx' ht') h
  have e : (rebrConj (u.comp v) (Word.id m) ε.symm hx ht).inv =
      (rebrConj (Word.id m) (u.comp v) ε ht.symm hx.symm).hom := by
    rw [rebrConj_inv, rebrConj_hom]; rfl
  have e' : (rebrConj (uh.comp vh) (Word.id p) (ctxIso L (trW ε.symm O) post) hx' ht').inv =
      (rebrConj (Word.id p) (uh.comp vh) (ctxIso L (trW ε O) post) ht'.symm hx'.symm).hom := by
    rw [rebrConj_inv, rebrConj_hom]; rfl
  exact IsModif.congr_cell h'
    (congrArg (fun z => (tensorIdIso m.eval O.eval).inv ≫ (tensorFun B).map₂ (z ×ₘ 𝟙 (𝟙 O.eval))) e) e'


/-- **The carry law of a merge, in word form** (the hypothesis `hr` of `topSinkPass_natural` for the hexagon-merge
chains): with a target word `w` (`wh` carried) in place of the identity, and the 2-cell `η : hs ⟹ ht` in the context
`pre ⊙ − ⊙ post` on the base words and `preb ⊙ (− ⊗ U_O) ⊙ postb` on the carried words, the re-bracketings of
`uv` and of `w` carry the transported cell `rebrConj uv w (ctxIso pre η post)` tensored with `U_O` to the carried
transported cell `rebrConj uvh wh (ctxIso preb (trW η O) postb)`. The carried context is the base context's
(`hpre`, `hpost`: `L ⊙ (pre ⊗ U_O)` and `preb`, `post ⊗ U_O` and `postb ⊙ L'` have the same braids; `rfl` on the
generated words). Pure rebrConj calculus: both sides are the transported cell of `η ⊗ U_O` between the same words
(`rebrConj_trW`, `rebrConj_whiskerLeft`, `trW_ctx_eq`, `rebrConj_conj`, `rebrConj_wl_ctx`, `rebrConj_trans_rebr`;
`rebrConj_whiskerRight`, `rebrConj_ctx_wr`, `rebr_trans_rebrConj`; `rebrConj_ctx'`). -/
theorem topSink_carry_rebrConj_merge {p p' m m' m₀ m₀' : Obj B} (O : Obj B) (L : Word p (m.tensor O))
    (L' : Word p' (m'.tensor O)) (uv w : Word m m') (uvh wh : Word p p') (pre : Word m m₀) (post : Word m₀' m')
    {hs ht : Word m₀ m₀'} (η : hs.eval ≅ ht.eval) (preb : Word p (m₀.tensor O)) (postb : Word (m₀'.tensor O) p')
    (h : (L.comp (Word.whiskerR uv O)).braids = (uvh.comp L').braids)
    (h' : (L.comp (Word.whiskerR w O)).braids = (wh.comp L').braids)
    (hx : uv.braids = (pre.comp (hs.comp post)).braids) (ht₀ : (pre.comp (ht.comp post)).braids = w.braids)
    (hx' : uvh.braids = (preb.comp ((Word.whiskerR hs O).comp postb)).braids)
    (ht' : (preb.comp ((Word.whiskerR ht O).comp postb)).braids = wh.braids)
    (hpre : (L.comp (Word.whiskerR pre O)).braids = preb.braids)
    (hpost : (Word.whiskerR post O).braids = (postb.comp L').braids) :
    IsModif (rebr (L.comp (Word.whiskerR uv O)) (uvh.comp L') h) (rebr (L.comp (Word.whiskerR w O)) (wh.comp L') h')
      (trW (rebrConj uv w (ctxIso pre η post) hx ht₀) O).hom
      (rebrConj uvh wh (ctxIso preb (trW η O) postb) hx' ht').hom := by
  have e : wlIso L (trW (rebrConj uv w (ctxIso pre η post) hx ht₀) O) ≪≫
        rebr (L.comp (Word.whiskerR w O)) (wh.comp L') h' =
      rebr (L.comp (Word.whiskerR uv O)) (uvh.comp L') h ≪≫
        wrIso (rebrConj uvh wh (ctxIso preb (trW η O) postb) hx' ht') L' := by
    rw [rebrConj_trW, rebrConj_wlIso, trW_ctx_eq, rebrConj_wlIso, rebrConj_conj, rebrConj_wl_ctx, rebrConj_trans_rebr,
      rebrConj_wrIso, rebrConj_ctx_wr, rebr_trans_rebrConj, rebrConj_ctx' _ preb (postb.comp L') hpre hpost]
  unfold IsModif
  exact congrArg Iso.hom e

end Words

end BraidedMonoidalBicategory

end Cattrace
