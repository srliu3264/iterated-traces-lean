import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatSymmetry
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.SymmetryBridge
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry
import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetryViaBraiding
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak

/-!
# The symmetry of `B(I, I)` is the centrality of the right scalar box at the unit object — the proof of `ScalarBoxNatSymmetry s W`

One theorem with its parts, proved, no `sorry` (proved by SHEAF G2 hand fa for G4, 2026-12-02):

`MonoidalBicategory.scalarBoxNatSymmetry (s W : I ⟶ I) : ScalarBoxNatSymmetry s W`.

The proposition is that of its statement module, unchanged
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatSymmetry`):

`(β_ s W).hom = (scalarBoxUnit s).inv ▷ W ≫ (scalarBoxNat W s).hom ≫ W ◁ (scalarBoxUnit s).hom`.

## In words

`I` is the unit 0-cell, `U_X` the identity 1-cell, `L_X : I ⊗ X ⟶ X` and `R_X : X ⊗ I ⟶ X` the unitors, `L•_X`, `R•_X` their adjoint
inverses, `υ_I : L_I ≅ R_I` (`unitorsAgreeIso`). For a scalar `s : I ⟶ I` the RIGHT SCALAR BOX at a 0-cell `X` is
`[s]_X = R•_X ⊙ (U_X ⊗ s) ⊙ R_X` (`Cattrace.ScalarBox.scalarBox`, `Cattrace.Bicategory.Monoidal.ScalarBox`): the scalar stands to the right of
the strand `X`. The box is central — `Cattrace.ScalarBox.scalarBoxNat g s : [s] ⊙ g ≅ g ⊙ [s]`, the pasting of `R_g⁻¹` (`runitNat g`), the
interchange of the blocks `g` and `s` (`blockInterchange g s`) and `R•_g⁻¹` (`runitInvNaturality g`) — and at the unit object it is
the scalar itself: `Cattrace.ScalarBox.scalarBoxUnit s : [s]_I ≅ s` (`υ_I⁻¹`, the pseudonaturality cell `L_s` of the left unitor, `υ_I`, the counit
of `R` at `I`). `β_ s W` is the braiding of the braided category `B(I, I)` (`unitEndBraidedCategoryWeak`,
`Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak`), by definition the Eckmann–Hilton cell
`γ_{s,W} = unitEndSymmetryIso s W : s ⊙ W ≅ W ⊙ s` (`Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry`).

The theorem: `γ_{s,W}` is "read `s` as its box at `I`, pass `W` through the box by its centrality, read the box as `s` again".

## The proof, in three layers

1. **Stack and unstack.** With `φ(X, Y) = L•_I ⊙ (X ⊗ Y) ⊙ R_I` (`unitEndMulObj`), the landed
   `unitEndSymmetry_eq_stack_tau_unstack` and `unitEndStack_comp_tau`
   (`Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetryViaBraiding`, node `lem_unit_endomorphism_symmetry_via_braiding`) give
   `γ_{s,W} = ω'_{s,W} ; ω_{W,s}⁻¹` (`unitEndStack' s W ≫ (unitEndStackIso W s).inv`): `s` is lifted into the second tensor slot and
   `W` into the first — the slots of the right box — and they are read off in the other order.
2. **The bridge** `unitEndStack'_unstack_eq_scalarBoxNat s W`: that composite is the right side of the proposition. It is the
   formal lemma `Cattrace.scalarBox_symmetry_bridge` (any bicategory, one letter per cell; ONE lemma for the right and the left
   scalar box; `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.SymmetryBridge`, proved by SHEAF G2 hand t1) at the letters of the table
   below. Its hypotheses are closed by: the two triangle identities of `runitAdj I`
   (`Cattrace.Bicategory.Monoidal.TriangleAdjunction`); `rUnit_whiskerRight_runitInvNaturality W`
   (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`: the unit of `R` is a modification at `W`); the definition of
   `blockInterchange W s` as `unitBlockMerge W s ≪≫ (blockUnitMerge W s).symm`
   (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`); and the three frame facts of layer 3. The two sides of the bridge are
   matched with the cells of `unitEndStackIso'`, `unitEndStackIso`, `unitEndMulTensor`, `unitEndMulMapIso` and of
   `Cattrace.ScalarBox.scalarBoxNat` by unfolding and coherence.
3. **The frame facts.** The stacking stands behind `L•_I`, `R_I`, the box behind `R•_I`, `R_I`; the two frames are compared by the
   landed isomorphism `Swallowtail.lunitInvIsoRunitInv : L•_I ≅ R•_I`, the mate of `υ_I`
   (`Cattrace.Bicategory.Monoidal.CoherentDualPair`), inverted. Behind this comparison:
   * `unitEndTheta_hom_eq_runit_frame` — the contraction `θ : R_I ⊙ L•_I ≅ 𝟙` of the stacking (`unitEndTheta`) is the inverse unit of
     `R_I ⊣ R•_I`;
   * `lunitInvIsoRunitInv_inv_counit` — the counit of `L_I ⊣ L•_I`, after `υ_I⁻¹`, is the counit of `R_I ⊣ R•_I`;
   * `scalarBoxUnit_hom_eq_unitEndMulLambda s` — the unit cell of the box is the left unit isomorphism `λ^φ_s : φ(U, s) ≅ s` of the
     multiplication (`unitEndMulLambda s`);
   * `runitNat_rCounit_eq_unitEndMulRho W` — `R_W` followed by the counit of `R` is the right unit isomorphism
     `ρ^φ_W : φ(W, U) ≅ W` (`unitEndMulRho W`).
   Each is one formal lemma over an arbitrary bicategory (`adjEquivMate_contraction_eq_unit_inv`, `adjEquivMate_counit_eq`, `adjEquivMate_boxUnit_eq`,
   `adjEquivMate_strand_counit_eq`: two adjoint equivalences `Lu ⊣ Li`, `Ru ⊣ Ri` between the same two objects, an isomorphism `υ : Lu ≅ Ru` and
   its mate `κ : Li ≅ Ri`; the landed definitions enter as hypotheses that hold by `rfl`), applied to the cells of the two unitors.
   The first is proved from the left triangle identity of `lunitAdj I`, the second from that of `runitAdj I`
   (`Cattrace.Bicategory.Monoidal.TriangleAdjunction`), each by interchanges and cancellations; the third and the fourth take the
   second as a hypothesis and need one interchange each.

The letters of `scalarBox_symmetry_bridge` at the right box:

| letter | cell |
|---|---|
| `u`, `u'`, `η`, `ε` | `runit I`, `runitInv I`, `Cattrace.ScalarBox.rUnit I`, `Cattrace.ScalarBox.rCounit I` |
| `l'`, `r` | `lunitInv I`, `runit I` (the frame of the stacking) |
| `S`, `W`, `T` | `𝟙 I ⊗ₘ s`, `W ⊗ₘ 𝟙 I`, `W ⊗ₘ s` |
| `bu` | `Cattrace.ScalarBox.scalarBoxUnit s` |
| `n`, `n'` | `runitNat W`, `runitInvNaturality W` |
| `x` | `blockInterchange W s` |
| `ρs`, `ρw` | `unitEndMulLambda s`, `unitEndMulRho W` |
| `θ` | `unitEndTheta` |
| `σ₁`, `σ₂` | `unitBlockMerge W s`, `blockUnitMerge W s` |
| `a`, `b` | `(Swallowtail.lunitInvIsoRunitInv).symm`, `Iso.refl (runit I)` |

In the declaration docstrings, "(G)" is the proposition `ScalarBoxNatSymmetry s W`, "(B)" the bridge of layer 2, and `hθ`, `hu`,
`hw` the names of three hypotheses of `scalarBox_symmetry_bridge`: `θ` behind the comparison of the frames, the unit cell of the
box behind it, the reading of the strand `W` behind it (the three frame facts above).

## The class

The proposition is typed over `MonoidalBicategoryWeak`: it names the braiding of the category `B(I, I)`, which that class gives, and
the two cells of the box. The four formal lemmas hold in any bicategory; the four frame facts bind `MonoidalBicategoryWeak`. The
bridge and the theorem bind `SymmetricMonoidalBicategoryWeak`: the bridge because `unitEndStack'`, `unitEndStackIso` are declared in
a module that binds that class (its two sides hold no braiding cell of `B`); the theorem because layer 1 uses the slide
`τ_{s,W} : φ(s, W) ≅ φ(W, s)` (`unitEndCompTau`, `Cattrace.Bicategory.Monoidal.UnitEndomorphismComparison`), which is built from
the braiding of `B` — `γ_{s,W}` is defined through `φ(s, W)`, the box passes through `W ⊗ s`, and `τ` joins the two.

## Where it comes from, and the consumer

The statement is G4's (typed by SHEAF G4 hand RF3, 2026-12-02), for the direct route for the weak big square: it identifies the
Eckmann–Hilton symmetry of `B(I, I)` (`Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry`, node
`def_unit_endomorphism_symmetry`) with a cell of the scalar box. Its consumer is `ShadowEventsUpper.scBoxUpSwapNu_of_core`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxUpSwapNuOfCore`), which binds the symmetric class and uses it at
`W = d.sh (f ≫ g)`.

Triangle weights: no datum, no triangle 2-cell (triangle 0 | 0, triangleDual 0 | 0). Syllepsis cells: none.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

section Formal

variable {C : Type u} [Bicategory.{w, v} C] {i j : C} {Lu Ru : j ⟶ i} {Li Ri : i ⟶ j}

/-- **Formal: `θ` behind the comparison.** Two adjoint equivalences `Lu ⊣ Li`, `Ru ⊣ Ri` between the same objects, `υ : Lu ≅ Ru`,
`κ : Li ≅ Ri` the mate of `υ` (in its landed form `hκ`), `θ := (υ⁻¹ ▷ Li) ; η_L⁻¹`. Then `θ` is `η_R⁻¹` behind `κ`. Proof: the left
triangle identity of `Lu ⊣ Li` turns the counit of `L` inside `κ` into `η_L⁻¹`, which passes the unit of `R` by one interchange;
`υ⁻¹ ; υ` cancels. -/
theorem adjEquivMate_contraction_eq_unit_inv (υ : Lu ≅ Ru) (ηL : 𝟙 j ≅ Lu ≫ Li) (εL : Li ≫ Lu ≅ 𝟙 i) (ηR : 𝟙 j ≅ Ru ≫ Ri)
    (κ : Li ≅ Ri) (θ : Ru ≫ Li ≅ 𝟙 j)
    (hκ : κ = (ρ_ Li).symm ≪≫ whiskerLeftIso Li (ηR ≪≫ whiskerRightIso υ.symm Ri) ≪≫ (α_ Li Lu Ri).symm ≪≫
      whiskerRightIso εL Ri ≪≫ λ_ Ri)
    (hθ : θ = whiskerRightIso υ.symm Li ≪≫ ηL.symm)
    (htL : leftZigzag ηL.hom εL.hom = (λ_ Lu).hom ≫ (ρ_ Lu).inv) :
    θ.hom = (Iso.refl Ru).inv ▷ Li ≫ Ru ◁ κ.symm.inv ≫ ηR.inv := by
  subst hθ
  simp only [leftZigzag] at htL
  have tL : Lu ◁ εL.hom = 𝟙 _ ⊗≫ ηL.inv ▷ Lu ⊗≫ 𝟙 _ := by
    calc Lu ◁ εL.hom = 𝟙 _ ⊗≫ (ηL.inv ▷ Lu ≫ ηL.hom ▷ Lu) ⊗≫ Lu ◁ εL.hom := by rw [inv_hom_whiskerRight]; bicategory
      _ = 𝟙 _ ⊗≫ ηL.inv ▷ Lu ⊗≫ (ηL.hom ▷ Lu ⊗≫ Lu ◁ εL.hom) := by bicategory
      _ = 𝟙 _ ⊗≫ ηL.inv ▷ Lu ⊗≫ 𝟙 _ := by rw [htL]; bicategory
  have key : Lu ◁ κ.hom ≫ υ.hom ▷ Ri ≫ ηR.inv = ηL.inv := by
    calc Lu ◁ κ.hom ≫ υ.hom ▷ Ri ≫ ηR.inv
        = 𝟙 _ ⊗≫ (Lu ≫ Li) ◁ (ηR.hom ≫ υ.inv ▷ Ri) ⊗≫ (Lu ◁ εL.hom) ▷ Ri ⊗≫ υ.hom ▷ Ri ⊗≫ ηR.inv := by
          rw [hκ]; simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]; bicategory
      _ = 𝟙 _ ⊗≫ ((Lu ≫ Li) ◁ (ηR.hom ≫ υ.inv ▷ Ri) ≫ ηL.inv ▷ (Lu ≫ Ri)) ⊗≫ υ.hom ▷ Ri ⊗≫ ηR.inv := by
          rw [tL]; bicategory
      _ = 𝟙 _ ⊗≫ (ηL.inv ▷ 𝟙 j ≫ 𝟙 j ◁ (ηR.hom ≫ υ.inv ▷ Ri)) ⊗≫ υ.hom ▷ Ri ⊗≫ ηR.inv := by rw [whisker_exchange]
      _ = ηL.inv ≫ ηR.hom ≫ (υ.inv ≫ υ.hom) ▷ Ri ≫ ηR.inv := by bicategory
      _ = ηL.inv := by simp
  calc (whiskerRightIso υ.symm Li ≪≫ ηL.symm).hom = υ.inv ▷ Li ≫ ηL.inv := by simp
    _ = υ.inv ▷ Li ≫ (Lu ◁ κ.hom ≫ υ.hom ▷ Ri) ≫ ηR.inv := by rw [← key]; simp
    _ = υ.inv ▷ Li ≫ (υ.hom ▷ Li ≫ Ru ◁ κ.hom) ≫ ηR.inv := by rw [whisker_exchange]
    _ = _ := by simp

/-- **Formal: the counits agree behind the comparison.** With `κ : Li ≅ Ri` the mate of `υ : Lu ≅ Ru` (`hκ`), the counit of
`Lu ⊣ Li` behind `κ⁻¹` and `υ⁻¹` is the counit of `Ru ⊣ Ri`. Proof: the left triangle identity of `Ru ⊣ Ri` turns `η_R⁻¹` inside
`κ⁻¹` into the counit of `R`, which passes to the front by one interchange; `υ ; υ⁻¹` and `ε_L⁻¹ ; ε_L` cancel. -/
theorem adjEquivMate_counit_eq (υ : Lu ≅ Ru) (εL : Li ≫ Lu ≅ 𝟙 i) (ηR : 𝟙 j ≅ Ru ≫ Ri) (εR : Ri ≫ Ru ≅ 𝟙 i) (κ : Li ≅ Ri)
    (hκ : κ = (ρ_ Li).symm ≪≫ whiskerLeftIso Li (ηR ≪≫ whiskerRightIso υ.symm Ri) ≪≫ (α_ Li Lu Ri).symm ≪≫
      whiskerRightIso εL Ri ≪≫ λ_ Ri)
    (htR : leftZigzag ηR.hom εR.hom = (λ_ Ru).hom ≫ (ρ_ Ru).inv) :
    κ.inv ▷ Ru ≫ Li ◁ υ.inv ≫ εL.hom = εR.hom := by
  simp only [leftZigzag] at htR
  have tR : ηR.inv ▷ Ru = 𝟙 _ ⊗≫ Ru ◁ εR.hom ⊗≫ 𝟙 _ := by
    calc ηR.inv ▷ Ru = 𝟙 _ ⊗≫ ηR.inv ▷ Ru ⊗≫ ((λ_ Ru).hom ≫ (ρ_ Ru).inv) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (ηR.inv ▷ Ru ≫ ηR.hom ▷ Ru) ⊗≫ Ru ◁ εR.hom ⊗≫ 𝟙 _ := by rw [← htR]; bicategory
      _ = 𝟙 _ ⊗≫ Ru ◁ εR.hom ⊗≫ 𝟙 _ := by rw [inv_hom_whiskerRight]; bicategory
  calc κ.inv ▷ Ru ≫ Li ◁ υ.inv ≫ εL.hom
      = 𝟙 _ ⊗≫ (εL.inv ≫ Li ◁ υ.hom) ▷ (Ri ≫ Ru) ⊗≫ Li ◁ (ηR.inv ▷ Ru) ⊗≫ Li ◁ υ.inv ⊗≫ εL.hom := by
        rw [hκ]; simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]; bicategory
    _ = 𝟙 _ ⊗≫ ((εL.inv ≫ Li ◁ υ.hom) ▷ (Ri ≫ Ru) ≫ (Li ≫ Ru) ◁ εR.hom) ⊗≫ Li ◁ υ.inv ⊗≫ εL.hom := by
        rw [tR]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 i ◁ εR.hom ≫ (εL.inv ≫ Li ◁ υ.hom) ▷ 𝟙 i) ⊗≫ Li ◁ υ.inv ⊗≫ εL.hom := by rw [whisker_exchange]
    _ = εR.hom ≫ εL.inv ≫ Li ◁ (υ.hom ≫ υ.inv) ≫ εL.hom := by bicategory
    _ = εR.hom := by simp

/-- **Formal: the unit cell of the box behind the comparison.** `bu : Ri ⊙ S ⊙ Ru ≅ s` reads `s` by `υ⁻¹`, `Ls`, `υ`, the counit of
`R` (`hbu`, the landed text of `Cattrace.ScalarBox.scalarBoxUnit`); `ρs : Li ⊙ S ⊙ Ru ≅ s` by `υ⁻¹`, `Ls`, the counit of `L` (`hρs`, the landed
text of `unitEndMulLambda`). If the counits agree behind `κ` (`hk`), then `bu` is `ρs` behind `κ⁻¹`. -/
theorem adjEquivMate_boxUnit_eq {s : i ⟶ i} {S : j ⟶ j} (υ : Lu ≅ Ru) (εL : Li ≫ Lu ≅ 𝟙 i) (εR : Ri ≫ Ru ≅ 𝟙 i) (κ : Li ≅ Ri)
    (Ls : S ≫ Lu ≅ Lu ≫ s) (bu : Ri ≫ (S ≫ Ru) ≅ s) (ρs : Li ≫ (S ≫ Ru) ≅ s)
    (hbu : bu = Iso.refl (Ri ≫ (S ≫ Ru)) ≪⊗≫ whiskerLeftIso Ri (whiskerLeftIso S υ.symm) ≪⊗≫ whiskerLeftIso Ri Ls ≪⊗≫
      whiskerLeftIso Ri (whiskerRightIso υ s) ≪⊗≫ whiskerRightIso εR s ≪⊗≫ Iso.refl s)
    (hρs : ρs = whiskerLeftIso Li (whiskerLeftIso S υ.symm) ≪≫ whiskerLeftIso Li Ls ≪≫ (α_ Li Lu s).symm ≪≫
      whiskerRightIso εL s ≪≫ λ_ s)
    (hk : κ.inv ▷ Ru ≫ Li ◁ υ.inv ≫ εL.hom = εR.hom) :
    bu.hom = κ.symm.hom ▷ (S ≫ Ru) ≫ Li ◁ S ◁ (Iso.refl Ru).hom ≫ ρs.hom := by
  subst hbu hρs
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ Ri ◁ (S ◁ υ.inv ≫ Ls.hom) ⊗≫ Ri ◁ υ.hom ▷ s ⊗≫ εR.hom ▷ s ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ Ri ◁ (S ◁ υ.inv ≫ Ls.hom) ⊗≫ Ri ◁ υ.hom ▷ s ⊗≫ (κ.inv ▷ Ru ≫ Li ◁ υ.inv ≫ εL.hom) ▷ s ⊗≫ 𝟙 _ := by
        rw [hk]
    _ = 𝟙 _ ⊗≫ (Ri ◁ (S ◁ υ.inv ≫ Ls.hom ≫ υ.hom ▷ s) ≫ κ.inv ▷ (Ru ≫ s)) ⊗≫ Li ◁ υ.inv ▷ s ⊗≫ εL.hom ▷ s ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (κ.inv ▷ (S ≫ Ru) ≫ Li ◁ (S ◁ υ.inv ≫ Ls.hom ≫ υ.hom ▷ s)) ⊗≫ Li ◁ υ.inv ▷ s ⊗≫ εL.hom ▷ s ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ κ.inv ▷ (S ≫ Ru) ⊗≫ Li ◁ (S ◁ υ.inv ≫ Ls.hom) ⊗≫ Li ◁ (υ.hom ≫ υ.inv) ▷ s ⊗≫ εL.hom ▷ s ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- **Formal: the reading of the strand behind the comparison.** `n : Wt ⊙ Ru ≅ Ru ⊙ w`; `ρw : Li ⊙ Wt ⊙ Ru ≅ w` is `n`, `υ⁻¹`, the
counit of `L` (`hρw`, the landed text of `unitEndMulRho`). If the counits agree behind `κ` (`hk`), then `n` followed by the counit
of `R` is `ρw` behind `κ⁻¹`. -/
theorem adjEquivMate_strand_counit_eq {w : i ⟶ i} {Wt : j ⟶ j} (υ : Lu ≅ Ru) (εL : Li ≫ Lu ≅ 𝟙 i) (εR : Ri ≫ Ru ≅ 𝟙 i) (κ : Li ≅ Ri)
    (n : Wt ≫ Ru ≅ Ru ≫ w) (ρw : Li ≫ (Wt ≫ Ru) ≅ w)
    (hρw : ρw = whiskerLeftIso Li n ≪≫ whiskerLeftIso Li (whiskerRightIso υ.symm w) ≪≫ (α_ Li Lu w).symm ≪≫
      whiskerRightIso εL w ≪≫ λ_ w)
    (hk : κ.inv ▷ Ru ≫ Li ◁ υ.inv ≫ εL.hom = εR.hom) :
    Ri ◁ n.hom ≫ (α_ Ri Ru w).inv ≫ εR.hom ▷ w ≫ (λ_ w).hom =
      κ.symm.hom ▷ (Wt ≫ Ru) ≫ Li ◁ Wt ◁ (Iso.refl Ru).hom ≫ ρw.hom := by
  subst hρw
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ Ri ◁ n.hom ⊗≫ εR.hom ▷ w ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ Ri ◁ n.hom ⊗≫ (κ.inv ▷ Ru ≫ Li ◁ υ.inv ≫ εL.hom) ▷ w ⊗≫ 𝟙 _ := by rw [hk]
    _ = 𝟙 _ ⊗≫ (Ri ◁ n.hom ≫ κ.inv ▷ (Ru ≫ w)) ⊗≫ Li ◁ υ.inv ▷ w ⊗≫ εL.hom ▷ w ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (κ.inv ▷ (Wt ≫ Ru) ≫ Li ◁ n.hom) ⊗≫ Li ◁ υ.inv ▷ w ⊗≫ εL.hom ▷ w ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by bicategory

end Formal

namespace MonoidalBicategory

open Cattrace.ScalarBox

section Frame

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- **The hypothesis `hθ` of `scalarBox_symmetry_bridge` at the right box.** `θ : R_I ⊙ L•_I ≅ 𝟙` is the inverse unit of
`R_I ⊣ R•_I` behind the comparison `R•_I ≅ L•_I` (the landed mate `Swallowtail.lunitInvIsoRunitInv` of `υ_I`, inverted).
`adjEquivMate_contraction_eq_unit_inv` at the cells of the two unitors. -/
theorem unitEndTheta_hom_eq_runit_frame :
    (unitEndTheta (B := B)).hom =
      (Iso.refl (runit I)).inv ▷ lunitInv I ≫ runit I ◁ (Swallowtail.lunitInvIsoRunitInv (B := B)).symm.inv ≫
        (rUnit I).inv :=
  adjEquivMate_contraction_eq_unit_inv unitorsAgreeIso (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) I)
    (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I) (rUnit I) Swallowtail.lunitInvIsoRunitInv unitEndTheta rfl rfl
    (lunitAdj I).left_triangle

/-- The counit of `L_I ⊣ L•_I` behind the comparison `R•_I ≅ L•_I` and `υ_I⁻¹` is the counit of `R_I ⊣ R•_I`. `adjEquivMate_counit_eq` at
the cells of the two unitors. -/
theorem lunitInvIsoRunitInv_inv_counit :
    (Swallowtail.lunitInvIsoRunitInv (B := B)).inv ▷ runit I ≫ lunitInv I ◁ (unitorsAgreeIso (B := B)).inv ≫
        (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I).hom = (rCounit I).hom :=
  adjEquivMate_counit_eq unitorsAgreeIso (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I) (rUnit I) (rCounit I)
    Swallowtail.lunitInvIsoRunitInv rfl (runitAdj I).left_triangle

/-- **The hypothesis `hu` of `scalarBox_symmetry_bridge` at the right box.** The unit cell `R•_I ⊙ (U ⊗ s) ⊙ R_I ≅ s` of the right
scalar box is `λ^φ_s : L•_I ⊙ (U ⊗ s) ⊙ R_I ≅ s` behind the comparison `R•_I ≅ L•_I`: both read `s` by `υ_I⁻¹`, `L_s`, then a
counit, and the counits agree (`lunitInvIsoRunitInv_inv_counit`). -/
theorem scalarBoxUnit_hom_eq_unitEndMulLambda (s : I ⟶ I) :
    (scalarBoxUnit s).hom =
      (Swallowtail.lunitInvIsoRunitInv (B := B)).symm.hom ▷ ((𝟙 I ⊗ₘ s) ≫ runit I) ≫
        lunitInv I ◁ (𝟙 I ⊗ₘ s) ◁ (Iso.refl (runit I)).hom ≫ (unitEndMulLambda s).hom :=
  adjEquivMate_boxUnit_eq unitorsAgreeIso (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I) (rCounit I)
    Swallowtail.lunitInvIsoRunitInv (lunitNat s) (scalarBoxUnit s) (unitEndMulLambda s) rfl rfl
    lunitInvIsoRunitInv_inv_counit

/-- **The hypothesis `hw` of `scalarBox_symmetry_bridge` at the right box.** Reading `W` through `R` — `R_W`, then the counit of
`R_I ⊣ R•_I` — is `ρ^φ_W : L•_I ⊙ (W ⊗ U) ⊙ R_I ≅ W` behind the comparison `R•_I ≅ L•_I` (`ρ^φ_W` is `R_W`, `υ_I⁻¹`, the counit
of `L`; `lunitInvIsoRunitInv_inv_counit`). -/
theorem runitNat_rCounit_eq_unitEndMulRho (W : I ⟶ I) :
    runitInv I ◁ (runitNat W).hom ≫ (α_ (runitInv I) (runit I) W).inv ≫ (rCounit I).hom ▷ W ≫ (λ_ W).hom =
      (Swallowtail.lunitInvIsoRunitInv (B := B)).symm.hom ▷ ((W ⊗ₘ 𝟙 I) ≫ runit I) ≫
        lunitInv I ◁ (W ⊗ₘ 𝟙 I) ◁ (Iso.refl (runit I)).hom ≫ (unitEndMulRho W).hom :=
  adjEquivMate_strand_counit_eq unitorsAgreeIso (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) I) (rCounit I)
    Swallowtail.lunitInvIsoRunitInv (runitNat W) (unitEndMulRho W) rfl lunitInvIsoRunitInv_inv_counit

end Frame

section Symmetric

open BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- **The bridge (B) for the right box**: stack / unstack through `φ(W, s)` (`s` lifted into the second tensor slot behind
`L•_I`, `R_I`, `W` into the first, and read off in the other order) is the centrality of the right scalar box at `W` between the
unit cells of the box. G2 hand t1's `scalarBox_symmetry_bridge` at the letters of the right box (table in the module docstring);
the two sides are matched with the landed cells by unfolding and coherence. -/
theorem unitEndStack'_unstack_eq_scalarBoxNat (s W : I ⟶ I) :
    unitEndStack' s W ≫ (unitEndStackIso W s).inv =
      (scalarBoxUnit s).inv ▷ W ≫ (scalarBoxNat W s).hom ≫ W ◁ (scalarBoxUnit s).hom := by
  have h := scalarBox_symmetry_bridge (rUnit I) (rCounit I) (scalarBoxUnit s) (runitNat W)
    (runitInvNaturality W) (blockInterchange W s) (unitEndMulLambda s) (unitEndMulRho W) unitEndTheta
    (unitBlockMerge W s) (blockUnitMerge W s)
    (Swallowtail.lunitInvIsoRunitInv (B := B)).symm (Iso.refl (runit I))
    (runitAdj I).left_triangle (runitAdj I).right_triangle
    (rUnit_whiskerRight_runitInvNaturality W) (scalarBoxUnit_hom_eq_unitEndMulLambda s)
    (runitNat_rCounit_eq_unitEndMulRho W) unitEndTheta_hom_eq_runit_frame
    (by simp [blockInterchange])
  refine (Eq.trans ?_ h).trans ?_
  · simp only [unitEndStack', unitEndStackIso', unitEndStackIso, unitEndMulTensor, unitEndMulMapIso, unitBlockMerge, blockUnitMerge,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, whiskerRightIso_inv]
    bicategory
  · simp only [scalarBoxNat, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory

/-- **(G)** `ScalarBoxNatSymmetry s W`: the symmetry `β_{s,W}` of `B(I, I)` is the centrality of the right scalar box at `W`
between the unit cells of the box. `β_ s W = unitEndSymmetryIso s W` by definition; `unitEndSymmetry s W = ω_{s,W} ; τ_{s,W} ;
ω_{W,s}⁻¹` (`unitEndSymmetry_eq_stack_tau_unstack`) and `ω_{s,W} ; τ_{s,W} = ω'_{s,W}` (`unitEndStack_comp_tau`); then the
bridge (B), `unitEndStack'_unstack_eq_scalarBoxNat s W`. -/
theorem scalarBoxNatSymmetry (s W : I ⟶ I) : ScalarBoxNatSymmetry s W := by
  have hS : unitEndSymmetry s W = unitEndStack' s W ≫ (unitEndStackIso W s).inv := by
    rw [unitEndSymmetry_eq_stack_tau_unstack, ← Category.assoc, unitEndStack_comp_tau]
  exact hS.trans (unitEndStack'_unstack_eq_scalarBoxNat s W)

end Symmetric

end MonoidalBicategory

end Cattrace
