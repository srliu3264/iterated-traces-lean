import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# The generic core of the closing half of transport (A), over a bicategory

Companion of `Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsCompose.TransportBot` (DAG node
`lem_three_block_swaps_transport_bot`, G4): the sorting S4-S7 of the closing half `stbs_transportA_close_weak`
(`σ_open ; omegaTopClose₂ = omegaBotClose₁ ; RebracketFront₁ ; RebracketBack₁ ; T^{bot}_1`) stated over a bare bicategory `C`,
with every letter of the necklace a variable 1-cell and every cell of the two sides a variable 2-isomorphism, the three
identities that carry mathematics as hypotheses: the strand junction (the modification axiom of `Θ` at the one-slot letter,
`cyclicShiftBraid_naturality_slotFirst`), the E-level (`braidNat_two_close_three_inv`) and the unit's modification axiom of `a ⊣ a•`
(`assocUnit_isModif`) with its right triangle identity. The sorting itself is `whisker_exchange` on one-letter atoms and the
coherence of `⊙` (`bicategory`), so it is cheap here and expensive at the instance; `TransportBot` instantiates `stbs_closeA_core`
after identifying each factor of both sides with its chain of cells (`simp only` of the definitions, then `bicategory`).

Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`fig:shadow_isomorphism_assoc`,
`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "all regions commute by the naturality of the monoidal symmetry map
and the unit maps"); the lemma is the agent's (G4 hand TB2, 2026-11-14), the generic form of the node's S4-S7. Nothing of route (B)
and no cast is used. Conventions as in `TransportBot`: composition diagrammatic, `⊗≫` the coherence of `⊙`.
-/

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum
open MonoidalBicategory
universe w v u
section ClosingCore
variable {C : Type u} [Bicategory.{w, v} C]

/-- **S6, the prefix** (`lem_three_block_swaps_transport_bot`, the closing half): at the prefix `l ⊙ m'` (`L•_I ⊙ (L•_I ⊗ U_I)`) the
cells `lius` (`lunitInvUnitSplit`: `l ⊙ m' ≅ l ⊙ m ⊙ a•`), `uspre` (`unitSwapBotPre`, by `H5` the counit `ε⁻¹`, `lius⁻¹` and
`σpre`) and the inverse unit `η⁻¹` of `a ⊣ a•` compose to `σpre` (`sigmaOpenBotPre`): the right triangle identity `H4` of
`a ⊣ a•` turns `ε⁻¹ ▷ a•` into `a• ◁ η`, one `whisker_exchange` moves `η` to the prefix, `lius` cancels `lius⁻¹`, and `η` cancels `η⁻¹`
after passing `σpre`. Generic over a bicategory `C`: the letters are variables. -/
theorem stbs_closeA_unit_prefix {A₀ A₁ A₂ A₄ : C} {l : A₀ ⟶ A₄} {m' : A₄ ⟶ A₁} {m : A₄ ⟶ A₂}
    {b₀ : A₂ ⟶ A₁} {a₀ : A₁ ⟶ A₂} {a₀' : A₂ ⟶ A₁}
    (σpre : l ≫ m' ≅ l ≫ m ≫ b₀) (lius : l ≫ m' ≅ l ≫ m ≫ a₀') (uspre : l ≫ m ≅ l ≫ m ≫ b₀ ≫ a₀)
    (η₀ : 𝟙 A₁ ≅ a₀ ≫ a₀') (ε₀ : a₀' ≫ a₀ ≅ 𝟙 A₂)
    (H4 : a₀' ◁ η₀.hom ⊗≫ ε₀.hom ▷ a₀' = (ρ_ a₀').hom ≫ (λ_ a₀').inv)
    (H5 : uspre.hom = 𝟙 _ ⊗≫ (l ≫ m) ◁ ε₀.inv ⊗≫ lius.inv ▷ a₀ ⊗≫ σpre.hom ▷ a₀ ⊗≫ 𝟙 _) :
    (lius.hom ⊗≫ uspre.hom ▷ a₀' ⊗≫ (l ≫ m ≫ b₀) ◁ η₀.inv ⊗≫ 𝟙 _ : l ≫ m' ⟶ l ≫ m ≫ b₀) = σpre.hom := by
  have H4' : a₀' ◁ η₀.hom ≫ (α_ a₀' a₀ a₀').inv ≫ ε₀.hom ▷ a₀' = (ρ_ a₀').hom ≫ (λ_ a₀').inv := by
    rw [← H4]; bicategory
  have h2 : ε₀.hom ▷ a₀' = (α_ a₀' a₀ a₀').hom ≫ a₀' ◁ η₀.inv ≫ (ρ_ a₀').hom ≫ (λ_ a₀').inv := by
    rw [← H4']; simp
  have hε : ε₀.inv ▷ a₀' = (λ_ a₀').hom ≫ (ρ_ a₀').inv ≫ a₀' ◁ η₀.hom ≫ (α_ a₀' a₀ a₀').inv := by
    rw [← cancel_epi (ε₀.hom ▷ a₀'), hom_inv_whiskerRight, h2]; simp
  rw [H5]
  calc _ = 𝟙 _ ⊗≫ lius.hom ⊗≫ (l ≫ m) ◁ (ε₀.inv ▷ a₀') ⊗≫ lius.inv ▷ (a₀ ≫ a₀') ⊗≫ σpre.hom ▷ (a₀ ≫ a₀') ⊗≫
          (l ≫ m ≫ b₀) ◁ η₀.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ lius.hom ⊗≫ ((l ≫ m ≫ a₀') ◁ η₀.hom ≫ lius.inv ▷ (a₀ ≫ a₀')) ⊗≫ σpre.hom ▷ (a₀ ≫ a₀') ⊗≫
          (l ≫ m ≫ b₀) ◁ η₀.inv ⊗≫ 𝟙 _ := by rw [hε]; bicategory
    _ = 𝟙 _ ⊗≫ lius.hom ⊗≫ (lius.inv ▷ (𝟙 A₁) ≫ (l ≫ m') ◁ η₀.hom) ⊗≫ σpre.hom ▷ (a₀ ≫ a₀') ⊗≫
          (l ≫ m ≫ b₀) ◁ η₀.inv ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (lius.hom ≫ lius.inv) ⊗≫ ((l ≫ m') ◁ η₀.hom ≫ σpre.hom ▷ (a₀ ≫ a₀')) ⊗≫
          (l ≫ m ≫ b₀) ◁ η₀.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (σpre.hom ▷ (𝟙 A₁) ≫ (l ≫ m ≫ b₀) ◁ η₀.hom) ⊗≫ (l ≫ m ≫ b₀) ◁ η₀.inv ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ σpre.hom ▷ (𝟙 A₁) ⊗≫ ((l ≫ m ≫ b₀) ◁ η₀.hom ≫ (l ≫ m ≫ b₀) ◁ η₀.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whiskerLeft_hom_inv]; bicategory

/-- **S4, one level's travelling associators**: the pseudonaturality cell of `a•` at a letter `ℓ` inverted under `a₀`, then that of `a`
inverted over `a₁'`, is "cancel `a₀ ⊙ a₀'` by `η₀⁻¹`, re-create `a₁ ⊙ a₁'` by `η₁`": the modification axiom `H` of the unit
(`assocUnit_isModif`) for `compNat an ain`, read on the inverse. Generic over a bicategory `C`. -/
theorem stbs_closeA_level_pair {M N M' N' : C} {ℓ : M ⟶ N} {ℓ'' : M' ⟶ N'} {a₀ : M ⟶ M'} {a₀' : M' ⟶ M}
    {a₁ : N ⟶ N'} {a₁' : N' ⟶ N} (η₀ : 𝟙 M ≅ a₀ ≫ a₀') (η₁ : 𝟙 N ≅ a₁ ≫ a₁')
    (an : ℓ ≫ a₁ ≅ a₀ ≫ ℓ'') (ain : ℓ'' ≫ a₁' ≅ a₀' ≫ ℓ)
    (H : ℓ ◁ η₁.hom ≫ (compNat an ain).hom = (idNat ℓ).hom ≫ η₀.hom ▷ ℓ) :
    (𝟙 _ ⊗≫ a₀ ◁ ain.inv ⊗≫ an.inv ▷ a₁' ⊗≫ 𝟙 _ : (a₀ ≫ a₀') ≫ ℓ ⟶ ℓ ≫ (a₁ ≫ a₁')) =
      𝟙 _ ⊗≫ η₀.inv ▷ ℓ ⊗≫ ℓ ◁ η₁.hom ⊗≫ 𝟙 _ := by
  have H' : (compNat an ain).hom = ℓ ◁ η₁.inv ≫ (ρ_ ℓ).hom ≫ (λ_ ℓ).inv ≫ η₀.hom ▷ ℓ := by
    rw [← cancel_epi (ℓ ◁ η₁.hom), H, idNat_hom]; simp
  have Hinv : (compNat an ain).inv = η₀.inv ▷ ℓ ≫ (λ_ ℓ).hom ≫ (ρ_ ℓ).inv ≫ ℓ ◁ η₁.hom := by
    rw [← cancel_epi (compNat an ain).hom, Iso.hom_inv_id, H']; simp
  have Hc : (compNat an ain).inv =
      (α_ _ _ _).hom ≫ a₀ ◁ ain.inv ≫ (α_ _ _ _).inv ≫ an.inv ▷ a₁' ≫ (α_ _ _ _).hom := by
    simp [compNat]
  calc _ = (compNat an ain).inv := by rw [Hc]; bicategory
    _ = _ := by rw [Hinv]; bicategory

/-- **The prefix core of the closing half** (S4/S6 at the prefix, the C- and the box level): the nine prefix cells of the bottom route
(`lius`, `ainC⁻¹`, `ainX⁻¹` of `omegaBotRebracketFront`; `uspre`, the `a`-halves `anC⁻¹`, `anX⁻¹` and the `b`-halves `βC⁻¹`, `βX⁻¹` of the
two inverted `stbs_botNat`, and `ηX⁻¹` of `swapBotBlock`) equal the three prefix cells of the opened swap (`σpre`, `βC⁻¹`, `βX⁻¹`):
the `a•`/`a` pairs at each level telescope by `stbs_closeA_level_pair` (`H3C`, `H3X`), the units cancel level by level, and the
prefix closes by `stbs_closeA_unit_prefix` (`H4`, `H5`). Generic over a bicategory `C`. -/
theorem stbs_closeA_prefix_core
    {A₀ A₁ A₂ A₄ B₁ B₂ B₃ D₁ D₂ D₃ : C}
    {l : A₀ ⟶ A₄} {m' : A₄ ⟶ A₁} {m : A₄ ⟶ A₂} {b₀ : A₂ ⟶ A₁} {a₀ : A₁ ⟶ A₂} {a₀' : A₂ ⟶ A₁}
    {c : A₁ ⟶ B₁} {c' : A₂ ⟶ B₂} {c'' : A₂ ⟶ B₃} {bC : B₂ ⟶ B₁} {aC : B₁ ⟶ B₃} {aC' : B₃ ⟶ B₁}
    {x : B₁ ⟶ D₁} {x' : B₂ ⟶ D₂} {x'' : B₃ ⟶ D₃} {bX : D₂ ⟶ D₁} {aX : D₁ ⟶ D₃} {aX' : D₃ ⟶ D₁}
    (σpre : l ≫ m' ≅ l ≫ m ≫ b₀) (lius : l ≫ m' ≅ l ≫ m ≫ a₀') (uspre : l ≫ m ≅ l ≫ m ≫ b₀ ≫ a₀)
    (η₀ : 𝟙 A₁ ≅ a₀ ≫ a₀') (ε₀ : a₀' ≫ a₀ ≅ 𝟙 A₂) (ηC : 𝟙 B₁ ≅ aC ≫ aC') (ηX : 𝟙 D₁ ≅ aX ≫ aX')
    (βC : c' ≫ bC ≅ b₀ ≫ c) (anC : c ≫ aC ≅ a₀ ≫ c'') (ainC : c'' ≫ aC' ≅ a₀' ≫ c)
    (βX : x' ≫ bX ≅ bC ≫ x) (anX : x ≫ aX ≅ aC ≫ x'') (ainX : x'' ≫ aX' ≅ aC' ≫ x)
    (H4 : a₀' ◁ η₀.hom ⊗≫ ε₀.hom ▷ a₀' = (ρ_ a₀').hom ≫ (λ_ a₀').inv)
    (H5 : uspre.hom = 𝟙 _ ⊗≫ (l ≫ m) ◁ ε₀.inv ⊗≫ lius.inv ▷ a₀ ⊗≫ σpre.hom ▷ a₀ ⊗≫ 𝟙 _)
    (H3C : c ◁ ηC.hom ≫ (compNat anC ainC).hom = (idNat c).hom ≫ η₀.hom ▷ c)
    (H3X : x ◁ ηX.hom ≫ (compNat anX ainX).hom = (idNat x).hom ≫ ηC.hom ▷ x) :
    (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (ainC.inv ▷ x) ⊗≫ (l ≫ m ≫ c'') ◁ ainX.inv ⊗≫
      uspre.hom ▷ (c'' ≫ x'' ≫ aX') ⊗≫ (l ≫ m ≫ b₀) ◁ (anC.inv ▷ (x'' ≫ aX')) ⊗≫
      (l ≫ m) ◁ (βC.inv ▷ (aC ≫ x'' ≫ aX')) ⊗≫ (l ≫ m ≫ c' ≫ bC) ◁ (anX.inv ▷ aX') ⊗≫
      (l ≫ m ≫ c') ◁ (βX.inv ▷ (aX ≫ aX')) ⊗≫ (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ ηX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) :
        l ≫ m' ≫ c ≫ x ⟶ l ≫ m ≫ c' ≫ x' ≫ bX) =
      (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ x) ⊗≫ (l ≫ m ≫ c') ◁ βX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) :
        l ≫ m' ≫ c ≫ x ⟶ l ≫ m ≫ c' ≫ x' ≫ bX) := by
  have LC := stbs_closeA_level_pair η₀ ηC anC ainC H3C
  have LX := stbs_closeA_level_pair ηC ηX anX ainX H3X
  have G0 := stbs_closeA_unit_prefix σpre lius uspre η₀ ε₀ H4 H5
  calc _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫
          ((l ≫ m) ◁ (ainC.inv ▷ x ⊗≫ c'' ◁ ainX.inv) ≫ uspre.hom ▷ (c'' ≫ x'' ≫ aX')) ⊗≫
          (l ≫ m ≫ b₀) ◁ (anC.inv ▷ (x'' ≫ aX')) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ (aC ≫ x'' ≫ aX')) ⊗≫
          (l ≫ m ≫ c' ≫ bC) ◁ (anX.inv ▷ aX') ⊗≫ (l ≫ m ≫ c') ◁ (βX.inv ▷ (aX ≫ aX')) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ ηX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) := by bicategory
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫
          (uspre.hom ▷ ((a₀' ≫ c) ≫ x) ≫ (l ≫ m ≫ b₀ ≫ a₀) ◁ (ainC.inv ▷ x ⊗≫ c'' ◁ ainX.inv)) ⊗≫
          (l ≫ m ≫ b₀) ◁ (anC.inv ▷ (x'' ≫ aX')) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ (aC ≫ x'' ≫ aX')) ⊗≫
          (l ≫ m ≫ c' ≫ bC) ◁ (anX.inv ▷ aX') ⊗≫ (l ≫ m ≫ c') ◁ (βX.inv ▷ (aX ≫ aX')) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ ηX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) := by rw [whisker_exchange]
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫ uspre.hom ▷ (a₀' ≫ c ≫ x) ⊗≫
          (l ≫ m ≫ b₀) ◁ (a₀ ◁ (ainC.inv ▷ x) ⊗≫
            ((a₀ ≫ c'') ◁ ainX.inv ≫ anC.inv ▷ (x'' ≫ aX'))) ⊗≫
          (l ≫ m) ◁ (βC.inv ▷ (aC ≫ x'' ≫ aX')) ⊗≫
          (l ≫ m ≫ c' ≫ bC) ◁ (anX.inv ▷ aX') ⊗≫ (l ≫ m ≫ c') ◁ (βX.inv ▷ (aX ≫ aX')) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ ηX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) := by bicategory
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫ uspre.hom ▷ (a₀' ≫ c ≫ x) ⊗≫
          (l ≫ m ≫ b₀) ◁ (a₀ ◁ (ainC.inv ▷ x) ⊗≫
            (anC.inv ▷ (aC' ≫ x) ≫ (c ≫ aC) ◁ ainX.inv)) ⊗≫
          (l ≫ m) ◁ (βC.inv ▷ (aC ≫ x'' ≫ aX')) ⊗≫
          (l ≫ m ≫ c' ≫ bC) ◁ (anX.inv ▷ aX') ⊗≫ (l ≫ m ≫ c') ◁ (βX.inv ▷ (aX ≫ aX')) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ ηX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) := by rw [whisker_exchange]
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫ uspre.hom ▷ (a₀' ≫ c ≫ x) ⊗≫
          (l ≫ m ≫ b₀) ◁ ((𝟙 _ ⊗≫ a₀ ◁ ainC.inv ⊗≫ anC.inv ▷ aC' ⊗≫ 𝟙 _ :
            (a₀ ≫ a₀') ≫ c ⟶ c ≫ (aC ≫ aC')) ▷ x) ⊗≫
          (l ≫ m) ◁ ((b₀ ≫ c) ◁ (aC ◁ ainX.inv) ≫ βC.inv ▷ (aC ≫ x'' ≫ aX')) ⊗≫
          (l ≫ m ≫ c' ≫ bC) ◁ (anX.inv ▷ aX') ⊗≫ (l ≫ m ≫ c') ◁ (βX.inv ▷ (aX ≫ aX')) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ ηX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) := by bicategory
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫ uspre.hom ▷ (a₀' ≫ c ≫ x) ⊗≫
          (l ≫ m ≫ b₀) ◁ ((𝟙 _ ⊗≫ η₀.inv ▷ c ⊗≫ c ◁ ηC.hom ⊗≫ 𝟙 _ :
            (a₀ ≫ a₀') ≫ c ⟶ c ≫ (aC ≫ aC')) ▷ x) ⊗≫
          (l ≫ m) ◁ (βC.inv ▷ (aC ≫ aC' ≫ x) ≫ (c' ≫ bC) ◁ (aC ◁ ainX.inv)) ⊗≫
          (l ≫ m ≫ c' ≫ bC) ◁ (anX.inv ▷ aX') ⊗≫ (l ≫ m ≫ c') ◁ (βX.inv ▷ (aX ≫ aX')) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ ηX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) := by rw [LC, whisker_exchange]
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫ uspre.hom ▷ (a₀' ≫ c ≫ x) ⊗≫
          (l ≫ m ≫ b₀) ◁ (η₀.inv ▷ (c ≫ x)) ⊗≫
          (l ≫ m) ◁ ((b₀ ≫ c) ◁ (ηC.hom ▷ x) ≫ βC.inv ▷ ((aC ≫ aC') ≫ x)) ⊗≫
          (l ≫ m ≫ c' ≫ bC) ◁ ((𝟙 _ ⊗≫ aC ◁ ainX.inv ⊗≫ anX.inv ▷ aX' ⊗≫ 𝟙 _ :
            (aC ≫ aC') ≫ x ⟶ x ≫ (aX ≫ aX'))) ⊗≫
          (l ≫ m ≫ c') ◁ (βX.inv ▷ (aX ≫ aX')) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ ηX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) := by bicategory
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫ uspre.hom ▷ (a₀' ≫ c ≫ x) ⊗≫
          (l ≫ m ≫ b₀) ◁ (η₀.inv ▷ (c ≫ x)) ⊗≫
          (l ≫ m) ◁ (βC.inv ▷ (𝟙 B₁ ≫ x) ≫ (c' ≫ bC) ◁ (ηC.hom ▷ x)) ⊗≫
          (l ≫ m ≫ c' ≫ bC) ◁ ((𝟙 _ ⊗≫ ηC.inv ▷ x ⊗≫ x ◁ ηX.hom ⊗≫ 𝟙 _ :
            (aC ≫ aC') ≫ x ⟶ x ≫ (aX ≫ aX'))) ⊗≫
          (l ≫ m ≫ c') ◁ (βX.inv ▷ (aX ≫ aX')) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ ηX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) := by rw [LX, whisker_exchange]
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫ uspre.hom ▷ (a₀' ≫ c ≫ x) ⊗≫
          (l ≫ m ≫ b₀) ◁ (η₀.inv ▷ (c ≫ x)) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ x) ⊗≫
          (l ≫ m ≫ c' ≫ bC) ◁ ((ηC.hom ≫ ηC.inv) ▷ x) ⊗≫
          (l ≫ m ≫ c') ◁ ((bC ≫ x) ◁ ηX.hom ≫ βX.inv ▷ (aX ≫ aX')) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ ηX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) := by bicategory
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫ uspre.hom ▷ (a₀' ≫ c ≫ x) ⊗≫
          (l ≫ m ≫ b₀) ◁ (η₀.inv ▷ (c ≫ x)) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ x) ⊗≫
          (l ≫ m ≫ c') ◁ (βX.inv ▷ (𝟙 D₁) ≫ (x' ≫ bX) ◁ ηX.hom) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ ηX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) := by
          rw [Iso.hom_inv_id, id_whiskerRight, whisker_exchange]; bicategory
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫ uspre.hom ▷ (a₀' ≫ c ≫ x) ⊗≫
          (l ≫ m ≫ b₀) ◁ (η₀.inv ▷ (c ≫ x)) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ x) ⊗≫ (l ≫ m ≫ c') ◁ βX.inv ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ (ηX.hom ≫ ηX.inv) ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) := by bicategory
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ (lius.hom ⊗≫ uspre.hom ▷ a₀' ⊗≫ (l ≫ m ≫ b₀) ◁ η₀.inv ⊗≫ 𝟙 _ : l ≫ m' ⟶ l ≫ m ≫ b₀) ▷ (c ≫ x) ⊗≫
          (l ≫ m) ◁ (βC.inv ▷ x) ⊗≫ (l ≫ m ≫ c') ◁ βX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) := by
          rw [Iso.hom_inv_id, whiskerLeft_id]; bicategory
    _ = (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ x) ⊗≫ (l ≫ m ≫ c') ◁ βX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) :
        l ≫ m' ≫ c ≫ x ⟶ l ≫ m ≫ c' ≫ x' ≫ bX) := by rw [G0]

/-- **The strand and E-level core of the closing half** (S4/S5): the strand junction `H1` (the modification axiom of `Θ` at the one-slot
letter, `cyclicShiftBraid_naturality_slotFirst`) turns `βZ⁻¹ ; Θ ; ss2` into `ssf ; Θ'` with the cell `βu` left after the shift, and the
E-level identity `H2` (`braidNat_two_close_three_inv`) turns `squarePaste(βu, βe)⁻¹ ; tcg ▷ b_{I,I}` into `bcg ; βψ⁻¹ ; βE⁻¹ ; βL⁻¹`; the
cells `et1` (`lunitUnitMerge`) and `anE` (`assocNat` at the evaluations) of `evalTail` cancel their inverses in `stbs_botNat⁻¹` and
`unitSwapBotSuf`. Generic over a bicategory `C`. -/
theorem stbs_closeA_strand_core
    {A₀ A₁ A₂ A₃ D₁ D₂ E₁ E₂ F₁ F₂ G₁ G₂ G₃ G₄ H₁ H₂ H₃ : C}
    {bX : D₂ ⟶ D₁} {y : D₁ ⟶ E₁} {y' : D₂ ⟶ E₂} {bY : E₂ ⟶ E₁} {z : E₁ ⟶ F₁} {z' : E₂ ⟶ F₂} {bZ : F₂ ⟶ F₁}
    {P : F₁ ⟶ G₁} {P₂ : F₂ ⟶ G₂} {P₃ : E₂ ⟶ G₄} {P₄ : E₁ ⟶ G₃} {b₃ : G₂ ⟶ G₁} {b₃' : G₄ ⟶ G₃}
    {u : G₃ ⟶ G₁} {u' : G₄ ⟶ G₂} {e : G₁ ⟶ A₃} {e' : G₂ ⟶ A₃} {bII : A₃ ⟶ A₃} {L : A₃ ⟶ A₀}
    {w₁ : G₃ ⟶ H₁} {w₁' : G₄ ⟶ H₂} {bH : H₂ ⟶ H₁} {w₂ : H₁ ⟶ A₁} {w₂' : H₂ ⟶ A₂} {w₃ : A₁ ⟶ A₃} {w₃' : A₂ ⟶ A₃}
    {aE : H₁ ⟶ H₃} {w₂'' : H₃ ⟶ A₂} {a₀ : A₁ ⟶ A₂} {b₀ : A₂ ⟶ A₁}
    (βY : y' ≫ bY ≅ bX ≫ y) (βZ : z' ≫ bZ ≅ bY ≫ z) (Θ : bZ ≫ P ≅ P₂ ≫ b₃) (Θ' : bY ≫ P₄ ≅ P₃ ≫ b₃')
    (βe : e' ≫ bII ≅ b₃ ≫ e) (s4b : bII ≫ L ≅ L) (ss2 : z' ≫ P₂ ≅ P₃ ≫ u') (ssf : z ≫ P ≅ P₄ ≫ u)
    (βu : u' ≫ b₃ ≅ b₃' ≫ u) (tcg : u' ≫ e' ≅ w₁' ≫ w₂' ≫ w₃') (bcg : u ≫ e ≅ w₁ ≫ w₂ ≫ w₃)
    (βψ : w₁' ≫ bH ≅ b₃' ≫ w₁) (βE : w₂' ≫ b₀ ≅ bH ≫ w₂) (βL : w₃' ≫ bII ≅ b₀ ≫ w₃)
    (anE : w₂ ≫ a₀ ≅ aE ≫ w₂'') (et1 : w₃ ≫ L ≅ a₀ ≫ w₃' ≫ L)
    (H1 : z' ◁ Θ.hom ≫ (compNat ss2 βu).hom = (compNat βZ ssf).hom ≫ Θ'.hom ▷ u)
    (H2 : (squarePaste βu βe).inv ≫ tcg.hom ▷ bII =
      b₃' ◁ bcg.hom ≫ (squarePaste βψ (squarePaste βE βL)).inv) :
    (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫ (y' ≫ z') ◁ (Θ.hom ▷ (e ≫ L)) ⊗≫
      (y' ≫ z' ≫ P₂) ◁ (βe.inv ▷ L) ⊗≫ (y' ≫ z' ≫ P₂ ≫ e') ◁ s4b.hom ⊗≫ y' ◁ (ss2.hom ▷ (e' ≫ L)) ⊗≫
      (y' ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) :
        bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) =
    (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (bX ≫ y) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫ (bX ≫ y ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫
      (bX ≫ y ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (bX ≫ y ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫
      βY.inv ▷ (P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₃) ◁ (βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
      (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
      (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) :
        bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by
  have SP1 : (squarePaste βu βe).inv =
      (α_ _ _ _).inv ≫ βu.inv ▷ e ≫ (α_ _ _ _).hom ≫ u' ◁ βe.inv ≫ (α_ _ _ _).inv := by simp [squarePaste]
  have SP2 : (squarePaste βψ (squarePaste βE βL)).inv =
      (α_ _ _ _).inv ≫ βψ.inv ▷ (w₂ ≫ w₃) ≫ (α_ _ _ _).hom ≫
        w₁' ◁ ((α_ _ _ _).inv ≫ βE.inv ▷ w₃ ≫ (α_ _ _ _).hom ≫ w₂' ◁ βL.inv ≫ (α_ _ _ _).inv) ≫
        (α_ _ _ _).inv := by simp [squarePaste]
  -- the normal form
  have hL : (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫ (y' ≫ z') ◁ (Θ.hom ▷ (e ≫ L)) ⊗≫
      (y' ≫ z' ≫ P₂) ◁ (βe.inv ▷ L) ⊗≫ (y' ≫ z' ≫ P₂ ≫ e') ◁ s4b.hom ⊗≫ y' ◁ (ss2.hom ▷ (e' ≫ L)) ⊗≫
      (y' ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) :
        bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) =
      𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫ y' ◁ (Θ'.hom ▷ (u ≫ e ≫ L)) ⊗≫
      (y' ≫ P₃ ≫ b₃') ◁ (bcg.hom ▷ L) ⊗≫ (y' ≫ P₃) ◁ (βψ.inv ▷ (w₂ ≫ w₃ ≫ L)) ⊗≫
      (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (w₃ ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫
      (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by
    calc _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫ (y' ≫ z') ◁ (Θ.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ ((z' ≫ P₂) ◁ (βe.inv ▷ L ⊗≫ e' ◁ s4b.hom) ≫ ss2.hom ▷ (e' ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by bicategory
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫ (y' ≫ z') ◁ (Θ.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (ss2.hom ▷ ((b₃ ≫ e) ≫ L) ≫ (P₃ ≫ u') ◁ (βe.inv ▷ L ⊗≫ e' ◁ s4b.hom)) ⊗≫
          (y' ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by rw [whisker_exchange]
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫
          y' ◁ ((z' ◁ Θ.hom ≫ (compNat ss2 βu).hom) ▷ (e ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (βu.inv ▷ (e ≫ L)) ⊗≫ (y' ≫ P₃ ≫ u') ◁ (βe.inv ▷ L) ⊗≫
          (y' ≫ P₃) ◁ ((u' ≫ e') ◁ s4b.hom ≫ tcg.hom ▷ L) ⊗≫ 𝟙 _ := by
            rw [compNat_hom]
            calc _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫
                  (y' ≫ z') ◁ (Θ.hom ▷ (e ≫ L)) ⊗≫ y' ◁ (ss2.hom ▷ (b₃ ≫ e ≫ L)) ⊗≫
                  (y' ≫ P₃) ◁ ((βu.hom ≫ βu.inv) ▷ (e ≫ L)) ⊗≫ (y' ≫ P₃ ≫ u') ◁ (βe.inv ▷ L) ⊗≫
                  (y' ≫ P₃ ≫ u' ≫ e') ◁ s4b.hom ⊗≫ (y' ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by
                    rw [Iso.hom_inv_id, id_whiskerRight]; bicategory
              _ = _ := by bicategory
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫
          y' ◁ (((compNat βZ ssf).hom ≫ Θ'.hom ▷ u) ▷ (e ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (βu.inv ▷ (e ≫ L)) ⊗≫ (y' ≫ P₃ ≫ u') ◁ (βe.inv ▷ L) ⊗≫
          (y' ≫ P₃) ◁ (tcg.hom ▷ (bII ≫ L) ≫ (w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom) ⊗≫ 𝟙 _ := by
            rw [H1, whisker_exchange]
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u ≫ e ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (((squarePaste βu βe).inv ≫ tcg.hom ▷ bII) ▷ L) ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by
            rw [compNat_hom, SP1]
            calc _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫
                  y' ◁ ((βZ.inv ≫ βZ.hom) ▷ (P ≫ e ≫ L)) ⊗≫ (y' ≫ bY) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫
                  y' ◁ (Θ'.hom ▷ (u ≫ e ≫ L)) ⊗≫ (y' ≫ P₃) ◁ (βu.inv ▷ (e ≫ L)) ⊗≫
                  (y' ≫ P₃ ≫ u') ◁ (βe.inv ▷ L) ⊗≫ (y' ≫ P₃) ◁ (tcg.hom ▷ (bII ≫ L)) ⊗≫
                  (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by bicategory
              _ = _ := by rw [Iso.inv_hom_id, id_whiskerRight]; bicategory
      _ = _ := by rw [H2, SP2]; bicategory
  have hR : (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (bX ≫ y) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫ (bX ≫ y ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫
      (bX ≫ y ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (bX ≫ y ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫
      βY.inv ▷ (P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₃) ◁ (βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
      (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
      (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) :
        bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) =
      𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫ y' ◁ (Θ'.hom ▷ (u ≫ e ≫ L)) ⊗≫
      (y' ≫ P₃ ≫ b₃') ◁ (bcg.hom ▷ L) ⊗≫ (y' ≫ P₃) ◁ (βψ.inv ▷ (w₂ ≫ w₃ ≫ L)) ⊗≫
      (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (w₃ ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫
      (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by
    calc _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ ((bX ≫ y) ◁ (𝟙 (z ≫ P ≫ e ≫ L) ⊗≫ ssf.hom ▷ (e ≫ L) ⊗≫ P₄ ◁ (bcg.hom ▷ L) ⊗≫ (P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : z ≫ P ≫ e ≫ L ⟶ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ≫ βY.inv ▷ (P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by
            bicategory
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (βY.inv ▷ (z ≫ P ≫ e ≫ L) ≫ (y' ≫ bY) ◁ (𝟙 (z ≫ P ≫ e ≫ L) ⊗≫ ssf.hom ▷ (e ≫ L) ⊗≫ P₄ ◁ (bcg.hom ▷ L) ⊗≫ (P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : z ≫ P ≫ e ≫ L ⟶ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by
            rw [whisker_exchange]
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ ((bY ≫ P₄) ◁ (𝟙 (u ≫ e ≫ L) ⊗≫ bcg.hom ▷ L ⊗≫ (w₁ ≫ w₂) ◁ et1.hom ⊗≫ w₁ ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : u ≫ e ≫ L ⟶ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ≫ Θ'.hom ▷ (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by
            bicategory
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u ≫ e ≫ L) ≫ (P₃ ≫ b₃') ◁ (𝟙 (u ≫ e ≫ L) ⊗≫ bcg.hom ▷ L ⊗≫ (w₁ ≫ w₂) ◁ et1.hom ⊗≫ w₁ ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : u ≫ e ≫ L ⟶ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by
            rw [whisker_exchange]
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u ≫ e ≫ L)) ⊗≫ (y' ≫ P₃ ≫ b₃') ◁ (bcg.hom ▷ L) ⊗≫
          (y' ≫ P₃) ◁ ((b₃' ≫ w₁) ◁ (𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ w₂ ◁ et1.hom ⊗≫ anE.hom ▷ (w₃' ≫ L) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) : w₂ ≫ w₃ ≫ L ⟶ aE ≫ w₂'' ≫ w₃' ≫ L) ≫ βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by
            bicategory
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u ≫ e ≫ L)) ⊗≫ (y' ≫ P₃ ≫ b₃') ◁ (bcg.hom ▷ L) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (w₂ ≫ w₃ ≫ L) ≫ (w₁' ≫ bH) ◁ (𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ w₂ ◁ et1.hom ⊗≫ anE.hom ▷ (w₃' ≫ L) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) : w₂ ≫ w₃ ≫ L ⟶ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by
            rw [whisker_exchange]
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u ≫ e ≫ L)) ⊗≫ (y' ≫ P₃ ≫ b₃') ◁ (bcg.hom ▷ L) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (w₂ ≫ w₃ ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (w₂ ◁ et1.hom ⊗≫ ((anE.hom ≫ anE.inv) ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (w₂ ≫ a₀ ≫ w₃' ≫ L) :
            w₂ ≫ w₃ ≫ L ⟶ w₂ ≫ a₀ ≫ w₃' ≫ L) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by
            bicategory
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u ≫ e ≫ L)) ⊗≫ (y' ≫ P₃ ≫ b₃') ◁ (bcg.hom ▷ L) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (w₂ ≫ w₃ ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ ((bH ≫ w₂) ◁ et1.hom ≫ βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by
            rw [Iso.hom_inv_id, id_whiskerRight]; bicategory
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u ≫ e ≫ L)) ⊗≫ (y' ≫ P₃ ≫ b₃') ◁ (bcg.hom ▷ L) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (w₂ ≫ w₃ ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (w₃ ≫ L) ≫ (w₂' ≫ b₀) ◁ et1.hom) ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by
            rw [whisker_exchange]
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u ≫ e ≫ L)) ⊗≫ (y' ≫ P₃ ≫ b₃') ◁ (bcg.hom ▷ L) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (w₂ ≫ w₃ ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (w₃ ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ (et1.hom ≫ et1.inv) ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) := by
            bicategory
      _ = _ := by rw [Iso.hom_inv_id, whiskerLeft_id]; bicategory
  rw [hL, hR]

/-! ### The two sides as chains of their cells, over a bicategory -/

/-- The left side's first factor, `sigmaOpenBot` as the chain of its cells (the prefix cell, the five braiding cells inverted, `Θ`, the two cells of `s4`), over a bicategory `C` with the letters as variables. -/
def closeA_Lσ {A₀ A₁ A₂ A₃ A₄ B₁ B₂ D₁ D₂ E₁ E₂ F₁ F₂ G₁ G₂ : C}
    {l : A₀ ⟶ A₄} {m' : A₄ ⟶ A₁} {m : A₄ ⟶ A₂} {b₀ : A₂ ⟶ A₁} {c : A₁ ⟶ B₁} {c' : A₂ ⟶ B₂} {bC : B₂ ⟶ B₁} {x : B₁ ⟶ D₁} {x' : B₂ ⟶ D₂} {bX : D₂ ⟶ D₁} {y : D₁ ⟶ E₁} {y' : D₂ ⟶ E₂} {bY : E₂ ⟶ E₁} {z : E₁ ⟶ F₁} {z' : E₂ ⟶ F₂} {bZ : F₂ ⟶ F₁} {P : F₁ ⟶ G₁} {P₂ : F₂ ⟶ G₂} {b₃ : G₂ ⟶ G₁} {e : G₁ ⟶ A₃} {e' : G₂ ⟶ A₃} {bII : A₃ ⟶ A₃} {L : A₃ ⟶ A₀}
    (σpre : l ≫ m' ≅ l ≫ m ≫ b₀) (βC : c' ≫ bC ≅ b₀ ≫ c) (βX : x' ≫ bX ≅ bC ≫ x) (βY : y' ≫ bY ≅ bX ≫ y) (βZ : z' ≫ bZ ≅ bY ≫ z) (Θ : bZ ≫ P ≅ P₂ ≫ b₃) (βe : e' ≫ bII ≅ b₃ ≫ e) (s4b : bII ≫ L ≅ L) :
    l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ l ≫ m ≫ c' ≫ x' ≫ y' ≫ z' ≫ P₂ ≫ e' ≫ L :=
  𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ σpre.hom ▷ (c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫
        (l ≫ m) ◁ (βC.inv ▷ (x ≫ y ≫ z ≫ P ≫ e ≫ L)) ⊗≫ (l ≫ m ≫ c') ◁ (βX.inv ▷ (y ≫ z ≫ P ≫ e ≫ L)) ⊗≫
        (l ≫ m ≫ c' ≫ x') ◁ (βY.inv ▷ (z ≫ P ≫ e ≫ L)) ⊗≫ (l ≫ m ≫ c' ≫ x' ≫ y') ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫
        (l ≫ m ≫ c' ≫ x' ≫ y' ≫ z') ◁ (Θ.hom ▷ (e ≫ L)) ⊗≫ (l ≫ m ≫ c' ≫ x' ≫ y' ≫ z' ≫ P₂) ◁ (βe.inv ▷ L) ⊗≫
        (l ≫ m ≫ c' ≫ x' ≫ y' ≫ z' ≫ P₂ ≫ e') ◁ s4b.hom ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ y' ≫ z' ≫ P₂ ≫ e' ≫ L)

/-- The left side's second factor, `omegaTopClose` as `strandShiftSecond` and `topCloseGen` whiskered into the necklace. -/
def closeA_Lω {A₀ A₂ A₃ A₄ B₂ D₂ E₂ F₂ G₂ G₄ H₂ : C}
    {z' : E₂ ⟶ F₂} {P₂ : F₂ ⟶ G₂} {P₃ : E₂ ⟶ G₄} {u' : G₄ ⟶ G₂} {e' : G₂ ⟶ A₃} {w₁' : G₄ ⟶ H₂} {w₂' : H₂ ⟶ A₂} {w₃' : A₂ ⟶ A₃}
    (l : A₀ ⟶ A₄) (m : A₄ ⟶ A₂) (c' : A₂ ⟶ B₂) (x' : B₂ ⟶ D₂) (y' : D₂ ⟶ E₂) (L : A₃ ⟶ A₀) (ss2 : z' ≫ P₂ ≅ P₃ ≫ u') (tcg : u' ≫ e' ≅ w₁' ≫ w₂' ≫ w₃') :
    l ≫ m ≫ c' ≫ x' ≫ y' ≫ z' ≫ P₂ ≫ e' ≫ L ⟶ l ≫ m ≫ c' ≫ x' ≫ (y' ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L :=
  𝟙 (l ≫ m ≫ c' ≫ x' ≫ y' ≫ z' ≫ P₂ ≫ e' ≫ L) ⊗≫ (l ≫ m ≫ c' ≫ x' ≫ y') ◁ (ss2.hom ▷ (e' ≫ L)) ⊗≫
        (l ≫ m ≫ c' ≫ x' ≫ y' ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ (y' ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L)

/-- The right side's first factor, `omegaBotClose` as `strandShiftFirst`, `botCloseGen` and the two cells of `evalTail` whiskered. -/
def closeA_Rclose {A₀ A₁ A₂ A₃ A₄ B₁ D₁ E₁ F₁ G₁ G₃ H₁ H₃ : C}
    {a₀ : A₁ ⟶ A₂} {z : E₁ ⟶ F₁} {P : F₁ ⟶ G₁} {P₄ : E₁ ⟶ G₃} {u : G₃ ⟶ G₁} {e : G₁ ⟶ A₃} {L : A₃ ⟶ A₀} {w₁ : G₃ ⟶ H₁} {w₂ : H₁ ⟶ A₁} {w₃ : A₁ ⟶ A₃} {w₃' : A₂ ⟶ A₃} {aE : H₁ ⟶ H₃} {w₂'' : H₃ ⟶ A₂}
    (l : A₀ ⟶ A₄) (m' : A₄ ⟶ A₁) (c : A₁ ⟶ B₁) (x : B₁ ⟶ D₁) (y : D₁ ⟶ E₁) (ssf : z ≫ P ≅ P₄ ≫ u) (bcg : u ≫ e ≅ w₁ ≫ w₂ ≫ w₃) (et1 : w₃ ≫ L ≅ a₀ ≫ w₃' ≫ L) (anE : w₂ ≫ a₀ ≅ aE ≫ w₂'') :
    l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ l ≫ m' ≫ c ≫ x ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L :=
  𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (l ≫ m' ≫ c ≫ x ≫ y) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫
        (l ≫ m' ≫ c ≫ x ≫ y ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫ (l ≫ m' ≫ c ≫ x ≫ y ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫
        (l ≫ m' ≫ c ≫ x ≫ y ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)

/-- The right side's rebracketing `omegaBotRebracketFront ≫ omegaBotRebracketBack`: `lunitInvUnitSplit`, the two inverted `assocInvNat`, and the (w5) cells as one iso `κ = cyclicShiftThreeFirstIso`. -/
def closeA_Rfb {A₀ A₁ A₂ A₃ A₄ B₁ B₃ D₁ D₃ E₁ G₃ H₁ H₃ : C}
    {l : A₀ ⟶ A₄} {m' : A₄ ⟶ A₁} {m : A₄ ⟶ A₂} {a₀' : A₂ ⟶ A₁} {c : A₁ ⟶ B₁} {c'' : A₂ ⟶ B₃} {aC' : B₃ ⟶ B₁} {x : B₁ ⟶ D₁} {x'' : B₃ ⟶ D₃} {aX' : D₃ ⟶ D₁} {y : D₁ ⟶ E₁} {P₄ : E₁ ⟶ G₃} {w₁ : G₃ ⟶ H₁} {aE : H₁ ⟶ H₃} {T₁ : D₃ ⟶ H₃}
    (w₂'' : H₃ ⟶ A₂) (w₃' : A₂ ⟶ A₃) (L : A₃ ⟶ A₀) (lius : l ≫ m' ≅ l ≫ m ≫ a₀') (ainC : c'' ≫ aC' ≅ a₀' ≫ c) (ainX : x'' ≫ aX' ≅ aC' ≫ x) (κ : aX' ≫ y ≫ P₄ ≫ w₁ ≫ aE ≅ T₁) :
    l ≫ m' ≫ c ≫ x ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L ⟶ l ≫ m ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L :=
  𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ lius.hom ▷ (c ≫ x ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫
        (l ≫ m) ◁ (ainC.inv ▷ (x ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
        (l ≫ m ≫ c'') ◁ (ainX.inv ▷ (y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
        (l ≫ m ≫ c'' ≫ x'') ◁ (κ.hom ▷ (w₂'' ≫ w₃' ≫ L)) ⊗≫ 𝟙 (l ≫ m ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L)

/-- The right side's last factor, `stbs_swapBotIntrinsic` as the chain of its cells: `unitSwapBotPre`, the two halves of each inverted `stbs_botNat`, the five cells of `swapBotBlock` (`κ⁻¹` whole), the three of `unitSwapBotSuf`. -/
def closeA_Rswap {A₀ A₁ A₂ A₃ A₄ B₁ B₂ B₃ D₁ D₂ D₃ E₁ E₂ G₃ G₄ H₁ H₂ H₃ : C}
    {l : A₀ ⟶ A₄} {m : A₄ ⟶ A₂} {b₀ : A₂ ⟶ A₁} {a₀ : A₁ ⟶ A₂} {c : A₁ ⟶ B₁} {c' : A₂ ⟶ B₂} {c'' : A₂ ⟶ B₃} {bC : B₂ ⟶ B₁} {aC : B₁ ⟶ B₃} {x : B₁ ⟶ D₁} {x' : B₂ ⟶ D₂} {x'' : B₃ ⟶ D₃} {bX : D₂ ⟶ D₁} {aX : D₁ ⟶ D₃} {aX' : D₃ ⟶ D₁} {y : D₁ ⟶ E₁} {y' : D₂ ⟶ E₂} {bY : E₂ ⟶ E₁} {P₃ : E₂ ⟶ G₄} {P₄ : E₁ ⟶ G₃} {b₃' : G₄ ⟶ G₃} {bII : A₃ ⟶ A₃} {L : A₃ ⟶ A₀} {w₁ : G₃ ⟶ H₁} {w₁' : G₄ ⟶ H₂} {bH : H₂ ⟶ H₁} {w₂ : H₁ ⟶ A₁} {w₂' : H₂ ⟶ A₂} {w₃ : A₁ ⟶ A₃} {w₃' : A₂ ⟶ A₃} {aE : H₁ ⟶ H₃} {w₂'' : H₃ ⟶ A₂} {T₁ : D₃ ⟶ H₃}
    (uspre : l ≫ m ≅ l ≫ m ≫ b₀ ≫ a₀) (anC : c ≫ aC ≅ a₀ ≫ c'') (βC : c' ≫ bC ≅ b₀ ≫ c) (anX : x ≫ aX ≅ aC ≫ x'') (βX : x' ≫ bX ≅ bC ≫ x) (κ : aX' ≫ y ≫ P₄ ≫ w₁ ≫ aE ≅ T₁) (ηX : 𝟙 D₁ ≅ aX ≫ aX') (βY : y' ≫ bY ≅ bX ≫ y) (Θ' : bY ≫ P₄ ≅ P₃ ≫ b₃') (βψ : w₁' ≫ bH ≅ b₃' ≫ w₁) (anE : w₂ ≫ a₀ ≅ aE ≫ w₂'') (βE : w₂' ≫ b₀ ≅ bH ≫ w₂) (et1 : w₃ ≫ L ≅ a₀ ≫ w₃' ≫ L) (βL : w₃' ≫ bII ≅ b₀ ≫ w₃) (s4b : bII ≫ L ≅ L) :
    l ≫ m ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L ⟶ l ≫ m ≫ c' ≫ x' ≫ (y' ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L :=
  𝟙 (l ≫ m ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ uspre.hom ▷ (c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L) ⊗≫
        (l ≫ m ≫ b₀) ◁ (anC.inv ▷ (x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ (aC ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
        (l ≫ m ≫ c' ≫ bC) ◁ (anX.inv ▷ (T₁ ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫ (l ≫ m ≫ c') ◁ (βX.inv ▷ (aX ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
        (l ≫ m ≫ c' ≫ x' ≫ bX ≫ aX) ◁ (κ.inv ▷ (w₂'' ≫ w₃' ≫ L)) ⊗≫
        (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ (ηX.inv ▷ (y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
        (l ≫ m ≫ c' ≫ x') ◁ (βY.inv ▷ (P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
        (l ≫ m ≫ c' ≫ x' ≫ y') ◁ (Θ'.hom ▷ (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
        (l ≫ m ≫ c' ≫ x' ≫ y' ≫ P₃) ◁ (βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
        (l ≫ m ≫ c' ≫ x' ≫ y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
        (l ≫ m ≫ c' ≫ x' ≫ y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫
        (l ≫ m ≫ c' ≫ x' ≫ y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
        (l ≫ m ≫ c' ≫ x' ≫ y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫
        (l ≫ m ≫ c' ≫ x' ≫ y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ (y' ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L)

/-- **The generic core of the closing half of transport (A)** (`lem_three_block_swaps_transport_bot`, steps S4-S7 over a bicategory `C`,
the letters variables): `σ_open ; omegaTopClose` (left) equals `omegaBotClose ; RebracketFront ; RebracketBack ; T^{bot}` (right), each
written as the `⊗≫`-chain of its whiskered cells in the order of the landed definitions, with `κ = cyclicShiftThreeFirstIso` the
(w5) cells of the rebracketing and their inverse inside `swapBotBlock`. Hypotheses: the strand junction `H1`, the E-level `H2`, the
unit's modification axiom at the C- and the box level `H3C`, `H3X`, the right triangle `H4`, and `unitSwapBotPre` as its three cells `H5`.
Proof: `κ` cancels its inverse after one `whisker_exchange`; the prefix cells pass the E-cells; `stbs_closeA_prefix_core` and
`stbs_closeA_strand_core`. Source: the node (the agent's lemma on Figure `fig:shadow_isomorphism_assoc`,
`literature/iterated_traces-src/iterated_traces.tex` l. 1111). -/
theorem stbs_closeA_core
    {A₀ A₁ A₂ A₃ A₄ B₁ B₂ B₃ D₁ D₂ D₃ E₁ E₂ F₁ F₂ G₁ G₂ G₃ G₄ H₁ H₂ H₃ : C}
    {l : A₀ ⟶ A₄} {m' : A₄ ⟶ A₁} {m : A₄ ⟶ A₂} {b₀ : A₂ ⟶ A₁} {a₀ : A₁ ⟶ A₂} {a₀' : A₂ ⟶ A₁}
    {c : A₁ ⟶ B₁} {c' : A₂ ⟶ B₂} {c'' : A₂ ⟶ B₃} {bC : B₂ ⟶ B₁} {aC : B₁ ⟶ B₃} {aC' : B₃ ⟶ B₁}
    {x : B₁ ⟶ D₁} {x' : B₂ ⟶ D₂} {x'' : B₃ ⟶ D₃} {bX : D₂ ⟶ D₁} {aX : D₁ ⟶ D₃} {aX' : D₃ ⟶ D₁}
    {y : D₁ ⟶ E₁} {y' : D₂ ⟶ E₂} {bY : E₂ ⟶ E₁} {z : E₁ ⟶ F₁} {z' : E₂ ⟶ F₂} {bZ : F₂ ⟶ F₁}
    {P : F₁ ⟶ G₁} {P₂ : F₂ ⟶ G₂} {P₃ : E₂ ⟶ G₄} {P₄ : E₁ ⟶ G₃} {b₃ : G₂ ⟶ G₁} {b₃' : G₄ ⟶ G₃}
    {u : G₃ ⟶ G₁} {u' : G₄ ⟶ G₂} {e : G₁ ⟶ A₃} {e' : G₂ ⟶ A₃} {bII : A₃ ⟶ A₃} {L : A₃ ⟶ A₀}
    {w₁ : G₃ ⟶ H₁} {w₁' : G₄ ⟶ H₂} {bH : H₂ ⟶ H₁} {w₂ : H₁ ⟶ A₁} {w₂' : H₂ ⟶ A₂} {w₃ : A₁ ⟶ A₃} {w₃' : A₂ ⟶ A₃}
    {aE : H₁ ⟶ H₃} {w₂'' : H₃ ⟶ A₂} {T₁ : D₃ ⟶ H₃}
    (σpre : l ≫ m' ≅ l ≫ m ≫ b₀) (lius : l ≫ m' ≅ l ≫ m ≫ a₀') (uspre : l ≫ m ≅ l ≫ m ≫ b₀ ≫ a₀)
    (η₀ : 𝟙 A₁ ≅ a₀ ≫ a₀') (ε₀ : a₀' ≫ a₀ ≅ 𝟙 A₂) (ηC : 𝟙 B₁ ≅ aC ≫ aC') (ηX : 𝟙 D₁ ≅ aX ≫ aX')
    (βC : c' ≫ bC ≅ b₀ ≫ c) (anC : c ≫ aC ≅ a₀ ≫ c'') (ainC : c'' ≫ aC' ≅ a₀' ≫ c)
    (βX : x' ≫ bX ≅ bC ≫ x) (anX : x ≫ aX ≅ aC ≫ x'') (ainX : x'' ≫ aX' ≅ aC' ≫ x)
    (βY : y' ≫ bY ≅ bX ≫ y) (βZ : z' ≫ bZ ≅ bY ≫ z) (Θ : bZ ≫ P ≅ P₂ ≫ b₃) (Θ' : bY ≫ P₄ ≅ P₃ ≫ b₃')
    (βe : e' ≫ bII ≅ b₃ ≫ e) (s4b : bII ≫ L ≅ L) (ss2 : z' ≫ P₂ ≅ P₃ ≫ u') (ssf : z ≫ P ≅ P₄ ≫ u)
    (βu : u' ≫ b₃ ≅ b₃' ≫ u) (tcg : u' ≫ e' ≅ w₁' ≫ w₂' ≫ w₃') (bcg : u ≫ e ≅ w₁ ≫ w₂ ≫ w₃)
    (βψ : w₁' ≫ bH ≅ b₃' ≫ w₁) (βE : w₂' ≫ b₀ ≅ bH ≫ w₂) (βL : w₃' ≫ bII ≅ b₀ ≫ w₃)
    (anE : w₂ ≫ a₀ ≅ aE ≫ w₂'') (et1 : w₃ ≫ L ≅ a₀ ≫ w₃' ≫ L) (κ : aX' ≫ y ≫ P₄ ≫ w₁ ≫ aE ≅ T₁)
    (H1 : z' ◁ Θ.hom ≫ (compNat ss2 βu).hom = (compNat βZ ssf).hom ≫ Θ'.hom ▷ u)
    (H2 : (squarePaste βu βe).inv ≫ tcg.hom ▷ bII =
      b₃' ◁ bcg.hom ≫ (squarePaste βψ (squarePaste βE βL)).inv)
    (H3C : c ◁ ηC.hom ≫ (compNat anC ainC).hom = (idNat c).hom ≫ η₀.hom ▷ c)
    (H3X : x ◁ ηX.hom ≫ (compNat anX ainX).hom = (idNat x).hom ≫ ηC.hom ▷ x)
    (H4 : a₀' ◁ η₀.hom ⊗≫ ε₀.hom ▷ a₀' = (ρ_ a₀').hom ≫ (λ_ a₀').inv)
    (H5 : uspre.hom = 𝟙 _ ⊗≫ (l ≫ m) ◁ ε₀.inv ⊗≫ lius.inv ▷ a₀ ⊗≫ σpre.hom ▷ a₀ ⊗≫ 𝟙 _) :
    closeA_Lσ σpre βC βX βY βZ Θ βe s4b ≫ closeA_Lω l m c' x' y' L ss2 tcg =
      closeA_Rclose l m' c x y ssf bcg et1 anE ≫ closeA_Rfb w₂'' w₃' L lius ainC ainX κ ≫ closeA_Rswap uspre anC βC anX βX κ ηX βY Θ' βψ anE βE et1 βL s4b := by
  have hG1 : (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (ainC.inv ▷ x) ⊗≫ (l ≫ m ≫ c'') ◁ ainX.inv ⊗≫
          uspre.hom ▷ (c'' ≫ x'' ≫ aX') ⊗≫ (l ≫ m ≫ b₀) ◁ (anC.inv ▷ (x'' ≫ aX')) ⊗≫
          (l ≫ m) ◁ (βC.inv ▷ (aC ≫ x'' ≫ aX')) ⊗≫ (l ≫ m ≫ c' ≫ bC) ◁ (anX.inv ▷ aX') ⊗≫
          (l ≫ m ≫ c') ◁ (βX.inv ▷ (aX ≫ aX')) ⊗≫ (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ ηX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m ≫ c' ≫ x' ≫ bX) = (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ x) ⊗≫ (l ≫ m ≫ c') ◁ βX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m ≫ c' ≫ x' ≫ bX) :=
    stbs_closeA_prefix_core σpre lius uspre η₀ ε₀ ηC ηX βC anC ainC βX anX ainX H4 H5 H3C H3X
  have hG2 : (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫ (y' ≫ z') ◁ (Θ.hom ▷ (e ≫ L)) ⊗≫
          (y' ≫ z' ≫ P₂) ◁ (βe.inv ▷ L) ⊗≫ (y' ≫ z' ≫ P₂ ≫ e') ◁ s4b.hom ⊗≫ y' ◁ (ss2.hom ▷ (e' ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) : bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) = (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (bX ≫ y) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫ (bX ≫ y ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫
          (bX ≫ y ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (bX ≫ y ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫
          βY.inv ▷ (P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) : bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) :=
    stbs_closeA_strand_core βY βZ Θ Θ' βe s4b ss2 ssf βu tcg bcg βψ βE βL anE et1 H1 H2
  have hL : closeA_Lσ σpre βC βX βY βZ Θ βe s4b ≫ closeA_Lω l m c' x' y' L ss2 tcg =
      𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ x) ⊗≫ (l ≫ m ≫ c') ◁ βX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m ≫ c' ≫ x' ≫ bX) ▷ (y ≫ z ≫ P ≫ e ≫ L) ⊗≫
        (l ≫ m ≫ c' ≫ x') ◁ (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (bX ≫ y) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫ (bX ≫ y ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫
          (bX ≫ y ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (bX ≫ y ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫
          βY.inv ▷ (P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) : bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ (y' ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) := by
    unfold closeA_Lσ closeA_Lω; rw [← hG2]; bicategory
  have hR : closeA_Rclose l m' c x y ssf bcg et1 anE ≫ closeA_Rfb w₂'' w₃' L lius ainC ainX κ ≫ closeA_Rswap uspre anC βC anX βX κ ηX βY Θ' βψ anE βE et1 βL s4b =
      𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ x) ⊗≫ (l ≫ m ≫ c') ◁ βX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m ≫ c' ≫ x' ≫ bX) ▷ (y ≫ z ≫ P ≫ e ≫ L) ⊗≫
        (l ≫ m ≫ c' ≫ x') ◁ (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (bX ≫ y) ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫ (bX ≫ y ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫
          (bX ≫ y ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (bX ≫ y ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫
          βY.inv ▷ (P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) : bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ (y' ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) := by
    unfold closeA_Rclose closeA_Rfb closeA_Rswap
    calc _ = 𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (l ≫ m' ≫ c ≫ x) ◁ (𝟙 (y ≫ z ≫ P ≫ e ≫ L) ⊗≫ y ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫ (y ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫ (y ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : y ≫ z ≫ P ≫ e ≫ L ⟶ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (ainC.inv ▷ x) ⊗≫ (l ≫ m ≫ c'') ◁ ainX.inv ⊗≫ 𝟙 (l ≫ m ≫ c'' ≫ x'' ≫ aX') : l ≫ m' ≫ c ≫ x ⟶ l ≫ m ≫ c'' ≫ x'' ≫ aX') ▷ (y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫
          ((l ≫ m ≫ c'' ≫ x'') ◁ (κ.hom ▷ (w₂'' ≫ w₃' ≫ L)) ≫ (𝟙 (l ≫ m ≫ c'' ≫ x'') ⊗≫ uspre.hom ▷ (c'' ≫ x'') ⊗≫ (l ≫ m ≫ b₀) ◁ (anC.inv ▷ x'') ⊗≫ (l ≫ m) ◁ (βC.inv ▷ (aC ≫ x'')) ⊗≫ (l ≫ m ≫ c' ≫ bC) ◁ anX.inv ⊗≫ (l ≫ m ≫ c') ◁ (βX.inv ▷ aX) ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX ≫ aX) : l ≫ m ≫ c'' ≫ x'' ⟶ l ≫ m ≫ c' ≫ x' ≫ bX ≫ aX) ▷ (T₁ ≫ (w₂'' ≫ w₃' ≫ L))) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX ≫ aX) ◁ (κ.inv ▷ (w₂'' ≫ w₃' ≫ L)) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ (ηX.inv ▷ (y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (l ≫ m ≫ c' ≫ x') ◁ (𝟙 (bX ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ βY.inv ▷ (P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) : bX ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L ⟶ y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ (y' ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) := by bicategory
      _ = 𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (l ≫ m' ≫ c ≫ x) ◁ (𝟙 (y ≫ z ≫ P ≫ e ≫ L) ⊗≫ y ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫ (y ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫ (y ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : y ≫ z ≫ P ≫ e ≫ L ⟶ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (ainC.inv ▷ x) ⊗≫ (l ≫ m ≫ c'') ◁ ainX.inv ⊗≫ 𝟙 (l ≫ m ≫ c'' ≫ x'' ≫ aX') : l ≫ m' ≫ c ≫ x ⟶ l ≫ m ≫ c'' ≫ x'' ≫ aX') ▷ (y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫
          ((𝟙 (l ≫ m ≫ c'' ≫ x'') ⊗≫ uspre.hom ▷ (c'' ≫ x'') ⊗≫ (l ≫ m ≫ b₀) ◁ (anC.inv ▷ x'') ⊗≫ (l ≫ m) ◁ (βC.inv ▷ (aC ≫ x'')) ⊗≫ (l ≫ m ≫ c' ≫ bC) ◁ anX.inv ⊗≫ (l ≫ m ≫ c') ◁ (βX.inv ▷ aX) ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX ≫ aX) : l ≫ m ≫ c'' ≫ x'' ⟶ l ≫ m ≫ c' ≫ x' ≫ bX ≫ aX) ▷ ((aX' ≫ y ≫ P₄ ≫ w₁ ≫ aE) ≫ (w₂'' ≫ w₃' ≫ L)) ≫ (l ≫ m ≫ c' ≫ x' ≫ bX ≫ aX) ◁ (κ.hom ▷ (w₂'' ≫ w₃' ≫ L))) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX ≫ aX) ◁ (κ.inv ▷ (w₂'' ≫ w₃' ≫ L)) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ (ηX.inv ▷ (y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (l ≫ m ≫ c' ≫ x') ◁ (𝟙 (bX ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ βY.inv ▷ (P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) : bX ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L ⟶ y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ (y' ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) := by rw [whisker_exchange]
      _ = 𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (l ≫ m' ≫ c ≫ x) ◁ (𝟙 (y ≫ z ≫ P ≫ e ≫ L) ⊗≫ y ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫ (y ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫ (y ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : y ≫ z ≫ P ≫ e ≫ L ⟶ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (ainC.inv ▷ x) ⊗≫ (l ≫ m ≫ c'') ◁ ainX.inv ⊗≫ 𝟙 (l ≫ m ≫ c'' ≫ x'' ≫ aX') : l ≫ m' ≫ c ≫ x ⟶ l ≫ m ≫ c'' ≫ x'' ≫ aX') ▷ (y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫
          (𝟙 (l ≫ m ≫ c'' ≫ x'') ⊗≫ uspre.hom ▷ (c'' ≫ x'') ⊗≫ (l ≫ m ≫ b₀) ◁ (anC.inv ▷ x'') ⊗≫ (l ≫ m) ◁ (βC.inv ▷ (aC ≫ x'')) ⊗≫ (l ≫ m ≫ c' ≫ bC) ◁ anX.inv ⊗≫ (l ≫ m ≫ c') ◁ (βX.inv ▷ aX) ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX ≫ aX) : l ≫ m ≫ c'' ≫ x'' ⟶ l ≫ m ≫ c' ≫ x' ≫ bX ≫ aX) ▷ ((aX' ≫ y ≫ P₄ ≫ w₁ ≫ aE) ≫ (w₂'' ≫ w₃' ≫ L)) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX ≫ aX) ◁ ((κ.hom ≫ κ.inv) ▷ (w₂'' ≫ w₃' ≫ L)) ⊗≫
          (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ (ηX.inv ▷ (y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (l ≫ m ≫ c' ≫ x') ◁ (𝟙 (bX ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ βY.inv ▷ (P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) : bX ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L ⟶ y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ (y' ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) := by bicategory
      _ = 𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ ((l ≫ m' ≫ c ≫ x) ◁ (𝟙 (y ≫ z ≫ P ≫ e ≫ L) ⊗≫ y ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫ (y ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫ (y ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : y ≫ z ≫ P ≫ e ≫ L ⟶ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ≫ (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ lius.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (ainC.inv ▷ x) ⊗≫ (l ≫ m ≫ c'') ◁ ainX.inv ⊗≫
          uspre.hom ▷ (c'' ≫ x'' ≫ aX') ⊗≫ (l ≫ m ≫ b₀) ◁ (anC.inv ▷ (x'' ≫ aX')) ⊗≫
          (l ≫ m) ◁ (βC.inv ▷ (aC ≫ x'' ≫ aX')) ⊗≫ (l ≫ m ≫ c' ≫ bC) ◁ (anX.inv ▷ aX') ⊗≫
          (l ≫ m ≫ c') ◁ (βX.inv ▷ (aX ≫ aX')) ⊗≫ (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ ηX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m ≫ c' ≫ x' ≫ bX) ▷ (y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (l ≫ m ≫ c' ≫ x') ◁ (𝟙 (bX ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ βY.inv ▷ (P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) : bX ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L ⟶ y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ (y' ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) := by
            rw [Iso.hom_inv_id, id_whiskerRight]; bicategory
      _ = 𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ ((𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ x) ⊗≫ (l ≫ m ≫ c') ◁ βX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m ≫ c' ≫ x' ≫ bX) ▷ (y ≫ z ≫ P ≫ e ≫ L) ≫ (l ≫ m ≫ c' ≫ x' ≫ bX) ◁ (𝟙 (y ≫ z ≫ P ≫ e ≫ L) ⊗≫ y ◁ (ssf.hom ▷ (e ≫ L)) ⊗≫ (y ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫ (y ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : y ≫ z ≫ P ≫ e ≫ L ⟶ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (l ≫ m ≫ c' ≫ x') ◁ (𝟙 (bX ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ βY.inv ▷ (P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₃) ◁ (βψ.inv ▷ (aE ≫ w₂'' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ bH) ◁ (anE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₃ ≫ w₁') ◁ (βE.inv ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ b₀) ◁ et1.inv ⊗≫
          (y' ≫ P₃ ≫ w₁' ≫ w₂') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) : bX ≫ y ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L ⟶ y' ≫ P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ (y' ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) := by rw [hG1, whisker_exchange]
      _ = _ := by bicategory
  rw [hL, hR]

end ClosingCore
end Cattrace.ShadowDatum
