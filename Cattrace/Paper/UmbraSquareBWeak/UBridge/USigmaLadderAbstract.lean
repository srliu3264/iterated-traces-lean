import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The ladder of the swap square (A-σ), abstractly: four squares pasted along a sliding crossing, in an arbitrary bicategory

Three theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G4 hand UD,
2026-12-02). One letter per 1-cell and per 2-cell. The declarations stand in the namespace `Cattrace.USigmaAbstract`; their one
application is `Cattrace.Paper.UmbraSquareBWeak.UBridge.USigmaSquare`, which assembles (A-σ), the square that compares the mirror
swap with the lower swap at the braided events.

## The letters

Two words `U0 ⊙ U1 ⊙ U2 ⊙ U3` (upper) and `L0 ⊙ L1 ⊙ L2 ⊙ L3` (lower), and their primed versions. A crossing slides through the upper
word by `S1 : U0 ≅ U0' ⊙ b1`, `S2 : b1 ⊙ U1 ≅ U1' ⊙ b2`, `S3 : b2 ⊙ U2 ≅ U2' ⊙ b5`, `S4 : b5 ⊙ U3 ≅ U3'`, and through the lower word by
`T1 : L0 ≅ L0' ⊙ b6`, `T2 : b6 ⊙ L1 ≅ L1' ⊙ b3`, `T3 : b3 ⊙ L2 ≅ L2' ⊙ b4`, `T4 : b4 ⊙ L3 ≅ L3'`. The bridge from the upper word to the
lower word is made of segment cells joined by the connecting 1-cells `d1`, `d2`, `d3`: `v0 : U0 ⊙ d1 ⟹ L0`, `v1 : U1 ⊙ d2 ⟹ d1 ⊙ L1`,
`v2 : U2 ⟹ d2 ⊙ L2 ⊙ d3`, `v3 : d3 ⊙ U3 ⟹ L3`, and primed cells `v0'`–`v3'` for the primed words; the crossing passes the connecting
1-cells by `m1 : d1' ⊙ b6 ≅ b1 ⊙ d1`, `m2 : d2' ⊙ b3 ≅ b2 ⊙ d2`, `m3 : d3' ⊙ b5 ≅ b4 ⊙ d3`.

## The theorems

* `sigma_ladder`: given the four squares `Sq0`–`Sq3`, one per segment (each says: the slide above and then the primed segment cell is
  the segment cell and then the slide below, with the `m` cells between), the slide `S1`, `S2`, `S3`, `S4` through the upper word
  followed by the primed bridge `v2'`, `v1'`, `v0'`, `v3'` is the bridge `v2`, `v1`, `v0`, `v3` followed by the slide `T1`, `T2`, `T3`,
  `T4` through the lower word — 2-cells `U0 ⊙ U1 ⊙ U2 ⊙ U3 ⟹ L0' ⊙ L1' ⊙ L2' ⊙ L3'`. Seven interchanges.
* `sigma_ladder_units`: the same with the head and tail cells split as `v0 = w0 ; y0`, `v3 = w3 ; y3` (and primed) and written in
  the order `v2, v1, w0, w3, y0, y3` — in the application the order of the necklace bridge: the merges first, the unit cells last.
  From `sigma_ladder` and two more interchanges.
* `sq2_of_viaLower`: the square `Sq2` from a hypothesis `hΘ` that writes the upper slide `S3` as `v2` behind `b2`, `m2⁻¹`, `T3`, `m3⁻¹`
  and a last factor `π'⁻¹` before `b5` — the shape of the landed `thetaMirrorViaLower`
  (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic`); the factor `π'⁻¹` cancels against the bridge cell `π'` of the
  primed word. No interchange.

**Source.** No document states them; they are the bookkeeping of the assembly of (A-σ), separated from the monoidal bicategory so
that each step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.USigmaAbstract

/-- **The ladder.** -/
theorem sigma_ladder {C : Type u} [Bicategory.{w, v} C] {z q₀ q₁ q₂ q₃ q₄ q₅ q₆ q₇ p₁ p₈ t₀ t₁ z' : C}
    {U0 : z ⟶ q₁} {U0' : z ⟶ q₀} {b1 : q₀ ⟶ q₁} {U1 : q₁ ⟶ q₂} {U1' : q₀ ⟶ q₄} {b2 : q₄ ⟶ q₂} {U2 : q₂ ⟶ p₁}
    {U2' : q₄ ⟶ p₈} {b5 : p₈ ⟶ p₁} {U3 : p₁ ⟶ z'} {U3' : p₈ ⟶ z'}
    {L0 : z ⟶ q₇} {L0' : z ⟶ q₆} {b6 : q₆ ⟶ q₇} {L1 : q₇ ⟶ q₃} {L1' : q₆ ⟶ q₅} {b3 : q₅ ⟶ q₃} {L2 : q₃ ⟶ t₀}
    {L2' : q₅ ⟶ t₁} {b4 : t₁ ⟶ t₀} {L3 : t₀ ⟶ z'} {L3' : t₁ ⟶ z'}
    {d1 : q₁ ⟶ q₇} {d1' : q₀ ⟶ q₆} {d2 : q₂ ⟶ q₃} {d2' : q₄ ⟶ q₅} {d3 : t₀ ⟶ p₁} {d3' : t₁ ⟶ p₈}
    (S1 : U0 ≅ U0' ≫ b1) (S2 : b1 ≫ U1 ≅ U1' ≫ b2) (S3 : b2 ≫ U2 ≅ U2' ≫ b5) (S4 : b5 ≫ U3 ≅ U3')
    (T1 : L0 ≅ L0' ≫ b6) (T2 : b6 ≫ L1 ≅ L1' ≫ b3) (T3 : b3 ≫ L2 ≅ L2' ≫ b4) (T4 : b4 ≫ L3 ≅ L3')
    (m1 : d1' ≫ b6 ≅ b1 ≫ d1) (m2 : d2' ≫ b3 ≅ b2 ≫ d2) (m3 : d3' ≫ b5 ≅ b4 ≫ d3)
    (v0 : U0 ≫ d1 ⟶ L0) (v1 : U1 ≫ d2 ⟶ d1 ≫ L1) (v2 : U2 ⟶ d2 ≫ L2 ≫ d3) (v3 : d3 ≫ U3 ⟶ L3)
    (v0' : U0' ≫ d1' ⟶ L0') (v1' : U1' ≫ d2' ⟶ d1' ≫ L1') (v2' : U2' ⟶ d2' ≫ L2' ≫ d3') (v3' : d3' ≫ U3' ⟶ L3')
    (Sq0 : 𝟙 (U0 ≫ d1) ⊗≫ S1.hom ▷ d1 ⊗≫ U0' ◁ m1.inv ⊗≫ v0' ▷ b6 ⊗≫ 𝟙 (L0' ≫ b6) = v0 ≫ T1.hom)
    (Sq1 : 𝟙 (b1 ≫ U1 ≫ d2) ⊗≫ S2.hom ▷ d2 ⊗≫ U1' ◁ m2.inv ⊗≫ v1' ▷ b3 ⊗≫ 𝟙 (d1' ≫ L1' ≫ b3) =
      𝟙 (b1 ≫ U1 ≫ d2) ⊗≫ b1 ◁ v1 ⊗≫ m1.inv ▷ L1 ⊗≫ d1' ◁ T2.hom ⊗≫ 𝟙 (d1' ≫ L1' ≫ b3))
    (Sq2 : 𝟙 (b2 ≫ U2) ⊗≫ S3.hom ⊗≫ v2' ▷ b5 ⊗≫ 𝟙 (d2' ≫ L2' ≫ d3' ≫ b5) =
      𝟙 (b2 ≫ U2) ⊗≫ b2 ◁ v2 ⊗≫ m2.inv ▷ (L2 ≫ d3) ⊗≫ d2' ◁ (T3.hom ▷ d3) ⊗≫ (d2' ≫ L2') ◁ m3.inv ⊗≫
        𝟙 (d2' ≫ L2' ≫ d3' ≫ b5))
    (Sq3 : 𝟙 (b4 ≫ d3 ≫ U3) ⊗≫ m3.inv ▷ U3 ⊗≫ d3' ◁ S4.hom ⊗≫ v3' ⊗≫ 𝟙 L3' =
      𝟙 (b4 ≫ d3 ≫ U3) ⊗≫ b4 ◁ v3 ⊗≫ T4.hom ⊗≫ 𝟙 L3') :
    𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ S1.hom ▷ (U1 ≫ U2 ≫ U3) ⊗≫ U0' ◁ (S2.hom ▷ (U2 ≫ U3)) ⊗≫
        (U0' ≫ U1') ◁ (S3.hom ▷ U3) ⊗≫ (U0' ≫ U1' ≫ U2') ◁ S4.hom ⊗≫ (U0' ≫ U1') ◁ (v2' ▷ U3') ⊗≫
        U0' ◁ (v1' ▷ (L2' ≫ d3' ≫ U3')) ⊗≫ v0' ▷ (L1' ≫ L2' ≫ d3' ≫ U3') ⊗≫ (L0' ≫ L1' ≫ L2') ◁ v3' ⊗≫
        𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') =
      𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ (U0 ≫ U1) ◁ (v2 ▷ U3) ⊗≫ U0 ◁ (v1 ▷ (L2 ≫ d3 ≫ U3)) ⊗≫
        v0 ▷ (L1 ≫ L2 ≫ d3 ≫ U3) ⊗≫ (L0 ≫ L1 ≫ L2) ◁ v3 ⊗≫ T1.hom ▷ (L1 ≫ L2 ≫ L3) ⊗≫
        L0' ◁ (T2.hom ▷ (L2 ≫ L3)) ⊗≫ (L0' ≫ L1') ◁ (T3.hom ▷ L3) ⊗≫ (L0' ≫ L1' ≫ L2') ◁ T4.hom ⊗≫
        𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
  obtain ⟨S12, hS12⟩ : ∃ S12 : U0 ≫ U1 ⟶ U0' ≫ U1' ≫ b2,
      S12 = 𝟙 _ ⊗≫ S1.hom ▷ U1 ⊗≫ U0' ◁ S2.hom ⊗≫ 𝟙 (U0' ≫ U1' ≫ b2) := ⟨_, rfl⟩
  obtain ⟨P01', hP01'⟩ : ∃ P01' : U0' ≫ U1' ≫ d2' ⟶ L0' ≫ L1',
      P01' = 𝟙 _ ⊗≫ U0' ◁ v1' ⊗≫ v0' ▷ L1' ⊗≫ 𝟙 (L0' ≫ L1') := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : b3 ≫ L2 ≫ d3 ≫ U3 ⟶ L2' ≫ L3',
      Q = 𝟙 _ ⊗≫ T3.hom ▷ (d3 ≫ U3) ⊗≫ L2' ◁ (b4 ◁ v3) ⊗≫ L2' ◁ T4.hom ⊗≫ 𝟙 (L2' ≫ L3') := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q2 : b6 ≫ L1 ≫ L2 ≫ d3 ≫ U3 ⟶ L1' ≫ L2' ≫ L3',
      Q2 = 𝟙 _ ⊗≫ T2.hom ▷ (L2 ≫ d3 ≫ U3) ⊗≫ L1' ◁ Q ⊗≫ 𝟙 (L1' ≫ L2' ≫ L3') := ⟨_, rfl⟩
  obtain ⟨T123, hT123⟩ : ∃ T123 : L0 ≫ L1 ≫ L2 ⟶ L0' ≫ L1' ≫ L2' ≫ b4,
      T123 = 𝟙 _ ⊗≫ T1.hom ▷ (L1 ≫ L2) ⊗≫ L0' ◁ (T2.hom ▷ L2) ⊗≫ (L0' ≫ L1') ◁ T3.hom ⊗≫
        𝟙 (L0' ≫ L1' ≫ L2' ≫ b4) := ⟨_, rfl⟩
  calc _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ S12 ▷ (U2 ≫ U3) ⊗≫ (U0' ≫ U1') ◁ (S3.hom ▷ U3) ⊗≫
        (U0' ≫ U1') ◁ (U2' ◁ S4.hom ≫ v2' ▷ U3') ⊗≫ P01' ▷ (L2' ≫ d3' ≫ U3') ⊗≫ (L0' ≫ L1' ≫ L2') ◁ v3' ⊗≫
        𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        rw [hS12, hP01']
        bicategory
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ S12 ▷ (U2 ≫ U3) ⊗≫ (U0' ≫ U1') ◁ (S3.hom ▷ U3) ⊗≫
        (U0' ≫ U1') ◁ (v2' ▷ (b5 ≫ U3) ≫ (d2' ≫ L2' ≫ d3') ◁ S4.hom) ⊗≫ P01' ▷ (L2' ≫ d3' ≫ U3') ⊗≫
        (L0' ≫ L1' ≫ L2') ◁ v3' ⊗≫ 𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        rw [whisker_exchange]
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ S12 ▷ (U2 ≫ U3) ⊗≫
        (U0' ≫ U1') ◁ ((𝟙 (b2 ≫ U2) ⊗≫ S3.hom ⊗≫ v2' ▷ b5 ⊗≫ 𝟙 (d2' ≫ L2' ≫ d3' ≫ b5)) ▷ U3) ⊗≫
        (U0' ≫ U1' ≫ d2' ≫ L2' ≫ d3') ◁ S4.hom ⊗≫
        (P01' ▷ (L2' ≫ d3' ≫ U3') ≫ (L0' ≫ L1') ◁ (L2' ◁ v3')) ⊗≫ 𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        bicategory
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ S12 ▷ (U2 ≫ U3) ⊗≫
        (U0' ≫ U1') ◁ ((𝟙 (b2 ≫ U2) ⊗≫ b2 ◁ v2 ⊗≫ m2.inv ▷ (L2 ≫ d3) ⊗≫ d2' ◁ (T3.hom ▷ d3) ⊗≫
          (d2' ≫ L2') ◁ m3.inv ⊗≫ 𝟙 (d2' ≫ L2' ≫ d3' ≫ b5)) ▷ U3) ⊗≫
        (U0' ≫ U1' ≫ d2' ≫ L2' ≫ d3') ◁ S4.hom ⊗≫
        ((U0' ≫ U1' ≫ d2') ◁ (L2' ◁ v3') ≫ P01' ▷ (L2' ≫ L3')) ⊗≫ 𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        rw [Sq2, ← whisker_exchange P01' (L2' ◁ v3')]
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ (S12 ▷ (U2 ≫ U3) ≫ (U0' ≫ U1' ≫ b2) ◁ (v2 ▷ U3)) ⊗≫
        (U0' ≫ U1') ◁ (m2.inv ▷ (L2 ≫ d3 ≫ U3)) ⊗≫ (U0' ≫ U1' ≫ d2') ◁ (T3.hom ▷ (d3 ≫ U3)) ⊗≫
        (U0' ≫ U1' ≫ d2' ≫ L2') ◁ (𝟙 (b4 ≫ d3 ≫ U3) ⊗≫ m3.inv ▷ U3 ⊗≫ d3' ◁ S4.hom ⊗≫ v3' ⊗≫ 𝟙 L3') ⊗≫
        P01' ▷ (L2' ≫ L3') ⊗≫ 𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        bicategory
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ ((U0 ≫ U1) ◁ (v2 ▷ U3) ≫ S12 ▷ ((d2 ≫ L2 ≫ d3) ≫ U3)) ⊗≫
        (U0' ≫ U1') ◁ (m2.inv ▷ (L2 ≫ d3 ≫ U3)) ⊗≫ (U0' ≫ U1' ≫ d2') ◁ (T3.hom ▷ (d3 ≫ U3)) ⊗≫
        (U0' ≫ U1' ≫ d2' ≫ L2') ◁ (𝟙 (b4 ≫ d3 ≫ U3) ⊗≫ b4 ◁ v3 ⊗≫ T4.hom ⊗≫ 𝟙 L3') ⊗≫
        P01' ▷ (L2' ≫ L3') ⊗≫ 𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        rw [Sq3, ← whisker_exchange S12 (v2 ▷ U3)]
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ (U0 ≫ U1) ◁ (v2 ▷ U3) ⊗≫ S1.hom ▷ (U1 ≫ d2 ≫ L2 ≫ d3 ≫ U3) ⊗≫
        U0' ◁ (S2.hom ▷ (d2 ≫ L2 ≫ d3 ≫ U3)) ⊗≫ (U0' ≫ U1') ◁ (m2.inv ▷ (L2 ≫ d3 ≫ U3)) ⊗≫
        U0' ◁ ((U1' ≫ d2') ◁ Q ≫ v1' ▷ (L2' ≫ L3')) ⊗≫ v0' ▷ (L1' ≫ L2' ≫ L3') ⊗≫
        𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        rw [hS12, hP01', hQ]
        bicategory
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ (U0 ≫ U1) ◁ (v2 ▷ U3) ⊗≫ S1.hom ▷ (U1 ≫ d2 ≫ L2 ≫ d3 ≫ U3) ⊗≫
        U0' ◁ (S2.hom ▷ (d2 ≫ L2 ≫ d3 ≫ U3)) ⊗≫ (U0' ≫ U1') ◁ (m2.inv ▷ (L2 ≫ d3 ≫ U3)) ⊗≫
        U0' ◁ (v1' ▷ (b3 ≫ L2 ≫ d3 ≫ U3) ≫ (d1' ≫ L1') ◁ Q) ⊗≫ v0' ▷ (L1' ≫ L2' ≫ L3') ⊗≫
        𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        rw [whisker_exchange]
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ (U0 ≫ U1) ◁ (v2 ▷ U3) ⊗≫ S1.hom ▷ (U1 ≫ d2 ≫ L2 ≫ d3 ≫ U3) ⊗≫
        U0' ◁ ((𝟙 (b1 ≫ U1 ≫ d2) ⊗≫ S2.hom ▷ d2 ⊗≫ U1' ◁ m2.inv ⊗≫ v1' ▷ b3 ⊗≫ 𝟙 (d1' ≫ L1' ≫ b3)) ▷
          (L2 ≫ d3 ≫ U3)) ⊗≫
        (U0' ≫ d1' ≫ L1') ◁ Q ⊗≫ v0' ▷ (L1' ≫ L2' ≫ L3') ⊗≫ 𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        bicategory
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ (U0 ≫ U1) ◁ (v2 ▷ U3) ⊗≫
        (S1.hom ▷ ((U1 ≫ d2) ≫ L2 ≫ d3 ≫ U3) ≫ (U0' ≫ b1) ◁ (v1 ▷ (L2 ≫ d3 ≫ U3))) ⊗≫
        U0' ◁ (m1.inv ▷ (L1 ≫ L2 ≫ d3 ≫ U3)) ⊗≫ ((U0' ≫ d1') ◁ Q2 ≫ v0' ▷ (L1' ≫ L2' ≫ L3')) ⊗≫
        𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        rw [Sq1, hQ2]
        bicategory
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ (U0 ≫ U1) ◁ (v2 ▷ U3) ⊗≫
        (U0 ◁ (v1 ▷ (L2 ≫ d3 ≫ U3)) ≫ S1.hom ▷ ((d1 ≫ L1) ≫ L2 ≫ d3 ≫ U3)) ⊗≫
        U0' ◁ (m1.inv ▷ (L1 ≫ L2 ≫ d3 ≫ U3)) ⊗≫ (v0' ▷ (b6 ≫ L1 ≫ L2 ≫ d3 ≫ U3) ≫ L0' ◁ Q2) ⊗≫
        𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        rw [← whisker_exchange S1.hom (v1 ▷ (L2 ≫ d3 ≫ U3)), whisker_exchange v0' Q2]
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ (U0 ≫ U1) ◁ (v2 ▷ U3) ⊗≫ U0 ◁ (v1 ▷ (L2 ≫ d3 ≫ U3)) ⊗≫
        (𝟙 (U0 ≫ d1) ⊗≫ S1.hom ▷ d1 ⊗≫ U0' ◁ m1.inv ⊗≫ v0' ▷ b6 ⊗≫ 𝟙 (L0' ≫ b6)) ▷ (L1 ≫ L2 ≫ d3 ≫ U3) ⊗≫
        L0' ◁ Q2 ⊗≫ 𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        bicategory
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ (U0 ≫ U1) ◁ (v2 ▷ U3) ⊗≫ U0 ◁ (v1 ▷ (L2 ≫ d3 ≫ U3)) ⊗≫
        v0 ▷ (L1 ≫ L2 ≫ d3 ≫ U3) ⊗≫ (T123 ▷ (d3 ≫ U3) ≫ (L0' ≫ L1' ≫ L2' ≫ b4) ◁ v3) ⊗≫
        (L0' ≫ L1' ≫ L2') ◁ T4.hom ⊗≫ 𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        rw [Sq0, hQ2, hQ, hT123]
        simp only [comp_whiskerRight]
        bicategory
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ (U0 ≫ U1) ◁ (v2 ▷ U3) ⊗≫ U0 ◁ (v1 ▷ (L2 ≫ d3 ≫ U3)) ⊗≫
        v0 ▷ (L1 ≫ L2 ≫ d3 ≫ U3) ⊗≫ ((L0 ≫ L1 ≫ L2) ◁ v3 ≫ T123 ▷ L3) ⊗≫
        (L0' ≫ L1' ≫ L2') ◁ T4.hom ⊗≫ 𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        rw [← whisker_exchange]
    _ = _ := by
        rw [hT123]
        bicategory

/-- **The ladder, with the unit cells last**: `v0 = w0 ; y0`, `v3 = w3 ; y3`, written in the order `…, w0, w3, y0, y3`. -/
theorem sigma_ladder_units {C : Type u} [Bicategory.{w, v} C] {z q₀ q₁ q₂ q₃ q₄ q₅ q₆ q₇ p₁ p₈ t₀ t₁ z' : C}
    {U0 : z ⟶ q₁} {U0' : z ⟶ q₀} {b1 : q₀ ⟶ q₁} {U1 : q₁ ⟶ q₂} {U1' : q₀ ⟶ q₄} {b2 : q₄ ⟶ q₂} {U2 : q₂ ⟶ p₁}
    {U2' : q₄ ⟶ p₈} {b5 : p₈ ⟶ p₁} {U3 : p₁ ⟶ z'} {U3' : p₈ ⟶ z'}
    {M0 L0 : z ⟶ q₇} {M0' L0' : z ⟶ q₆} {b6 : q₆ ⟶ q₇} {L1 : q₇ ⟶ q₃} {L1' : q₆ ⟶ q₅} {b3 : q₅ ⟶ q₃} {L2 : q₃ ⟶ t₀}
    {L2' : q₅ ⟶ t₁} {b4 : t₁ ⟶ t₀} {M3 L3 : t₀ ⟶ z'} {M3' L3' : t₁ ⟶ z'}
    {d1 : q₁ ⟶ q₇} {d1' : q₀ ⟶ q₆} {d2 : q₂ ⟶ q₃} {d2' : q₄ ⟶ q₅} {d3 : t₀ ⟶ p₁} {d3' : t₁ ⟶ p₈}
    (S1 : U0 ≅ U0' ≫ b1) (S2 : b1 ≫ U1 ≅ U1' ≫ b2) (S3 : b2 ≫ U2 ≅ U2' ≫ b5) (S4 : b5 ≫ U3 ≅ U3')
    (T1 : L0 ≅ L0' ≫ b6) (T2 : b6 ≫ L1 ≅ L1' ≫ b3) (T3 : b3 ≫ L2 ≅ L2' ≫ b4) (T4 : b4 ≫ L3 ≅ L3')
    (m1 : d1' ≫ b6 ≅ b1 ≫ d1) (m2 : d2' ≫ b3 ≅ b2 ≫ d2) (m3 : d3' ≫ b5 ≅ b4 ≫ d3)
    (w0 : U0 ≫ d1 ⟶ M0) (y0 : M0 ⟶ L0) (v1 : U1 ≫ d2 ⟶ d1 ≫ L1) (v2 : U2 ⟶ d2 ≫ L2 ≫ d3)
    (w3 : d3 ≫ U3 ⟶ M3) (y3 : M3 ⟶ L3)
    (w0' : U0' ≫ d1' ⟶ M0') (y0' : M0' ⟶ L0') (v1' : U1' ≫ d2' ⟶ d1' ≫ L1') (v2' : U2' ⟶ d2' ≫ L2' ≫ d3')
    (w3' : d3' ≫ U3' ⟶ M3') (y3' : M3' ⟶ L3')
    (Sq0 : 𝟙 (U0 ≫ d1) ⊗≫ S1.hom ▷ d1 ⊗≫ U0' ◁ m1.inv ⊗≫ (w0' ≫ y0') ▷ b6 ⊗≫ 𝟙 (L0' ≫ b6) =
      (w0 ≫ y0) ≫ T1.hom)
    (Sq1 : 𝟙 (b1 ≫ U1 ≫ d2) ⊗≫ S2.hom ▷ d2 ⊗≫ U1' ◁ m2.inv ⊗≫ v1' ▷ b3 ⊗≫ 𝟙 (d1' ≫ L1' ≫ b3) =
      𝟙 (b1 ≫ U1 ≫ d2) ⊗≫ b1 ◁ v1 ⊗≫ m1.inv ▷ L1 ⊗≫ d1' ◁ T2.hom ⊗≫ 𝟙 (d1' ≫ L1' ≫ b3))
    (Sq2 : 𝟙 (b2 ≫ U2) ⊗≫ S3.hom ⊗≫ v2' ▷ b5 ⊗≫ 𝟙 (d2' ≫ L2' ≫ d3' ≫ b5) =
      𝟙 (b2 ≫ U2) ⊗≫ b2 ◁ v2 ⊗≫ m2.inv ▷ (L2 ≫ d3) ⊗≫ d2' ◁ (T3.hom ▷ d3) ⊗≫ (d2' ≫ L2') ◁ m3.inv ⊗≫
        𝟙 (d2' ≫ L2' ≫ d3' ≫ b5))
    (Sq3 : 𝟙 (b4 ≫ d3 ≫ U3) ⊗≫ m3.inv ▷ U3 ⊗≫ d3' ◁ S4.hom ⊗≫ (w3' ≫ y3') ⊗≫ 𝟙 L3' =
      𝟙 (b4 ≫ d3 ≫ U3) ⊗≫ b4 ◁ (w3 ≫ y3) ⊗≫ T4.hom ⊗≫ 𝟙 L3') :
    𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ S1.hom ▷ (U1 ≫ U2 ≫ U3) ⊗≫ U0' ◁ (S2.hom ▷ (U2 ≫ U3)) ⊗≫
        (U0' ≫ U1') ◁ (S3.hom ▷ U3) ⊗≫ (U0' ≫ U1' ≫ U2') ◁ S4.hom ⊗≫ (U0' ≫ U1') ◁ (v2' ▷ U3') ⊗≫
        U0' ◁ (v1' ▷ (L2' ≫ d3' ≫ U3')) ⊗≫ w0' ▷ (L1' ≫ L2' ≫ d3' ≫ U3') ⊗≫ (M0' ≫ L1' ≫ L2') ◁ w3' ⊗≫
        y0' ▷ (L1' ≫ L2' ≫ M3') ⊗≫ (L0' ≫ L1' ≫ L2') ◁ y3' ⊗≫ 𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') =
      𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ (U0 ≫ U1) ◁ (v2 ▷ U3) ⊗≫ U0 ◁ (v1 ▷ (L2 ≫ d3 ≫ U3)) ⊗≫
        w0 ▷ (L1 ≫ L2 ≫ d3 ≫ U3) ⊗≫ (M0 ≫ L1 ≫ L2) ◁ w3 ⊗≫ y0 ▷ (L1 ≫ L2 ≫ M3) ⊗≫ (L0 ≫ L1 ≫ L2) ◁ y3 ⊗≫
        T1.hom ▷ (L1 ≫ L2 ≫ L3) ⊗≫ L0' ◁ (T2.hom ▷ (L2 ≫ L3)) ⊗≫ (L0' ≫ L1') ◁ (T3.hom ▷ L3) ⊗≫
        (L0' ≫ L1' ≫ L2') ◁ T4.hom ⊗≫ 𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
  have hl := sigma_ladder S1 S2 S3 S4 T1 T2 T3 T4 m1 m2 m3 (w0 ≫ y0) v1 v2 (w3 ≫ y3) (w0' ≫ y0') v1' v2'
    (w3' ≫ y3') Sq0 Sq1 Sq2 Sq3
  calc _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ S1.hom ▷ (U1 ≫ U2 ≫ U3) ⊗≫ U0' ◁ (S2.hom ▷ (U2 ≫ U3)) ⊗≫
        (U0' ≫ U1') ◁ (S3.hom ▷ U3) ⊗≫ (U0' ≫ U1' ≫ U2') ◁ S4.hom ⊗≫ (U0' ≫ U1') ◁ (v2' ▷ U3') ⊗≫
        U0' ◁ (v1' ▷ (L2' ≫ d3' ≫ U3')) ⊗≫ w0' ▷ (L1' ≫ L2' ≫ d3' ≫ U3') ⊗≫
        (M0' ◁ ((L1' ≫ L2') ◁ w3') ≫ y0' ▷ ((L1' ≫ L2') ≫ M3')) ⊗≫ (L0' ≫ L1' ≫ L2') ◁ y3' ⊗≫
        𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        bicategory
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ S1.hom ▷ (U1 ≫ U2 ≫ U3) ⊗≫ U0' ◁ (S2.hom ▷ (U2 ≫ U3)) ⊗≫
        (U0' ≫ U1') ◁ (S3.hom ▷ U3) ⊗≫ (U0' ≫ U1' ≫ U2') ◁ S4.hom ⊗≫ (U0' ≫ U1') ◁ (v2' ▷ U3') ⊗≫
        U0' ◁ (v1' ▷ (L2' ≫ d3' ≫ U3')) ⊗≫ w0' ▷ (L1' ≫ L2' ≫ d3' ≫ U3') ⊗≫
        (y0' ▷ ((L1' ≫ L2') ≫ d3' ≫ U3') ≫ L0' ◁ ((L1' ≫ L2') ◁ w3')) ⊗≫ (L0' ≫ L1' ≫ L2') ◁ y3' ⊗≫
        𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        rw [whisker_exchange]
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ S1.hom ▷ (U1 ≫ U2 ≫ U3) ⊗≫ U0' ◁ (S2.hom ▷ (U2 ≫ U3)) ⊗≫
        (U0' ≫ U1') ◁ (S3.hom ▷ U3) ⊗≫ (U0' ≫ U1' ≫ U2') ◁ S4.hom ⊗≫ (U0' ≫ U1') ◁ (v2' ▷ U3') ⊗≫
        U0' ◁ (v1' ▷ (L2' ≫ d3' ≫ U3')) ⊗≫ (w0' ≫ y0') ▷ (L1' ≫ L2' ≫ d3' ≫ U3') ⊗≫
        (L0' ≫ L1' ≫ L2') ◁ (w3' ≫ y3') ⊗≫ 𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        simp only [comp_whiskerRight, whiskerLeft_comp]
        bicategory
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ (U0 ≫ U1) ◁ (v2 ▷ U3) ⊗≫ U0 ◁ (v1 ▷ (L2 ≫ d3 ≫ U3)) ⊗≫
        (w0 ≫ y0) ▷ (L1 ≫ L2 ≫ d3 ≫ U3) ⊗≫ (L0 ≫ L1 ≫ L2) ◁ (w3 ≫ y3) ⊗≫ T1.hom ▷ (L1 ≫ L2 ≫ L3) ⊗≫
        L0' ◁ (T2.hom ▷ (L2 ≫ L3)) ⊗≫ (L0' ≫ L1') ◁ (T3.hom ▷ L3) ⊗≫ (L0' ≫ L1' ≫ L2') ◁ T4.hom ⊗≫
        𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := hl
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ (U0 ≫ U1) ◁ (v2 ▷ U3) ⊗≫ U0 ◁ (v1 ▷ (L2 ≫ d3 ≫ U3)) ⊗≫
        w0 ▷ (L1 ≫ L2 ≫ d3 ≫ U3) ⊗≫ (y0 ▷ ((L1 ≫ L2) ≫ d3 ≫ U3) ≫ L0 ◁ ((L1 ≫ L2) ◁ w3)) ⊗≫
        (L0 ≫ L1 ≫ L2) ◁ y3 ⊗≫ T1.hom ▷ (L1 ≫ L2 ≫ L3) ⊗≫
        L0' ◁ (T2.hom ▷ (L2 ≫ L3)) ⊗≫ (L0' ≫ L1') ◁ (T3.hom ▷ L3) ⊗≫ (L0' ≫ L1' ≫ L2') ◁ T4.hom ⊗≫
        𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        simp only [comp_whiskerRight, whiskerLeft_comp]
        bicategory
    _ = 𝟙 (U0 ≫ U1 ≫ U2 ≫ U3) ⊗≫ (U0 ≫ U1) ◁ (v2 ▷ U3) ⊗≫ U0 ◁ (v1 ▷ (L2 ≫ d3 ≫ U3)) ⊗≫
        w0 ▷ (L1 ≫ L2 ≫ d3 ≫ U3) ⊗≫ (M0 ◁ ((L1 ≫ L2) ◁ w3) ≫ y0 ▷ ((L1 ≫ L2) ≫ M3)) ⊗≫
        (L0 ≫ L1 ≫ L2) ◁ y3 ⊗≫ T1.hom ▷ (L1 ≫ L2 ≫ L3) ⊗≫
        L0' ◁ (T2.hom ▷ (L2 ≫ L3)) ⊗≫ (L0' ≫ L1') ◁ (T3.hom ▷ L3) ⊗≫ (L0' ≫ L1' ≫ L2') ◁ T4.hom ⊗≫
        𝟙 (L0' ≫ L1' ≫ L2' ≫ L3') := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- **The square `Sq2` from the "via lower" form of the upper slide** (`hΘ`: the shape of the landed `thetaMirrorViaLower`, whose
last factor is `π'⁻¹ ▷ b5`): the factor `π'⁻¹` cancels against the bridge cell `π'` of the primed word. -/
theorem sq2_of_viaLower {C : Type u} [Bicategory.{w, v} C] {q₂ q₃ q₄ q₅ p₁ p₈ t₀ t₁ : C}
    {b2 : q₄ ⟶ q₂} {U2 : q₂ ⟶ p₁} {U2' : q₄ ⟶ p₈} {b5 : p₈ ⟶ p₁} {b3 : q₅ ⟶ q₃} {L2 : q₃ ⟶ t₀} {L2' : q₅ ⟶ t₁}
    {b4 : t₁ ⟶ t₀} {d2 : q₂ ⟶ q₃} {d2' : q₄ ⟶ q₅} {d3 : t₀ ⟶ p₁} {d3' : t₁ ⟶ p₈}
    (S3 : b2 ≫ U2 ≅ U2' ≫ b5) (T3 : b3 ≫ L2 ≅ L2' ≫ b4) (m2 : d2' ≫ b3 ≅ b2 ≫ d2) (m3 : d3' ≫ b5 ≅ b4 ≫ d3)
    (v2 : U2 ⟶ d2 ≫ L2 ≫ d3) (π' : U2' ≅ d2' ≫ L2' ≫ d3')
    (hΘ : S3.hom = 𝟙 _ ⊗≫ b2 ◁ v2 ⊗≫ m2.inv ▷ (L2 ≫ d3) ⊗≫ d2' ◁ (T3.hom ▷ d3) ⊗≫ (d2' ≫ L2') ◁ m3.inv ⊗≫
      π'.inv ▷ b5 ⊗≫ 𝟙 (U2' ≫ b5)) :
    𝟙 (b2 ≫ U2) ⊗≫ S3.hom ⊗≫ π'.hom ▷ b5 ⊗≫ 𝟙 (d2' ≫ L2' ≫ d3' ≫ b5) =
      𝟙 (b2 ≫ U2) ⊗≫ b2 ◁ v2 ⊗≫ m2.inv ▷ (L2 ≫ d3) ⊗≫ d2' ◁ (T3.hom ▷ d3) ⊗≫ (d2' ≫ L2') ◁ m3.inv ⊗≫
        𝟙 (d2' ≫ L2' ≫ d3' ≫ b5) := by
  calc _ = 𝟙 (b2 ≫ U2) ⊗≫ b2 ◁ v2 ⊗≫ m2.inv ▷ (L2 ≫ d3) ⊗≫ d2' ◁ (T3.hom ▷ d3) ⊗≫ (d2' ≫ L2') ◁ m3.inv ⊗≫
        (π'.inv ≫ π'.hom) ▷ b5 ⊗≫ 𝟙 (d2' ≫ L2' ≫ d3' ≫ b5) := by
        rw [hΘ]
        simp only [comp_whiskerRight]
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

end Cattrace.USigmaAbstract
