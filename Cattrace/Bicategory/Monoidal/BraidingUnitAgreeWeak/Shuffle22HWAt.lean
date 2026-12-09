import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HW
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidUnitWordTrivialization

/-!
# `H_W` at the canonical trivialisations — region B3c, the instance (vi) for (M)

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, last piece. `H_W_identified` (`Shuffle22HW`) holds for ANY
trivialisations `bb`, `b₂a`, `b₂'ā` of the braiding letters `b_{I⊗I,I⊗I}`, `b_{I⊗I,I}`, `b_{I,I⊗I}` and ANY (co)unit data
`ε₁ η₁ ε₂` of the chain words `wW₁`, `wW₂`. This module pins them:

* the trivialisations are BU's (`BraidUnitWordTrivialization`, node `lem_braiding_unit_agree_weak_braid_unit_word_trivialization`):
  `bb := braidTensorUnitBothTriv β`, **`b₂aTriv β := braidTensorUnitLeftTriv β ≪≫ tauIsoAssoc : b_{I⊗I,I} ≅ a`**,
  **`b₂'āTriv β := braidTensorUnitRightTriv β ≪≫ tauIsoAssocInv : b_{I,I⊗I} ≅ a•`** — `b₂ ≅ (L_I⊗U) ⊙ (U⊗L_I^•) ≅ a` and
  `b₂' ≅ (U⊗L_I) ⊙ (L_I^•⊗U) ≅ a•` (the words `τ`, `τ'` of PLAN §12);
* the chain (co)units are the letterwise ones: **`εW₁ : wW₁ ≫ wW₁' ≅ 𝟙`**, **`ηW₁ : 𝟙 ≅ wW₁' ≫ wW₁`** with
  `wW₁' = (U⊗a) ⊙ a•₃ ⊙ a•₁ ⊙ (a⊗U)`, and **`εW₂ : wW₂ ≫ wW₂' ≅ 𝟙`** with `wW₂' = a•₂ ⊙ (a•⊗U) ⊙ a₁ ⊙ a₃ ⊙ (U⊗a•) ⊙ a•₂`
  (`compCounit`/`compUnit` of the letters' pinned (co)units, `AutClassTransport`; the letter data are the class's
  `assocUnit`/`assocCounit` and their whiskerings, `εC2 εUa εaU` of `Shuffle22HexFaceR13R14`, `ηāU` of `Shuffle22HW`).

**`H_W_at β`** is `H_W_identified` at these: in `A_W = Aut(𝟙 ((I⊗I)⊗I))`,
`rHatOf β (b₂'āTriv β) − trA (sHatOf β (b₂aTriv β)) = tr4X₀(jR12 − jR3 + jQ − jP) + tr4R(n̂_{R,tgt} − n̂_{R,src}) − tr4Y₂(n̂_{S,tgt} − n̂_{S,src})`,
every class at the pinned data. It is the input (vi) of (M) (`BraidPseudonatAtUnitMain`, hand NL); the junction classes
`jP jQ jR3 jR12` at `εW₁`/`εW₂` are the named glue whose vanishing is PLAN §12.4 (v).

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory Cattrace.BraidedMonoidalBicategory.LetterStock
open scoped Cattrace.Bicategory.AutId

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-! ### The canonical trivialisations of `b₂`, `b₂'` (BU's bricks composed with the `τ ≅ a`, `τ' ≅ a•` comparisons) -/

/-- `b₂ = b_{I⊗I,I} ≅ a`: BU's `braidTensorUnitLeftTriv β : b₂ ≅ (L_I⊗U) ⊙ (U⊗L_I^•)` followed by `tauIsoAssoc`. -/
def b₂aTriv (β : Lb B ≅ 𝟙 (I ⊗ I)) : Lb₂ B ≅ La B := braidTensorUnitLeftTriv β ≪≫ tauIsoAssoc

/-- `b₂' = b_{I,I⊗I} ≅ a•`: BU's `braidTensorUnitRightTriv β : b₂' ≅ (U⊗L_I) ⊙ (L_I^•⊗U)` followed by `tauIsoAssocInv`. -/
def b₂'āTriv (β : Lb B ≅ 𝟙 (I ⊗ I)) : Lb₂' B ≅ Lā B := braidTensorUnitRightTriv β ≪≫ tauIsoAssocInv

/-! ### The pinned (co)units of the chain words `wW₁`, `wW₂` (letterwise) -/

/-- Counit of `a•⊗U` (the first letter of `wW₁`). -/
def εāU : (Lā B ⊗ₘ 𝟙 I) ≫ (La B ⊗ₘ 𝟙 I) ≅ 𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) := whiskerRightEquivCounit (assocCounit I I I) I
/-- Counit of `U⊗a•` (the last letter of `wW₁`). -/
def εUā : (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ La B) ≅ 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) := whiskerLeftEquivCounit I (assocCounit I I I)
/-- Unit of `U⊗a•`. -/
def ηUā : 𝟙 (I ⊗ ((I ⊗ I) ⊗ I)) ≅ (𝟙 I ⊗ₘ La B) ≫ (𝟙 I ⊗ₘ Lā B) := whiskerLeftEquivUnit I (assocUnit I I I)

/-- **Counit of `wW₁ = (a•⊗U) ⊙ a₁ ⊙ a₃ ⊙ (U⊗a•)`**, letterwise; its inverse word is `wW₁' = (U⊗a) ⊙ a•₃ ⊙ a•₁ ⊙ (a⊗U)`. -/
def εW₁ : wW₁ B ≫ ((((𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ≫ Lā₁ B) ≫ (La B ⊗ₘ 𝟙 I)) ≅ 𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) :=
  compCounit εāU (compCounit (assocUnit (I ⊗ I) I I).symm (compCounit (assocUnit I I (I ⊗ I)).symm εUā))

/-- **Unit of `wW₁`**, letterwise, with the same inverse word `wW₁'`. -/
def ηW₁ : 𝟙 (I ⊗ ((I ⊗ I) ⊗ I)) ≅ ((((𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ≫ Lā₁ B) ≫ (La B ⊗ₘ 𝟙 I)) ≫ wW₁ B :=
  compUnit ηāU (compUnit (assocCounit (I ⊗ I) I I).symm (compUnit (assocCounit I I (I ⊗ I)).symm ηUā))

/-- **Counit of `wW₂ = a₂ ⊙ (U⊗a) ⊙ a•₃ ⊙ a•₁ ⊙ (a⊗U) ⊙ a₂`**, letterwise; its inverse word is
`wW₂' = a•₂ ⊙ (a•⊗U) ⊙ a₁ ⊙ a₃ ⊙ (U⊗a•) ⊙ a•₂`. -/
def εW₂ :
    wW₂ B ≫ (((((Lā₂ B ≫ (Lā B ⊗ₘ 𝟙 I)) ≫ La₁ B) ≫ La₃ B) ≫ (𝟙 I ⊗ₘ Lā B)) ≫ Lā₂ B) ≅ 𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) :=
  compCounit εC2 (compCounit εUa (compCounit (assocCounit I I (I ⊗ I))
    (compCounit (assocCounit (I ⊗ I) I I) (compCounit εaU εC2))))

/-! ### `H_W` at the pinned data -/

/-- **(H) in `A_W` at the canonical trivialisations and chain (co)units — the input (vi) of (M):**
`r̂ − trA ŝ = tr4X₀(jR12 − jR3 + jQ − jP) + tr4R(n̂_{R,tgt} − n̂_{R,src}) − tr4Y₂(n̂_{S,tgt} − n̂_{S,src})`, with
`r̂ = rHatOf β (b₂'āTriv β)`, `ŝ = sHatOf β (b₂aTriv β)`, `bb = braidTensorUnitBothTriv β`, the junction classes at `εW₁`, `εW₂`,
the naturality letters at BU's `σ₁L`, `σ₂L`. -/
theorem H_W_at (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    rHatOf β (b₂'āTriv β) - trA (sHatOf β (b₂aTriv β)) =
      tr4X₀ (jR12 β εW₂) - tr4X₀ (jR3 β εW₁) + tr4X₀ (jQ (b₂'āTriv β) εW₂) - tr4X₀ (jP (b₂aTriv β) εW₁) +
        tr4R (nRTgt β (b₂aTriv β) σ₁L) - tr4R (nRSrc (b₂'āTriv β) (braidTensorUnitBothTriv β) σ₁L) -
        tr4Y₂ (nSTgt β (b₂'āTriv β) σ₂L) + tr4Y₂ (nSSrc (b₂aTriv β) (braidTensorUnitBothTriv β) σ₂L) :=
  H_W_identified β (braidTensorUnitBothTriv β) (b₂aTriv β) (b₂'āTriv β) εW₁ ηW₁ εW₂

end Cattrace.BraidedMonoidalBicategory.Shuffle22
