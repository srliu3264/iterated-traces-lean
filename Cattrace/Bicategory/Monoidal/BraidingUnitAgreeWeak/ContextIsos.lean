import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidUnitWordTrivialization
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.HexagonClassesAtUnit
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Bridge
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.UnitorsAgree

/-!
# Context isomorphisms at the unit (the bricks of C1's assembly)

G3 hand BU, 2026-11-17, text protocol with NL (the lead's item of 22:28Z; NL's spec
`lean/.sandbox/G3/braiding_unit_A_NL/CONTEXT_ISOS_SPEC.md`, md5 dda35712; DAG node
`lem_braiding_unit_agree_weak_braid_pseudonat_at_unit`, C1).

Every letter class of the ledgers of (W) is transported into `A_W = Aut(𝟙 ((I⊗I)⊗I))` along a context 1-cell, and two
occurrences of one letter cancel iff their contexts are isomorphic 1-cells (`autTransport_eq_of_iso`; a context isomorphic
to `𝟙` transports trivially, `autTransport_eq_self_of_iso_id`). This module gives, for each context `T` that occurs in the
ledgers, the explicit isomorphism `Pi₀ : T ≅ canonical(T)` to the canonical representative of its (source, target):
`𝟙` for endo-contexts, `a• = assocInv I I I : I⊗(I⊗I) ⟶ (I⊗I)⊗I`, `a = assoc I I I`, `L_{I⊗I} = lunit (I ⊗ I)` out of `I⊗(I⊗I)`,
`R_{I⊗I} = runit (I ⊗ I)` out of `(I⊗I)⊗I`. Only isomorphisms of 1-cells: no inverse data, no 2-cell equation, no class
(those are NL's). Parameters: the letter-level trivialisations `β : b ≅ U_{I⊗I}`, `b₂a : b_{I⊗I,I} ≅ a`, `b₂'ā : b_{I,I⊗I} ≅ a•`,
exactly as in `HexagonClassesAtUnit`.

## §1 of the spec: the primitive isos
Existing: `Shuffle22.trivbU β : b ⊗ U ≅ 𝟙`, `Shuffle22.trivUb β : U ⊗ b ≅ 𝟙` (BL), `refSSrc b₂a : hexSSrc I I I ≅ a•`,
`refRSrc b₂'ā : hexRSrc I I I ≅ a` (BL), `(omegaI).symm : a ⊙ L_{I⊗I} ≅ R_{I⊗I}` (Bridge). New, here, under the spec's names:
`braidInvTriv β`, `trivbInvU β`, `trivUbInv β`, `assocInvBraid₂Triv b₂a`, `assocBraid₂'Triv b₂'ā`, `assocInvRunitTensorUnit`,
`assocInvRunit`, `assocTensorLunit`.

## §2 of the spec: the contexts, row by row (`ctx<row>`)
Rows that are an existing name or canonical are not restated:
E1 = `Shuffle22.trivUb β`, E2 = `Shuffle22.trivbU β`, E8 = `β`, E9 = `(assocUnit I I I).symm`, A3 = `refSSrc b₂a`,
B3 = `refRSrc b₂'ā`, D4 = `(omegaI (B := B)).symm`; A4, B4, C4, D5 are the canonical words themselves.
Here: E3 = `trivbInvU β`, E4 = `trivUbInv β`, E5 = `assocInvBraid₂Triv b₂a`, E6 = `assocBraid₂'Triv b₂'ā`, `ctxE7 β b₂'ā`,
`ctxA1 β`, `ctxA2 β b₂a`, `ctxB1 β`, `ctxB2 β b₂'ā`, C1 = `assocInvRunitTensorUnit`, `ctxC2 β b₂a`, `ctxC3 β`,
D1 = `assocTensorLunit`, `ctxD2 β b₂'ā`, `ctxD3 β`. The three-letter rows C2, D2, E7 are stated in the association
`(X ≫ Y) ≫ Z` of `compCounit (compCounit εX εY) εZ` (spec §3); their right-nested forms `X ≫ (Y ≫ Z)` are `ctxC2'`, `ctxD2'`, `ctxE7'`.

Imports: the defining modules only, never the parent statement module `BraidingUnitAgreeWeak`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-! ### §1. Primitive isos -/

/-- `b^•_{I,I} ≅ U_{I⊗I}` from `β : b ≅ U`: `(λ_ b•)⁻¹ ; (β⁻¹ ▷ b•) ; (η^b)⁻¹` with `η^b = braidUnit I I : 𝟙 ≅ b ⊙ b•`. -/
def braidInvTriv (β : braid I I ≅ 𝟙 (I ⊗ I)) : braidInv I I ≅ 𝟙 (I ⊗ I) :=
  (λ_ (braidInv I I)).symm ≪≫ whiskerRightIso β.symm (braidInv I I) ≪≫ (braidUnit I I).symm

/-- `b^• ⊗ U ≅ U_{(I⊗I)⊗I}`: `⊗(braidInvTriv β, 𝟙)` then the unit constraint `ι_{I⊗I,I}` (row E3). -/
def trivbInvU (β : braid I I ≅ 𝟙 (I ⊗ I)) : (braidInv I I ⊗ₘ 𝟙 I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  (tensorFun B).map₂Iso (Iso.prod (braidInvTriv β) (Iso.refl (𝟙 I))) ≪≫ (tensorFun B).mapId (I ⊗ I, I)

/-- `U ⊗ b^• ≅ U_{I⊗(I⊗I)}`: `⊗(𝟙, braidInvTriv β)` then `ι_{I,I⊗I}` (row E4). -/
def trivUbInv (β : braid I I ≅ 𝟙 (I ⊗ I)) : (𝟙 I ⊗ₘ braidInv I I) ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) (braidInvTriv β)) ≪≫ (tensorFun B).mapId (I, I ⊗ I)

/-- `a• ⊙ b_{I⊗I,I} ≅ U_{I⊗(I⊗I)}`: `a• ◁ b₂a ; ε^a` with `ε^a = assocCounit I I I : a• ⊙ a ≅ 𝟙` (row E5). -/
def assocInvBraid₂Triv (b₂a : braid (I ⊗ I) I ≅ assoc I I I) :
    assocInv I I I ≫ braid (I ⊗ I) I ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  whiskerLeftIso (assocInv I I I) b₂a ≪≫ assocCounit I I I

/-- `a ⊙ b_{I,I⊗I} ≅ U_{(I⊗I)⊗I}`: `a ◁ b₂'ā ; (η^a)⁻¹` with `η^a = assocUnit I I I : 𝟙 ≅ a ⊙ a•` (row E6). -/
def assocBraid₂'Triv (b₂'ā : braid I (I ⊗ I) ≅ assocInv I I I) :
    assoc I I I ≫ braid I (I ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  whiskerLeftIso (assoc I I I) b₂'ā ≪≫ (assocUnit I I I).symm

/-- `a• ⊙ (R_I ⊗ U) ≅ L_{I⊗I}` (monoidal only; row C1): `a• ◁ μ_{I,I} ; (ε^a ▷ (U ⊗ L_I)) ; λ_ ; θ₁`, with
`μ_{I,I} = middleTwoUnitor I I : R_I ⊗ U ≅ a ⊙ (U ⊗ L_I)` and `θ₁ = unitorsAgreeStep₁ : U ⊗ L_I ≅ L_{I⊗I}`. -/
def assocInvRunitTensorUnit : assocInv I I I ≫ (runit I ⊗ₘ 𝟙 I) ≅ lunit (I ⊗ I) :=
  whiskerLeftIso (assocInv I I I) (middleTwoUnitor I I) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocCounit I I I) (𝟙 I ⊗ₘ lunit I) ≪≫ λ_ _ ≪≫ unitorsAgreeStep₁

/-- `a• ⊙ R_{I⊗I} ≅ L_{I⊗I}` (monoidal only): `rightTwoUnitorAssocInv I I : a• ⊙ R_{I⊗I} ≅ U ⊗ R_I` (the mate of `ρ_{I,I}`),
then `U ⊗ υ⁻¹ : U ⊗ R_I ≅ U ⊗ L_I`, then `θ₁`. -/
def assocInvRunit : assocInv I I I ≫ runit (I ⊗ I) ≅ lunit (I ⊗ I) :=
  rightTwoUnitorAssocInv I I ≪≫ tensorLeftIso₁₁ I unitorsAgreeIso.symm ≪≫ unitorsAgreeStep₁

/-- `a ⊙ (U ⊗ L_I) ≅ R_{I⊗I}` (monoidal only; row D1), by the short route: `a ◁ (U ⊗ υ) : a ⊙ (U ⊗ L_I) ≅ a ⊙ (U ⊗ R_I)`, then
`ρ_{I,I}⁻¹ = (rightTwoUnitor I I).symm : a ⊙ (U ⊗ R_I) ≅ R_{I⊗I}`. -/
def assocTensorLunit : assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≅ runit (I ⊗ I) :=
  whiskerLeftIso (assoc I I I) (tensorLeftIso₁₁ I unitorsAgreeIso) ≪≫ (rightTwoUnitor I I).symm

/-! ### §2b. Contexts `I⊗(I⊗I) ⟶ (I⊗I)⊗I`, canonical `a•` -/

/-- Row A1: `(U ⊗ b) ⊙ a• ≅ a•` by `trivUb β ▷ a• ; λ_`. -/
def ctxA1 (β : braid I I ≅ 𝟙 (I ⊗ I)) : (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I ≅ assocInv I I I :=
  whiskerRightIso (Shuffle22.trivUb β) (assocInv I I I) ≪≫ λ_ _

/-- Row A2: `hexSSrc ⊙ (b• ⊗ U) ≅ a•` by `hexSSrc ◁ trivbInvU β ; ρ_ ; refSSrc b₂a`. -/
def ctxA2 (β : braid I I ≅ 𝟙 (I ⊗ I)) (b₂a : braid (I ⊗ I) I ≅ assoc I I I) :
    hexSSrc I I I ≫ (braidInv I I ⊗ₘ 𝟙 I) ≅ assocInv I I I :=
  whiskerLeftIso (hexSSrc I I I) (trivbInvU β) ≪≫ ρ_ _ ≪≫ refSSrc b₂a

/-! ### §2c. Contexts `(I⊗I)⊗I ⟶ I⊗(I⊗I)`, canonical `a` -/

/-- Row B1: `(b ⊗ U) ⊙ a ≅ a` by `trivbU β ▷ a ; λ_`. -/
def ctxB1 (β : braid I I ≅ 𝟙 (I ⊗ I)) : (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≅ assoc I I I :=
  whiskerRightIso (Shuffle22.trivbU β) (assoc I I I) ≪≫ λ_ _

/-- Row B2: `hexRSrc ⊙ (U ⊗ b•) ≅ a` by `hexRSrc ◁ trivUbInv β ; ρ_ ; refRSrc b₂'ā`. -/
def ctxB2 (β : braid I I ≅ 𝟙 (I ⊗ I)) (b₂'ā : braid I (I ⊗ I) ≅ assocInv I I I) :
    hexRSrc I I I ≫ (𝟙 I ⊗ₘ braidInv I I) ≅ assoc I I I :=
  whiskerLeftIso (hexRSrc I I I) (trivUbInv β) ≪≫ ρ_ _ ≪≫ refRSrc b₂'ā

/-! ### §2a. The remaining endo-context -/

/-- Row E7: `(hexRSrc ⊙ (U ⊗ b•)) ⊙ a• ≅ 𝟙` by `ctxB2 ▷ a• ; (η^a)⁻¹` (left-nested, as `compCounit (compCounit _ _) _` nests). -/
def ctxE7 (β : braid I I ≅ 𝟙 (I ⊗ I)) (b₂'ā : braid I (I ⊗ I) ≅ assocInv I I I) :
    (hexRSrc I I I ≫ (𝟙 I ⊗ₘ braidInv I I)) ≫ assocInv I I I ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  whiskerRightIso (ctxB2 β b₂'ā) (assocInv I I I) ≪≫ (assocUnit I I I).symm

/-- Row E7, right-nested form `hexRSrc ⊙ ((U ⊗ b•) ⊙ a•)`. -/
def ctxE7' (β : braid I I ≅ 𝟙 (I ⊗ I)) (b₂'ā : braid I (I ⊗ I) ≅ assocInv I I I) :
    hexRSrc I I I ≫ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  (α_ _ _ _).symm ≪≫ ctxE7 β b₂'ā

/-! ### §2d. Contexts `I⊗(I⊗I) ⟶ I⊗I`, canonical `L_{I⊗I}` -/

/-- Row C2: `(hexSSrc ⊙ (b• ⊗ U)) ⊙ R_{I⊗I} ≅ L_{I⊗I}` by `ctxA2 ▷ R_{I⊗I} ; assocInvRunit` (left-nested). -/
def ctxC2 (β : braid I I ≅ 𝟙 (I ⊗ I)) (b₂a : braid (I ⊗ I) I ≅ assoc I I I) :
    (hexSSrc I I I ≫ (braidInv I I ⊗ₘ 𝟙 I)) ≫ runit (I ⊗ I) ≅ lunit (I ⊗ I) :=
  whiskerRightIso (ctxA2 β b₂a) (runit (I ⊗ I)) ≪≫ assocInvRunit

/-- Row C2, right-nested form `hexSSrc ⊙ ((b• ⊗ U) ⊙ R_{I⊗I})`. -/
def ctxC2' (β : braid I I ≅ 𝟙 (I ⊗ I)) (b₂a : braid (I ⊗ I) I ≅ assoc I I I) :
    hexSSrc I I I ≫ ((braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I)) ≅ lunit (I ⊗ I) :=
  (α_ _ _ _).symm ≪≫ ctxC2 β b₂a

/-- Row C3: `(U ⊗ b•) ⊙ L_{I⊗I} ≅ L_{I⊗I}` by `trivUbInv β ▷ L_{I⊗I} ; λ_`. -/
def ctxC3 (β : braid I I ≅ 𝟙 (I ⊗ I)) : (𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I) ≅ lunit (I ⊗ I) :=
  whiskerRightIso (trivUbInv β) (lunit (I ⊗ I)) ≪≫ λ_ _

/-! ### §2e. Contexts `(I⊗I)⊗I ⟶ I⊗I`, canonical `R_{I⊗I}` -/

/-- Row D2: `(hexRSrc ⊙ (U ⊗ b•)) ⊙ L_{I⊗I} ≅ R_{I⊗I}` by `ctxB2 ▷ L_{I⊗I} ; Ω_I⁻¹` (left-nested). -/
def ctxD2 (β : braid I I ≅ 𝟙 (I ⊗ I)) (b₂'ā : braid I (I ⊗ I) ≅ assocInv I I I) :
    (hexRSrc I I I ≫ (𝟙 I ⊗ₘ braidInv I I)) ≫ lunit (I ⊗ I) ≅ runit (I ⊗ I) :=
  whiskerRightIso (ctxB2 β b₂'ā) (lunit (I ⊗ I)) ≪≫ (omegaI (B := B)).symm

/-- Row D2, right-nested form `hexRSrc ⊙ ((U ⊗ b•) ⊙ L_{I⊗I})`. -/
def ctxD2' (β : braid I I ≅ 𝟙 (I ⊗ I)) (b₂'ā : braid I (I ⊗ I) ≅ assocInv I I I) :
    hexRSrc I I I ≫ ((𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I)) ≅ runit (I ⊗ I) :=
  (α_ _ _ _).symm ≪≫ ctxD2 β b₂'ā

/-- Row D3: `(b• ⊗ U) ⊙ R_{I⊗I} ≅ R_{I⊗I}` by `trivbInvU β ▷ R_{I⊗I} ; λ_`. -/
def ctxD3 (β : braid I I ≅ 𝟙 (I ⊗ I)) : (braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I) ≅ runit (I ⊗ I) :=
  whiskerRightIso (trivbInvU β) (runit (I ⊗ I)) ≪≫ λ_ _

end Cattrace.BraidedMonoidalBicategory
