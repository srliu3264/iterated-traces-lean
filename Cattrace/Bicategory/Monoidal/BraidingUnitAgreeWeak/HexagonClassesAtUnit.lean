import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22AtUnit

/-!
# The classes `r̂`, `ŝ` of the hexagon modifications at the unit — region B3c, the letters' classes (convention (A))

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, step 5 (B3c), and the interface of the direct proof of
`lem_braiding_unit_2cells_agree_weak` (hand BU's PLAN.md §11.4, hand NL's convention (A)): every named letter has its class
defined ONCE, at its own words, with the references as parameters; its occurrences inside bigger words are read by the transport
bricks (`AutClassTransport`, `AutClassTransportRel`), and NL's first letter identifications `phi3_class`, `phi'3_class`
(`BraidPseudonatAtUnitMain`) are stated in exactly these terms.

* `rHat ρRS ρRT := relClass (assocUnit I I I)⁻¹ ρRS ρRT (hexR I I I) ∈ Aut(U_{(I⊗I)⊗I})`: the class of the hexagon modification
  `R_{I,I,I} : a ⊙ b_{I,I⊗I} ⊙ a ⇒ (b ⊗ U) ⊙ a ⊙ (U ⊗ b)` read through references `ρRS`, `ρRT` of its two words to the base `a = a_{I,I,I}`
  with inverse data `ε_a = (assocUnit I I I)⁻¹ : a ⊙ a• ≅ U`.
* `sHat ρSS ρST := relClass (assocCounit I I I) ρSS ρST (hexS I I I) ∈ Aut(U_{I⊗(I⊗I)})`: the class of `S_{I,I,I} : a• ⊙ b_{I⊗I,I} ⊙ a• ⇒
  (U ⊗ b) ⊙ a• ⊙ (b ⊗ U)` read to the base `a• = a•_{I,I,I}` with `ε_{a•} = assocCounit I I I : a• ⊙ a ≅ U`.
* The canonical references, from the letter-level trivialisations `β : b_{I,I} ≅ U`, `b₂a : b_{I⊗I,I} ≅ a`, `b₂'ā : b_{I,I⊗I} ≅ a•`
  (BU's `lem_braiding_unit_agree_weak_braid_unit_word_trivialization`, instantiated in the final module): `refRSrc b₂'ā`, `refRTgt β`,
  `refSSrc b₂a`, `refSTgt β`, each a whiskering of the letter-level references followed by the unit/counit of `a` and the unitors; and
  `rHatOf β b₂'ā`, `sHatOf β b₂a`, the two classes at these references.

Conventions as in `Shuffle22AtUnit`; `I := unitObj B`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-- **`r̂`, the class of the hexagon modification `R_{I,I,I}`** w.r.t. references `ρRS : hexRSrc I I I ≅ a`, `ρRT : hexRTgt I I I ≅ a` to the
base `a = a_{I,I,I}` with inverse data `ε_a = (assocUnit I I I)⁻¹`: `cl_a (ρRS⁻¹ ; R_{I,I,I} ; ρRT) ∈ Aut(U_{(I⊗I)⊗I})`. -/
def rHat (ρRS : hexRSrc I I I ≅ assoc I I I) (ρRT : hexRTgt I I I ≅ assoc I I I) : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  relClass (assocUnit I I I).symm ρRS ρRT (hexR I I I)

/-- **`ŝ`, the class of the hexagon modification `S_{I,I,I}`** w.r.t. references `ρSS : hexSSrc I I I ≅ a•`, `ρST : hexSTgt I I I ≅ a•` to
the base `a• = a•_{I,I,I}` with inverse data `ε_{a•} = assocCounit I I I`: `cl_{a•} (ρSS⁻¹ ; S_{I,I,I} ; ρST) ∈ Aut(U_{I⊗(I⊗I)})`. -/
def sHat (ρSS : hexSSrc I I I ≅ assocInv I I I) (ρST : hexSTgt I I I ≅ assocInv I I I) : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  relClass (assocCounit I I I) ρSS ρST (hexS I I I)

/-- `rHat` unfolded (the form of `phi'3_class`). -/
theorem rHat_eq (ρRS : hexRSrc I I I ≅ assoc I I I) (ρRT : hexRTgt I I I ≅ assoc I I I) :
    rHat ρRS ρRT = relClass (assocUnit I I I).symm ρRS ρRT (hexR I I I) :=
  rfl

/-- `sHat` unfolded (the form of `phi3_class`). -/
theorem sHat_eq (ρSS : hexSSrc I I I ≅ assocInv I I I) (ρST : hexSTgt I I I ≅ assocInv I I I) :
    sHat ρSS ρST = relClass (assocCounit I I I) ρSS ρST (hexS I I I) :=
  rfl

/-! ### The canonical references of the four hexagon words at `I`, from the letter-level trivialisations -/

/-- `hexRSrc I I I = a ⊙ b_{I,I⊗I} ⊙ a ≅ a`: `a ◁ (b₂'ā ▷ a ; ε_{a•}) ; r°`. -/
def refRSrc (b₂'ā : braid I (I ⊗ I) ≅ assocInv I I I) : hexRSrc I I I ≅ assoc I I I :=
  whiskerLeftIso (assoc I I I) (whiskerRightIso b₂'ā (assoc I I I) ≪≫ assocCounit I I I) ≪≫ ρ_ _

/-- `hexRTgt I I I = (b ⊗ U) ⊙ a ⊙ (U ⊗ b) ≅ a`: `(trivbU β) ▷ _ ; l° ; a ◁ (trivUb β) ; r°`. -/
def refRTgt (β : braid I I ≅ 𝟙 (I ⊗ I)) : hexRTgt I I I ≅ assoc I I I :=
  whiskerRightIso (Shuffle22.trivbU β) (assoc I I I ≫ (𝟙 I ⊗ₘ braid I I)) ≪≫ λ_ _ ≪≫
    whiskerLeftIso (assoc I I I) (Shuffle22.trivUb β) ≪≫ ρ_ _

/-- `hexSSrc I I I = a• ⊙ b_{I⊗I,I} ⊙ a• ≅ a•`: `a• ◁ (b₂a ▷ a• ; ε_a) ; r°`. -/
def refSSrc (b₂a : braid (I ⊗ I) I ≅ assoc I I I) : hexSSrc I I I ≅ assocInv I I I :=
  whiskerLeftIso (assocInv I I I) (whiskerRightIso b₂a (assocInv I I I) ≪≫ (assocUnit I I I).symm) ≪≫ ρ_ _

/-- `hexSTgt I I I = (U ⊗ b) ⊙ a• ⊙ (b ⊗ U) ≅ a•`: `(trivUb β) ▷ _ ; l° ; a• ◁ (trivbU β) ; r°`. -/
def refSTgt (β : braid I I ≅ 𝟙 (I ⊗ I)) : hexSTgt I I I ≅ assocInv I I I :=
  whiskerRightIso (Shuffle22.trivUb β) (assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I)) ≪≫ λ_ _ ≪≫
    whiskerLeftIso (assocInv I I I) (Shuffle22.trivbU β) ≪≫ ρ_ _

/-- `r̂` at the canonical references (BU's `rHat β b₂'ā`). -/
def rHatOf (β : braid I I ≅ 𝟙 (I ⊗ I)) (b₂'ā : braid I (I ⊗ I) ≅ assocInv I I I) : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  rHat (refRSrc b₂'ā) (refRTgt β)

/-- `ŝ` at the canonical references (BU's `sHat β b₂a`). -/
def sHatOf (β : braid I I ≅ 𝟙 (I ⊗ I)) (b₂a : braid (I ⊗ I) I ≅ assoc I I I) : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  sHat (refSSrc b₂a) (refSTgt β)

end Cattrace.BraidedMonoidalBicategory
