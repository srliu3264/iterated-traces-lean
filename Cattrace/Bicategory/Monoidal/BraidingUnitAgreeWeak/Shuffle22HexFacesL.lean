import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HexRefs
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HexFaceR13R14
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22Refs

/-!
# Faces L1, L4 of axiom (5) at `I⁴`: the hexagon letters at `(I⊗I,I,I)`, `(I,I,I⊗I)` — region B3c, part 2c

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, step 5 (B3c). Face L1 is `R⁻¹_{I⊗I,I,I}` between `(a•⊗U)` and
`(U⊗a•)` (words `wP`, `wL1`); face L4 is `S_{I,I,I⊗I}` between `a₂ ⊙ (U⊗a)` and `(a⊗U) ⊙ a₂` (words `wL3`, `wQ`). Following
PLAN §12 (A1)–(A2) and `LetterStock`, the two hexagon letters get their own classes at the stock:

* bases `V₁ := a₁ ⊙ a₃` (type `((I⊗I)⊗I)⊗I ⟶ I⊗(I⊗(I⊗I))`, counit `εV₁`) and `V₂ := a•₃ ⊙ a•₁` (type
  `I⊗(I⊗(I⊗I)) ⟶ ((I⊗I)⊗I)⊗I`, counit `εV₂`);
* references `refR₂Src bb : hexRSrc (I⊗I) I I = a₁ ⊙ b₂₂ ⊙ a₃ ≅ V₁` (through `bb`), `refR₂Tgt b₂a : hexRTgt (I⊗I) I I =
  (b₂⊗U) ⊙ a₂ ⊙ (U⊗b₂) ≅ V₁` (through `b₂a` twice and the pentagonator `π_{I,I,I,I} : pentSrc ≅ pentTgt`), `refS₂Src bb`,
  `refS₂Tgt b₂'ā` (through `b₂'ā` twice and the full reversal `pentRev I I I I`);
* the two unknowns **`rHat₂ b₂a bb := relClass εV₁ (refR₂Src bb) (refR₂Tgt b₂a) (hexR (I⊗I) I I)`** and
  **`sHat₂ b₂'ā bb := relClass εV₂ (refS₂Src bb) (refS₂Tgt b₂'ā) (hexS I I (I⊗I))`** — B1 (i)/(ii) (`HexagonFacesAtUnit`) relate
  them to `rHat`/`sHat` and the `(L_I,U,U)` naturality letters, in a module of their own.

The chain references of `wP`, `wQ` are the routed ones, `ρP b₂a = R1 ≪≫ ρR1 b₂a`, `ρQ b₂'ā = R15⁻¹ ≪≫ ρR14 b₂'ā`
(`Shuffle22HexRefs`); the factored references `ρP' b₂a`, `ρQ' b₂'ā` read the hexagon letter through `refR₂Tgt`/`refS₂Tgt`. The
difference is a loop of stock cells: the junction classes **`jP b₂a ε₁`**, **`jQ b₂'ā ε₂`** (`π₃`'s/`π₄`'s mate form against the
pentagonator, `b₂a`/`b₂'ā` in tensor form against themselves, `ι`/`χ`; PLAN §12.4 (iv)–(v)). Likewise the α-route references of
`wR3`, `wR12` against the landed one-by-one ones: **`jR3 β ε₁`**, **`jR12 β ε₂`** (`ι`/`χ` only, (12.4)(iv)). Results:
`relClass_fL1 : relClass ε₁ (ρP b₂a) (tL₁ bb) fL1 = jP b₂a ε₁ ≪≫ autTransport ε_{a•⊗U} (rHat₂ b₂a bb).symm` and
`relClass_fL4_symm : relClass ε₂ (ρQ b₂'ā) (tL₂ bb) fL4.symm = jQ b₂'ā ε₂ ≪≫ autTransport ε_{a₂⊙(U⊗a)} (sHat₂ b₂'ā bb).symm`.

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-! ### The bases of the hexagon letters at `(I⊗I,I,I)` and `(I,I,I⊗I)` -/

/-- Counit of the base `V₁ = a₁ ⊙ a₃ : ((I⊗I)⊗I)⊗I ⟶ I⊗(I⊗(I⊗I))`. -/
def εV₁ := compCounit (assocUnit (I ⊗ I) I I).symm (assocUnit I I (I ⊗ I)).symm
/-- Unit of the base `V₁`. -/
def ηV₁ := compUnit (assocCounit (I ⊗ I) I I).symm (assocCounit I I (I ⊗ I)).symm
/-- Counit of the base `V₂ = a•₃ ⊙ a•₁ : (I⊗I)⊗(I⊗I) ⟶ ((I⊗I)⊗I)⊗I`. -/
def εV₂ := compCounit (assocCounit I I (I ⊗ I)) (assocCounit (I ⊗ I) I I)
/-- Unit of the base `V₂`. -/
def ηV₂ := compUnit (assocUnit I I (I ⊗ I)) (assocUnit (I ⊗ I) I I)

/-! ### The stock references of the four hexagon words at `(I⊗I,I,I)`, `(I,I,I⊗I)` -/

/-- `hexRSrc (I⊗I) I I = a₁ ⊙ b₂₂ ⊙ a₃ ≅ a₁ ⊙ a₃` through `bb`. -/
def refR₂Src (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) : La₁ B ≫ Lb₂₂ B ≫ La₃ B ≅ La₁ B ≫ La₃ B :=
  whiskerLeftIso (La₁ B) (whiskerRightIso bb (La₃ B) ≪≫ λ_ (La₃ B))

/-- `hexRTgt (I⊗I) I I = (b₂⊗U) ⊙ a₂ ⊙ (U⊗b₂) ≅ a₁ ⊙ a₃` through `b₂a` (twice) and the pentagonator `π_{I,I,I,I}`. -/
def refR₂Tgt (b₂a : Lb₂ B ≅ La B) : (Lb₂ B ⊗ₘ 𝟙 I) ≫ La₂ B ≫ (𝟙 I ⊗ₘ Lb₂ B) ≅ La₁ B ≫ La₃ B :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod b₂a (Iso.refl (𝟙 I)))) (La₂ B ≫ (𝟙 I ⊗ₘ Lb₂ B)) ≪≫
    whiskerLeftIso (La B ⊗ₘ 𝟙 I)
      (whiskerLeftIso (La₂ B) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂a))) ≪≫
    pentagonator I I I I

/-- `hexSSrc I I (I⊗I) = a•₃ ⊙ b₂₂ ⊙ a•₁ ≅ a•₃ ⊙ a•₁` through `bb`. -/
def refS₂Src (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) : Lā₃ B ≫ Lb₂₂ B ≫ Lā₁ B ≅ Lā₃ B ≫ Lā₁ B :=
  whiskerLeftIso (Lā₃ B) (whiskerRightIso bb (Lā₁ B) ≪≫ λ_ (Lā₁ B))

/-- `hexSTgt I I (I⊗I) = (U⊗b₂') ⊙ a•₂ ⊙ (b₂'⊗U) ≅ a•₃ ⊙ a•₁` through `b₂'ā` (twice) and the full reversal `π•_{I,I,I,I}`. -/
def refS₂Tgt (b₂'ā : Lb₂' B ≅ Lā B) : (𝟙 I ⊗ₘ Lb₂' B) ≫ Lā₂ B ≫ (Lb₂' B ⊗ₘ 𝟙 I) ≅ Lā₃ B ≫ Lā₁ B :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂'ā)) (Lā₂ B ≫ (Lb₂' B ⊗ₘ 𝟙 I)) ≪≫
    whiskerLeftIso (𝟙 I ⊗ₘ Lā B)
      (whiskerLeftIso (Lā₂ B) ((tensorFun B).map₂Iso (Iso.prod b₂'ā (Iso.refl (𝟙 I))))) ≪≫
    pentRev I I I I

/-! ### The two unknowns -/

/-- **`r̂₂`, the class of the hexagon letter `R_{I⊗I,I,I}` at the stock** (`Aut(𝟙 (((I⊗I)⊗I)⊗I))`). -/
def rHat₂ (b₂a : Lb₂ B ≅ La B) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) :
    𝟙 (((I ⊗ I) ⊗ I) ⊗ I) ≅ 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) :=
  relClass εV₁ (refR₂Src bb) (refR₂Tgt b₂a) (hexR (I ⊗ I) I I)

/-- **`ŝ₂`, the class of the hexagon letter `S_{I,I,I⊗I}` at the stock** (`Aut(𝟙 (I⊗(I⊗(I⊗I))))`). -/
def sHat₂ (b₂'ā : Lb₂' B ≅ Lā B) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) :
    𝟙 (I ⊗ (I ⊗ (I ⊗ I))) ≅ 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) :=
  relClass εV₂ (refS₂Src bb) (refS₂Tgt b₂'ā) (hexS I I (I ⊗ I))

/-! ### The factored references of `wP`, `wQ` and the junction classes -/

/-- The common outer part of the left references: `(a•⊗U) ⊙ V₁ ⊙ (U⊗a•) ≅ W₁ᵗ` (an associator). -/
def σP : (Lā B ⊗ₘ 𝟙 I) ≫ (La₁ B ≫ La₃ B) ≫ (𝟙 I ⊗ₘ Lā B) ≅ wW₁ B :=
  whiskerLeftIso (Lā B ⊗ₘ 𝟙 I) (α_ (La₁ B) (La₃ B) (𝟙 I ⊗ₘ Lā B))

/-- `wP ≅ W₁ᵗ` reading the hexagon letter through `refR₂Tgt b₂a`. -/
def ρP' (b₂a : Lb₂ B ≅ La B) : wP B ≅ wW₁ B :=
  (⊗𝟙 : wP B ≅ (Lā B ⊗ₘ 𝟙 I) ≫ ((Lb₂ B ⊗ₘ 𝟙 I) ≫ La₂ B ≫ (𝟙 I ⊗ₘ Lb₂ B)) ≫ (𝟙 I ⊗ₘ Lā B)) ≪≫
    whiskerLeftIso (Lā B ⊗ₘ 𝟙 I) (whiskerRightIso (refR₂Tgt b₂a) (𝟙 I ⊗ₘ Lā B)) ≪≫ σP

/-- The common outer part of the right references: `(a₂ ⊙ (U⊗a)) ⊙ V₂ ⊙ ((a⊗U) ⊙ a₂) ≅ W₂ᵗ` (glue). -/
def σQ : (La₂ B ≫ (𝟙 I ⊗ₘ La B)) ≫ (Lā₃ B ≫ Lā₁ B) ≫ ((La B ⊗ₘ 𝟙 I) ≫ La₂ B) ≅ wW₂ B :=
  ⊗𝟙

/-- `wQ ≅ W₂ᵗ` reading the hexagon letter through `refS₂Tgt b₂'ā`. -/
def ρQ' (b₂'ā : Lb₂' B ≅ Lā B) : wQ B ≅ wW₂ B :=
  (⊗𝟙 : wQ B ≅ (La₂ B ≫ (𝟙 I ⊗ₘ La B)) ≫ ((𝟙 I ⊗ₘ Lb₂' B) ≫ Lā₂ B ≫ (Lb₂' B ⊗ₘ 𝟙 I)) ≫ ((La B ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B)) (whiskerRightIso (refS₂Tgt b₂'ā) ((La B ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪≫ σQ

/-- **Junction class at `wP`:** the routed reference `ρP b₂a = R1 ≪≫ ρR1 b₂a` against the factored one `ρP' b₂a` (the loop
`π₃` vs `π`, `b₂a` in tensor form vs `b₂a`, `ι`/`χ`). -/
def jP (b₂a : Lb₂ B ≅ La B) {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) :
    𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ≅ 𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) :=
  relClass ε₁ (ρP b₂a) (ρP' b₂a) (Iso.refl _)

/-- **Junction class at `wQ`:** `ρQ b₂'ā = R15⁻¹ ≪≫ ρR14 b₂'ā` against `ρQ' b₂'ā` (`π₄` vs `π•`, `b₂'ā`, `ι`/`χ`). -/
def jQ (b₂'ā : Lb₂' B ≅ Lā B) {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ≅ 𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) :=
  relClass ε₂ (ρQ b₂'ā) (ρQ' b₂'ā) (Iso.refl _)

/-- **Junction class at `wR3`:** the landed one-by-one reference `refR3 β` against the α-route `ρR3α β` (`ι`/`χ` only). -/
def jR3 (β : Lb B ≅ 𝟙 (I ⊗ I)) {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) :
    𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ≅ 𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) :=
  relClass ε₁ (refR3 β) (ρR3α β) (Iso.refl _)

/-- **Junction class at `wR12`:** `refR12 β` against `ρR12α β` (`ι`/`χ` only). -/
def jR12 (β : Lb B ≅ 𝟙 (I ⊗ I)) {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ≅ 𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) :=
  relClass ε₂ (refR12 β) (ρR12α β) (Iso.refl _)

/-! ### Face L1 -/

/-- **Shape:** the class of L1 w.r.t. `ρP'`, `tL₁ bb` is the class of the middle face `(a•⊗U) ◁ (R⁻¹_{I⊗I,I,I} ▷ (U⊗a•))` w.r.t.
`refR₂Tgt b₂a`, `refR₂Src bb` followed by `σP`. -/
theorem relClass_fL1_shape (b₂a : Lb₂ B ≅ La B) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)))
    {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) :
    relClass ε₁ (ρP' b₂a) (tL₁ bb) fL1 =
      relClass ε₁ (whiskerLeftIso (Lā B ⊗ₘ 𝟙 I) (whiskerRightIso (refR₂Tgt b₂a) (𝟙 I ⊗ₘ Lā B)) ≪≫ σP)
        (whiskerLeftIso (Lā B ⊗ₘ 𝟙 I) (whiskerRightIso (refR₂Src bb) (𝟙 I ⊗ₘ Lā B)) ≪≫ σP)
        (whiskerLeftIso (Lā B ⊗ₘ 𝟙 I) (whiskerRightIso (hexR (I ⊗ I) I I).symm (𝟙 I ⊗ₘ Lā B))) := by
  unfold relClass
  congr 1
  ext
  simp only [fL1, ρP', tL₁, σP, refR₂Src, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.refl_hom, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- **The class of face L1 is the junction class plus `r̂₂⁻¹` transported along `a•⊗U`:**
`relClass ε₁ (ρP b₂a) (tL₁ bb) L1 = jP b₂a ε₁ ≪≫ autTransport ε_{a•⊗U} (rHat₂ b₂a bb).symm`. -/
theorem relClass_fL1 (b₂a : Lb₂ B ≅ La B) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)))
    {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) :
    relClass ε₁ (ρP b₂a) (tL₁ bb) fL1 =
      jP b₂a ε₁ ≪≫ autTransport (whiskerRightEquivCounit (assocCounit I I I) I) (rHat₂ b₂a bb).symm := by
  have h := relClass_trans ε₁ (ρP b₂a) (ρP' b₂a) (tL₁ bb) (Iso.refl _) fL1
  rw [Iso.refl_trans] at h
  rw [h, relClass_fL1_shape b₂a bb ε₁,
    relClass_middle (whiskerRightEquivCounit (assocCounit I I I) I) (whiskerRightEquivUnit (assocUnit I I I) I) εV₁ ηV₁
      (whiskerLeftEquivCounit I (assocCounit I I I)) (whiskerLeftEquivUnit I (assocUnit I I I)) ε₁ σP,
    relClass_symm]
  rfl

/-! ### Face L4 -/

/-- **Shape:** the class of L4⁻¹ w.r.t. `ρQ'`, `tL₂ bb` is the class of the middle face
`(a₂ ⊙ (U⊗a)) ◁ (S⁻¹_{I,I,I⊗I} ▷ ((a⊗U) ⊙ a₂))` w.r.t. `refS₂Tgt b₂'ā`, `refS₂Src bb` followed by `σQ`. -/
theorem relClass_fL4_symm_shape (b₂'ā : Lb₂' B ≅ Lā B) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)))
    {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    relClass ε₂ (ρQ' b₂'ā) (tL₂ bb) fL4.symm =
      relClass ε₂
        (whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B)) (whiskerRightIso (refS₂Tgt b₂'ā) ((La B ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪≫ σQ)
        (whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B)) (whiskerRightIso (refS₂Src bb) ((La B ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪≫ σQ)
        (whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B))
          (whiskerRightIso (hexS I I (I ⊗ I)).symm ((La B ⊗ₘ 𝟙 I) ≫ La₂ B))) := by
  unfold relClass
  congr 1
  ext
  simp only [fL4, ρQ', tL₂, σQ, refS₂Src, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.refl_hom, Iso.refl_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- **The class of face L4⁻¹ is the junction class plus `ŝ₂⁻¹` transported along `a₂ ⊙ (U⊗a)`:**
`relClass ε₂ (ρQ b₂'ā) (tL₂ bb) L4⁻¹ = jQ b₂'ā ε₂ ≪≫ autTransport ε_{a₂⊙(U⊗a)} (sHat₂ b₂'ā bb).symm`. -/
theorem relClass_fL4_symm (b₂'ā : Lb₂' B ≅ Lā B) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)))
    {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    relClass ε₂ (ρQ b₂'ā) (tL₂ bb) fL4.symm =
      jQ b₂'ā ε₂ ≪≫ autTransport (compCounit εC2 εUa) (sHat₂ b₂'ā bb).symm := by
  have h := relClass_trans ε₂ (ρQ b₂'ā) (ρQ' b₂'ā) (tL₂ bb) (Iso.refl _) fL4.symm
  rw [Iso.refl_trans] at h
  rw [h, relClass_fL4_symm_shape b₂'ā bb ε₂,
    relClass_middle (compCounit εC2 εUa) (compUnit ηC2 ηUa) εV₂ ηV₂ (compCounit εaU εC2) (compUnit ηaU ηC2) ε₂ σQ,
    relClass_symm]
  rfl

end Cattrace.BraidedMonoidalBicategory.Shuffle22
