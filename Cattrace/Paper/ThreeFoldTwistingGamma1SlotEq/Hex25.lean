import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Blk25Pre
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink

/-! Block square (25, 1) of `gamma1Slot_eq` side A (G3 worker a0426): the words, the generated slot events `τ25`, `τ25'`
and their letters. Compiled against G4's snapshot `Blk25.lean` (the brick-4 helpers `chainNat4`, `srcAcrossTree4`,
`srcAcrossTree4_eq`, `g1eASrcAcross4_symm_eq` moved there from `EqStepsA31`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The restless crossing word `a• ⊙ b ⊙ a` of `Z = W = A ⊗ A*`. -/
abbrev w25₃ (d : TwoDualizableData A) : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  (assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))

/-- The re-nesting of `R ⊗ T` into the generated nested word, `T = A* ⊗ A`. -/
abbrev nest25 (d : TwoDualizableData A) : (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A) ⟶ A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) :=
  (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))

/-- The generated 7-letter crossing word with rest `T = A* ⊗ A`. -/
abbrev w25₇ (d : TwoDualizableData A) :
    A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ⟶ A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) :=
  ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))

/-- The generated refinement of the nested right insertion into the un-nested one followed by the re-nesting. -/
abbrev ref25 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≅
      runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ ((𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual) ≫ nest25 d) :=
  tlWhisk A (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)) ≪≫ tlComp₁₂ A (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A (d.dual ⊗ (A ⊗ d.dual)) d.evDual) (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (α_ _ _ _)

/-- The grown crossing word (after brick 1). -/
abbrev w25₃g (d : TwoDualizableData A) : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⟶ A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) :=
  (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))

abbrev nest25g (d : TwoDualizableData A) :
    (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ⊗ (d.dual ⊗ A) ⟶ A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) :=
  (assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))

abbrev w25₇g (d : TwoDualizableData A) :
    A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ⟶
      A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) :=
  ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))

abbrev ref25g (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≅
      runitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ ((𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ⊗ₘ d.evDual) ≫ nest25g d) :=
  tlWhisk A (tlWhisk d.dual (tlWhisk A (tlWhisk d.dual (topInsertUnnest A d.dual d.evDual) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ d.dual) d.evDual) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ d.dual))) (α_ _ _ _)) ≪≫ tlComp₁₂ A (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A (d.dual ⊗ (A ⊗ d.dual)) d.evDual) (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (α_ _ _ _)) ≪≫ tlComp₁₂ d.dual (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.evDual) (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) (α_ _ _ _)) ≪≫ tlComp₁₂ A (α_ _ _ _).symm ≪≫ whiskerRightIso (topInsertUnnest A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) d.evDual) (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) (α_ _ _ _)

/-- The slot step of the block (the inner cell of `g1eAD25x8`), as the hexagon's slot event. -/
abbrev τ25 (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso (w25₃ d) (ref25 d) ≪≫
    compNat (runitInvNaturality (w25₃ d))
      (compNat (blockInterchange (w25₃ d) d.evDual).symm (g1eAD25x8Aux1 d M N P)) ≪≫
    whiskerRightIso (ref25 d).symm (w25₇ d)).symm

abbrev τ25' (d : TwoDualizableData A) (M N P : A ⟶ A) :=
  (whiskerLeftIso (w25₃g d) (ref25g d) ≪≫
    compNat (runitInvNaturality (w25₃g d))
      (compNat (blockInterchange (w25₃g d) d.evDual).symm (g1eAD25x10Aux1 d M N P)) ≪≫
    whiskerRightIso (ref25g d).symm (w25₇g d)).symm

theorem D25x8_cell_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eAD25x8 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (τ25 d M N P))).symm _ ≪≫ α_ _ _ _))) := by
  unfold g1eAD25x8
  iterate 3 (congr 1)
  congr 1; congr 1; congr 1
  rw [← tlComp₂₂_symm, ← tlComp₂₂_symm]
  congr 2
  ext
  simp only [τ25, compNat, Iso.symm_symm_eq, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]

theorem D25x10_cell_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eAD25x10 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (τ25' d M N P))).symm _ ≪≫ α_ _ _ _)))) := by
  unfold g1eAD25x10
  iterate 4 (congr 1)
  congr 1; congr 1; congr 1
  rw [← tlComp₂₂_symm, ← tlComp₂₂_symm]
  congr 2
  ext
  simp only [τ25', compNat, Iso.symm_symm_eq, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]

/-! ### Brick 1 as the pasting of its three letter squares -/

/-- Letter `a•_{A,A*,W}` of brick 1: the insertion `U_A ⊗ ins` on `W = A ⊗ A*` carried across it (`slotKappaInv`). -/
abbrev σ25₂ (d : TwoDualizableData A) := slotKappaInv A d.dual (𝟙 A ⊗ₘ e8Ins d)

/-- Letter `b_{Z,W}` of brick 1: the pseudonaturality of the braiding along `U_A ⊗ ins`. -/
abbrev σ25₄ (d : TwoDualizableData A) := braidNat (𝟙 (A ⊗ d.dual)) (𝟙 A ⊗ₘ e8Ins d)

/-- Letter `a_{A,A*,Z}` of brick 1 together with the regrouping of the source onto the strand `A*` (`srcRegroup`), read as
one square against the two last letters `a ⊙ (U_A ⊗ Φ_Z)` of the grown word. -/
abbrev σ25₆ (d : TwoDualizableData A) :
    ((𝟙 A ⊗ₘ e8Ins d) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ rhoNest d (A ⊗ d.dual))) ≅
      assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ e8InsOn d (d.dual ⊗ (A ⊗ d.dual))) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (assocNat (𝟙 A) (e8Ins d) (𝟙 (A ⊗ d.dual))) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (assoc A d.dual (A ⊗ d.dual)) (tlComp₁₂ A (srcRegroup d.evDual d.dual (A ⊗ d.dual))).symm

/-- Brick 1 (inverted) is the pasting of its three letter squares along `a• ⊙ (b ⊙ a)`. -/
theorem g1eASrcAcross1_symm_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eASrcAcross1 d M N P).symm = compNat (σ25₂ d) (compNat (σ25₄ d) (σ25₆ d)) := by
  ext
  simp only [g1eASrcAcross1, σ25₂, σ25₄, σ25₆, slotKappaInv, compNat, bicategoricalIsoComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.refl_inv, Category.id_comp, Category.assoc]
  bicategory

/-! ### The braid letter: the sub-hexagon of the group `L4' | L4` -/

/-- The insertion `U_A ⊗ ins` on the bundle `W = A ⊗ A*`. -/
abbrev ins25 (d : TwoDualizableData A) : A ⊗ d.dual ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) := 𝟙 A ⊗ₘ e8Ins d

/-- Brick 4's form `(U_A ⊗ U_{A*}) ⊗ (U_A ⊗ ins)` of the insertion before the braid, against brick 1's `U_Z ⊗ (U_A ⊗ ins)`,
tensored with `U_T`. -/
abbrev ε25₂ (d : TwoDualizableData A) :
    ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ ins25 d) ⊗ₘ 𝟙 (d.dual ⊗ A) ≅ (𝟙 (A ⊗ d.dual) ⊗ₘ ins25 d) ⊗ₘ 𝟙 (d.dual ⊗ A) :=
  (tensorFun B).map₂Iso (Iso.prod (tensorIdLeft A d.dual (ins25 d)) (Iso.refl (𝟙 (d.dual ⊗ A))))

/-- Brick 4's form `(U_A ⊗ ins) ⊗ (U_A ⊗ U_{A*})` of the insertion after the braid, against brick 1's
`(U_A ⊗ ins) ⊗ U_Z`, tensored with `U_T`. -/
abbrev ε25₄ (d : TwoDualizableData A) :
    (ins25 d ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A) ≅ (ins25 d ⊗ₘ 𝟙 (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A) :=
  (tensorFun B).map₂Iso (Iso.prod (tensorIdRight (ins25 d) A d.dual) (Iso.refl (𝟙 (d.dual ⊗ A))))

/-- The swap of the insertion `U_Z ⊗ (U_A ⊗ ins)` with the right insertion, landing in brick 4's form. -/
abbrev I25₂ (d : TwoDualizableData A) :=
  srcBottomPastR d.evDual (𝟙 (A ⊗ d.dual) ⊗ₘ ins25 d) ≪≫
    whiskerLeftIso (runitInv ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ≫ (𝟙 ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual))
      (ε25₂ d).symm

/-- The swap of the insertion `(U_A ⊗ ins) ⊗ U_Z` with the right insertion, landing in brick 4's form. -/
abbrev I25₄ (d : TwoDualizableData A) :=
  srcBottomPastR d.evDual (ins25 d ⊗ₘ 𝟙 (A ⊗ d.dual)) ≪≫
    whiskerLeftIso (runitInv ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ≫ (𝟙 ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual))
      (ε25₄ d).symm

/-- Brick 4's braid square is brick 1's tensored with `U_T`, conjugated by the unit constraints `U_A ⊗ U_{A*} ≅ U_Z`. -/
theorem L4sq_eq (d : TwoDualizableData A) :
    whiskerNatRight (braidNat (𝟙 A ⊗ₘ 𝟙 d.dual) (ins25 d)) (𝟙 (d.dual ⊗ A)) =
      whiskerRightIso (ε25₂ d) (braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≪≫
        whiskerNatRight (σ25₄ d) (𝟙 (d.dual ⊗ A)) ≪≫
        whiskerLeftIso (braid (A ⊗ d.dual) (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) (ε25₄ d).symm := by
  rw [braidNat_conj_fst (tensorIdIso A d.dual) (ins25 d), whiskerNatRight_conj_edges]
  rfl

/-- **The sub-hexagon of the braid letter**: the right insertion carried across `b_{Z,W}` (the slot event's braid letter)
and the source insertion carried across it (brick 1's `σ25₄`, brick 4's `L4` square), with the swaps `I25₂`, `I25₄`. -/
theorem hex25L4 (d : TwoDualizableData A) :
    whiskerRightIso (I25₂ d).symm (braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≪≫
        squarePaste (σ25₄ d) (srcBottomPastR d.evDual (braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm =
      squarePaste (srcBottomPastR d.evDual (braid (A ⊗ d.dual) (A ⊗ d.dual))).symm
          (whiskerNatRight (braidNat (𝟙 A ⊗ₘ 𝟙 d.dual) (ins25 d)) (𝟙 (d.dual ⊗ A))) ≪≫
        whiskerLeftIso (braid (A ⊗ d.dual) (A ⊗ d.dual)) (I25₄ d).symm := by
  have h := hex_swap (I₁ := (srcBottomPastR d.evDual _).symm) (I₂ := (srcBottomPastR d.evDual _).symm)
    (srcBottomPastR_hex' d.evDual (σ25₄ d))
  have h2 := hex_conj_events_g (ε25₂ d) (ε25₄ d) h
  rw [L4sq_eq]
  exact h2

/-! ### The associator letter: the sub-hexagon of the group `L6' | L5 L6` -/

/-- Brick 1's square of the letter `a_{A,A*,Z}` proper (without the regrouping). -/
abbrev σ25₆a (d : TwoDualizableData A) := assocNat (𝟙 A) (e8Ins d) (𝟙 (A ⊗ d.dual))

/-- Brick 4's form `U_A ⊗ (ins ⊗ (U_A ⊗ U_{A*}))` of the insertion after `a_{A,A*,Z}`, against brick 1's
`U_A ⊗ (ins ⊗ U_Z)`, tensored with `U_T`. -/
abbrev ε25₆ (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (e8Ins d ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual))) ⊗ₘ 𝟙 (d.dual ⊗ A) ≅
      (𝟙 A ⊗ₘ (e8Ins d ⊗ₘ 𝟙 (A ⊗ d.dual))) ⊗ₘ 𝟙 (d.dual ⊗ A) :=
  (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A))
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (e8Ins d)) (tensorIdIso A d.dual))))) (Iso.refl (𝟙 (d.dual ⊗ A))))

/-- The two nest letters `a_{A,A*⊗Z,T} ⊙ (U_A ⊗ a_{A*,Z,T})` carrying the insertion `U_A ⊗ (ins ⊗ (U ⊗ U))` (brick 4's
letters 5 and 6 read on the un-nested side). -/
abbrev ν25₆ (d : TwoDualizableData A) :=
  compNat (assocNat (𝟙 A) (e8Ins d ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) (𝟙 (d.dual ⊗ A)))
    (whiskerNatLeft (𝟙 A) (assocNat (e8Ins d) (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 (d.dual ⊗ A))))

/-- The swap of the insertion `U_A ⊗ (ins ⊗ U_Z)` with the right insertion carried through the two nest letters, in
brick 4's form. -/
abbrev I25₆ (d : TwoDualizableData A) :=
  compNat (srcBottomPastR d.evDual (𝟙 A ⊗ₘ (e8Ins d ⊗ₘ 𝟙 (A ⊗ d.dual))) ≪≫
      whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual))
        (ε25₆ d).symm)
    (ν25₆ d)

/-- The slot event's letter `a_{A,A*,Z}`: the right insertion carried across it, through the two nest letters, read on
the generated letters `L5 ⊙ L6` by the pentagonator. -/
abbrev τ25₆ (d : TwoDualizableData A) :=
  whiskerLeftIso (runitInv ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ≫ (𝟙 ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual))
      (pentagonator A d.dual (A ⊗ d.dual) (d.dual ⊗ A)).symm ≪≫
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPastR d.evDual (assoc A d.dual (A ⊗ d.dual))).symm _ ≪≫ α_ _ _ _)

abbrev τ25₆' (d : TwoDualizableData A) :=
  whiskerLeftIso (runitInv ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (A ⊗ d.dual)) ≫
        (𝟙 ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (A ⊗ d.dual)) ⊗ₘ d.evDual))
      (pentagonator A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A)).symm ≪≫
    ((α_ _ _ _).symm ≪≫
      whiskerRightIso (srcBottomPastR d.evDual (assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual))).symm _ ≪≫ α_ _ _ _)

/-- Brick 4's form of brick 1's `a_{A,A*,Z}` square tensored with `U_T`, by the unit constraints. -/
theorem L6a_eq (d : TwoDualizableData A) :
    whiskerNatRight (assocNat (𝟙 A) (e8Ins d) (𝟙 A ⊗ₘ 𝟙 d.dual)) (𝟙 (d.dual ⊗ A)) =
      whiskerRightIso (ε25₄ d) (assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≪≫
        whiskerNatRight (σ25₆a d) (𝟙 (d.dual ⊗ A)) ≪≫
        whiskerLeftIso (assoc A d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) (ε25₆ d).symm := by
  rw [assocNat_conj_thd (𝟙 A) (e8Ins d) (tensorIdIso A d.dual), whiskerNatRight_conj_edges]
  rfl

/-- **The sub-hexagon of the associator letter**: the right insertion carried across `a_{A,A*,Z}` and re-nested by the two
nest letters, against the source insertion carried across it (brick 1's `σ25₆a`, brick 4's `L5 ⊙ L6` =
`pentTgtNat`), the pentagonator mediating (`pentagonator_isModif`). -/
theorem hex25L6 (d : TwoDualizableData A) :
    whiskerRightIso (I25₄ d).symm
        (assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A) ≫
          assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≪≫
        squarePaste (σ25₆a d) (τ25₆' d) =
      squarePaste (τ25₆ d) (pentTgtNat (𝟙 A) (e8Ins d) (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 (d.dual ⊗ A))) ≪≫
        whiskerLeftIso (assoc A d.dual (A ⊗ d.dual)) (I25₆ d).symm := by
  have h₀ := hex_swap (I₁ := (srcBottomPastR d.evDual _).symm) (I₂ := (srcBottomPastR d.evDual _).symm)
    (srcBottomPastR_hex' d.evDual (σ25₆a d))
  have h₁ := hex_conj_events_g (ε25₄ d) (ε25₆ d) h₀
  rw [← L6a_eq] at h₁
  have h₂ := hex_extend_g (ν25₆ d) h₁
  have h₃ := hex_conj_letters (Iso.refl _) (Iso.refl _) (pentagonator A d.dual (A ⊗ d.dual) (d.dual ⊗ A))
    (pentagonator A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A)) h₂
  have e := IsModif.conj_eq' (θ := pentagonator A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A))
    (θ' := pentagonator A d.dual (A ⊗ d.dual) (d.dual ⊗ A))
    (pentagonator_isModif (𝟙 A) (e8Ins d) (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 (d.dual ⊗ A)))
  simp only [Iso.refl_symm, whiskerLeftIso_refl', whiskerRightIso_refl', Iso.trans_refl, Iso.refl_trans] at h₃
  rw [show compNat (whiskerNatRight (assocNat (𝟙 A) (e8Ins d) (𝟙 A ⊗ₘ 𝟙 d.dual)) (𝟙 (d.dual ⊗ A))) (ν25₆ d) =
    pentSrcNat (𝟙 A) (e8Ins d) (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 (d.dual ⊗ A)) from rfl, e] at h₃
  exact h₃

/-! ### The inverse-associator letter: the sub-hexagon of the group `L2' | L2 L3` -/

/-- The unit of the whiskered associator letter `U_A ⊗ a_{A*,W,T}` against its inverse. -/
abbrev η25₂ (d : TwoDualizableData A) (W : B) :
    𝟙 (A ⊗ ((d.dual ⊗ W) ⊗ (d.dual ⊗ A))) ≅
      (𝟙 A ⊗ₘ assoc d.dual W (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assocInv d.dual W (d.dual ⊗ A)) :=
  ((tensorFun B).mapId (A, (d.dual ⊗ W) ⊗ (d.dual ⊗ A))).symm ≪≫
    tlWhisk A (assocUnit d.dual W (d.dual ⊗ A)) ≪≫
    (tensorLeftComp A (assoc d.dual W (d.dual ⊗ A)) (assocInv d.dual W (d.dual ⊗ A))).symm

/-- The factorization of the right insertion through the first nest letter `a_{A,A*⊗W,T}` and back. -/
abbrev θ25₁ (d : TwoDualizableData A) (W : B) :=
  α_ (runitInv (A ⊗ (d.dual ⊗ W)) ≫ (𝟙 (A ⊗ (d.dual ⊗ W)) ⊗ₘ d.evDual)) (assoc A (d.dual ⊗ W) (d.dual ⊗ A))
      (assocInv A (d.dual ⊗ W) (d.dual ⊗ A)) ≪≫
    whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ W)) ≫ (𝟙 (A ⊗ (d.dual ⊗ W)) ⊗ₘ d.evDual))
      (assocUnit A (d.dual ⊗ W) (d.dual ⊗ A)).symm ≪≫
    ρ_ (runitInv (A ⊗ (d.dual ⊗ W)) ≫ (𝟙 (A ⊗ (d.dual ⊗ W)) ⊗ₘ d.evDual))

/-- The factorization through the second nest letter `U_A ⊗ a_{A*,W,T}` and back. -/
abbrev θ25₂ (d : TwoDualizableData A) (W : B) :=
  α_ ((runitInv (A ⊗ (d.dual ⊗ W)) ≫ (𝟙 (A ⊗ (d.dual ⊗ W)) ⊗ₘ d.evDual)) ≫ assoc A (d.dual ⊗ W) (d.dual ⊗ A))
      (𝟙 A ⊗ₘ assoc d.dual W (d.dual ⊗ A)) (𝟙 A ⊗ₘ assocInv d.dual W (d.dual ⊗ A)) ≪≫
    whiskerLeftIso ((runitInv (A ⊗ (d.dual ⊗ W)) ≫ (𝟙 (A ⊗ (d.dual ⊗ W)) ⊗ₘ d.evDual)) ≫
        assoc A (d.dual ⊗ W) (d.dual ⊗ A)) (η25₂ d W).symm ≪≫
    ρ_ ((runitInv (A ⊗ (d.dual ⊗ W)) ≫ (𝟙 (A ⊗ (d.dual ⊗ W)) ⊗ₘ d.evDual)) ≫ assoc A (d.dual ⊗ W) (d.dual ⊗ A))

/-- The nest carries of the insertion `U_A ⊗ (U_{A*} ⊗ ins)` forward through the two nest letters. -/
abbrev ν25₁ (d : TwoDualizableData A) := assocNat (𝟙 A) (𝟙 d.dual ⊗ₘ ins25 d) (𝟙 (d.dual ⊗ A))
abbrev ν25₂ (d : TwoDualizableData A) := whiskerNatLeft (𝟙 A) (assocNat (𝟙 d.dual) (ins25 d) (𝟙 (d.dual ⊗ A)))

/-- The swap of the insertion `U_A ⊗ (U_{A*} ⊗ ins)` with the right insertion carried forward through the two nest
letters (the position after brick 4's letter 1). -/
abbrev I25₀ (d : TwoDualizableData A) :=
  compNat (compNat (srcBottomPastR d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ins25 d))) (ν25₁ d)) (ν25₂ d)

/-- The slot event's letter `a•_{A,A*,W}`: the right insertion (partially nested) carried back through the two nest letters
and across `a•`, read on the generated letters `L2 ⊙ L3` by the reversed pentagonator. -/
abbrev τ25₂ (d : TwoDualizableData A) :=
  whiskerLeftIso (((runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual)) ≫
        assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)))
      (pentRev A d.dual (A ⊗ d.dual) (d.dual ⊗ A)).symm ≪≫
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (θ25₂ d (A ⊗ d.dual)) _ ≪≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (θ25₁ d (A ⊗ d.dual)) _ ≪≫
        (srcBottomPastR d.evDual (assocInv A d.dual (A ⊗ d.dual))).symm))

abbrev τ25₂' (d : TwoDualizableData A) :=
  whiskerLeftIso (((runitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫
          (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ⊗ₘ d.evDual)) ≫
        assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ≫
        (𝟙 A ⊗ₘ assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)))
      (pentRev A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)).symm ≪≫
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (θ25₂ d (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) _ ≪≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (θ25₁ d (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) _ ≪≫
        (srcBottomPastR d.evDual (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm))

/-- The unit of the whiskered letter pastes its two carries to the trivial square. -/
theorem η25₂_isModif (d : TwoDualizableData A) :
    IsModif (idNat (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ ins25 d) ⊗ₘ 𝟙 (d.dual ⊗ A))))
      (compNat (ν25₂ d) (whiskerNatLeft (𝟙 A) (assocInvNat (𝟙 d.dual) (ins25 d) (𝟙 (d.dual ⊗ A)))))
      (η25₂ d (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))).hom (η25₂ d (A ⊗ d.dual)).hom :=
  (whiskerNatLeft_idNat_isModif A _).symm.comp
    ((tlWhisk_isModif A (assocUnit_isModif (𝟙 d.dual) (ins25 d) (𝟙 (d.dual ⊗ A)))).comp
      (tensorLeftComp_whiskerNatLeft_isModif (assocNat (𝟙 d.dual) (ins25 d) (𝟙 (d.dual ⊗ A)))
        (assocInvNat (𝟙 d.dual) (ins25 d) (𝟙 (d.dual ⊗ A))) (𝟙 A)).symm)

/-- The reversed pentagonator's target squares are brick 4's letters 2 and 3 up to the unit constraint on the way out. -/
theorem pentRevTgt_eq (d : TwoDualizableData A) :
    compNat (slotKappaInv A d.dual (ins25 d ⊗ₘ 𝟙 (d.dual ⊗ A)))
        (assocInvNat (𝟙 (A ⊗ d.dual)) (ins25 d) (𝟙 (d.dual ⊗ A))) =
      compNat (assocInvNat (𝟙 A) (𝟙 d.dual) (ins25 d ⊗ₘ 𝟙 (d.dual ⊗ A)))
          (assocInvNat (𝟙 A ⊗ₘ 𝟙 d.dual) (ins25 d) (𝟙 (d.dual ⊗ A))) ≪≫
        whiskerLeftIso (assocInv A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)) ≫
          assocInv (A ⊗ d.dual) (A ⊗ d.dual) (d.dual ⊗ A)) (ε25₂ d) := by
  have e := assocInvNat_tensorIdLeft_strand A d.dual (ins25 d) (𝟙 (d.dual ⊗ A))
  unfold slotKappaInv
  rw [compNat_conj_middle, ← compNat_conj_last, ← e]

/-- **The sub-hexagon of the inverse-associator letter**: the right insertion carried back through the two nest letters
and across `a•_{A,A*,W}`, against the source insertion carried across it (brick 1's `σ25₂`, brick 4's `L2 ⊙ L3`), the
reversed pentagonator mediating (`pentRev_isModif_strand`). -/
theorem hex25L2 (d : TwoDualizableData A) :
    whiskerRightIso (I25₀ d).symm
        (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)) ≫
          assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≪≫
        squarePaste (σ25₂ d) (τ25₂' d) =
      squarePaste (τ25₂ d)
          (compNat (assocInvNat (𝟙 A) (𝟙 d.dual) (ins25 d ⊗ₘ 𝟙 (d.dual ⊗ A)))
            (assocInvNat (𝟙 A ⊗ₘ 𝟙 d.dual) (ins25 d) (𝟙 (d.dual ⊗ A)))) ≪≫
        whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (I25₂ d).symm := by
  have h₀ := hex_swap (I₁ := (srcBottomPastR d.evDual _).symm) (I₂ := (srcBottomPastR d.evDual _).symm)
    (srcBottomPastR_hex' d.evDual (σ25₂ d))
  have h₁ := hex_shift_b (θ25₁ d (A ⊗ d.dual)) (θ25₁ d (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))
    (assocInvNat (𝟙 A) (𝟙 d.dual ⊗ₘ ins25 d) (𝟙 (d.dual ⊗ A)))
    (compNat (srcBottomPastR d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ins25 d))) (ν25₁ d))
    (by rw [swapTransport_compNat_unit _ _ _ _ (assocUnit_isModif (𝟙 A) (𝟙 d.dual ⊗ₘ ins25 d) (𝟙 (d.dual ⊗ A)))]
        exact h₀)
  have h₂ := hex_shift_b (θ25₂ d (A ⊗ d.dual)) (θ25₂ d (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))
    (whiskerNatLeft (𝟙 A) (assocInvNat (𝟙 d.dual) (ins25 d) (𝟙 (d.dual ⊗ A)))) (I25₀ d)
    (by rw [swapTransport_compNat_unit _ _ _ _ (η25₂_isModif d)]
        exact h₁)
  have h₃ := hex_conj_letters (Iso.refl _) (Iso.refl _) (pentRev A d.dual (A ⊗ d.dual) (d.dual ⊗ A))
    (pentRev A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) h₂
  have e := IsModif.conj_eq' (θ := pentRev A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))
    (θ' := pentRev A d.dual (A ⊗ d.dual) (d.dual ⊗ A)) (pentRev_isModif_strand A d.dual (ins25 d) (𝟙 (d.dual ⊗ A)))
  simp only [Iso.refl_symm, whiskerLeftIso_refl', whiskerRightIso_refl', Iso.trans_refl, Iso.refl_trans] at h₃
  rw [e, pentRevTgt_eq] at h₃
  have h₄ := hex_conj_events_g (Iso.refl _) (ε25₂ d) h₃
  simp only [Iso.refl_symm, whiskerLeftIso_refl', whiskerRightIso_refl', Iso.trans_refl, Iso.refl_trans] at h₄
  convert h₄ using 3
  exact (trans_whiskerLeftIso_symm _ _).symm

/-! ### The regrouping: the sub-hexagon of the group `𝟙 | L7` (the post-crossing end) -/

/-- Brick 1's regrouping of the source onto the strand `A*` (after `a_{A,A*,Z}`), as the square of the trivial letter
against the re-nesting `U_A ⊗ Φ_Z` of the grown word. -/
abbrev ρ25 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (e8Ins d ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ rhoNest d (A ⊗ d.dual)) ≅
      𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ e8InsOn d (d.dual ⊗ (A ⊗ d.dual))) :=
  (tlComp₁₂ A (srcRegroup d.evDual d.dual (A ⊗ d.dual))).symm ≪≫ (λ_ _).symm

/-- Brick 1 (inverted) as the pasting of its three letter squares and the regrouping, the trivial letter removed by the
right unitor. -/
theorem g1eASrcAcross1_symm_eq' (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eASrcAcross1 d M N P).symm =
      compNat (σ25₂ d) (compNat (σ25₄ d) (compNat (σ25₆a d) (ρ25 d))) ≪≫
        whiskerRightIso (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual))
          (whiskerLeftIso (braid (A ⊗ d.dual) (A ⊗ d.dual)) (ρ_ (assoc A d.dual (A ⊗ d.dual))))) _ := by
  ext
  simp only [g1eASrcAcross1, σ25₂, σ25₄, σ25₆a, ρ25, slotKappaInv, compNat, bicategoricalIsoComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_inv, Category.id_comp, Category.assoc]
  bicategory

/-- The generated letter 7 of the grown crossing word (the re-nesting of the source's strands with the rest). -/
abbrev L7g25 (d : TwoDualizableData A) :
    A ⊗ ((d.dual ⊗ (A ⊗ d.dual)) ⊗ ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ⟶
      A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) :=
  𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)) ≫
    (𝟙 d.dual ⊗ₘ (assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))))

/-- The second swap of the block, inside `A ⊗ (A* ⊗ −)`: the source at the bundle `A* ⊗ Z` carried past the nested right
insertion. -/
abbrev J25₂ (d : TwoDualizableData A) :=
  tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))

/-- The slot event at the trivial letter: the partially nested right insertion re-nested by the last nest letter
(`L7`) is the nested right insertion `E_b` (the generated refinement `ref25` read backwards). -/
abbrev τ25ρ (d : TwoDualizableData A) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ d.evDual))
      (α_ _ _ _ ≪≫ whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))
        (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A)))) ≪≫
    α_ _ _ _ ≪≫ (ref25 d).symm ≪≫ (λ_ _).symm

/-- The grown object before the last letter of the grown crossing word. -/
abbrev R25₆ (d : TwoDualizableData A) : B := A ⊗ ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual))

/-- The grown word's last letter `U_A ⊗ Φ_Z` (brick 1's re-nesting). -/
abbrev N25 (d : TwoDualizableData A) : R25₆ d ⟶ A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) :=
  𝟙 A ⊗ₘ rhoNest d (A ⊗ d.dual)

/-- The coherence between the re-nesting of `R₆ ⊗ T` through `U_A ⊗ Φ_Z` and through the two nest letters and the
generated letter 7 (a bookkeeping cell `rebr` of pure associator words). -/
abbrev coh25ρ' (d : TwoDualizableData A) :
    (N25 d ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ nest25g d ≅
      (assoc A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫
        (𝟙 A ⊗ₘ assoc (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A))) ≫ L7g25 d :=
  let oA : BraidedMonoidalBicategory.Obj B := BraidedMonoidalBicategory.Obj.atom A
  let oD : BraidedMonoidalBicategory.Obj B := BraidedMonoidalBicategory.Obj.atom d.dual
  let oT : BraidedMonoidalBicategory.Obj B := oD.tensor oA
  let oZ : BraidedMonoidalBicategory.Obj B := oA.tensor oD
  let oW : BraidedMonoidalBicategory.Obj B := oD.tensor (oA.tensor oD)
  BraidedMonoidalBicategory.rebr
    ((BraidedMonoidalBicategory.Word.whiskerR
        (BraidedMonoidalBicategory.Word.whiskerL oA
          ((BraidedMonoidalBicategory.Word.assoc oD oZ oZ).comp
            (BraidedMonoidalBicategory.Word.whiskerL oD (BraidedMonoidalBicategory.Word.assoc oA oD oZ)))) oT).comp
      ((BraidedMonoidalBicategory.Word.assoc oA (oD.tensor (oA.tensor oW)) oT).comp
        (BraidedMonoidalBicategory.Word.whiskerL oA
          ((BraidedMonoidalBicategory.Word.assoc oD (oA.tensor oW) oT).comp
            (BraidedMonoidalBicategory.Word.whiskerL oD
              ((BraidedMonoidalBicategory.Word.assoc oA oW oT).comp
                (BraidedMonoidalBicategory.Word.whiskerL oA
                  ((BraidedMonoidalBicategory.Word.assoc oD oZ oT).comp
                    (BraidedMonoidalBicategory.Word.whiskerL oD (BraidedMonoidalBicategory.Word.assoc oA oD oT))))))))))
    (((BraidedMonoidalBicategory.Word.assoc oA (oW.tensor oZ) oT).comp
        (BraidedMonoidalBicategory.Word.whiskerL oA (BraidedMonoidalBicategory.Word.assoc oW oZ oT))).comp
      (BraidedMonoidalBicategory.Word.whiskerL oA
        ((BraidedMonoidalBicategory.Word.assoc oD oZ (oZ.tensor oT)).comp
          (BraidedMonoidalBicategory.Word.whiskerL oD
            ((BraidedMonoidalBicategory.Word.assoc oA oD (oZ.tensor oT)).comp
              (BraidedMonoidalBicategory.Word.whiskerL oA
                (BraidedMonoidalBicategory.Word.whiskerL oD (BraidedMonoidalBicategory.Word.assoc oA oD oT))))))))

/-- The slot event at the grown word's last letter `U_A ⊗ Φ_Z`: the partially nested right insertion carried across it and
re-nested by the generated letter 7 is the nested right insertion `E_b'` (`srcBottomPastR` across `U_A ⊗ Φ_Z`, the
coherence `coh25ρ'`, the generated refinement `ref25g` read backwards). -/
abbrev τ25ρ' (d : TwoDualizableData A) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (R25₆ d) ≫ (𝟙 (R25₆ d) ⊗ₘ d.evDual)) (coh25ρ' d).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (srcBottomPastR d.evDual (N25 d)).symm (nest25g d) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (N25 d) (α_ _ _ _ ≪≫ (ref25g d).symm)

end

end Cattrace.TwoDualizableData
