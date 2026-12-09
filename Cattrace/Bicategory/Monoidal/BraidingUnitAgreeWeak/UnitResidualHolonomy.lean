import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidPseudonatAtUnitRefs
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# C2, step (d): the mismatch class `m` of the stock is `0` — the holonomy of the forced references

DAG node `lem_braiding_unit_agree_weak_unit_residual` (G3, hand NL; BU's PLAN.md §12.4, §13.4 (i)). `mStock β b₂a b₂'ā` (`BraidPseudonatAtUnitRefs`)
is the class of the loop `wEndR⁻¹ ; wEndL` of the two forced references of `R_{I⊗I} ⊙ R_I` at the stock. This module evaluates it, for ANY
trivialisations `b₂a : b₂ ≅ a`, `b₂'ā : b₂' ≅ a•`, under four letter facts that hold at the canonical ones:

* **Reduction (M1).** Both forced references are the direct reading `canonW β = R_{I⊗I} ◁ refbR β⁻¹` as soon as the two level loops close
  (`wEndL_of_phiEnd`, `wEndR_of_phi'End`): the W- and Ψ-level junctions (`Ω_I`, `υ`, `θ₁`, `refUbUR/refUbR`, `refbUR/refRb`, `refRL`) close by
  naturality alone, so `mStock_eq_refl_of_loops : phiEnd = 𝟙 → phi'End = 𝟙 → mStock = 𝟙`.
* **Step A.** The forced end reference of the Φ-chain is Stay's `Φ_I` with the hexagon `S` replaced by its stock trivialisation
  `refSTgt β ; refSSrc b₂a⁻¹` (`phiTriv β b₂a`), run backwards, then `refPhi₀ β` (`phiEnd_stock`), once `b_{(R_I,U)}` (`bHatRU`) and
  `R_{b•}` (`rHatBInv`) have class `0`; the mirror `phi'End_stock` for Φ' with `bHatUL`, `lHatBInv`. A letter of class `0` at references
  `ρ₁, ρ₂` is the reference transport `ρ₁ ; ρ₂⁻¹` (`letter_eq_of_relClass_refl`).
* **Step B.** `phiTriv β b₂a = refPhi₀ β` (`phiTriv_eq`) and `phi'Triv β b₂'ā = refPhi'₀ β` (`phi'Triv_eq`): Stay's chains with the braiding
  trivialised are the direct β-trivialisations. The braid letters cancel by interchange (`exchange_cancel_right/left`), the mate
  `braidInvTriv β` against `η^b` and `β`, and the ⊗-pseudofunctor axioms for the whiskered units `η^{b⊗U}`, `η^{U⊗b}` against the letterwise
  trivialisations (`mapComp_unit_triv`, `unit_triv_bU`, `unit_triv_Ub`); the unit skeleton closes by the RIGHT triangle of `a ⊣ a•` on the
  Φ side and the LEFT triangle on the Φ' side (`assocUnit_assocCounit_right/left`, DS's `AssocEquivTriangles`), the definitions of `θ₂`,
  `Ω_I`, `assocTensorLunit`, `leftTwoUnitorAssocInv`, and `U ⊗ υ` against itself. Coherence steps by `bicategory`.
* **Result.** `mStock_eq_refl (hb : bHatRU β b₂a = 𝟙) (hr : rHatBInv β = 𝟙) (hb' : bHatUL β b₂'ā = 𝟙) (hl : lHatBInv β = 𝟙) : mStock β b₂a b₂'ā = 𝟙`.
  No unit identity T1, T2(I) or T3 enters `m`. The four hypotheses are landed facts at BL's canonical `b₂aTriv β`, `b₂'āTriv β`
  (`rHatBInv_eq_refl`, `lHatBInv_eq_refl` in `UnitResidualZeros`; `bHatRU_eq_bHatLU` in `UnitResidualBraidNat` with `bHatLU_b₂aTriv`,
  `bHatUL_b₂'āTriv` in `UnitResidualConstituents`), which the closing module instantiates; this module stays below them (imports Refs only).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory LetterStock

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-! ### Generic lemmas: letters of class `0`, interchange cancellations, a unit against a letterwise trivialisation -/

omit [BraidedMonoidalBicategoryHexStructWeak B] in
/-- A letter whose class at references `ρ₁`, `ρ₂` is `0` is the reference transport `ρ₁ ; ρ₂⁻¹` (`autClass_injective`). -/
theorem letter_eq_of_relClass_refl {X Y : B} {V : X ⟶ Y} {V' : Y ⟶ X} (ε : V ≫ V' ≅ 𝟙 X) (η : 𝟙 Y ≅ V' ≫ V) {w₁ w₂ : X ⟶ Y}
    (ρ₁ : w₁ ≅ V) (ρ₂ : w₂ ≅ V) (θ : w₁ ≅ w₂) (h : relClass ε ρ₁ ρ₂ θ = Iso.refl (𝟙 X)) : θ = ρ₁ ≪≫ ρ₂.symm := by
  unfold relClass at h
  rw [← autClass_refl ε] at h
  have h1 := autClass_injective ε η h
  have h2 := congrArg Iso.hom h1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom] at h2
  ext
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [Iso.inv_comp_eq, Category.comp_id] at h2
  rw [Iso.eq_comp_inv]
  exact h2

omit [BraidedMonoidalBicategoryHexStructWeak B] in
/-- A letter `θ : 𝟙 ≅ i` inserted on the right, a cell on the rest of the word, the letter removed: the cell alone. -/
theorem exchange_cancel_right {X Y : B} {W₁ W₂ : X ⟶ Y} (Y₀ : W₁ ⟶ W₂) {i : Y ⟶ Y} (θ : 𝟙 Y ≅ i) :
    W₁ ◁ θ.hom ≫ Y₀ ▷ i ≫ W₂ ◁ θ.inv = Y₀ ▷ 𝟙 Y := by
  rw [whisker_exchange_assoc, Bicategory.whiskerLeft_hom_inv, Category.comp_id]

omit [BraidedMonoidalBicategoryHexStructWeak B] in
/-- A letter `φ : f ≅ g` undone on the left, a cell on the rest of the word, the letter redone: the cell alone. -/
theorem exchange_cancel_left {X Y Z : B} {f g : X ⟶ Y} (φ : f ≅ g) {h k : Y ⟶ Z} (Z₀ : h ⟶ k) :
    φ.inv ▷ h ≫ f ◁ Z₀ ≫ φ.hom ▷ k = g ◁ Z₀ := by
  rw [← whisker_exchange_assoc, inv_hom_whiskerRight, Category.comp_id]

omit [BraidedMonoidalBicategoryHexStructWeak B] in
/-- **A unit against the letterwise trivialisation under a pseudofunctor.** For `η : 𝟙 ≅ s ≫ s'`, `φ : s ≅ 𝟙` and the mate
`φ' := λ_⁻¹ ; φ⁻¹ ▷ s' ; η⁻¹ : s' ≅ 𝟙`: `F η` (conjugated by `ι⁻¹`, `χ`) followed by `(F φ ; ι) ▷ F s' ; λ_ ; F φ' ; ι` is the identity
(naturality of `χ` in the 2-cell `φ`, the unit axiom `χ_{𝟙,s'} ; ι ▷ F s' ; λ_ = F λ_`, and the definition of the mate). -/
theorem mapComp_unit_triv {C : Type*} [Bicategory C] (F : B ⥤ᵖ C) {a : B} {s s' : a ⟶ a} (η : 𝟙 a ≅ s ≫ s') (φ : s ≅ 𝟙 a) :
    (F.mapId a).inv ≫ F.map₂ η.hom ≫ (F.mapComp s s').hom ≫ (F.map₂ φ.hom ≫ (F.mapId a).hom) ▷ F.map s' ≫
        (λ_ (F.map s')).hom ≫ F.map₂ ((λ_ s').inv ≫ φ.inv ▷ s' ≫ η.inv) ≫ (F.mapId a).hom = 𝟙 (𝟙 (F.obj a)) := by
  have hn : (F.mapComp s s').hom ≫ F.map₂ φ.hom ▷ F.map s' = F.map₂ (φ.hom ▷ s') ≫ (F.mapComp (𝟙 a) s').hom := by
    rw [F.map₂_whisker_right]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% hn, F.whiskerRight_mapId_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp,
    hom_inv_whiskerRight_assoc, Iso.hom_inv_id, PrelaxFunctor.map₂_id, Category.id_comp, Iso.inv_hom_id]

/-! ### M1: the reduction to the two level loops -/

section Reduction
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))
  (b₂a : braid (unitObj B ⊗ unitObj B) (unitObj B) ≅ assoc (unitObj B) (unitObj B) (unitObj B))
  (b₂'ā : braid (unitObj B) (unitObj B ⊗ unitObj B) ≅ assocInv (unitObj B) (unitObj B) (unitObj B))

/-- The direct stock reading of `R_{I⊗I} ⊙ R_I ≅ R_{I⊗I} ⊙ (b ⊙ R_I)`: `R_{I⊗I} ◁ refbR⁻¹`. -/
def canonW : runit (I ⊗ I) ≫ runit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) := whiskerLeftIso _ (refbR β).symm

theorem refPhi₀_inv_refUbUR : (refPhi₀ β).inv ≫ (refUbUR β).hom = unitorsAgreeStep₁.hom := by
  unfold refPhi₀ refUbUR refUL
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

theorem refPhi'₀_inv_refbULU : (refPhi'₀ β).inv ≫ (refbULU β).hom = refRU.hom := by
  unfold refPhi'₀ refbULU
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

theorem wEndL_of_phiEnd (h : (stockData β b₂a b₂'ā).phiEnd = Iso.refl _) :
    (stockData β b₂a b₂'ā).wEndL = canonW β := by
  ext
  simp only [RefData.wEndL, RefData.wRef5, RefData.wRef4, RefData.psiEnd, RefData.psiRef3, RefData.psiRef2, RefData.psiRef1,
    RefData.wRef2, RefData.wRef1, h]
  simp only [stockData, canonW, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_symm_eq, Category.id_comp, Category.comp_id, id_whiskerRight, whiskerLeft_id]
  rw [← whiskerLeft_comp_assoc (assoc I I I) ((refPhi₀ β).inv ▷ lunit I) ((refUbUR β).hom ▷ lunit I),
    ← comp_whiskerRight (refPhi₀ β).inv (refUbUR β).hom, refPhi₀_inv_refUbUR]
  unfold refULL refUbRL refUL refLL refLbR refRL refLI
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  simp only [inv_hom_whiskerRight_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  rw [← comp_whiskerLeft_assoc, ← whisker_exchange_assoc, inv_hom_whiskerRight, Category.comp_id, ← whiskerLeft_comp,
    Iso.inv_hom_id_assoc]

theorem wEndR_of_phi'End (h : (stockData β b₂a b₂'ā).phi'End = Iso.refl _) :
    (stockData β b₂a b₂'ā).wEndR = canonW β := by
  ext
  simp only [RefData.wEndR, RefData.psi'Ref3, RefData.psi'Ref2, RefData.psi'Ref1, RefData.wRef'7, RefData.wRef'6, RefData.wRef'5,
    RefData.wRef'4, RefData.wRef'3, RefData.wRef'2, RefData.wRef'1, h]
  simp only [stockData, canonW, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_symm_eq, Category.id_comp, Category.comp_id, id_whiskerRight, whiskerLeft_id]
  rw [← comp_whiskerRight_assoc (refPhi'₀ β).inv (refbULU β).hom, refPhi'₀_inv_refbULU]
  unfold refRUR refbLUR refRL refLI
  simp only [whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_hom, inv_hom_whiskerRight_assoc]
  rw [← comp_whiskerLeft_assoc, ← whisker_exchange_assoc, inv_hom_whiskerRight_assoc, ← whisker_exchange_assoc,
    hom_inv_whiskerRight_assoc, comp_whiskerLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  unfold refRbL refbL refbR refLI
  simp only [whiskerLeftIso_inv, Iso.trans_inv, whiskerRightIso_inv, Category.assoc]
  rw [← whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← whisker_exchange, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

/-- **`m = 0` once the two level loops close**: `mStock β b₂a b₂'ā = 0` when the forced end references of the Φ- and Φ'-chains at the stock are the
identities (`wEndL_of_phiEnd`, `wEndR_of_phi'End`: both forced references of `R_{I⊗I} ⊙ R_I` are then the direct reading `canonW β`). -/
theorem mStock_eq_refl_of_loops (h : (stockData β b₂a b₂'ā).phiEnd = Iso.refl _) (h' : (stockData β b₂a b₂'ā).phi'End = Iso.refl _) :
    mStock β b₂a b₂'ā = Iso.refl _ := by
  unfold mStock RefData.mW
  rw [wEndL_of_phiEnd β b₂a b₂'ā h, wEndR_of_phi'End β b₂a b₂'ā h']
  exact relClass_refl _ _

/-! ### Step A: the forced end references are the trivialised chains run backwards -/

/-- **`Φ_I` with the hexagon `S_{I,I,I}` replaced by its stock trivialisation** `refSTgt β ; refSSrc b₂a⁻¹ : hexSTgt ≅ a• ≅ hexSSrc`
(`braidUnitUPhiIso I` letter for letter, Φ3 excepted). -/
def phiTriv : (𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I) ≅ 𝟙 I ⊗ₘ lunit I :=
  Iso.refl _ ≪⊗≫
  whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braid I I) (assocCounit I I I).symm) (𝟙 I ⊗ₘ runit I) ≪⊗≫
  whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braid I I)
    (whiskerLeftIso (assocInv I I I) (whiskerRightEquivUnit (braidUnit I I) I))) (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≪⊗≫
  whiskerRightIso (refSTgt β ≪≫ (refSSrc b₂a).symm) ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≪⊗≫
  whiskerLeftIso (hexSSrc I I I) (whiskerLeftIso (braidInv I I ⊗ₘ 𝟙 I) (rightTwoUnitor I I).symm) ≪⊗≫
  whiskerLeftIso (hexSSrc I I I) (runitNat (braidInv I I)) ≪⊗≫
  whiskerLeftIso (hexSSrc I I I) (whiskerRightIso (rightTwoUnitor I I) (braidInv I I)) ≪⊗≫
  whiskerLeftIso (assocInv I I I ≫ braid (I ⊗ I) I) (whiskerRightIso (assocCounit I I I) ((𝟙 I ⊗ₘ runit I) ≫ braidInv I I)) ≪⊗≫
  whiskerLeftIso (assocInv I I I) (whiskerRightIso (braidNat (runit I) (𝟙 I)).symm (braidInv I I)) ≪⊗≫
  whiskerLeftIso (assocInv I I I ≫ (runit I ⊗ₘ 𝟙 I)) (braidUnit I I).symm ≪⊗≫
  whiskerLeftIso (assocInv I I I) (middleTwoUnitor I I) ≪⊗≫
  whiskerRightIso (assocCounit I I I) (𝟙 I ⊗ₘ lunit I) ≪⊗≫
  Iso.refl _

/-- The forced end reference of the Φ-chain at the stock is the trivialised `Φ_I` run backwards, then `refPhi₀ β`, once the two letters
`b_{(R_I,U)}` and `R_{b•}` have class `0` at the stock (F1, F2). -/
theorem phiEnd_stock (hb : bHatRU β b₂a = Iso.refl _) (hr : rHatBInv β = Iso.refl _) :
    (stockData β b₂a b₂'ā).phiEnd = (phiTriv β b₂a).symm ≪≫ refPhi₀ β := by
  have hF1 := letter_eq_of_relClass_refl runitIICounit runitIIUnit _ _ _ hb
  have hF2 := letter_eq_of_relClass_refl runitIICounit runitIIUnit _ _ _ hr
  ext
  simp only [RefData.phiEnd, RefData.phiRef11, RefData.phiRef10, RefData.phiRef9, RefData.phiRef8, RefData.phiRef7, RefData.phiRef6,
    RefData.phiRef5, RefData.phiRef4, RefData.phiRef3, RefData.phiRef2, RefData.phiRef1, stockData, phiTriv, hF1, hF2, refRU,
    bicategoricalIsoComp]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.id_comp, Category.comp_id, id_whiskerRight, whiskerLeft_id,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  simp only [Bicategory.whiskerLeft_hom_inv_assoc]
  bicategory

/-- **`Φ'_I` with the hexagon `R_{I,I,I}` replaced by its stock trivialisation** `refRTgt β ; refRSrc b₂'ā⁻¹ : hexRTgt ≅ a ≅ hexRSrc`
(`braidUnitZetaPhiIso I` letter for letter, Φ'3 excepted). -/
def phi'Triv : (braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ runit I ⊗ₘ 𝟙 I :=
  Iso.refl _ ≪⊗≫
  whiskerRightIso (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) (assocUnit I I I)) (lunit I ⊗ₘ 𝟙 I) ≪⊗≫
  whiskerRightIso (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) (whiskerLeftIso (assoc I I I) (whiskerLeftEquivUnit I (braidUnit I I))))
    (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ≪⊗≫
  whiskerRightIso (refRTgt β ≪≫ (refRSrc b₂'ā).symm) ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ≪⊗≫
  whiskerLeftIso (hexRSrc I I I) (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (whiskerLeftIso (assocInv I I I) (leftTwoUnitor I I))) ≪⊗≫
  whiskerLeftIso (hexRSrc I I I) (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (whiskerRightIso (assocCounit I I I) (lunit (I ⊗ I)))) ≪⊗≫
  whiskerLeftIso (hexRSrc I I I) (lunitNat (braidInv I I)) ≪⊗≫
  whiskerLeftIso (assoc I I I ≫ braid I (I ⊗ I)) (whiskerRightIso (leftTwoUnitor I I).symm (braidInv I I)) ≪⊗≫
  whiskerLeftIso (assoc I I I) (whiskerRightIso (braidNat (𝟙 I) (lunit I)).symm (braidInv I I)) ≪⊗≫
  whiskerLeftIso (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I)) (braidUnit I I).symm ≪⊗≫
  (middleTwoUnitor I I).symm ≪⊗≫
  Iso.refl _

/-- The mirror: the forced end reference of the Φ'-chain at the stock is the trivialised `Φ'_I` run backwards, then `refPhi'₀ β`, once
`b_{(U,L_I)}` and `L_{b•}` have class `0` at the stock (F1', F2'). -/
theorem phi'End_stock (hb : bHatUL β b₂'ā = Iso.refl _) (hl : lHatBInv β = Iso.refl _) :
    (stockData β b₂a b₂'ā).phi'End = (phi'Triv β b₂'ā).symm ≪≫ refPhi'₀ β := by
  have hF1 := letter_eq_of_relClass_refl lunitIICounit lunitIIUnit _ _ _ hb
  have hF2 := letter_eq_of_relClass_refl lunitIICounit lunitIIUnit _ _ _ hl
  have hla : leftTwoUnitor I I = refLU ≪≫ refAL.symm := by
    ext; simp [refLU]
  ext
  simp only [RefData.phi'End, RefData.phi'Ref10, RefData.phi'Ref9, RefData.phi'Ref8, RefData.phi'Ref7, RefData.phi'Ref6,
    RefData.phi'Ref5, RefData.phi'Ref4, RefData.phi'Ref3, RefData.phi'Ref2, RefData.phi'Ref1, stockData, phi'Triv, hF1, hF2, refRU, hla,
    bicategoricalIsoComp]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.id_comp, Category.comp_id, id_whiskerRight, whiskerLeft_id,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  simp only [Iso.hom_inv_id_assoc]

end Reduction

/-! ### Step B, Φ side -/

section Phi
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))
  (b₂a : braid (unitObj B ⊗ unitObj B) (unitObj B) ≅ assoc (unitObj B) (unitObj B) (unitObj B))

/-- **Φ4 ; Φ5 ; Φ6 at the stock** (F2: `R_{b•}` is its stock transport): moving `b•U` across `R_{I⊗I}` is the letterwise trivialisation
`trivbInvU β ▷ _ ; λ_ ; ρ_⁻¹ ; _ ◁ braidInvTriv β⁻¹`, the two `ρ_{I,I}` cancelling across it. -/
theorem phi456_hom (hr : rHatBInv β = Iso.refl _) :
    (braidInv I I ⊗ₘ 𝟙 I) ◁ (rightTwoUnitor I I).inv ≫ (runitNat (braidInv I I)).hom ≫ (rightTwoUnitor I I).hom ▷ braidInv I I =
      (trivbInvU β).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫
        (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ◁ (braidInvTriv β).inv := by
  have hF2 := letter_eq_of_relClass_refl runitIICounit runitIIUnit _ _ _ hr
  rw [hF2]
  unfold refbInvUR refRbInv ctxD3
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_inv, Category.assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    inv_hom_whiskerRight, Category.comp_id]

/-- **Φ8 ; Φ9 ; Φ10 at the stock** (F1: `b_{(R_I,U)}` is its stock transport, `bHatRU = 0`): `(b₂ ≫ UR) ≫ b• → a ≫ UL` is
`(b₂a ▷ UR ; a ◁ (U ⊗ υ⁻¹)) ▷ b•`, then `b•` killed by `braidInvTriv β`; the `μ_{I,I}` and the `ρ_{I,I}` cancel. -/
theorem phi8910_hom (hb : bHatRU β b₂a = Iso.refl _) :
    (braidNat (runit I) (𝟙 I)).inv ▷ braidInv I I ≫ (α_ _ _ _).hom ≫ (runit I ⊗ₘ 𝟙 I) ◁ (braidUnit I I).inv ≫ (ρ_ _).hom ≫
        (middleTwoUnitor I I).hom =
      (b₂a.hom ▷ (𝟙 I ⊗ₘ runit I) ≫ assoc I I I ◁ (tensorLeftIso₁₁ I unitorsAgreeIso).inv) ▷ braidInv I I ≫
        (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I)) ◁ (braidInvTriv β).hom ≫ (ρ_ _).hom := by
  have hF1 := letter_eq_of_relClass_refl runitIICounit runitIIUnit _ _ _ hb
  rw [hF1]
  unfold refRUb refB₂UR refAUR refRU refAUL assocTensorLunit braidInvTriv
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerLeftIso_hom,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp, inv_hom_whiskerRight_assoc]
  calc _ = b₂a.hom ▷ (𝟙 I ⊗ₘ runit I) ▷ braidInv I I ≫ (assoc I I I ◁ (tensorLeftIso₁₁ I unitorsAgreeIso).inv) ▷ braidInv I I ≫
          (middleTwoUnitor I I).inv ▷ braidInv I I ≫
          (runit I ⊗ₘ 𝟙 I) ◁ ((λ_ (braidInv I I)).inv ≫ β.inv ▷ braidInv I I ≫ (braidUnit I I).inv) ≫
          (ρ_ (runit I ⊗ₘ 𝟙 I)).hom ≫ (middleTwoUnitor I I).hom := by
        bicategory
    _ = b₂a.hom ▷ (𝟙 I ⊗ₘ runit I) ▷ braidInv I I ≫ (assoc I I I ◁ (tensorLeftIso₁₁ I unitorsAgreeIso).inv) ▷ braidInv I I ≫
          (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I)) ◁ ((λ_ (braidInv I I)).inv ≫ β.inv ▷ braidInv I I ≫ (braidUnit I I).inv) ≫
          (middleTwoUnitor I I).inv ▷ 𝟙 (I ⊗ I) ≫ (ρ_ (runit I ⊗ₘ 𝟙 I)).hom ≫ (middleTwoUnitor I I).hom := by
        rw [← whisker_exchange_assoc]
    _ = _ := by
        rw [rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
        simp only [whiskerLeft_comp, Category.assoc]

/-- **The tail of the trivialised `Φ_I`** (`refSSrc b₂a⁻¹ ▷ ctx`, then Φ4 … Φ11) at the stock: kill `b•U` by `trivbInvU β`, then `ε^a`, then
`U ⊗ υ⁻¹`. -/
theorem phiTail_hom (hb : bHatRU β b₂a = Iso.refl _) (hr : rHatBInv β = Iso.refl _) :
    (refSSrc b₂a).inv ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
      hexSSrc I I I ◁ (braidInv I I ⊗ₘ 𝟙 I) ◁ (rightTwoUnitor I I).inv ⊗≫
      hexSSrc I I I ◁ (runitNat (braidInv I I)).hom ⊗≫
      hexSSrc I I I ◁ (rightTwoUnitor I I).hom ▷ braidInv I I ⊗≫
      (assocInv I I I ≫ braid (I ⊗ I) I) ◁ (assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ runit I) ≫ braidInv I I) ⊗≫
      assocInv I I I ◁ (braidNat (runit I) (𝟙 I)).inv ▷ braidInv I I ⊗≫
      (assocInv I I I ≫ (runit I ⊗ₘ 𝟙 I)) ◁ (braidUnit I I).inv ⊗≫
      assocInv I I I ◁ (middleTwoUnitor I I).hom ⊗≫
      (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ lunit I) ⊗≫ 𝟙 (𝟙 I ⊗ₘ lunit I) =
    assocInv I I I ◁ ((trivbInvU β).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≫ (λ_ _).hom) ⊗≫
      (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ runit I) ⊗≫ (tensorLeftIso₁₁ I unitorsAgreeIso).inv := by
  calc _ = (refSSrc b₂a).inv ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        hexSSrc I I I ◁ ((braidInv I I ⊗ₘ 𝟙 I) ◁ (rightTwoUnitor I I).inv ≫ (runitNat (braidInv I I)).hom ≫
          (rightTwoUnitor I I).hom ▷ braidInv I I) ⊗≫
        (assocInv I I I ≫ braid (I ⊗ I) I) ◁ (assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ runit I) ≫ braidInv I I) ⊗≫
        assocInv I I I ◁ ((braidNat (runit I) (𝟙 I)).inv ▷ braidInv I I ≫ (α_ _ _ _).hom ≫
          (runit I ⊗ₘ 𝟙 I) ◁ (braidUnit I I).inv ≫ (ρ_ _).hom ≫ (middleTwoUnitor I I).hom) ⊗≫
        (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ lunit I) ⊗≫ 𝟙 (𝟙 I ⊗ₘ lunit I) := by
        bicategory
    _ = (ρ_ (assocInv I I I)).inv ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        assocInv I I I ◁ ((assocUnit I I I).hom ≫ b₂a.inv ▷ assocInv I I I) ▷
          ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        hexSSrc I I I ◁ ((trivbInvU β).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≫ (λ_ _).hom) ⊗≫
        ((hexSSrc I I I ≫ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I))) ◁ (braidInvTriv β).symm.hom ≫
          (𝟙 _ ⊗≫ (assocInv I I I ≫ braid (I ⊗ I) I) ◁ ((assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ runit I)) ⊗≫
            assocInv I I I ◁ (b₂a.hom ▷ (𝟙 I ⊗ₘ runit I) ≫ assoc I I I ◁ (tensorLeftIso₁₁ I unitorsAgreeIso).inv) ⊗≫ 𝟙 _ :
              hexSSrc I I I ≫ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⟶ assocInv I I I ≫ (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I))) ▷ braidInv I I ≫
          (assocInv I I I ≫ (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I))) ◁ (braidInvTriv β).symm.inv) ⊗≫
        (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ lunit I) ⊗≫ 𝟙 (𝟙 I ⊗ₘ lunit I) := by
        rw [phi456_hom β hr, phi8910_hom β b₂a hb]
        unfold refSSrc
        simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Iso.symm_hom]
        bicategory
    _ = (ρ_ (assocInv I I I)).inv ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        assocInv I I I ◁ ((assocUnit I I I).hom ≫ b₂a.inv ▷ assocInv I I I) ▷
          ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        hexSSrc I I I ◁ ((trivbInvU β).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≫ (λ_ _).hom) ⊗≫
        (𝟙 _ ⊗≫ (assocInv I I I ≫ braid (I ⊗ I) I) ◁ ((assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ runit I)) ⊗≫
            assocInv I I I ◁ (b₂a.hom ▷ (𝟙 I ⊗ₘ runit I) ≫ assoc I I I ◁ (tensorLeftIso₁₁ I unitorsAgreeIso).inv) ⊗≫ 𝟙 _ :
              hexSSrc I I I ≫ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⟶ assocInv I I I ≫ (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I))) ▷ 𝟙 (I ⊗ I) ⊗≫
        (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ lunit I) ⊗≫ 𝟙 (𝟙 I ⊗ₘ lunit I) := by
        rw [exchange_cancel_right]
    _ = (ρ_ (assocInv I I I)).inv ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        assocInv I I I ◁ ((assocUnit I I I).hom ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I))) ⊗≫
        assocInv I I I ◁ (b₂a.inv ▷ (assocInv I I I ≫ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I))) ≫
          braid (I ⊗ I) I ◁ (𝟙 _ ⊗≫ assocInv I I I ◁ ((trivbInvU β).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≫ (λ_ _).hom) ⊗≫
            (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ runit I) ⊗≫ 𝟙 _ :
              assocInv I I I ≫ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⟶ 𝟙 I ⊗ₘ runit I) ≫
          b₂a.hom ▷ (𝟙 I ⊗ₘ runit I)) ⊗≫
        assocInv I I I ◁ assoc I I I ◁ (tensorLeftIso₁₁ I unitorsAgreeIso).inv ⊗≫
        (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ lunit I) ⊗≫ 𝟙 (𝟙 I ⊗ₘ lunit I) := by
        bicategory
    _ = (ρ_ (assocInv I I I)).inv ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        assocInv I I I ◁ ((assocUnit I I I).hom ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I))) ⊗≫
        assocInv I I I ◁ (assoc I I I ◁ (𝟙 _ ⊗≫ assocInv I I I ◁ ((trivbInvU β).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≫ (λ_ _).hom) ⊗≫
            (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ runit I) ⊗≫ 𝟙 _ :
              assocInv I I I ≫ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⟶ 𝟙 I ⊗ₘ runit I)) ⊗≫
        assocInv I I I ◁ assoc I I I ◁ (tensorLeftIso₁₁ I unitorsAgreeIso).inv ⊗≫
        (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ lunit I) ⊗≫ 𝟙 (𝟙 I ⊗ₘ lunit I) := by
        rw [exchange_cancel_left]
    _ = (ρ_ (assocInv I I I)).inv ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        assocInv I I I ◁ ((assocUnit I I I).hom ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I))) ⊗≫
        ((assocInv I I I ≫ assoc I I I) ◁ ((𝟙 _ ⊗≫ assocInv I I I ◁ ((trivbInvU β).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≫ (λ_ _).hom) ⊗≫
            (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ runit I) ⊗≫ 𝟙 _ :
              assocInv I I I ≫ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⟶ 𝟙 I ⊗ₘ runit I) ≫
            (tensorLeftIso₁₁ I unitorsAgreeIso).inv) ≫
          (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ lunit I)) ⊗≫ 𝟙 (𝟙 I ⊗ₘ lunit I) := by
        bicategory
    _ = (ρ_ (assocInv I I I)).inv ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        assocInv I I I ◁ ((assocUnit I I I).hom ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I))) ⊗≫
        ((assocCounit I I I).hom ▷ (assocInv I I I ≫ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I))) ≫
          𝟙 (I ⊗ (I ⊗ I)) ◁ ((𝟙 _ ⊗≫ assocInv I I I ◁ ((trivbInvU β).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≫ (λ_ _).hom) ⊗≫
            (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ runit I) ⊗≫ 𝟙 _ :
              assocInv I I I ≫ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⟶ 𝟙 I ⊗ₘ runit I) ≫
            (tensorLeftIso₁₁ I unitorsAgreeIso).inv)) ⊗≫ 𝟙 (𝟙 I ⊗ₘ lunit I) := by
        rw [whisker_exchange]
    _ = (ρ_ (assocInv I I I)).inv ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        (assocInv I I I ◁ (assocUnit I I I).hom ≫ (α_ (assocInv I I I) (assoc I I I) (assocInv I I I)).inv ≫
          (assocCounit I I I).hom ▷ assocInv I I I) ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        𝟙 (I ⊗ (I ⊗ I)) ◁ ((𝟙 _ ⊗≫ assocInv I I I ◁ ((trivbInvU β).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≫ (λ_ _).hom) ⊗≫
            (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ runit I) ⊗≫ 𝟙 _ :
              assocInv I I I ≫ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⟶ 𝟙 I ⊗ₘ runit I) ≫
            (tensorLeftIso₁₁ I unitorsAgreeIso).inv) ⊗≫ 𝟙 (𝟙 I ⊗ₘ lunit I) := by
        bicategory
    _ = _ := by
        rw [assocUnit_assocCounit_right]
        bicategory

/-- **`η^{b⊗U}` against the letterwise trivialisation**: `whiskerRightEquivUnit η^b I ; (trivbU β ▷ b•U) ; λ_ ; trivbInvU β = 𝟙`
(`mapComp_unit_triv` for `− ⊗ I`; `braidInvTriv β` is the mate of `β`). -/
theorem unit_triv_bU :
    (whiskerRightEquivUnit (braidUnit I I) I).hom ≫ (Shuffle22.trivbU β).hom ▷ (braidInv I I ⊗ₘ 𝟙 I) ≫
        (λ_ (braidInv I I ⊗ₘ 𝟙 I)).hom ≫ (trivbInvU β).hom = 𝟙 (𝟙 ((I ⊗ I) ⊗ I)) := by
  have h : ((tensorFun B).mapId (I ⊗ I, I)).inv ≫ (tensorFun B).map₂ ((braidUnit I I).hom ×ₘ 𝟙 (𝟙 I)) ≫
      (tensorRightComp (braid I I) (braidInv I I) I).inv ≫
      ((tensorFun B).map₂ (β.hom ×ₘ 𝟙 (𝟙 I)) ≫ ((tensorFun B).mapId (I ⊗ I, I)).hom) ▷ (braidInv I I ⊗ₘ 𝟙 I) ≫
      (λ_ (braidInv I I ⊗ₘ 𝟙 I)).hom ≫
      (tensorFun B).map₂ (((λ_ (braidInv I I)).inv ≫ β.inv ▷ braidInv I I ≫ (braidUnit I I).inv) ×ₘ 𝟙 (𝟙 I)) ≫
      ((tensorFun B).mapId (I ⊗ I, I)).hom = 𝟙 (𝟙 ((I ⊗ I) ⊗ I)) := by
    have h0 := mapComp_unit_triv (tensorRight I) (braidUnit I I) β
    simp only [tensorRight_mapId, tensorRight_mapComp_eq, Iso.symm_hom] at h0
    exact h0
  have e : (whiskerRightEquivUnit (braidUnit I I) I).hom =
      ((tensorFun B).mapId (I ⊗ I, I)).inv ≫ (tensorFun B).map₂ ((braidUnit I I).hom ×ₘ 𝟙 (𝟙 I)) ≫
        (tensorRightComp (braid I I) (braidInv I I) I).inv := by
    rw [whiskerRightEquivUnit_hom_eq, tensorRight_mapId, tensorRight_mapComp_eq]
    rfl
  rw [e]
  unfold Shuffle22.trivbU trivbInvU braidInvTriv
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom,
    comp_whiskerRight, Category.assoc] at h ⊢
  exact h

/-- **The trivialised `Φ_I` is the direct trivialisation**: `phiTriv β b₂a = refPhi₀ β` whenever `b_{(R_I,U)}` and `R_{b•}` have class `0`
at the stock (true at the canonical `b₂aTriv β`). -/
theorem phiTriv_eq (hb : bHatRU β b₂a = Iso.refl _) (hr : rHatBInv β = Iso.refl _) : phiTriv β b₂a = refPhi₀ β := by
  ext
  simp only [phiTriv, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id, Category.assoc, comp_whiskerRight]
  calc _ = 𝟙 ((𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫ ((𝟙 I ⊗ₘ braid I I) ◁ (assocCounit I I I).inv) ▷ (𝟙 I ⊗ₘ runit I) ⊗≫
        ((𝟙 I ⊗ₘ braid I I) ◁ assocInv I I I ◁ (whiskerRightEquivUnit (braidUnit I I) I).hom) ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        (refSTgt β).hom ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        ((refSSrc b₂a).inv ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
          hexSSrc I I I ◁ (braidInv I I ⊗ₘ 𝟙 I) ◁ (rightTwoUnitor I I).inv ⊗≫
          hexSSrc I I I ◁ (runitNat (braidInv I I)).hom ⊗≫
          hexSSrc I I I ◁ (rightTwoUnitor I I).hom ▷ braidInv I I ⊗≫
          (assocInv I I I ≫ braid (I ⊗ I) I) ◁ (assocCounit I I I).hom ▷ ((𝟙 I ⊗ₘ runit I) ≫ braidInv I I) ⊗≫
          assocInv I I I ◁ (braidNat (runit I) (𝟙 I)).inv ▷ braidInv I I ⊗≫
          (assocInv I I I ≫ (runit I ⊗ₘ 𝟙 I)) ◁ (braidUnit I I).inv ⊗≫
          assocInv I I I ◁ (middleTwoUnitor I I).hom ⊗≫
          (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ lunit I) ⊗≫ 𝟙 (𝟙 I ⊗ₘ lunit I)) := by
        bicategory
    _ = 𝟙 ((𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫ ((𝟙 I ⊗ₘ braid I I) ◁ (assocCounit I I I).inv) ▷ (𝟙 I ⊗ₘ runit I) ⊗≫
        ((𝟙 I ⊗ₘ braid I I) ◁ assocInv I I I ◁ (whiskerRightEquivUnit (braidUnit I I) I).hom) ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        (refSTgt β).hom ▷ ((braidInv I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        (assocInv I I I ◁ ((trivbInvU β).hom ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≫ (λ_ _).hom) ⊗≫
          (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ runit I) ⊗≫ (tensorLeftIso₁₁ I unitorsAgreeIso).inv) := by
        rw [phiTail_hom β b₂a hb hr]
    _ = 𝟙 ((𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫ ((𝟙 I ⊗ₘ braid I I) ◁ (assocCounit I I I).inv) ▷ (𝟙 I ⊗ₘ runit I) ⊗≫
        ((𝟙 I ⊗ₘ braid I I) ◁ (assocInv I I I ◁ (whiskerRightEquivUnit (braidUnit I I) I).hom) ≫
          (Shuffle22.trivUb β).hom ▷ (assocInv I I I ≫ ((braid I I ⊗ₘ 𝟙 I) ≫ (braidInv I I ⊗ₘ 𝟙 I)))) ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        assocInv I I I ◁ (((Shuffle22.trivbU β).hom ▷ (braidInv I I ⊗ₘ 𝟙 I) ≫ (λ_ (braidInv I I ⊗ₘ 𝟙 I)).hom ≫ (trivbInvU β).hom) ▷
          (assoc I I I ≫ (𝟙 I ⊗ₘ runit I))) ⊗≫
        (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ runit I) ⊗≫ (tensorLeftIso₁₁ I unitorsAgreeIso).inv := by
        unfold refSTgt
        simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
        bicategory
    _ = 𝟙 ((𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫ ((𝟙 I ⊗ₘ braid I I) ◁ (assocCounit I I I).inv) ▷ (𝟙 I ⊗ₘ runit I) ⊗≫
        ((Shuffle22.trivUb β).hom ▷ (assocInv I I I ≫ 𝟙 ((I ⊗ I) ⊗ I)) ≫
          𝟙 (I ⊗ (I ⊗ I)) ◁ (assocInv I I I ◁ (whiskerRightEquivUnit (braidUnit I I) I).hom)) ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        assocInv I I I ◁ (((Shuffle22.trivbU β).hom ▷ (braidInv I I ⊗ₘ 𝟙 I) ≫ (λ_ (braidInv I I ⊗ₘ 𝟙 I)).hom ≫ (trivbInvU β).hom) ▷
          (assoc I I I ≫ (𝟙 I ⊗ₘ runit I))) ⊗≫
        (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ runit I) ⊗≫ (tensorLeftIso₁₁ I unitorsAgreeIso).inv := by
        rw [whisker_exchange]
    _ = 𝟙 ((𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫ ((𝟙 I ⊗ₘ braid I I) ◁ (assocCounit I I I).inv) ▷ (𝟙 I ⊗ₘ runit I) ⊗≫
        (Shuffle22.trivUb β).hom ▷ ((assocInv I I I ≫ 𝟙 ((I ⊗ I) ⊗ I)) ≫ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I))) ⊗≫
        assocInv I I I ◁ (((whiskerRightEquivUnit (braidUnit I I) I).hom ≫ (Shuffle22.trivbU β).hom ▷ (braidInv I I ⊗ₘ 𝟙 I) ≫
          (λ_ (braidInv I I ⊗ₘ 𝟙 I)).hom ≫ (trivbInvU β).hom) ▷ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I))) ⊗≫
        (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ runit I) ⊗≫ (tensorLeftIso₁₁ I unitorsAgreeIso).inv := by
        bicategory
    _ = 𝟙 ((𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        (((𝟙 I ⊗ₘ braid I I) ◁ (assocCounit I I I).inv) ≫ (Shuffle22.trivUb β).hom ▷ (assocInv I I I ≫ assoc I I I)) ▷ (𝟙 I ⊗ₘ runit I) ⊗≫
        (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ runit I) ⊗≫ (tensorLeftIso₁₁ I unitorsAgreeIso).inv := by
        rw [unit_triv_bU]
        bicategory
    _ = 𝟙 ((𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I)) ⊗≫
        ((Shuffle22.trivUb β).hom ▷ 𝟙 (I ⊗ (I ⊗ I)) ≫ 𝟙 (I ⊗ (I ⊗ I)) ◁ (assocCounit I I I).inv) ▷ (𝟙 I ⊗ₘ runit I) ⊗≫
        (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ runit I) ⊗≫ (tensorLeftIso₁₁ I unitorsAgreeIso).inv := by
        rw [whisker_exchange]
    _ = (Shuffle22.trivUb β).hom ▷ (𝟙 I ⊗ₘ runit I) ⊗≫ ((assocCounit I I I).inv ▷ (𝟙 I ⊗ₘ runit I) ≫ (assocCounit I I I).hom ▷ (𝟙 I ⊗ₘ runit I)) ⊗≫
        (tensorLeftIso₁₁ I unitorsAgreeIso).inv := by
        bicategory
    _ = _ := by
        rw [inv_hom_whiskerRight]
        unfold refPhi₀ refUR refUL
        simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
        have e : (tensorLeftIso₁₁ I unitorsAgreeIso.symm).hom = (tensorLeftIso₁₁ I unitorsAgreeIso).inv := rfl
        rw [e]
        bicategory

end Phi

/-! ### Step B, Φ' side -/

section Phi'
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))
  (b₂'ā : braid (unitObj B) (unitObj B ⊗ unitObj B) ≅ assocInv (unitObj B) (unitObj B) (unitObj B))

/-- **Φ'6 at the stock** (F2': `L_{b•}` is its stock transport): `trivUbInv β ▷ L₂ ; λ_ ; ρ_⁻¹ ; L₂ ◁ braidInvTriv β⁻¹`. -/
theorem phi'6_hom (hl : lHatBInv β = Iso.refl _) :
    (lunitNat (braidInv I I)).hom =
      (trivUbInv β).hom ▷ lunit (I ⊗ I) ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ lunit (I ⊗ I) ◁ (braidInvTriv β).inv := by
  have hF2 := letter_eq_of_relClass_refl lunitIICounit lunitIIUnit _ _ _ hl
  rw [hF2]
  unfold refUbInvL refLbInv ctxC3
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_inv, Category.assoc]

/-- **Φ'8 at the stock** (F1': `b_{(U,L_I)}` is its stock transport, `bHatUL = 0`). -/
theorem phi'8_hom (hb : bHatUL β b₂'ā = Iso.refl _) :
    (braidNat (𝟙 I) (lunit I)).inv =
      b₂'ā.hom ▷ (lunit I ⊗ₘ 𝟙 I) ≫ (leftTwoUnitorAssocInv I I).hom ≫ unitorsAgreeStep₁.inv ≫ (ρ_ _).inv ≫
        (𝟙 I ⊗ₘ lunit I) ◁ β.inv := by
  have hF1 := letter_eq_of_relClass_refl lunitIICounit lunitIIUnit _ _ _ hb
  rw [hF1]
  unfold refULb refB₂'LU refAInvLU refUL
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_inv, Category.assoc]

/-- **The tail of the trivialised `Φ'_I`** (`refRSrc b₂'ā⁻¹ ▷ ctx'`, then Φ'4 … Φ'10) at the stock: kill `U⊗b•` by `trivUbInv β`, then
`leftTwoUnitorAssocInv`, `θ₁⁻¹`, then `μ⁻¹`. -/
theorem phi'Tail_hom (hb : bHatUL β b₂'ā = Iso.refl _) (hl : lHatBInv β = Iso.refl _) :
    (refRSrc b₂'ā).inv ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
      hexRSrc I I I ◁ (𝟙 I ⊗ₘ braidInv I I) ◁ assocInv I I I ◁ (leftTwoUnitor I I).hom ⊗≫
      hexRSrc I I I ◁ (𝟙 I ⊗ₘ braidInv I I) ◁ (assocCounit I I I).hom ▷ lunit (I ⊗ I) ⊗≫
      hexRSrc I I I ◁ (lunitNat (braidInv I I)).hom ⊗≫
      (assoc I I I ≫ braid I (I ⊗ I)) ◁ (leftTwoUnitor I I).inv ▷ braidInv I I ⊗≫
      assoc I I I ◁ (braidNat (𝟙 I) (lunit I)).inv ▷ braidInv I I ⊗≫
      (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I)) ◁ (braidUnit I I).inv ⊗≫
      (middleTwoUnitor I I).inv =
    assoc I I I ◁ ((trivUbInv β).hom ▷ (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ≫ (λ_ _).hom ≫ (leftTwoUnitorAssocInv I I).hom ≫
        unitorsAgreeStep₁.inv) ⊗≫ (middleTwoUnitor I I).inv := by
  calc _ = (refRSrc b₂'ā).inv ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        hexRSrc I I I ◁ (𝟙 I ⊗ₘ braidInv I I) ◁ (leftTwoUnitorAssocInv I I).hom ⊗≫
        hexRSrc I I I ◁ (lunitNat (braidInv I I)).hom ⊗≫
        assoc I I I ◁ (braid I (I ⊗ I) ◁ (leftTwoUnitor I I).inv ▷ braidInv I I ≫ (α_ _ _ _).inv ≫
          (braidNat (𝟙 I) (lunit I)).inv ▷ braidInv I I ≫ (α_ _ _ _).hom ≫ (𝟙 I ⊗ₘ lunit I) ◁ (braidUnit I I).inv ≫ (ρ_ _).hom) ⊗≫
        (middleTwoUnitor I I).inv := by
        unfold leftTwoUnitorAssocInv
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = (ρ_ (assoc I I I)).inv ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        assoc I I I ◁ ((assocCounit I I I).inv ≫ b₂'ā.inv ▷ assoc I I I) ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        hexRSrc I I I ◁ (𝟙 I ⊗ₘ braidInv I I) ◁ (leftTwoUnitorAssocInv I I).hom ⊗≫
        hexRSrc I I I ◁ ((trivUbInv β).hom ▷ lunit (I ⊗ I) ≫ (λ_ _).hom) ⊗≫
        ((hexRSrc I I I ≫ lunit (I ⊗ I)) ◁ (braidInvTriv β).symm.hom ≫
          (𝟙 _ ⊗≫ assoc I I I ◁ (braid I (I ⊗ I) ◁ (leftTwoUnitor I I).inv) ⊗≫
            assoc I I I ◁ (b₂'ā.hom ▷ (lunit I ⊗ₘ 𝟙 I) ≫ (leftTwoUnitorAssocInv I I).hom ≫ unitorsAgreeStep₁.inv) ⊗≫ 𝟙 _ :
              hexRSrc I I I ≫ lunit (I ⊗ I) ⟶ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I)) ▷ braidInv I I ≫
          (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I)) ◁ (braidInvTriv β).symm.inv) ⊗≫
        (middleTwoUnitor I I).inv := by
        rw [phi'6_hom β hl, phi'8_hom β b₂'ā hb]
        unfold refRSrc braidInvTriv
        simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Iso.symm_hom, Iso.trans_hom, whiskerRightIso_hom]
        bicategory
    _ = (ρ_ (assoc I I I)).inv ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        assoc I I I ◁ ((assocCounit I I I).inv ≫ b₂'ā.inv ▷ assoc I I I) ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        hexRSrc I I I ◁ (𝟙 I ⊗ₘ braidInv I I) ◁ (leftTwoUnitorAssocInv I I).hom ⊗≫
        hexRSrc I I I ◁ ((trivUbInv β).hom ▷ lunit (I ⊗ I) ≫ (λ_ _).hom) ⊗≫
        (𝟙 _ ⊗≫ assoc I I I ◁ (braid I (I ⊗ I) ◁ (leftTwoUnitor I I).inv) ⊗≫
            assoc I I I ◁ (b₂'ā.hom ▷ (lunit I ⊗ₘ 𝟙 I) ≫ (leftTwoUnitorAssocInv I I).hom ≫ unitorsAgreeStep₁.inv) ⊗≫ 𝟙 _ :
              hexRSrc I I I ≫ lunit (I ⊗ I) ⟶ assoc I I I ≫ (𝟙 I ⊗ₘ lunit I)) ▷ 𝟙 (I ⊗ I) ⊗≫
        (middleTwoUnitor I I).inv := by
        rw [exchange_cancel_right]
    _ = (ρ_ (assoc I I I)).inv ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        assoc I I I ◁ ((assocCounit I I I).inv ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I))) ⊗≫
        assoc I I I ◁ (b₂'ā.inv ▷ (assoc I I I ≫ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I))) ≫
          braid I (I ⊗ I) ◁ (𝟙 _ ⊗≫ assoc I I I ◁ ((𝟙 I ⊗ₘ braidInv I I) ◁ (leftTwoUnitorAssocInv I I).hom) ⊗≫
            assoc I I I ◁ ((trivUbInv β).hom ▷ lunit (I ⊗ I) ≫ (λ_ _).hom) ⊗≫ (leftTwoUnitor I I).inv ⊗≫ 𝟙 _ :
              assoc I I I ≫ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⟶ lunit I ⊗ₘ 𝟙 I) ≫
          b₂'ā.hom ▷ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        assoc I I I ◁ ((leftTwoUnitorAssocInv I I).hom ≫ unitorsAgreeStep₁.inv) ⊗≫ (middleTwoUnitor I I).inv := by
        bicategory
    _ = (ρ_ (assoc I I I)).inv ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        assoc I I I ◁ ((assocCounit I I I).inv ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I))) ⊗≫
        assoc I I I ◁ (assocInv I I I ◁ (𝟙 _ ⊗≫ assoc I I I ◁ ((𝟙 I ⊗ₘ braidInv I I) ◁ (leftTwoUnitorAssocInv I I).hom) ⊗≫
            assoc I I I ◁ ((trivUbInv β).hom ▷ lunit (I ⊗ I) ≫ (λ_ _).hom) ⊗≫ (leftTwoUnitor I I).inv ⊗≫ 𝟙 _ :
              assoc I I I ≫ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⟶ lunit I ⊗ₘ 𝟙 I)) ⊗≫
        assoc I I I ◁ ((leftTwoUnitorAssocInv I I).hom ≫ unitorsAgreeStep₁.inv) ⊗≫ (middleTwoUnitor I I).inv := by
        rw [exchange_cancel_left]
    _ = (ρ_ (assoc I I I)).inv ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        assoc I I I ◁ ((assocCounit I I I).inv ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I))) ⊗≫
        assoc I I I ◁ (assocInv I I I ◁ ((𝟙 _ ⊗≫ assoc I I I ◁ ((𝟙 I ⊗ₘ braidInv I I) ◁ (leftTwoUnitorAssocInv I I).hom) ⊗≫
            assoc I I I ◁ ((trivUbInv β).hom ▷ lunit (I ⊗ I) ≫ (λ_ _).hom) ⊗≫ 𝟙 _ :
              assoc I I I ≫ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⟶ assoc I I I ≫ lunit (I ⊗ I)) ≫
            ((leftTwoUnitor I I).inv ≫ (leftTwoUnitor I I).hom))) ⊗≫
        assoc I I I ◁ ((α_ (assocInv I I I) (assoc I I I) (lunit (I ⊗ I))).inv ≫ (assocCounit I I I).hom ▷ lunit (I ⊗ I) ≫ (λ_ _).hom ≫
          unitorsAgreeStep₁.inv) ⊗≫ (middleTwoUnitor I I).inv := by
        unfold leftTwoUnitorAssocInv
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = (ρ_ (assoc I I I)).inv ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        assoc I I I ◁ ((assocCounit I I I).inv ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ≫
          (assocInv I I I ≫ assoc I I I) ◁ ((𝟙 I ⊗ₘ braidInv I I) ◁ (leftTwoUnitorAssocInv I I).hom ≫
            (trivUbInv β).hom ▷ lunit (I ⊗ I) ≫ (λ_ _).hom) ≫
          (assocCounit I I I).hom ▷ lunit (I ⊗ I)) ⊗≫
        assoc I I I ◁ unitorsAgreeStep₁.inv ⊗≫ (middleTwoUnitor I I).inv := by
        rw [Iso.inv_hom_id, Category.comp_id]
        unfold leftTwoUnitorAssocInv
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = (ρ_ (assoc I I I)).inv ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        assoc I I I ◁ (𝟙 (I ⊗ (I ⊗ I)) ◁ ((𝟙 I ⊗ₘ braidInv I I) ◁ (leftTwoUnitorAssocInv I I).hom ≫
            (trivUbInv β).hom ▷ lunit (I ⊗ I) ≫ (λ_ _).hom)) ⊗≫
        assoc I I I ◁ unitorsAgreeStep₁.inv ⊗≫ (middleTwoUnitor I I).inv := by
        rw [exchange_cancel_left]
    _ = assoc I I I ◁ (((𝟙 I ⊗ₘ braidInv I I) ◁ (leftTwoUnitorAssocInv I I).hom ≫ (trivUbInv β).hom ▷ lunit (I ⊗ I)) ≫ (λ_ _).hom ≫
          unitorsAgreeStep₁.inv) ⊗≫ (middleTwoUnitor I I).inv := by
        bicategory
    _ = assoc I I I ◁ (((trivUbInv β).hom ▷ (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ≫ 𝟙 (I ⊗ (I ⊗ I)) ◁ (leftTwoUnitorAssocInv I I).hom) ≫
          (λ_ _).hom ≫ unitorsAgreeStep₁.inv) ⊗≫ (middleTwoUnitor I I).inv := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **`η^{U⊗b}` against the letterwise trivialisation**: `whiskerLeftEquivUnit I η^b ; (trivUb β ▷ U⊗b•) ; λ_ ; trivUbInv β = 𝟙`
(`mapComp_unit_triv` for `I ⊗ −`). -/
theorem unit_triv_Ub :
    (whiskerLeftEquivUnit I (braidUnit I I)).hom ≫ (Shuffle22.trivUb β).hom ▷ (𝟙 I ⊗ₘ braidInv I I) ≫
        (λ_ (𝟙 I ⊗ₘ braidInv I I)).hom ≫ (trivUbInv β).hom = 𝟙 (𝟙 (I ⊗ (I ⊗ I))) := by
  have h : ((tensorFun B).mapId (I, I ⊗ I)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (braidUnit I I).hom) ≫
      (tensorLeftComp I (braid I I) (braidInv I I)).inv ≫
      ((tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ β.hom) ≫ ((tensorFun B).mapId (I, I ⊗ I)).hom) ▷ (𝟙 I ⊗ₘ braidInv I I) ≫
      (λ_ (𝟙 I ⊗ₘ braidInv I I)).hom ≫
      (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ ((λ_ (braidInv I I)).inv ≫ β.inv ▷ braidInv I I ≫ (braidUnit I I).inv)) ≫
      ((tensorFun B).mapId (I, I ⊗ I)).hom = 𝟙 (𝟙 (I ⊗ (I ⊗ I))) := by
    have h0 := mapComp_unit_triv (tensorLeft I) (braidUnit I I) β
    simp only [tensorLeft_mapId, tensorLeft_mapComp_eq, Iso.symm_hom] at h0
    exact h0
  have e : (whiskerLeftEquivUnit I (braidUnit I I)).hom =
      ((tensorFun B).mapId (I, I ⊗ I)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (braidUnit I I).hom) ≫
        (tensorLeftComp I (braid I I) (braidInv I I)).inv := by
    rw [whiskerLeftEquivUnit_hom_eq, tensorLeft_mapId, tensorLeft_mapComp_eq]
    rfl
  rw [e]
  unfold Shuffle22.trivUb trivUbInv braidInvTriv
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom,
    comp_whiskerRight, Category.assoc] at h ⊢
  exact h

/-- `(U ⊗ υ⁻¹)⁻¹ ; (U ⊗ υ)⁻¹ = 𝟙`. -/
theorem tl_symm_inv_inv : (tensorLeftIso₁₁ I unitorsAgreeIso.symm).inv ≫ (tensorLeftIso₁₁ I unitorsAgreeIso).inv = 𝟙 _ := by
  have e : (tensorLeftIso₁₁ I unitorsAgreeIso.symm).inv = (tensorLeftIso₁₁ I unitorsAgreeIso).hom := rfl
  rw [e, Iso.hom_inv_id]

/-- **The trivialised `Φ'_I` is the direct trivialisation**: `phi'Triv β b₂'ā = refPhi'₀ β` whenever `b_{(U,L_I)}` and `L_{b•}` have class `0`
at the stock (true at the canonical `b₂'āTriv β`). -/
theorem phi'Triv_eq (hb : bHatUL β b₂'ā = Iso.refl _) (hl : lHatBInv β = Iso.refl _) : phi'Triv β b₂'ā = refPhi'₀ β := by
  ext
  simp only [phi'Triv, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id, Category.assoc, comp_whiskerRight]
  calc _ = 𝟙 ((braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫ ((braid I I ⊗ₘ 𝟙 I) ◁ (assocUnit I I I).hom) ▷ (lunit I ⊗ₘ 𝟙 I) ⊗≫
        ((braid I I ⊗ₘ 𝟙 I) ◁ assoc I I I ◁ (whiskerLeftEquivUnit I (braidUnit I I)).hom) ▷ (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        (refRTgt β).hom ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        ((refRSrc b₂'ā).inv ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
          hexRSrc I I I ◁ (𝟙 I ⊗ₘ braidInv I I) ◁ assocInv I I I ◁ (leftTwoUnitor I I).hom ⊗≫
          hexRSrc I I I ◁ (𝟙 I ⊗ₘ braidInv I I) ◁ (assocCounit I I I).hom ▷ lunit (I ⊗ I) ⊗≫
          hexRSrc I I I ◁ (lunitNat (braidInv I I)).hom ⊗≫
          (assoc I I I ≫ braid I (I ⊗ I)) ◁ (leftTwoUnitor I I).inv ▷ braidInv I I ⊗≫
          assoc I I I ◁ (braidNat (𝟙 I) (lunit I)).inv ▷ braidInv I I ⊗≫
          (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I)) ◁ (braidUnit I I).inv ⊗≫
          (middleTwoUnitor I I).inv) := by
        bicategory
    _ = 𝟙 ((braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫ ((braid I I ⊗ₘ 𝟙 I) ◁ (assocUnit I I I).hom) ▷ (lunit I ⊗ₘ 𝟙 I) ⊗≫
        ((braid I I ⊗ₘ 𝟙 I) ◁ assoc I I I ◁ (whiskerLeftEquivUnit I (braidUnit I I)).hom) ▷ (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        (refRTgt β).hom ▷ ((𝟙 I ⊗ₘ braidInv I I) ≫ assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        (assoc I I I ◁ ((trivUbInv β).hom ▷ (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ≫ (λ_ _).hom ≫ (leftTwoUnitorAssocInv I I).hom ≫
          unitorsAgreeStep₁.inv) ⊗≫ (middleTwoUnitor I I).inv) := by
        rw [phi'Tail_hom β b₂'ā hb hl]
    _ = 𝟙 ((braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫ ((braid I I ⊗ₘ 𝟙 I) ◁ (assocUnit I I I).hom) ▷ (lunit I ⊗ₘ 𝟙 I) ⊗≫
        ((braid I I ⊗ₘ 𝟙 I) ◁ (assoc I I I ◁ (whiskerLeftEquivUnit I (braidUnit I I)).hom) ≫
          (Shuffle22.trivbU β).hom ▷ (assoc I I I ≫ ((𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ braidInv I I)))) ▷ (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        assoc I I I ◁ (((Shuffle22.trivUb β).hom ▷ (𝟙 I ⊗ₘ braidInv I I) ≫ (λ_ (𝟙 I ⊗ₘ braidInv I I)).hom ≫ (trivUbInv β).hom) ▷
          (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I))) ⊗≫
        assoc I I I ◁ ((leftTwoUnitorAssocInv I I).hom ≫ unitorsAgreeStep₁.inv) ⊗≫ (middleTwoUnitor I I).inv := by
        unfold refRTgt
        simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
        bicategory
    _ = 𝟙 ((braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫ ((braid I I ⊗ₘ 𝟙 I) ◁ (assocUnit I I I).hom) ▷ (lunit I ⊗ₘ 𝟙 I) ⊗≫
        ((Shuffle22.trivbU β).hom ▷ (assoc I I I ≫ 𝟙 (I ⊗ (I ⊗ I))) ≫
          𝟙 ((I ⊗ I) ⊗ I) ◁ (assoc I I I ◁ (whiskerLeftEquivUnit I (braidUnit I I)).hom)) ▷ (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        assoc I I I ◁ (((Shuffle22.trivUb β).hom ▷ (𝟙 I ⊗ₘ braidInv I I) ≫ (λ_ (𝟙 I ⊗ₘ braidInv I I)).hom ≫ (trivUbInv β).hom) ▷
          (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I))) ⊗≫
        assoc I I I ◁ ((leftTwoUnitorAssocInv I I).hom ≫ unitorsAgreeStep₁.inv) ⊗≫ (middleTwoUnitor I I).inv := by
        rw [whisker_exchange]
    _ = 𝟙 ((braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫ ((braid I I ⊗ₘ 𝟙 I) ◁ (assocUnit I I I).hom) ▷ (lunit I ⊗ₘ 𝟙 I) ⊗≫
        (Shuffle22.trivbU β).hom ▷ ((assoc I I I ≫ 𝟙 (I ⊗ (I ⊗ I))) ≫ (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I))) ⊗≫
        assoc I I I ◁ (((whiskerLeftEquivUnit I (braidUnit I I)).hom ≫ (Shuffle22.trivUb β).hom ▷ (𝟙 I ⊗ₘ braidInv I I) ≫
          (λ_ (𝟙 I ⊗ₘ braidInv I I)).hom ≫ (trivUbInv β).hom) ▷ (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I))) ⊗≫
        assoc I I I ◁ ((leftTwoUnitorAssocInv I I).hom ≫ unitorsAgreeStep₁.inv) ⊗≫ (middleTwoUnitor I I).inv := by
        bicategory
    _ = 𝟙 ((braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        (((braid I I ⊗ₘ 𝟙 I) ◁ (assocUnit I I I).hom) ≫ (Shuffle22.trivbU β).hom ▷ (assoc I I I ≫ assocInv I I I)) ▷ (lunit I ⊗ₘ 𝟙 I) ⊗≫
        assoc I I I ◁ ((leftTwoUnitorAssocInv I I).hom ≫ unitorsAgreeStep₁.inv) ⊗≫ (middleTwoUnitor I I).inv := by
        rw [unit_triv_Ub]
        bicategory
    _ = 𝟙 ((braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I)) ⊗≫
        ((Shuffle22.trivbU β).hom ▷ 𝟙 ((I ⊗ I) ⊗ I) ≫ 𝟙 ((I ⊗ I) ⊗ I) ◁ (assocUnit I I I).hom) ▷ (lunit I ⊗ₘ 𝟙 I) ⊗≫
        assoc I I I ◁ ((leftTwoUnitorAssocInv I I).hom ≫ unitorsAgreeStep₁.inv) ⊗≫ (middleTwoUnitor I I).inv := by
        rw [whisker_exchange]
    _ = (Shuffle22.trivbU β).hom ▷ (lunit I ⊗ₘ 𝟙 I) ⊗≫
        ((assocUnit I I I).hom ▷ (lunit I ⊗ₘ 𝟙 I) ≫ (assoc I I I ≫ assocInv I I I) ◁ (leftTwoUnitor I I).hom) ⊗≫
        assoc I I I ◁ ((α_ _ _ _).inv ≫ (assocCounit I I I).hom ▷ lunit (I ⊗ I) ≫ (λ_ _).hom ≫ unitorsAgreeStep₁.inv) ⊗≫
        (middleTwoUnitor I I).inv := by
        unfold leftTwoUnitorAssocInv
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = (Shuffle22.trivbU β).hom ▷ (lunit I ⊗ₘ 𝟙 I) ⊗≫
        (𝟙 ((I ⊗ I) ⊗ I) ◁ (leftTwoUnitor I I).hom ≫ (assocUnit I I I).hom ▷ (assoc I I I ≫ lunit (I ⊗ I))) ⊗≫
        assoc I I I ◁ ((α_ _ _ _).inv ≫ (assocCounit I I I).hom ▷ lunit (I ⊗ I) ≫ (λ_ _).hom ≫ unitorsAgreeStep₁.inv) ⊗≫
        (middleTwoUnitor I I).inv := by
        rw [whisker_exchange]
    _ = (Shuffle22.trivbU β).hom ▷ (lunit I ⊗ₘ 𝟙 I) ⊗≫ (leftTwoUnitor I I).hom ⊗≫
        ((assocUnit I I I).hom ▷ assoc I I I ≫ (α_ (assoc I I I) (assocInv I I I) (assoc I I I)).hom ≫
          assoc I I I ◁ (assocCounit I I I).hom) ▷ lunit (I ⊗ I) ⊗≫
        assoc I I I ◁ unitorsAgreeStep₁.inv ⊗≫ (middleTwoUnitor I I).inv := by
        bicategory
    _ = _ := by
        rw [assocUnit_assocCounit_left]
        unfold refPhi'₀ refLU refRU refAL omegaI refAUL assocTensorLunit
        simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
          Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]
        rw [← Bicategory.whiskerLeft_comp_assoc (assoc I I I) (tensorLeftIso₁₁ I unitorsAgreeIso.symm).inv (tensorLeftIso₁₁ I unitorsAgreeIso).inv,
          tl_symm_inv_inv, Bicategory.whiskerLeft_id, Category.id_comp]
        bicategory

end Phi'

/-! ### The result -/

section Main
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))
  (b₂a : braid (unitObj B ⊗ unitObj B) (unitObj B) ≅ assoc (unitObj B) (unitObj B) (unitObj B))
  (b₂'ā : braid (unitObj B) (unitObj B ⊗ unitObj B) ≅ assocInv (unitObj B) (unitObj B) (unitObj B))

/-- The Φ-level loop closes: `phiEnd = 𝟙` once `bHatRU β b₂a = 𝟙` and `rHatBInv β = 𝟙`. -/
theorem phiEnd_eq_refl (hb : bHatRU β b₂a = Iso.refl _) (hr : rHatBInv β = Iso.refl _) :
    (stockData β b₂a b₂'ā).phiEnd = Iso.refl _ := by
  rw [phiEnd_stock β b₂a b₂'ā hb hr, phiTriv_eq β b₂a hb hr, Iso.symm_self_id]

/-- The Φ'-level loop closes: `phi'End = 𝟙` once `bHatUL β b₂'ā = 𝟙` and `lHatBInv β = 𝟙`. -/
theorem phi'End_eq_refl (hb : bHatUL β b₂'ā = Iso.refl _) (hl : lHatBInv β = Iso.refl _) :
    (stockData β b₂a b₂'ā).phi'End = Iso.refl _ := by
  rw [phi'End_stock β b₂a b₂'ā hb hl, phi'Triv_eq β b₂'ā hb hl, Iso.symm_self_id]

/-- **`m = 0`**: the mismatch class of the stock vanishes for every `b₂a`, `b₂'ā` at which the four letters `b_{(R_I,U)}`, `R_{b•}`,
`b_{(U,L_I)}`, `L_{b•}` have class `0` — in particular at BL's canonical trivialisations. -/
theorem mStock_eq_refl (hb : bHatRU β b₂a = Iso.refl _) (hr : rHatBInv β = Iso.refl _) (hb' : bHatUL β b₂'ā = Iso.refl _)
    (hl : lHatBInv β = Iso.refl _) : mStock β b₂a b₂'ā = Iso.refl _ :=
  mStock_eq_refl_of_loops β b₂a b₂'ā (phiEnd_eq_refl β b₂a b₂'ā hb hr) (phi'End_eq_refl β b₂a b₂'ā hb' hl)

end Main

end Cattrace.BraidedMonoidalBicategory
