import Cattrace.Bicategory.Monoidal.SlotUnitForms.LowerOpenUnnest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle

/-!
# The slot bricks at the closed slot, part `LowerOpenUnnestAssembly`: item 4' assembled from the block laws

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G3, a1c63, 2026-10-26); imports the frozen statement part
`LowerOpenUnnest` (the three block laws `lowerOpen_srcBlock`, `lowerOpen_sinkBlock`, `lowerOpen_nestGlue` as `sorry`
statements, their takers prove them) and proves `lowerTriangleOpen_boxLower_unnest` from them under its own name. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans



namespace Cattrace.TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {A : B} (d : TwoDualizableData A) (R : B)

set_option hygiene false in
local notation "P" => ((lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)) ≫ assoc A d.dual A)
set_option hygiene false in
local notation "Q" => ((𝟙 A ⊗ₘ d.ev) ≫ runit A)
set_option hygiene false in
local notation "M" => (A ⊗ (d.dual ⊗ A))
set_option hygiene false in
local notation "W" => (d.dual ⊗ R)
set_option hygiene false in
local notation "ai" => assocInv A d.dual R
set_option hygiene false in
local notation "aa" => assoc A d.dual R
set_option hygiene false in
local notation "aM" => assoc M d.dual R
set_option hygiene false in
local notation "aMi" => assocInv M d.dual R
set_option hygiene false in
local notation "Pq" => ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "Qq" => ((Q ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "PW" => (P ⊗ₘ 𝟙 W)
set_option hygiene false in
local notation "QW" => (Q ⊗ₘ 𝟙 W)
set_option hygiene false in
local notation "N₀" => srcNest A d.dual A d.dual
set_option hygiene false in
local notation "N₀i" => srcNestInv A d.dual A d.dual
set_option hygiene false in
local notation "N₀q" => (srcNest A d.dual A d.dual ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "N₀iq" => (srcNestInv A d.dual A d.dual ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "NQq" => ((srcNestInv A d.dual A d.dual ≫ (Q ⊗ₘ 𝟙 d.dual)) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "N" => srcNest A d.dual A W
set_option hygiene false in
local notation "Ni" => srcNestInv A d.dual A W
set_option hygiene false in
local notation "C1q" => ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "C1W" => (lunitInv (A ⊗ W) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ W)) ≫ assoc A d.dual (A ⊗ W))
set_option hygiene false in
local notation "ExW" => (𝟙 A ⊗ₘ (assocInv d.dual A W ≫ (d.ev ⊗ₘ 𝟙 W) ≫ lunit W))
set_option hygiene false in
local notation "Φ" => (assoc A (d.dual ⊗ (A ⊗ d.dual)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) R) ≫
  (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual R)))
set_option hygiene false in
local notation "P'q" => (tensorFun B).map (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A, 𝟙 d.dual)
set_option hygiene false in
local notation "t₁i" => (tensorFun B).map₂ ((tensorRightComp P Q d.dual).inv ×ₘ 𝟙 (𝟙 R))
-- 2-cells
set_option hygiene false in
local notation "t₂i" => (tensorRightComp (P ⊗ₘ 𝟙 d.dual) (Q ⊗ₘ 𝟙 d.dual) R).inv
set_option hygiene false in
local notation "ηM" => (assocUnit M d.dual R).hom
set_option hygiene false in
local notation "LP" => (slotBoxLower' (y₂ := d.dual) P R).hom
set_option hygiene false in
local notation "LQ" => (slotBoxLower' (y₂ := d.dual) Q R).hom
set_option hygiene false in
local notation "κWi" => (srcNestCounit A d.dual A W).inv
set_option hygiene false in
local notation "brW" => (tensorFun B).map₂ ((α_ (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A)).hom ×ₘ 𝟙 (𝟙 W))
set_option hygiene false in
local notation "srWi" => (srcRegroup d.coev A W).inv
set_option hygiene false in
local notation "cEWi" => (sinkRegroupR d.ev A W).inv
set_option hygiene false in
local notation "mIdi" => ((tensorFun B).mapId (M ⊗ d.dual, R)).inv
set_option hygiene false in
local notation "κ₀qi" => (tensorFun B).map₂ ((srcNestCounit A d.dual A d.dual).inv ×ₘ 𝟙 (𝟙 R))
set_option hygiene false in
local notation "tNi" => (tensorRightComp (srcNest A d.dual A d.dual) (srcNestInv A d.dual A d.dual) R).inv
set_option hygiene false in
local notation "tQ" => (tensorRightComp (srcNestInv A d.dual A d.dual) (Q ⊗ₘ 𝟙 d.dual) R).hom
set_option hygiene false in
local notation "brq" => (tensorFun B).map₂
  ((tensorFun B).map₂ ((α_ (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A)).hom ×ₘ 𝟙 (𝟙 d.dual)) ×ₘ 𝟙 (𝟙 R))
set_option hygiene false in
local notation "tP'" => (tensorRightComp P'q (srcNest A d.dual A d.dual) R).hom
set_option hygiene false in
local notation "srqi" => (tensorFun B).map₂ ((srcRegroup d.coev A d.dual).inv ×ₘ 𝟙 (𝟙 R))
set_option hygiene false in
local notation "cEqi" => (tensorFun B).map₂ ((sinkRegroupR d.ev A d.dual).inv ×ₘ 𝟙 (𝟙 R))
set_option hygiene false in
local notation "sink" => (d.slotSinkEventUnnest R).hom
set_option hygiene false in
local notation "src" => (d.slotSrcEventUnnest R).hom
set_option hygiene false in
local notation "ν" => (nestAssoc A d.dual A d.dual R).hom
set_option hygiene false in
local notation "νi" => (nestAssocInv A d.dual A d.dual R).hom
set_option hygiene false in
local notation "SRC" => (brq ▷ N₀q ≫ tP' ≫ srqi)
set_option hygiene false in
local notation "SINK" => (cEqi ▷ aa ≫ sink)

set_option maxHeartbeats 1000000 in
set_option pp.proofs false in
/-- **The two openings of the nested closed slot agree** (item 4'): G4's opening of the nested slot at the full rest,
`slotBoxLower d.T R ≪≫ lowerTriangleOpen (A* ⊗ R)`, equals the pair-level opening followed by the unnesting,
`slotIso (lowerTriangleOpen A*) R ≪≫ slotEventsUnnestR R`. Proof: the dictionary `lowerTriangleOpen_eq_regroup` at `A* ⊗ R`
and at `A*`, `slotBoxLower'_natural` (the re-association `T_A ≅ P ⊙ Q`), `slotBoxLower'_comp` (the lowering of `P ⊙ Q`), the
tensorator toolkit on `slotIso` of the dictionary (`map₂_prod_id_comp`, `_whiskerLeft`, `_whiskerRight`,
`_associator_hom/inv`, `map₂_prod_id_leftUnitor_inv'`), the three block laws `lowerOpen_sinkBlock`, `lowerOpen_srcBlock`,
`lowerOpen_nestGlue` in the calc's normal forms, then three rewrites, seven interchanges (`whisker_exchange`) and
`bicategory`. -/
theorem lowerTriangleOpen_boxLower_unnest :
    slotBoxLower d.T R ≪≫ d.lowerTriangleOpen (d.dual ⊗ R) =
      slotIso (d.lowerTriangleOpen d.dual) R ≪≫ d.slotEventsUnnestR R := by
  rw [lowerTriangleOpen_eq_regroup d (d.dual ⊗ R), lowerTriangleOpen_eq_regroup d d.dual, ← slotBoxLower'_eq,
    ← Iso.trans_assoc, slotBoxLower'_natural]
  unfold slotIso
  rw [BraidedMonoidalBicategory.map₂Iso_prod_trans_left]
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]
  congr 1
  rw [slotBoxLower'_comp]
  unfold TwoDualizableData.slotEventsUnnestR
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv, bicategoricalIsoComp, trWhisk, Category.assoc,
    comp_whiskerRight, whiskerLeft_comp]
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_comp]
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft]
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerRight]
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_associator_hom]
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_associator_inv]
  repeat rw [map₂_prod_id_leftUnitor_inv']
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
    whiskerLeft_hom_inv_assoc]
  have hSH := congrArg Iso.hom (d.lowerOpen_srcBlock R)
  have hSinkH := congrArg Iso.hom (d.lowerOpen_sinkBlock R)
  have hG := congrArg Iso.hom (d.lowerOpen_nestGlue R)
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp,
    srcRegroupSplit, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, trWhisk, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_inv, tensorIdIso, Category.assoc,
    comp_whiskerRight, whiskerLeft_comp] at hSH hSinkH hG
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_comp] at hSH
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerRight] at hSH
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp] at hSH
  simp only [PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.symm_inv, Iso.refl_inv,
    ← whiskerLeft_comp_assoc] at hSH ⊢
  simp only [hom_inv_whiskerRight_assoc, hom_inv_whiskerRight, Category.comp_id] at hSH ⊢
  simp only [whiskerLeft_comp, Category.assoc] at hSH ⊢
  -- the block laws in the normal forms the calc uses
  have hSH' : ai ◁ ((brq ▷ N₀q) ▷ Φ) ≫ ai ◁ (tP' ▷ Φ) ≫ ai ◁ (srqi ▷ Φ) ≫ src =
      𝟙 (ai ≫ ((Pq ≫ N₀q) ≫ Φ)) ⊗≫ (ai ≫ Pq) ◁ ν ⊗≫ LP ▷ N ⊗≫ brW ▷ N ⊗≫ srWi ⊗≫ 𝟙 C1W := by
    refine Eq.trans ?_ (Eq.trans hSH ?_) <;> bicategory
  have hSinkH' : tQ ▷ aa ≫ cEqi ▷ aa ≫ sink =
      𝟙 ((N₀iq ≫ Qq) ≫ aa) ⊗≫ N₀iq ◁ (ηM ▷ (Qq ≫ aa)) ⊗≫ (N₀iq ≫ aM) ◁ LQ ⊗≫ νi ▷ QW ⊗≫ Φ ◁ cEWi ⊗≫
        𝟙 (Φ ≫ ExW) := by
    refine Eq.trans ?_ (Eq.trans hSinkH ?_) <;> bicategory
  have hG' : ηM ⊗≫ aM ◁ (κWi ▷ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi) =
      mIdi ≫ κ₀qi ≫ tNi ⊗≫ N₀q ◁ (N₀iq ◁ ηM) ⊗≫ N₀q ◁ (νi ▷ aMi) ⊗≫ ν ▷ (Ni ≫ aMi) ⊗≫
        𝟙 (aM ≫ N ≫ Ni ≫ aMi) := by
    refine Eq.trans ?_ (Eq.trans hG ?_) <;> bicategory
  symm
  calc _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (mIdi ▷ Qq)) ▷ aa) ⊗≫
          ai ◁ ((Pq ◁ (κ₀qi ▷ Qq)) ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (tNi ▷ Qq)) ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (N₀q ◁ tQ)) ▷ aa) ⊗≫
          ((ai ◁ SRC) ▷ (NQq ≫ aa) ≫ (ai ≫ C1q) ◁ SINK) ⊗≫ src ▷ ExW ⊗≫ 𝟙 _ := by
        bicategory
    -- (1) the source block after the sink block
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (mIdi ▷ Qq)) ▷ aa) ⊗≫
          ai ◁ ((Pq ◁ (κ₀qi ▷ Qq)) ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (tNi ▷ Qq)) ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (N₀q ◁ tQ)) ▷ aa) ⊗≫
          ((ai ≫ (Pq ≫ N₀q)) ◁ SINK ≫ (ai ◁ SRC) ▷ (Φ ≫ ExW)) ⊗≫ src ▷ ExW ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    -- (2) the two block laws
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (mIdi ▷ Qq)) ▷ aa) ⊗≫
          ai ◁ ((Pq ◁ (κ₀qi ▷ Qq)) ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (tNi ▷ Qq)) ▷ aa) ⊗≫ (ai ≫ (Pq ≫ N₀q)) ◁ (tQ ▷ aa ≫ cEqi ▷ aa ≫ sink) ⊗≫
          (ai ◁ ((brq ▷ N₀q) ▷ Φ) ≫ ai ◁ (tP' ▷ Φ) ≫ ai ◁ (srqi ▷ Φ) ≫ src) ▷ ExW ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (mIdi ▷ Qq)) ▷ aa) ⊗≫
          ai ◁ ((Pq ◁ (κ₀qi ▷ Qq)) ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (tNi ▷ Qq)) ▷ aa) ⊗≫ (ai ≫ (Pq ≫ N₀q)) ◁
            (𝟙 ((N₀iq ≫ Qq) ≫ aa) ⊗≫ N₀iq ◁ (ηM ▷ (Qq ≫ aa)) ⊗≫ (N₀iq ≫ aM) ◁ LQ ⊗≫ νi ▷ QW ⊗≫ Φ ◁ cEWi ⊗≫
              𝟙 (Φ ≫ ExW)) ⊗≫
          (𝟙 (ai ≫ ((Pq ≫ N₀q) ≫ Φ)) ⊗≫ (ai ≫ Pq) ◁ ν ⊗≫ LP ▷ N ⊗≫ brW ▷ N ⊗≫ srWi ⊗≫ 𝟙 C1W) ▷ ExW ⊗≫
          𝟙 _ := by
        rw [hSinkH', hSH']
    -- (3) the lowering of `Q` after the mate nest coherence
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (mIdi ▷ Qq)) ▷ aa) ⊗≫
          ai ◁ ((Pq ◁ (κ₀qi ▷ Qq)) ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (tNi ▷ Qq)) ▷ aa) ⊗≫ (ai ≫ Pq ≫ N₀q) ◁ (N₀iq ◁ (ηM ▷ (Qq ≫ aa))) ⊗≫
          (ai ≫ Pq ≫ N₀q) ◁ ((N₀iq ≫ aM) ◁ LQ ≫ νi ▷ QW) ⊗≫ (ai ≫ Pq ≫ N₀q) ◁ (Φ ◁ cEWi) ⊗≫
          ((ai ≫ Pq) ◁ ν) ▷ ExW ⊗≫ (LP ▷ N) ▷ ExW ⊗≫ (brW ▷ N) ▷ ExW ⊗≫ srWi ▷ ExW ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (mIdi ▷ Qq)) ▷ aa) ⊗≫
          ai ◁ ((Pq ◁ (κ₀qi ▷ Qq)) ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (tNi ▷ Qq)) ▷ aa) ⊗≫ (ai ≫ Pq ≫ N₀q) ◁ (N₀iq ◁ (ηM ▷ (Qq ≫ aa))) ⊗≫
          (ai ≫ Pq ≫ N₀q) ◁ (νi ▷ (aMi ≫ Qq ≫ aa) ≫ (Φ ≫ Ni) ◁ LQ) ⊗≫ (ai ≫ Pq ≫ N₀q) ◁ (Φ ◁ cEWi) ⊗≫
          ((ai ≫ Pq) ◁ ν) ▷ ExW ⊗≫ (LP ▷ N) ▷ ExW ⊗≫ (brW ▷ N) ▷ ExW ⊗≫ srWi ▷ ExW ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- (4) the sink's regroup after the nest coherence
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (mIdi ▷ Qq)) ▷ aa) ⊗≫
          ai ◁ ((Pq ◁ (κ₀qi ▷ Qq)) ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (tNi ▷ Qq)) ▷ aa) ⊗≫ (ai ≫ Pq ≫ N₀q) ◁ (N₀iq ◁ (ηM ▷ (Qq ≫ aa))) ⊗≫
          (ai ≫ Pq ≫ N₀q) ◁ (νi ▷ (aMi ≫ Qq ≫ aa)) ⊗≫ (ai ≫ Pq ≫ N₀q) ◁ ((Φ ≫ Ni) ◁ LQ) ⊗≫
          (((ai ≫ Pq) ≫ (N₀q ≫ Φ)) ◁ cEWi ≫ ((ai ≫ Pq) ◁ ν) ▷ ExW) ⊗≫ (LP ▷ N) ▷ ExW ⊗≫
          (brW ▷ N) ▷ ExW ⊗≫ srWi ▷ ExW ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (mIdi ▷ Qq)) ▷ aa) ⊗≫
          ai ◁ ((Pq ◁ (κ₀qi ▷ Qq)) ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (tNi ▷ Qq)) ▷ aa) ⊗≫ (ai ≫ Pq ≫ N₀q) ◁ (N₀iq ◁ (ηM ▷ (Qq ≫ aa))) ⊗≫
          (ai ≫ Pq ≫ N₀q) ◁ (νi ▷ (aMi ≫ Qq ≫ aa)) ⊗≫ (ai ≫ Pq ≫ N₀q) ◁ ((Φ ≫ Ni) ◁ LQ) ⊗≫
          (((ai ≫ Pq) ◁ ν) ▷ (Ni ≫ QW) ≫ ((ai ≫ Pq) ≫ (aM ≫ N)) ◁ cEWi) ⊗≫ (LP ▷ N) ▷ ExW ⊗≫
          (brW ▷ N) ▷ ExW ⊗≫ srWi ▷ ExW ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- (5) the lowering of `Q` after the nest coherence
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (mIdi ▷ Qq)) ▷ aa) ⊗≫
          ai ◁ ((Pq ◁ (κ₀qi ▷ Qq)) ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (tNi ▷ Qq)) ▷ aa) ⊗≫ (ai ≫ Pq ≫ N₀q) ◁ (N₀iq ◁ (ηM ▷ (Qq ≫ aa))) ⊗≫
          (ai ≫ Pq ≫ N₀q) ◁ (νi ▷ (aMi ≫ Qq ≫ aa)) ⊗≫
          ((((ai ≫ Pq) ≫ (N₀q ≫ Φ)) ≫ Ni) ◁ LQ ≫ (((ai ≫ Pq) ◁ ν) ▷ Ni) ▷ QW) ⊗≫
          ((ai ≫ Pq) ≫ (aM ≫ N)) ◁ cEWi ⊗≫ (LP ▷ N) ▷ ExW ⊗≫ (brW ▷ N) ▷ ExW ⊗≫ srWi ▷ ExW ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (mIdi ▷ Qq)) ▷ aa) ⊗≫
          ai ◁ ((Pq ◁ (κ₀qi ▷ Qq)) ▷ aa) ⊗≫ ai ◁ ((Pq ◁ (tNi ▷ Qq)) ▷ aa) ⊗≫ (ai ≫ Pq ≫ N₀q) ◁ (N₀iq ◁ (ηM ▷ (Qq ≫ aa))) ⊗≫
          (ai ≫ Pq ≫ N₀q) ◁ (νi ▷ (aMi ≫ Qq ≫ aa)) ⊗≫
          ((((ai ≫ Pq) ◁ ν) ▷ Ni) ▷ (aMi ≫ Qq ≫ aa) ≫ (((ai ≫ Pq) ≫ (aM ≫ N)) ≫ Ni) ◁ LQ) ⊗≫
          ((ai ≫ Pq) ≫ (aM ≫ N)) ◁ cEWi ⊗≫ (LP ▷ N) ▷ ExW ⊗≫ (brW ▷ N) ▷ ExW ⊗≫ srWi ▷ ExW ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- (6) the nest glue
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫
          (ai ≫ Pq) ◁ ((mIdi ≫ κ₀qi ≫ tNi ⊗≫ N₀q ◁ (N₀iq ◁ ηM) ⊗≫ N₀q ◁ (νi ▷ aMi) ⊗≫ ν ▷ (Ni ≫ aMi) ⊗≫
            𝟙 (aM ≫ N ≫ Ni ≫ aMi)) ▷ (Qq ≫ aa)) ⊗≫
          (((ai ≫ Pq) ≫ (aM ≫ N)) ≫ Ni) ◁ LQ ⊗≫ ((ai ≫ Pq) ≫ (aM ≫ N)) ◁ cEWi ⊗≫ (LP ▷ N) ▷ ExW ⊗≫
          (brW ▷ N) ▷ ExW ⊗≫ srWi ▷ ExW ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫
          (ai ≫ Pq) ◁ ((ηM ⊗≫ aM ◁ (κWi ▷ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi)) ▷ (Qq ≫ aa)) ⊗≫
          (((ai ≫ Pq) ≫ (aM ≫ N)) ≫ Ni) ◁ LQ ⊗≫ ((ai ≫ Pq) ≫ (aM ≫ N)) ◁ cEWi ⊗≫ (LP ▷ N) ▷ ExW ⊗≫
          (brW ▷ N) ▷ ExW ⊗≫ srWi ▷ ExW ⊗≫ 𝟙 _ := by
        rw [← hG']
    -- (7) the source cells before the sink's regroup
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫
          (ai ≫ Pq) ◁ ((ηM ⊗≫ aM ◁ (κWi ▷ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi)) ▷ (Qq ≫ aa)) ⊗≫
          (((ai ≫ Pq) ≫ (aM ≫ N)) ≫ Ni) ◁ LQ ⊗≫
          (((ai ≫ (Pq ≫ aM)) ≫ N) ◁ cEWi ≫ (LP ▷ N ≫ brW ▷ N ≫ srWi) ▷ ExW) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫
          (ai ≫ Pq) ◁ ((ηM ⊗≫ aM ◁ (κWi ▷ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi)) ▷ (Qq ≫ aa)) ⊗≫
          (((ai ≫ Pq) ≫ (aM ≫ N)) ≫ Ni) ◁ LQ ⊗≫
          ((LP ▷ N ≫ brW ▷ N ≫ srWi) ▷ (Ni ≫ QW) ≫ C1W ◁ cEWi) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- (8) the lowering of `P` before that of `Q`
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫
          (ai ≫ Pq) ◁ ((ηM ⊗≫ aM ◁ (κWi ▷ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi)) ▷ (Qq ≫ aa)) ⊗≫
          ((((ai ≫ (Pq ≫ aM)) ≫ N) ≫ Ni) ◁ LQ ≫ ((LP ▷ N) ▷ Ni) ▷ QW) ⊗≫
          (brW ▷ N) ▷ (Ni ≫ QW) ⊗≫ srWi ▷ (Ni ≫ QW) ⊗≫ C1W ◁ cEWi ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫
          (ai ≫ Pq) ◁ ((ηM ⊗≫ aM ◁ (κWi ▷ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi)) ▷ (Qq ≫ aa)) ⊗≫
          (((LP ▷ N) ▷ Ni) ▷ (aMi ≫ Qq ≫ aa) ≫ ((PW ≫ N) ≫ Ni) ◁ LQ) ⊗≫
          (brW ▷ N) ▷ (Ni ≫ QW) ⊗≫ srWi ▷ (Ni ≫ QW) ⊗≫ C1W ◁ cEWi ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- (9) the lowering of `P` before the inserted nest
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫
          (ai ≫ Pq) ◁ (ηM ▷ (Qq ≫ aa)) ⊗≫
          ((ai ≫ (Pq ≫ aM)) ◁ (κWi ▷ (aMi ≫ Qq ≫ aa)) ≫ LP ▷ ((N ≫ Ni) ≫ (aMi ≫ Qq ≫ aa))) ⊗≫
          ((PW ≫ N) ≫ Ni) ◁ LQ ⊗≫ (brW ▷ N) ▷ (Ni ≫ QW) ⊗≫ srWi ▷ (Ni ≫ QW) ⊗≫ C1W ◁ cEWi ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫
          (ai ≫ Pq) ◁ (ηM ▷ (Qq ≫ aa)) ⊗≫
          (LP ▷ (𝟙 (M ⊗ W) ≫ (aMi ≫ Qq ≫ aa)) ≫ PW ◁ (κWi ▷ (aMi ≫ Qq ≫ aa))) ⊗≫
          ((PW ≫ N) ≫ Ni) ◁ LQ ⊗≫ (brW ▷ N) ▷ (Ni ≫ QW) ⊗≫ srWi ▷ (Ni ≫ QW) ⊗≫ C1W ◁ cEWi ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- (10) the inserted nest after the lowering of `Q`
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Pq) ◁ (ηM ▷ (Qq ≫ aa)) ⊗≫
          LP ▷ (𝟙 (M ⊗ W) ≫ (aMi ≫ Qq ≫ aa)) ⊗≫ PW ◁ (κWi ▷ (aMi ≫ Qq ≫ aa) ≫ (N ≫ Ni) ◁ LQ) ⊗≫
          (brW ▷ N) ▷ (Ni ≫ QW) ⊗≫ srWi ▷ (Ni ≫ QW) ⊗≫ C1W ◁ cEWi ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Pq) ◁ (ηM ▷ (Qq ≫ aa)) ⊗≫
          LP ▷ (𝟙 (M ⊗ W) ≫ (aMi ≫ Qq ≫ aa)) ⊗≫ PW ◁ (𝟙 (M ⊗ W) ◁ LQ ≫ κWi ▷ QW) ⊗≫
          (brW ▷ N) ▷ (Ni ≫ QW) ⊗≫ srWi ▷ (Ni ≫ QW) ⊗≫ C1W ◁ cEWi ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

end Cattrace.TwoDualizableData
