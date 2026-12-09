import Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperOpenUnnest.Defs

/-!
# The two openings of the nested closed slot agree, upper triangle: the assembly (`UpperOpenUnnestY`)

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G3, a450e, 2026-10-26); imports `UpperOpenUnnest.Defs`
only. `uoy_assembly` proves the statement of `upperTriangleOpen_boxLower_unnestY` (`UpperOpenUnnest`) from the two block
laws `upperOpen_srcBlock`, `upperOpen_sinkBlock`, taken as hypotheses in their exact statements, so that `UpperOpenUnnest`
closes its `sorry` by `exact uoy_assembly d Y R (upperOpen_srcBlock d Y R) (upperOpen_sinkBlock d Y R)`.

The proof is that of `lowerTriangleOpen_boxLower_unnest` (a1c63's `LowerOpenUnnestAssembly`) with the two blocks exchanged
(`Q* = R• ⊙ (U_A ⊗ E*)` first, `P* = a• ⊙ (C* ⊗ U_A) ⊙ L` second, `T*_A ≅ Q* ⊙ P*`) and the generic `nestGlue` in place of
`lowerOpen_nestGlue`, split into lemmas of a few seconds each:

* `uoy_of_hom`: the dictionary `upperTriangleOpen_eq_regroup` at the rests `Y ⊗ R` and `Y`, `slotBoxLower'_natural` (the
  re-association `T*_A ≅ Q* ⊙ P*`), `slotBoxLower'_comp` (the lowering of `Q* ⊙ P*`), the tensorator toolkit on `slotIso` of
  the dictionary (`map₂_prod_id_comp`, `_whiskerLeft`, `_whiskerRight`, `_associator_hom/inv`,
  `map₂_prod_id_leftUnitor_inv'`), reducing the iso equation to one between two `⊗≫` normal forms;
* `uoy_srcBlock_nf`, `uoy_sinkBlock_nf`, `uoy_nestGlue_nf`: the two block laws and the nest glue in the normal forms the
  calc uses;
* `uoy_step1`–`uoy_step10`: the calc between the two normal forms (three rewrites, seven interchanges `whisker_exchange`,
  each step closed by `bicategory`), `uoy_chain` their composite.

Local names (file-local notation; `A`, `d`, `Y`, `R` are the section's): `Q`, `P` the two blocks, `M = A ⊗ (A* ⊗ A)`,
`W = Y ⊗ R`, `ai`/`aa` the associators of `(A, Y, R)`, `aM`/`aMi` those of `(M, Y, R)`, `Qq`, `Pq` the blocks on the pair
whiskered by `R`, `QW`, `PW` the blocks whiskered by `W`, `N₀q`/`N₀iq` the source nest at the rest `Y` whiskered by `R`,
`N`/`Ni` the nest at the rest `W`, `NPq` the nest inverse followed by `P*`, whiskered, `Φ` the chain of the unnesting,
`Srcq`/`SrcW` the source at the rests `Y` (whiskered by `R`)/`W`, `SinkW` the sink at the rest `W`; the 2-cells `t₁i`, `t₂i`
(tensorators), `ηM` (unit of `a`), `LQ`, `LP` (the lowerings), `κWi` (counit of the nest at `W`), `srWi`/`skWi` (the
regroups at `W`), `mIdi`, `κ₀qi`, `tNi`, `tP`, `tQ`, `srqi`, `skqi` (the cells at the rest `Y`, whiskered by `R`), `sink`,
`src` (the halves of the unnesting), `ν`, `νi` (the nest coherence), `SRC`, `SINK` (the cells of the two blocks). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : TwoDualizableData A) (Y R : B)

set_option hygiene false in
local notation "Q" => (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))
set_option hygiene false in
local notation "P" => (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)
set_option hygiene false in
local notation "M" => (A ⊗ (d.dual ⊗ A))
set_option hygiene false in
local notation "W" => (Y ⊗ R)
set_option hygiene false in
local notation "ai" => assocInv A Y R
set_option hygiene false in
local notation "aa" => assoc A Y R
set_option hygiene false in
local notation "aM" => assoc M Y R
set_option hygiene false in
local notation "aMi" => assocInv M Y R
set_option hygiene false in
local notation "Qq" => ((Q ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "Pq" => ((P ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "QW" => (Q ⊗ₘ 𝟙 W)
set_option hygiene false in
local notation "PW" => (P ⊗ₘ 𝟙 W)
set_option hygiene false in
local notation "N₀q" => (srcNest A d.dual A Y ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "N₀iq" => (srcNestInv A d.dual A Y ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "NPq" => ((srcNestInv A d.dual A Y ≫ (P ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "N" => srcNest A d.dual A W
set_option hygiene false in
local notation "Ni" => srcNestInv A d.dual A W
set_option hygiene false in
local notation "Srcq" => ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "SrcW" => (𝟙 A ⊗ₘ (lunitInv W ≫ (d.evDual ⊗ₘ 𝟙 W) ≫ assoc d.dual A W))
set_option hygiene false in
local notation "SinkW" => (assocInv A d.dual (A ⊗ W) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ W)) ≫ lunit (A ⊗ W))
set_option hygiene false in
local notation "Φ" => (assoc A (d.dual ⊗ (A ⊗ Y)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) R) ≫
  (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y R)))
-- 2-cells
set_option hygiene false in
local notation "t₁i" => (tensorFun B).map₂ ((tensorRightComp Q P Y).inv ×ₘ 𝟙 (𝟙 R))
set_option hygiene false in
local notation "t₂i" => (tensorRightComp (Q ⊗ₘ 𝟙 Y) (P ⊗ₘ 𝟙 Y) R).inv
set_option hygiene false in
local notation "ηM" => (assocUnit M Y R).hom
set_option hygiene false in
local notation "LQ" => (slotBoxLower' (y₂ := Y) Q R).hom
set_option hygiene false in
local notation "LP" => (slotBoxLower' (y₂ := Y) P R).hom
set_option hygiene false in
local notation "κWi" => (srcNestCounit A d.dual A W).inv
set_option hygiene false in
local notation "srWi" => (srcRegroupR d.evDual A W).inv
set_option hygiene false in
local notation "skWi" => (sinkRegroup d.coevDual A W).inv
set_option hygiene false in
local notation "mIdi" => ((tensorFun B).mapId (M ⊗ Y, R)).inv
set_option hygiene false in
local notation "κ₀qi" => (tensorFun B).map₂ ((srcNestCounit A d.dual A Y).inv ×ₘ 𝟙 (𝟙 R))
set_option hygiene false in
local notation "tNi" => (tensorRightComp (srcNest A d.dual A Y) (srcNestInv A d.dual A Y) R).inv
set_option hygiene false in
local notation "tP" => (tensorRightComp (srcNestInv A d.dual A Y) (P ⊗ₘ 𝟙 Y) R).hom
set_option hygiene false in
local notation "tQ" => (tensorRightComp (Q ⊗ₘ 𝟙 Y) (srcNest A d.dual A Y) R).hom
set_option hygiene false in
local notation "srqi" => (tensorFun B).map₂ ((srcRegroupR d.evDual A Y).inv ×ₘ 𝟙 (𝟙 R))
set_option hygiene false in
local notation "skqi" => (tensorFun B).map₂ ((sinkRegroup d.coevDual A Y).inv ×ₘ 𝟙 (𝟙 R))
set_option hygiene false in
local notation "sink" => (d.slotSinkEventUnnestY Y R).hom
set_option hygiene false in
local notation "src" => (d.slotSrcEventUnnestY Y R).hom
set_option hygiene false in
local notation "ν" => (nestAssoc A d.dual A Y R).hom
set_option hygiene false in
local notation "νi" => (nestAssocInv A d.dual A Y R).hom
set_option hygiene false in
local notation "SRC" => (tQ ≫ srqi)
set_option hygiene false in
local notation "SINK" => (skqi ▷ aa ≫ sink)

/-- The `Q*`-block law `upperOpen_srcBlock` (the hypothesis `hsrc`, in its exact statement) in the calc's normal form. -/
theorem uoy_srcBlock_nf (hsrc : whiskerLeftIso (assocInv A Y R)
        (whiskerRightIso (tensorRightComp ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 Y) (srcNest A d.dual A Y) R ≪≫
            trWhisk (srcRegroupR d.evDual A Y).symm R)
          (assoc A (d.dual ⊗ (A ⊗ Y)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) R) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y R)))) ≪≫
      d.slotSrcEventUnnestY Y R =
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (assocInv A Y R ≫ (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R)) (nestAssoc A d.dual A Y R) ≪⊗≫
      whiskerRightIso (slotBoxLower' (y₂ := Y) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) R) (srcNest A d.dual A (Y ⊗ R)) ≪⊗≫
      (srcRegroupR d.evDual A (Y ⊗ R)).symm ≪⊗≫ Iso.refl _) :
    ai ◁ (tQ ▷ Φ) ≫ ai ◁ (srqi ▷ Φ) ≫ src =
      𝟙 (ai ≫ ((Qq ≫ N₀q) ≫ Φ)) ⊗≫ (ai ≫ Qq) ◁ ν ⊗≫ LQ ▷ N ⊗≫ srWi ⊗≫ 𝟙 SrcW := by
  have h := congrArg Iso.hom hsrc
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp,
    trWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp] at h
  refine Eq.trans ?_ (Eq.trans h ?_) <;> bicategory

/-- The `P*`-block law `upperOpen_sinkBlock` (the hypothesis `hsink`, in its exact statement) in the calc's normal form. -/
theorem uoy_sinkBlock_nf (hsink : whiskerRightIso (tensorRightComp (srcNestInv A d.dual A Y)
          ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 Y) R ≪≫
          trWhisk (sinkRegroup d.coevDual A Y).symm R) (assoc A Y R) ≪≫
      d.slotSinkEventUnnestY Y R =
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (srcNestInv A d.dual A Y ⊗ₘ 𝟙 R)
        (whiskerRightIso (assocUnit (A ⊗ (d.dual ⊗ A)) Y R)
          ((((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ assoc A Y R)) ≪⊗≫
      whiskerLeftIso ((srcNestInv A d.dual A Y ⊗ₘ 𝟙 R) ≫ assoc (A ⊗ (d.dual ⊗ A)) Y R)
        (slotBoxLower' (y₂ := Y) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) R) ≪⊗≫
      whiskerRightIso (nestAssocInv A d.dual A Y R) ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 (Y ⊗ R)) ≪⊗≫
      whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ Y)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) R) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y R)))
        (sinkRegroup d.coevDual A (Y ⊗ R)).symm ≪⊗≫ Iso.refl _) :
    tP ▷ aa ≫ skqi ▷ aa ≫ sink =
      𝟙 ((N₀iq ≫ Pq) ≫ aa) ⊗≫ N₀iq ◁ (ηM ▷ (Pq ≫ aa)) ⊗≫ (N₀iq ≫ aM) ◁ LP ⊗≫ νi ▷ PW ⊗≫ Φ ◁ skWi ⊗≫
        𝟙 (Φ ≫ SinkW) := by
  have h := congrArg Iso.hom hsink
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp,
    trWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.assoc, comp_whiskerRight] at h
  refine Eq.trans ?_ (Eq.trans h ?_) <;> bicategory

/-- The nest glue `nestGlue A A* A Y R` (SlotBoxLowerNest) in the calc's normal form. -/
theorem uoy_nestGlue_nf :
    ηM ⊗≫ aM ◁ (κWi ▷ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi) =
      mIdi ≫ κ₀qi ≫ tNi ⊗≫ N₀q ◁ (N₀iq ◁ ηM) ⊗≫ N₀q ◁ (νi ▷ aMi) ⊗≫ ν ▷ (Ni ≫ aMi) ⊗≫
        𝟙 (aM ≫ N ≫ Ni ≫ aMi) := by
  have h := congrArg Iso.hom (nestGlue A d.dual A Y R)
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp,
    trWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, tensorIdIso] at h
  refine Eq.trans ?_ (Eq.trans h ?_) <;> bicategory

/-- Step 1 of the calc: the source block after the sink block (one interchange), then the shape of the block laws. -/
theorem uoy_step1 :
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (N₀q ◁ tP)) ▷ aa) ⊗≫
      ((ai ◁ SRC) ▷ (NPq ≫ aa) ≫ (ai ≫ Srcq) ◁ SINK) ⊗≫ src ▷ SinkW ⊗≫ 𝟙 (SrcW ≫ SinkW) =
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫
      (ai ≫ (Qq ≫ N₀q)) ◁ (tP ▷ aa ≫ skqi ▷ aa ≫ sink) ⊗≫ (ai ◁ (tQ ▷ Φ) ≫ ai ◁ (srqi ▷ Φ) ≫ src) ▷ SinkW ⊗≫
      𝟙 (SrcW ≫ SinkW) := by
  calc _ = 𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (N₀q ◁ tP)) ▷ aa) ⊗≫
      ((ai ≫ (Qq ≫ N₀q)) ◁ SINK ≫ (ai ◁ SRC) ▷ (Φ ≫ SinkW)) ⊗≫ src ▷ SinkW ⊗≫ 𝟙 (SrcW ≫ SinkW) := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- Step 2 of the calc: the two block laws (`uoy_srcBlock_nf`, `uoy_sinkBlock_nf` as hypotheses). -/
theorem uoy_step2 (hS : ai ◁ (tQ ▷ Φ) ≫ ai ◁ (srqi ▷ Φ) ≫ src =
      𝟙 (ai ≫ ((Qq ≫ N₀q) ≫ Φ)) ⊗≫ (ai ≫ Qq) ◁ ν ⊗≫ LQ ▷ N ⊗≫ srWi ⊗≫ 𝟙 SrcW) (hK : tP ▷ aa ≫ skqi ▷ aa ≫ sink =
      𝟙 ((N₀iq ≫ Pq) ≫ aa) ⊗≫ N₀iq ◁ (ηM ▷ (Pq ≫ aa)) ⊗≫ (N₀iq ≫ aM) ◁ LP ⊗≫ νi ▷ PW ⊗≫ Φ ◁ skWi ⊗≫
        𝟙 (Φ ≫ SinkW)) :
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫
      (ai ≫ (Qq ≫ N₀q)) ◁ (tP ▷ aa ≫ skqi ▷ aa ≫ sink) ⊗≫ (ai ◁ (tQ ▷ Φ) ≫ ai ◁ (srqi ▷ Φ) ≫ src) ▷ SinkW ⊗≫
      𝟙 (SrcW ≫ SinkW) =
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫
      (ai ≫ (Qq ≫ N₀q)) ◁ (𝟙 ((N₀iq ≫ Pq) ≫ aa) ⊗≫ N₀iq ◁ (ηM ▷ (Pq ≫ aa)) ⊗≫ (N₀iq ≫ aM) ◁ LP ⊗≫ νi ▷ PW ⊗≫
      Φ ◁ skWi ⊗≫ 𝟙 (Φ ≫ SinkW)) ⊗≫ (𝟙 (ai ≫ ((Qq ≫ N₀q) ≫ Φ)) ⊗≫ (ai ≫ Qq) ◁ ν ⊗≫ LQ ▷ N ⊗≫ srWi ⊗≫
      𝟙 SrcW) ▷ SinkW ⊗≫ 𝟙 (SrcW ≫ SinkW) := by
  rw [hK, hS]

/-- Step 3 of the calc: the lowering of `P*` after the mate nest coherence (one interchange). -/
theorem uoy_step3 :
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫
      (ai ≫ (Qq ≫ N₀q)) ◁ (𝟙 ((N₀iq ≫ Pq) ≫ aa) ⊗≫ N₀iq ◁ (ηM ▷ (Pq ≫ aa)) ⊗≫ (N₀iq ≫ aM) ◁ LP ⊗≫ νi ▷ PW ⊗≫
      Φ ◁ skWi ⊗≫ 𝟙 (Φ ≫ SinkW)) ⊗≫ (𝟙 (ai ≫ ((Qq ≫ N₀q) ≫ Φ)) ⊗≫ (ai ≫ Qq) ◁ ν ⊗≫ LQ ▷ N ⊗≫ srWi ⊗≫
      𝟙 SrcW) ▷ SinkW ⊗≫ 𝟙 (SrcW ≫ SinkW) =
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫
      (ai ≫ Qq ≫ N₀q) ◁ (N₀iq ◁ (ηM ▷ (Pq ≫ aa))) ⊗≫ (ai ≫ Qq ≫ N₀q) ◁ (νi ▷ (aMi ≫ Pq ≫ aa) ≫ (Φ ≫ Ni) ◁ LP) ⊗≫
      (ai ≫ Qq ≫ N₀q) ◁ (Φ ◁ skWi) ⊗≫ ((ai ≫ Qq) ◁ ν) ▷ SinkW ⊗≫ (LQ ▷ N) ▷ SinkW ⊗≫ srWi ▷ SinkW ⊗≫
      𝟙 (SrcW ≫ SinkW) := by
  calc _ = 𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫
      (ai ≫ Qq ≫ N₀q) ◁ (N₀iq ◁ (ηM ▷ (Pq ≫ aa))) ⊗≫ (ai ≫ Qq ≫ N₀q) ◁ ((N₀iq ≫ aM) ◁ LP ≫ νi ▷ PW) ⊗≫
      (ai ≫ Qq ≫ N₀q) ◁ (Φ ◁ skWi) ⊗≫ ((ai ≫ Qq) ◁ ν) ▷ SinkW ⊗≫ (LQ ▷ N) ▷ SinkW ⊗≫ srWi ▷ SinkW ⊗≫
      𝟙 (SrcW ≫ SinkW) := by
        bicategory
    _ = _ := by
        rw [whisker_exchange]

/-- Step 4 of the calc: the sink's regroup after the nest coherence (one interchange). -/
theorem uoy_step4 :
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫
      (ai ≫ Qq ≫ N₀q) ◁ (N₀iq ◁ (ηM ▷ (Pq ≫ aa))) ⊗≫ (ai ≫ Qq ≫ N₀q) ◁ (νi ▷ (aMi ≫ Pq ≫ aa) ≫ (Φ ≫ Ni) ◁ LP) ⊗≫
      (ai ≫ Qq ≫ N₀q) ◁ (Φ ◁ skWi) ⊗≫ ((ai ≫ Qq) ◁ ν) ▷ SinkW ⊗≫ (LQ ▷ N) ▷ SinkW ⊗≫ srWi ▷ SinkW ⊗≫
      𝟙 (SrcW ≫ SinkW) =
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫
      (ai ≫ Qq ≫ N₀q) ◁ (N₀iq ◁ (ηM ▷ (Pq ≫ aa))) ⊗≫ (ai ≫ Qq ≫ N₀q) ◁ (νi ▷ (aMi ≫ Pq ≫ aa)) ⊗≫
      (ai ≫ Qq ≫ N₀q) ◁ ((Φ ≫ Ni) ◁ LP) ⊗≫ (((ai ≫ Qq) ◁ ν) ▷ (Ni ≫ PW) ≫ ((ai ≫ Qq) ≫ (aM ≫ N)) ◁ skWi) ⊗≫
      (LQ ▷ N) ▷ SinkW ⊗≫ srWi ▷ SinkW ⊗≫ 𝟙 (SrcW ≫ SinkW) := by
  calc _ = 𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫
      (ai ≫ Qq ≫ N₀q) ◁ (N₀iq ◁ (ηM ▷ (Pq ≫ aa))) ⊗≫ (ai ≫ Qq ≫ N₀q) ◁ (νi ▷ (aMi ≫ Pq ≫ aa)) ⊗≫
      (ai ≫ Qq ≫ N₀q) ◁ ((Φ ≫ Ni) ◁ LP) ⊗≫ (((ai ≫ Qq) ≫ (N₀q ≫ Φ)) ◁ skWi ≫ ((ai ≫ Qq) ◁ ν) ▷ SinkW) ⊗≫
      (LQ ▷ N) ▷ SinkW ⊗≫ srWi ▷ SinkW ⊗≫ 𝟙 (SrcW ≫ SinkW) := by
        bicategory
    _ = _ := by
        rw [whisker_exchange]

/-- Step 5 of the calc: the lowering of `P*` after the nest coherence (one interchange). -/
theorem uoy_step5 :
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫
      (ai ≫ Qq ≫ N₀q) ◁ (N₀iq ◁ (ηM ▷ (Pq ≫ aa))) ⊗≫ (ai ≫ Qq ≫ N₀q) ◁ (νi ▷ (aMi ≫ Pq ≫ aa)) ⊗≫
      (ai ≫ Qq ≫ N₀q) ◁ ((Φ ≫ Ni) ◁ LP) ⊗≫ (((ai ≫ Qq) ◁ ν) ▷ (Ni ≫ PW) ≫ ((ai ≫ Qq) ≫ (aM ≫ N)) ◁ skWi) ⊗≫
      (LQ ▷ N) ▷ SinkW ⊗≫ srWi ▷ SinkW ⊗≫ 𝟙 (SrcW ≫ SinkW) =
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫
      (ai ≫ Qq ≫ N₀q) ◁ (N₀iq ◁ (ηM ▷ (Pq ≫ aa))) ⊗≫ (ai ≫ Qq ≫ N₀q) ◁ (νi ▷ (aMi ≫ Pq ≫ aa)) ⊗≫
      ((((ai ≫ Qq) ◁ ν) ▷ Ni) ▷ (aMi ≫ Pq ≫ aa) ≫ (((ai ≫ Qq) ≫ (aM ≫ N)) ≫ Ni) ◁ LP) ⊗≫
      ((ai ≫ Qq) ≫ (aM ≫ N)) ◁ skWi ⊗≫ (LQ ▷ N) ▷ SinkW ⊗≫ srWi ▷ SinkW ⊗≫ 𝟙 (SrcW ≫ SinkW) := by
  calc _ = 𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫
      (ai ≫ Qq ≫ N₀q) ◁ (N₀iq ◁ (ηM ▷ (Pq ≫ aa))) ⊗≫ (ai ≫ Qq ≫ N₀q) ◁ (νi ▷ (aMi ≫ Pq ≫ aa)) ⊗≫
      ((((ai ≫ Qq) ≫ (N₀q ≫ Φ)) ≫ Ni) ◁ LP ≫ (((ai ≫ Qq) ◁ ν) ▷ Ni) ▷ PW) ⊗≫ ((ai ≫ Qq) ≫ (aM ≫ N)) ◁ skWi ⊗≫
      (LQ ▷ N) ▷ SinkW ⊗≫ srWi ▷ SinkW ⊗≫ 𝟙 (SrcW ≫ SinkW) := by
        bicategory
    _ = _ := by
        rw [whisker_exchange]

/-- Step 6 of the calc: the nest glue (`uoy_nestGlue_nf`, backwards). -/
theorem uoy_step6 :
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫
      (ai ≫ Qq ≫ N₀q) ◁ (N₀iq ◁ (ηM ▷ (Pq ≫ aa))) ⊗≫ (ai ≫ Qq ≫ N₀q) ◁ (νi ▷ (aMi ≫ Pq ≫ aa)) ⊗≫
      ((((ai ≫ Qq) ◁ ν) ▷ Ni) ▷ (aMi ≫ Pq ≫ aa) ≫ (((ai ≫ Qq) ≫ (aM ≫ N)) ≫ Ni) ◁ LP) ⊗≫
      ((ai ≫ Qq) ≫ (aM ≫ N)) ◁ skWi ⊗≫ (LQ ▷ N) ▷ SinkW ⊗≫ srWi ▷ SinkW ⊗≫ 𝟙 (SrcW ≫ SinkW) =
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ ((ηM ⊗≫
      aM ◁ (κWi ▷ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi)) ▷ (Pq ≫ aa)) ⊗≫ (((ai ≫ Qq) ≫ (aM ≫ N)) ≫ Ni) ◁ LP ⊗≫
      ((ai ≫ Qq) ≫ (aM ≫ N)) ◁ skWi ⊗≫ (LQ ▷ N) ▷ SinkW ⊗≫ srWi ▷ SinkW ⊗≫ 𝟙 (SrcW ≫ SinkW) := by
  calc _ = 𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ ((mIdi ≫ κ₀qi ≫ tNi ⊗≫
      N₀q ◁ (N₀iq ◁ ηM) ⊗≫ N₀q ◁ (νi ▷ aMi) ⊗≫ ν ▷ (Ni ≫ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi)) ▷ (Pq ≫ aa)) ⊗≫
      (((ai ≫ Qq) ≫ (aM ≫ N)) ≫ Ni) ◁ LP ⊗≫ ((ai ≫ Qq) ≫ (aM ≫ N)) ◁ skWi ⊗≫ (LQ ▷ N) ▷ SinkW ⊗≫ srWi ▷ SinkW ⊗≫
      𝟙 (SrcW ≫ SinkW) := by
        bicategory
    _ = _ := by
        rw [← uoy_nestGlue_nf d Y R]

/-- Step 7 of the calc: the source cells before the sink's regroup (one interchange). -/
theorem uoy_step7 :
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ ((ηM ⊗≫
      aM ◁ (κWi ▷ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi)) ▷ (Pq ≫ aa)) ⊗≫ (((ai ≫ Qq) ≫ (aM ≫ N)) ≫ Ni) ◁ LP ⊗≫
      ((ai ≫ Qq) ≫ (aM ≫ N)) ◁ skWi ⊗≫ (LQ ▷ N) ▷ SinkW ⊗≫ srWi ▷ SinkW ⊗≫ 𝟙 (SrcW ≫ SinkW) =
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ ((ηM ⊗≫
      aM ◁ (κWi ▷ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi)) ▷ (Pq ≫ aa)) ⊗≫ (((ai ≫ Qq) ≫ (aM ≫ N)) ≫ Ni) ◁ LP ⊗≫
      ((LQ ▷ N ≫ srWi) ▷ (Ni ≫ PW) ≫ SrcW ◁ skWi) ⊗≫ 𝟙 (SrcW ≫ SinkW) := by
  calc _ = 𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ ((ηM ⊗≫
      aM ◁ (κWi ▷ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi)) ▷ (Pq ≫ aa)) ⊗≫ (((ai ≫ Qq) ≫ (aM ≫ N)) ≫ Ni) ◁ LP ⊗≫
      (((ai ≫ (Qq ≫ aM)) ≫ N) ◁ skWi ≫ (LQ ▷ N ≫ srWi) ▷ SinkW) ⊗≫ 𝟙 (SrcW ≫ SinkW) := by
        bicategory
    _ = _ := by
        rw [whisker_exchange]

/-- Step 8 of the calc: the lowering of `Q*` before that of `P*` (one interchange). -/
theorem uoy_step8 :
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ ((ηM ⊗≫
      aM ◁ (κWi ▷ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi)) ▷ (Pq ≫ aa)) ⊗≫ (((ai ≫ Qq) ≫ (aM ≫ N)) ≫ Ni) ◁ LP ⊗≫
      ((LQ ▷ N ≫ srWi) ▷ (Ni ≫ PW) ≫ SrcW ◁ skWi) ⊗≫ 𝟙 (SrcW ≫ SinkW) =
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ ((ηM ⊗≫
      aM ◁ (κWi ▷ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi)) ▷ (Pq ≫ aa)) ⊗≫
      (((LQ ▷ N) ▷ Ni) ▷ (aMi ≫ Pq ≫ aa) ≫ ((QW ≫ N) ≫ Ni) ◁ LP) ⊗≫ srWi ▷ (Ni ≫ PW) ⊗≫ SrcW ◁ skWi ⊗≫
      𝟙 (SrcW ≫ SinkW) := by
  calc _ = 𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ ((ηM ⊗≫
      aM ◁ (κWi ▷ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi)) ▷ (Pq ≫ aa)) ⊗≫
      ((((ai ≫ (Qq ≫ aM)) ≫ N) ≫ Ni) ◁ LP ≫ ((LQ ▷ N) ▷ Ni) ▷ PW) ⊗≫ srWi ▷ (Ni ≫ PW) ⊗≫ SrcW ◁ skWi ⊗≫
      𝟙 (SrcW ≫ SinkW) := by
        bicategory
    _ = _ := by
        rw [whisker_exchange]

/-- Step 9 of the calc: the lowering of `Q*` before the inserted nest (one interchange). -/
theorem uoy_step9 :
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ ((ηM ⊗≫
      aM ◁ (κWi ▷ aMi) ⊗≫ 𝟙 (aM ≫ N ≫ Ni ≫ aMi)) ▷ (Pq ≫ aa)) ⊗≫
      (((LQ ▷ N) ▷ Ni) ▷ (aMi ≫ Pq ≫ aa) ≫ ((QW ≫ N) ≫ Ni) ◁ LP) ⊗≫ srWi ▷ (Ni ≫ PW) ⊗≫ SrcW ◁ skWi ⊗≫
      𝟙 (SrcW ≫ SinkW) =
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ (ηM ▷ (Pq ≫ aa)) ⊗≫
      (LQ ▷ (𝟙 (M ⊗ W) ≫ (aMi ≫ Pq ≫ aa)) ≫ QW ◁ (κWi ▷ (aMi ≫ Pq ≫ aa))) ⊗≫ ((QW ≫ N) ≫ Ni) ◁ LP ⊗≫
      srWi ▷ (Ni ≫ PW) ⊗≫ SrcW ◁ skWi ⊗≫ 𝟙 (SrcW ≫ SinkW) := by
  calc _ = 𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ (ηM ▷ (Pq ≫ aa)) ⊗≫
      ((ai ≫ (Qq ≫ aM)) ◁ (κWi ▷ (aMi ≫ Pq ≫ aa)) ≫ LQ ▷ ((N ≫ Ni) ≫ (aMi ≫ Pq ≫ aa))) ⊗≫ ((QW ≫ N) ≫ Ni) ◁ LP ⊗≫
      srWi ▷ (Ni ≫ PW) ⊗≫ SrcW ◁ skWi ⊗≫ 𝟙 (SrcW ≫ SinkW) := by
        bicategory
    _ = _ := by
        rw [whisker_exchange]

/-- Step 10 of the calc: the inserted nest after the lowering of `P*` (one interchange). -/
theorem uoy_step10 :
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ (ηM ▷ (Pq ≫ aa)) ⊗≫
      (LQ ▷ (𝟙 (M ⊗ W) ≫ (aMi ≫ Pq ≫ aa)) ≫ QW ◁ (κWi ▷ (aMi ≫ Pq ≫ aa))) ⊗≫ ((QW ≫ N) ≫ Ni) ◁ LP ⊗≫
      srWi ▷ (Ni ≫ PW) ⊗≫ SrcW ◁ skWi ⊗≫ 𝟙 (SrcW ≫ SinkW) =
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ (ηM ▷ (Pq ≫ aa)) ⊗≫
      LQ ▷ (𝟙 (M ⊗ W) ≫ (aMi ≫ Pq ≫ aa)) ⊗≫ QW ◁ (𝟙 (M ⊗ W) ◁ LP ≫ κWi ▷ PW) ⊗≫ srWi ▷ (Ni ≫ PW) ⊗≫ SrcW ◁ skWi ⊗≫
      𝟙 (SrcW ≫ SinkW) := by
  calc _ = 𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ (ηM ▷ (Pq ≫ aa)) ⊗≫
      LQ ▷ (𝟙 (M ⊗ W) ≫ (aMi ≫ Pq ≫ aa)) ⊗≫ QW ◁ (κWi ▷ (aMi ≫ Pq ≫ aa) ≫ (N ≫ Ni) ◁ LP) ⊗≫ srWi ▷ (Ni ≫ PW) ⊗≫
      SrcW ◁ skWi ⊗≫ 𝟙 (SrcW ≫ SinkW) := by
        bicategory
    _ = _ := by
        rw [← whisker_exchange]

/-- The calc: from the pair-level opening's normal form to G4's opening's normal form, given the two block laws. -/
theorem uoy_chain (hS : ai ◁ (tQ ▷ Φ) ≫ ai ◁ (srqi ▷ Φ) ≫ src =
      𝟙 (ai ≫ ((Qq ≫ N₀q) ≫ Φ)) ⊗≫ (ai ≫ Qq) ◁ ν ⊗≫ LQ ▷ N ⊗≫ srWi ⊗≫ 𝟙 SrcW) (hK : tP ▷ aa ≫ skqi ▷ aa ≫ sink =
      𝟙 ((N₀iq ≫ Pq) ≫ aa) ⊗≫ N₀iq ◁ (ηM ▷ (Pq ≫ aa)) ⊗≫ (N₀iq ≫ aM) ◁ LP ⊗≫ νi ▷ PW ⊗≫ Φ ◁ skWi ⊗≫
        𝟙 (Φ ≫ SinkW)) :
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (N₀q ◁ tP)) ▷ aa) ⊗≫
      ((ai ◁ SRC) ▷ (NPq ≫ aa) ≫ (ai ≫ Srcq) ◁ SINK) ⊗≫ src ▷ SinkW ⊗≫ 𝟙 (SrcW ≫ SinkW) =
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ (ηM ▷ (Pq ≫ aa)) ⊗≫
      LQ ▷ (𝟙 (M ⊗ W) ≫ (aMi ≫ Pq ≫ aa)) ⊗≫ QW ◁ (𝟙 (M ⊗ W) ◁ LP ≫ κWi ▷ PW) ⊗≫ srWi ▷ (Ni ≫ PW) ⊗≫ SrcW ◁ skWi ⊗≫
      𝟙 (SrcW ≫ SinkW) :=
  (uoy_step1 d Y R) |>.trans
    (uoy_step2 d Y R hS hK) |>.trans
    (uoy_step3 d Y R) |>.trans
    (uoy_step4 d Y R) |>.trans
    (uoy_step5 d Y R) |>.trans
    (uoy_step6 d Y R) |>.trans
    (uoy_step7 d Y R) |>.trans
    (uoy_step8 d Y R) |>.trans
    (uoy_step9 d Y R) |>.trans
    (uoy_step10 d Y R)

set_option maxHeartbeats 1000000 in
/-- The reduction: the iso equation of `upperTriangleOpen_boxLower_unnestY` follows from the equation of the two `⊗≫` normal
forms (the dictionary at both rests, `slotBoxLower'_natural`, `slotBoxLower'_comp`, the tensorator toolkit, `bicategory`). -/
theorem uoy_of_hom (h : 𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (N₀q ◁ tP)) ▷ aa) ⊗≫
      ((ai ◁ SRC) ▷ (NPq ≫ aa) ≫ (ai ≫ Srcq) ◁ SINK) ⊗≫ src ▷ SinkW ⊗≫ 𝟙 (SrcW ≫ SinkW) =
    𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ (ai ≫ Qq) ◁ (ηM ▷ (Pq ≫ aa)) ⊗≫
      LQ ▷ (𝟙 (M ⊗ W) ≫ (aMi ≫ Pq ≫ aa)) ⊗≫ QW ◁ (𝟙 (M ⊗ W) ◁ LP ≫ κWi ▷ PW) ⊗≫ srWi ▷ (Ni ≫ PW) ⊗≫ SrcW ◁ skWi ⊗≫
      𝟙 (SrcW ≫ SinkW)) :
    slotBoxLower (y₂ := Y) d.TStar R ≪≫ d.upperTriangleOpen (Y ⊗ R) =
      slotIso (d.upperTriangleOpen Y) R ≪≫ slotEventsUnnestY d Y R := by
  rw [upperTriangleOpen_eq_regroup d (Y ⊗ R), upperTriangleOpen_eq_regroup d Y, ← slotBoxLower'_eq,
    ← Iso.trans_assoc, slotBoxLower'_natural]
  unfold slotIso
  rw [BraidedMonoidalBicategory.map₂Iso_prod_trans_left]
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]
  congr 1
  rw [slotBoxLower'_comp]
  unfold TwoDualizableData.slotEventsUnnestY
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, trWhisk, Category.assoc,
    comp_whiskerRight, whiskerLeft_comp]
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_comp]
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft]
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_whiskerRight]
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_associator_hom]
  repeat rw [BraidedMonoidalBicategory.map₂_prod_id_associator_inv]
  repeat rw [map₂_prod_id_leftUnitor_inv']
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp, Iso.hom_inv_id_assoc,
    whiskerLeft_hom_inv_assoc]
  simp only [← whiskerLeft_comp_assoc]
  simp only [hom_inv_whiskerRight, Category.comp_id]
  simp only [whiskerLeft_comp, Category.assoc]
  symm
  calc _ = 𝟙 (ai ≫ (((Q ≫ P) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ aa) ⊗≫ ai ◁ (t₁i ▷ aa) ⊗≫ ai ◁ (t₂i ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (mIdi ▷ Pq)) ▷ aa) ⊗≫
      ai ◁ ((Qq ◁ (κ₀qi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (tNi ▷ Pq)) ▷ aa) ⊗≫ ai ◁ ((Qq ◁ (N₀q ◁ tP)) ▷ aa) ⊗≫
      ((ai ◁ SRC) ▷ (NPq ≫ aa) ≫ (ai ≫ Srcq) ◁ SINK) ⊗≫ src ▷ SinkW ⊗≫ 𝟙 (SrcW ≫ SinkW) := by
        bicategory
    _ = _ := h
    _ = _ := by
        bicategory

/-- **The two openings of the nested closed slot agree, upper triangle, general second strand**, from the two block laws:
G4's opening at the full rest, `slotBoxLower d.TStar R ≪≫ upperTriangleOpen (Y ⊗ R)`, equals the pair-level opening followed by
the left unnesting, `slotIso (upperTriangleOpen Y) R ≪≫ slotEventsUnnestY d Y R`, given `upperOpen_srcBlock d Y R` (`hsrc`) and
`upperOpen_sinkBlock d Y R` (`hsink`) in their exact statements. -/
theorem uoy_assembly
    (hsrc : whiskerLeftIso (assocInv A Y R)
        (whiskerRightIso (tensorRightComp ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 Y) (srcNest A d.dual A Y) R ≪≫
            trWhisk (srcRegroupR d.evDual A Y).symm R)
          (assoc A (d.dual ⊗ (A ⊗ Y)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) R) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y R)))) ≪≫
      d.slotSrcEventUnnestY Y R =
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (assocInv A Y R ≫ (((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R)) (nestAssoc A d.dual A Y R) ≪⊗≫
      whiskerRightIso (slotBoxLower' (y₂ := Y) (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) R) (srcNest A d.dual A (Y ⊗ R)) ≪⊗≫
      (srcRegroupR d.evDual A (Y ⊗ R)).symm ≪⊗≫ Iso.refl _)
    (hsink : whiskerRightIso (tensorRightComp (srcNestInv A d.dual A Y)
          ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 Y) R ≪≫
          trWhisk (sinkRegroup d.coevDual A Y).symm R) (assoc A Y R) ≪≫
      d.slotSinkEventUnnestY Y R =
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (srcNestInv A d.dual A Y ⊗ₘ 𝟙 R)
        (whiskerRightIso (assocUnit (A ⊗ (d.dual ⊗ A)) Y R)
          ((((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 R) ≫ assoc A Y R)) ≪⊗≫
      whiskerLeftIso ((srcNestInv A d.dual A Y ⊗ₘ 𝟙 R) ≫ assoc (A ⊗ (d.dual ⊗ A)) Y R)
        (slotBoxLower' (y₂ := Y) (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) R) ≪⊗≫
      whiskerRightIso (nestAssocInv A d.dual A Y R) ((assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 (Y ⊗ R)) ≪⊗≫
      whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ Y)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) R) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y R)))
        (sinkRegroup d.coevDual A (Y ⊗ R)).symm ≪⊗≫ Iso.refl _) :
    slotBoxLower (y₂ := Y) d.TStar R ≪≫ d.upperTriangleOpen (Y ⊗ R) =
      slotIso (d.upperTriangleOpen Y) R ≪≫ slotEventsUnnestY d Y R :=
  uoy_of_hom d Y R (uoy_chain d Y R (uoy_srcBlock_nf d Y R hsrc) (uoy_sinkBlock_nf d Y R hsink))

end Cattrace.TwoDualizableData
