import Cattrace.Bicategory.Monoidal.SlotUnitForms.NestCarry

/-! FROZEN (G3 worker a0426, 2026-10-26 14:10Z, for the lead → a450e): **(C2)** `nestCarry_srcAt_unnest_eq` — the slot carry of
the right insertion `S` on `Z` through the regroup nest `(z₁, z₂, r)`, after the un-nesting at the top, is the top carry of `S`
across the nest letters `srcNest z₁ z₂ r Z`, the three-level un-nesting read backwards, and the coherence `nestLettersCoh`.

**Where it is used.** E5' (`τ25c'_eq`, node `lem_gamma1_slot_eq_block_25_ref_prime`), the regroup end at the level of
`R' = (z₁ ⊗ (z₂ ⊗ r)) ⊗ Z` with `(z₁, z₂, r) = (A*, A, A*)`, `Z = A ⊗ A*`, `S = d.evDual : I ⟶ A* ⊗ A`: the pasted event `τ25ρc'`
(`Hex25Rho`) carries the nested insertion `t25 ≅ riZ ≫ assoc A A* V` through `srcNest` by
`compNat (slotKappa z₁ (z₂ ⊗ r) t25) (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r t25))`; the generated event `τ25ρ'` (`Hex25`) has the top
carry `srcBottomPastR S N25`, `N25 = 𝟙 A ⊗ₘ srcNest …`, the generated coherence `coh25ρ'` and the un-nesting tower `ref25g`.
After `slotKappa_comp` (the `assoc A A* V` letter's carries cancel against `κfg25`) the remaining identity at level `R'` is (C2).

**Route.** `rw [slotKappa_srcAt_eq z₁ (z₂ ⊗ r) Z S, slotKappa_srcAt_eq z₂ r Z S]` ((C1) for the two nest letters),
`srcNestRightIns'_eq` (×2), `← tlComp₂₂_eq_whiskerNatLeft`, `tlComp₂₂_whiskerRight`, `tlComp₂₂_trans`/`tlComp₂₂_whiskerLeft` to
split the whiskered inner carry; on the right `srcBottomPastR_comp` (the top carry across `srcNest = assoc ≫ (𝟙 z₁ ⊗ₘ assoc)`
splits into the two letters, with `tensorRightComp`), then `tlComp₂₂_srcBottomPastR_eq` / `topInsertUnnest_conj` (the carry
across the whiskered letter `𝟙 z₁ ⊗ₘ assoc z₂ r Z` is the `z₁`-whiskered carry across `assoc z₂ r Z` between the un-nestings
`topInsertUnnest' z₁ ((z₂ ⊗ r) ⊗ Z) S`, `topInsertUnnest' z₁ (z₂ ⊗ (r ⊗ Z)) S`, with `assocNat (𝟙 z₁) (assoc z₂ r Z) (𝟙 V)`).
Expected bookkeeping: the pair `topInsertUnnest' (z₁ ⊗ (z₂ ⊗ r)) Z S`/its inverse cancels (first factor against the first factor of
(C1)₁); the pair `tlWhisk z₁ (topInsertUnnest' (z₂ ⊗ r) Z S)` (last factor of `unnestTower z₁ (z₂ ⊗ r) Z S` read backwards, against
the first factor of the inner carry) cancels by `whiskerRightIso_whiskerLeftIso_cancel_assoc`; the pair `tensorRightComp …` cancels;
two whisker exchanges move `tlWhisk z₁ (pentagonator z₂ r Z V)⁻¹` before `srcBottomPastR S (assoc z₁ (z₂ ⊗ r) Z)⁻¹` and before
`topInsertUnnest' z₁ ((z₂ ⊗ r) ⊗ Z) S` (they act on disjoint segments: `whiskerLeftIso_whiskerRightIso_exchange_assoc`,
`whiskerLeftIso_exchange_whiskerRightIso_assoc`); then `ext`, `simp only [compNat, squarePaste, tlComp₂₂, tlWhisk_trans, …]`,
`bicategory` (atoms in the same order on both sides). The coherence `nestLettersCoh` below is the arrangement this route produces
(two pentagonators, `assocNat (𝟙 z₁) (assoc z₂ r Z) (𝟙 V)`, `tensorRightComp`, `tensorLeftComp`s); if the computation produces
a different arrangement, change `nestLettersCoh` here (it is this file's definition, not landed) — any arrangement works for the block as
long as (C2) holds with it, since the block identifies it with the generated `coh25ρ'` by `rebr_eq_cell` afterwards.
Proved inputs: `NestCarry` (C1, SR', solved forms, `unnestStep`), `Hex25Unit` (`topInsertUnnest_conj`, `tlComp₂₂_trans`,
`tlComp₂₂_whiskerRight`, `tlComp₂₂_whiskerLeft`), `Hex` (`srcBottomPastR_comp`), `JumpStageIII` (`tlWhisk_*`).

**Proof as realized (G3 worker a450e, 2026-10-26).** The route above up to the conj identity, applied on the left
(`tlComp₂₂_whiskerRight_only`, `tlWhisk_symm`, `tlComp₂₂_srcBottomPastR_eq`), then `srcBottomPastR_comp` on the right;
`nestLettersCoh` is the frozen arrangement, unchanged. The bookkeeping is done at the hom level: after `ext` and the
hom-level `simp`, the two sides are brought to bicategorical normal form (`bicategory_nf`), where they carry the same
atoms up to three whisker exchanges (the prefix tensorator past the suffix tensorator, `topInsertUnnest' z₁ ((z₂ ⊗ r) ⊗ Z) S`
back over the P₂-block, `srcBottomPastR S (assoc z₁ (z₂ ⊗ r) Z)⁻¹` past the P₂-block and `assocNat`); each exchange is one
`rw` of the exact factor into `α ≫ A ◁ Γ⁻¹ ≫ atom ▷ W ≫ A' ◁ Γ ≫ α⁻¹` (`whisker_exchange`), the inverse pairs it leaves
cancel through `cancel_struct_aux`/`cancel_struct_aux₂` (the structural automorphism between them closed by `bicategory`),
and `bicategory` closes. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

open BraidedMonoidalBicategory

omit [SyllepticMonoidalBicategory B] in
/-- Two inverse 2-cells separated by a structural automorphism cancel. -/
theorem cancel_struct_aux {a b : B} {W₁ W₂ : a ⟶ b} (P : W₁ ⟶ W₂) (Q : W₂ ⟶ W₁) (hPQ : P ≫ Q = 𝟙 W₁) (s : W₂ ⟶ W₂)
    (hs : s = 𝟙 W₂) {k : a ⟶ b} (rest : W₁ ⟶ k) : P ≫ s ≫ Q ≫ rest = rest := by
  subst hs; rw [Category.id_comp, ← Category.assoc, hPQ, Category.id_comp]

omit [SyllepticMonoidalBicategory B] in
/-- Two inverse 2-cells separated by two structural pieces composing to the identity cancel. -/
theorem cancel_struct_aux₂ {a b : B} {W₁ W₂ : a ⟶ b} (P : W₁ ⟶ W₂) (Q : W₂ ⟶ W₁) (hPQ : P ≫ Q = 𝟙 W₁) {W₃ : a ⟶ b}
    (s₁ : W₂ ⟶ W₃) (s₂ : W₃ ⟶ W₂) (hs : s₁ ≫ s₂ = 𝟙 W₂) {k : a ⟶ b} (rest : W₁ ⟶ k) :
    P ≫ s₁ ≫ s₂ ≫ Q ≫ rest = rest := by
  rw [← Category.assoc s₁, hs, Category.id_comp, ← Category.assoc, hPQ, Category.id_comp]

/-- The nest letters at `Z ⊗ V`, one level deeper than `srcNest`: the target word of the three-level un-nesting. -/
abbrev nestL (z₁ z₂ r Z V : B) : (z₁ ⊗ (z₂ ⊗ (r ⊗ Z))) ⊗ V ⟶ z₁ ⊗ (z₂ ⊗ (r ⊗ (Z ⊗ V))) :=
  assoc z₁ (z₂ ⊗ (r ⊗ Z)) V ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ (r ⊗ Z) V ≫ (𝟙 z₂ ⊗ₘ assoc r Z V)))

/-- The coherence between the nest letters followed by the nest letters at `V` and the association of `V` followed by
the nest letters at `Z ⊗ V`: two pentagonators and the naturality of the associator in the whiskered nest letter. -/
def nestLettersCoh (z₁ z₂ r Z V : B) :
    (srcNest z₁ z₂ r Z ⊗ₘ 𝟙 V) ≫ nestL z₁ z₂ r Z V ≅ assoc (z₁ ⊗ (z₂ ⊗ r)) Z V ≫ srcNest z₁ z₂ r (Z ⊗ V) :=
  whiskerRightIso (tensorRightComp (assoc z₁ (z₂ ⊗ r) Z) (𝟙 z₁ ⊗ₘ assoc z₂ r Z) V).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (assoc z₁ (z₂ ⊗ r) Z ⊗ₘ 𝟙 V)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (assocNat (𝟙 z₁) (assoc z₂ r Z) (𝟙 V)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assoc z₁ ((z₂ ⊗ r) ⊗ Z) V)
          (tensorLeftComp z₁ (assoc z₂ r Z ⊗ₘ 𝟙 V) (assoc z₂ (r ⊗ Z) V ≫ (𝟙 z₂ ⊗ₘ assoc r Z V)) ≪≫
            tlWhisk z₁ (pentagonator z₂ r Z V) ≪≫
            (tensorLeftComp z₁ (assoc (z₂ ⊗ r) Z V) (assoc z₂ r (Z ⊗ V))).symm) ≪≫ (α_ _ _ _).symm) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (pentagonator z₁ (z₂ ⊗ r) Z V) (𝟙 z₁ ⊗ₘ assoc z₂ r (Z ⊗ V)) ≪≫ α_ _ _ _

set_option maxHeartbeats 1000000 in
/-- **(C2)** The slot carry of the right insertion `S` on `Z` through the nest `(z₁, z₂, r)`, after the un-nesting at the
top, is the top carry of `S` across the nest letters, the three-level un-nesting read backwards, and the coherence
`nestLettersCoh`. -/
theorem nestCarry_srcAt_unnest_eq (z₁ z₂ r Z : B) {V₁ V₂ : B} (S : unitObj B ⟶ V₁ ⊗ V₂) :
    whiskerRightIso (α_ _ _ _ ≪≫ (topInsertUnnest' (z₁ ⊗ (z₂ ⊗ r)) Z S).symm) (srcNest z₁ z₂ r (Z ⊗ (V₁ ⊗ V₂))) ≪≫
        compNat (slotKappa z₁ (z₂ ⊗ r) (runitInv Z ≫ (𝟙 Z ⊗ₘ S)))
          (whiskerNatLeft (𝟙 z₁) (slotKappa z₂ r (runitInv Z ≫ (𝟙 Z ⊗ₘ S)))) =
      α_ _ _ _ ≪≫
        whiskerLeftIso (runitInv ((z₁ ⊗ (z₂ ⊗ r)) ⊗ Z) ≫ (𝟙 ((z₁ ⊗ (z₂ ⊗ r)) ⊗ Z) ⊗ₘ S))
          (nestLettersCoh z₁ z₂ r Z (V₁ ⊗ V₂)).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (srcBottomPastR S (srcNest z₁ z₂ r Z)).symm (nestL z₁ z₂ r Z (V₁ ⊗ V₂)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (srcNest z₁ z₂ r Z)
          (α_ _ _ _ ≪≫ (unnestStep z₁ (unnestStep z₂ (topInsertUnnest' r Z S))).symm) := by
  rw [slotKappa_srcAt_eq z₁ (z₂ ⊗ r) Z S, slotKappa_srcAt_eq z₂ r Z S]
  rw [srcNestRightIns'_eq, srcNestRightIns'_eq]
  rw [← tlComp₂₂_eq_whiskerNatLeft]
  -- split tlComp₂₂ z₁ over the κ₂ chain
  rw [tlComp₂₂_whiskerRight]
  simp only [tlComp₂₂_trans]
  -- the inner carry R₂ through the conj identity: tlWhisk z₁ R₂ → tlComp₂₂ z₁ R₂ → R(𝟙 z₁ ⊗ a₂) with assocNat
  rw [tlComp₂₂_whiskerRight_only, tlWhisk_symm]
  have hw : tlWhisk z₁ (srcBottomPastR S (assoc z₂ r Z)) =
      (tensorLeftComp z₁ _ _).symm ≪≫ tlComp₂₂ z₁ (srcBottomPastR S (assoc z₂ r Z)) ≪≫ tensorLeftComp z₁ _ _ := by
    simp only [tlComp₂₂, Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]
  rw [hw, tlComp₂₂_srcBottomPastR_eq]
  -- the right: the top carry across the composite nest letter splits
  rw [srcBottomPastR_comp]
  -- everything else to the hom level
  unfold compNat squarePaste unnestTower unnestStep nestLettersCoh tlComp₂₂ tlComp₁₂
  simp only [tlWhisk_trans, tlWhisk_symm, tlWhisk_whiskerRightIso, tlWhisk_whiskerLeftIso, tlWhisk_associator]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
    whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
  -- E1: the tensorator of the prefix (tLC₅) jumps left over the tensorator of the suffix (tLC₁₂)
  rw [show (tensorLeftComp z₁ (runitInv ((z₂ ⊗ r) ⊗ Z)) (𝟙 ((z₂ ⊗ r) ⊗ Z) ⊗ₘ S)).hom ▷
        (𝟙 z₁ ⊗ₘ (assoc (z₂ ⊗ r) Z (V₁ ⊗ V₂) ≫ assoc z₂ r (Z ⊗ (V₁ ⊗ V₂)))) =
      ((𝟙 z₁ ⊗ₘ runitInv ((z₂ ⊗ r) ⊗ Z)) ≫ (𝟙 z₁ ⊗ₘ (𝟙 ((z₂ ⊗ r) ⊗ Z) ⊗ₘ S))) ◁
          (tensorLeftComp z₁ (assoc (z₂ ⊗ r) Z (V₁ ⊗ V₂)) (assoc z₂ r (Z ⊗ (V₁ ⊗ V₂)))).inv ≫
        (tensorLeftComp z₁ (runitInv ((z₂ ⊗ r) ⊗ Z)) (𝟙 ((z₂ ⊗ r) ⊗ Z) ⊗ₘ S)).hom ▷
          ((𝟙 z₁ ⊗ₘ assoc (z₂ ⊗ r) Z (V₁ ⊗ V₂)) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Z ⊗ (V₁ ⊗ V₂)))) ≫
        (𝟙 z₁ ⊗ₘ (runitInv ((z₂ ⊗ r) ⊗ Z) ≫ (𝟙 ((z₂ ⊗ r) ⊗ Z) ⊗ₘ S))) ◁
          (tensorLeftComp z₁ (assoc (z₂ ⊗ r) Z (V₁ ⊗ V₂)) (assoc z₂ r (Z ⊗ (V₁ ⊗ V₂)))).hom from by
      rw [whisker_exchange_assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]]
  bicategory_nf
  simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_refl',
    whiskerLeftIso_refl', id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc,
    Iso.hom_inv_id, Iso.inv_hom_id, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight]
  bicategory_nf
  -- E2: the un-nesting of the inner insertion (T z₁ (YZ)) jumps back over the P₂-block
  rw [show assoc z₁ (z₂ ⊗ r) Z ◁ (topInsertUnnest' z₁ ((z₂ ⊗ r) ⊗ Z) S).hom ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r Z ⊗ₘ 𝟙 (V₁ ⊗ V₂)) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂))) =
      assoc z₁ (z₂ ⊗ r) Z ◁ ((α_ _ (𝟙 z₁ ⊗ₘ (assoc z₂ r Z ⊗ₘ 𝟙 (V₁ ⊗ V₂))) (𝟙 z₁ ⊗ₘ (assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂))))).hom ≫ _ ◁ (tensorLeftComp z₁ (assoc (z₂ ⊗ r) Z (V₁ ⊗ V₂)) (assoc z₂ r (Z ⊗ (V₁ ⊗ V₂))) ≪≫ (tlWhisk z₁ (pentagonator z₂ r Z (V₁ ⊗ V₂))).symm ≪≫ (tensorLeftComp z₁ (assoc z₂ r Z ⊗ₘ 𝟙 (V₁ ⊗ V₂)) (assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂)))).symm).inv ≫ (topInsertUnnest' z₁ ((z₂ ⊗ r) ⊗ Z) S).hom ▷ ((𝟙 z₁ ⊗ₘ assoc (z₂ ⊗ r) Z (V₁ ⊗ V₂)) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Z ⊗ (V₁ ⊗ V₂)))) ≫
        _ ◁ (tensorLeftComp z₁ (assoc (z₂ ⊗ r) Z (V₁ ⊗ V₂)) (assoc z₂ r (Z ⊗ (V₁ ⊗ V₂))) ≪≫ (tlWhisk z₁ (pentagonator z₂ r Z (V₁ ⊗ V₂))).symm ≪≫ (tensorLeftComp z₁ (assoc z₂ r Z ⊗ₘ 𝟙 (V₁ ⊗ V₂)) (assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂)))).symm).hom ≫ (α_ _ (𝟙 z₁ ⊗ₘ (assoc z₂ r Z ⊗ₘ 𝟙 (V₁ ⊗ V₂))) (𝟙 z₁ ⊗ₘ (assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂))))).inv) from by
      rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
      bicategory]
  -- E3 (on the right): the top carry across a₁ jumps back over the P₂-block and assocNat
  rw [show (srcBottomPastR S (assoc z₁ (z₂ ⊗ r) Z)).inv ▷ ((𝟙 z₁ ⊗ₘ assoc z₂ r Z) ⊗ₘ 𝟙 (V₁ ⊗ V₂)) ▷ assoc z₁ (z₂ ⊗ r ⊗ Z) (V₁ ⊗ V₂) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂))) =
      (α_ (((runitInv ((z₁ ⊗ (z₂ ⊗ r)) ⊗ Z) ≫ (𝟙 ((z₁ ⊗ (z₂ ⊗ r)) ⊗ Z) ⊗ₘ S)) ≫ (assoc z₁ (z₂ ⊗ r) Z ⊗ₘ 𝟙 (V₁ ⊗ V₂))) ≫ ((𝟙 z₁ ⊗ₘ assoc z₂ r Z) ⊗ₘ 𝟙 (V₁ ⊗ V₂))) (assoc z₁ (z₂ ⊗ (r ⊗ Z)) (V₁ ⊗ V₂)) (𝟙 z₁ ⊗ₘ (assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂))))).hom ≫ (α_ ((runitInv ((z₁ ⊗ (z₂ ⊗ r)) ⊗ Z) ≫ (𝟙 ((z₁ ⊗ (z₂ ⊗ r)) ⊗ Z) ⊗ₘ S)) ≫ (assoc z₁ (z₂ ⊗ r) Z ⊗ₘ 𝟙 (V₁ ⊗ V₂))) ((𝟙 z₁ ⊗ₘ assoc z₂ r Z) ⊗ₘ 𝟙 (V₁ ⊗ V₂)) (assoc z₁ (z₂ ⊗ (r ⊗ Z)) (V₁ ⊗ V₂) ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂)))))).hom ≫ ((runitInv ((z₁ ⊗ (z₂ ⊗ r)) ⊗ Z) ≫ (𝟙 ((z₁ ⊗ (z₂ ⊗ r)) ⊗ Z) ⊗ₘ S)) ≫ (assoc z₁ (z₂ ⊗ r) Z ⊗ₘ 𝟙 (V₁ ⊗ V₂))) ◁ (α_ _ _ _ ≪≫ whiskerLeftIso (assoc z₁ ((z₂ ⊗ r) ⊗ Z) (V₁ ⊗ V₂)) (tensorLeftComp z₁ (assoc (z₂ ⊗ r) Z (V₁ ⊗ V₂)) (assoc z₂ r (Z ⊗ (V₁ ⊗ V₂))) ≪≫ (tlWhisk z₁ (pentagonator z₂ r Z (V₁ ⊗ V₂))).symm ≪≫ (tensorLeftComp z₁ (assoc z₂ r Z ⊗ₘ 𝟙 (V₁ ⊗ V₂)) (assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂)))).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (assocNat (𝟙 z₁) (assoc z₂ r Z) (𝟙 (V₁ ⊗ V₂))).symm (𝟙 z₁ ⊗ₘ (assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂)))) ≪≫ α_ _ _ _).inv ≫ (srcBottomPastR S (assoc z₁ (z₂ ⊗ r) Z)).inv ▷ ((assoc z₁ ((z₂ ⊗ r) ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₁ ⊗ₘ assoc (z₂ ⊗ r) Z (V₁ ⊗ V₂))) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Z ⊗ (V₁ ⊗ V₂)))) ≫
        (assoc z₁ (z₂ ⊗ r) Z ≫ (runitInv (z₁ ⊗ ((z₂ ⊗ r) ⊗ Z)) ≫ (𝟙 (z₁ ⊗ ((z₂ ⊗ r) ⊗ Z)) ⊗ₘ S))) ◁ (α_ _ _ _ ≪≫ whiskerLeftIso (assoc z₁ ((z₂ ⊗ r) ⊗ Z) (V₁ ⊗ V₂)) (tensorLeftComp z₁ (assoc (z₂ ⊗ r) Z (V₁ ⊗ V₂)) (assoc z₂ r (Z ⊗ (V₁ ⊗ V₂))) ≪≫ (tlWhisk z₁ (pentagonator z₂ r Z (V₁ ⊗ V₂))).symm ≪≫ (tensorLeftComp z₁ (assoc z₂ r Z ⊗ₘ 𝟙 (V₁ ⊗ V₂)) (assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂)))).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (assocNat (𝟙 z₁) (assoc z₂ r Z) (𝟙 (V₁ ⊗ V₂))).symm (𝟙 z₁ ⊗ₘ (assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂)))) ≪≫ α_ _ _ _).hom ≫ (α_ (assoc z₁ (z₂ ⊗ r) Z ≫ (runitInv (z₁ ⊗ ((z₂ ⊗ r) ⊗ Z)) ≫ (𝟙 (z₁ ⊗ ((z₂ ⊗ r) ⊗ Z)) ⊗ₘ S))) ((𝟙 z₁ ⊗ₘ assoc z₂ r Z) ⊗ₘ 𝟙 (V₁ ⊗ V₂)) (assoc z₁ (z₂ ⊗ (r ⊗ Z)) (V₁ ⊗ V₂) ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂)))))).inv ≫ (α_ ((assoc z₁ (z₂ ⊗ r) Z ≫ (runitInv (z₁ ⊗ ((z₂ ⊗ r) ⊗ Z)) ≫ (𝟙 (z₁ ⊗ ((z₂ ⊗ r) ⊗ Z)) ⊗ₘ S))) ≫ ((𝟙 z₁ ⊗ₘ assoc z₂ r Z) ⊗ₘ 𝟙 (V₁ ⊗ V₂))) (assoc z₁ (z₂ ⊗ (r ⊗ Z)) (V₁ ⊗ V₂)) (𝟙 z₁ ⊗ₘ (assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂))))).inv from by
      rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
      bicategory]
  -- the two inverse pairs separated by a structural automorphism
  have h₁ : assoc z₁ (z₂ ⊗ r) Z ◁ (tensorLeftComp z₁ (runitInv ((z₂ ⊗ r) ⊗ Z)) (𝟙 ((z₂ ⊗ r) ⊗ Z) ⊗ₘ S)).inv ▷ (𝟙 z₁ ⊗ₘ assoc (z₂ ⊗ r) Z (V₁ ⊗ V₂)) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Z ⊗ V₁ ⊗ V₂)) ≫ assoc z₁ (z₂ ⊗ r) Z ◁ (tensorLeftComp z₁ (runitInv ((z₂ ⊗ r) ⊗ Z)) (𝟙 ((z₂ ⊗ r) ⊗ Z) ⊗ₘ S)).hom ▷ (𝟙 z₁ ⊗ₘ assoc (z₂ ⊗ r) Z (V₁ ⊗ V₂)) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ r (Z ⊗ V₁ ⊗ V₂)) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, id_whiskerRight,
      whiskerLeft_id]
  have h₂ : runitInv ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ◁ (𝟙 ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ⊗ₘ S) ◁ (tensorRightComp (assoc z₁ (z₂ ⊗ r) Z) (𝟙 z₁ ⊗ₘ assoc z₂ r Z) (V₁ ⊗ V₂)).hom ▷ assoc z₁ (z₂ ⊗ r ⊗ Z) (V₁ ⊗ V₂) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂))) ≫ runitInv ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ◁ (𝟙 ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ⊗ₘ S) ◁ (tensorRightComp (assoc z₁ (z₂ ⊗ r) Z) (𝟙 z₁ ⊗ₘ assoc z₂ r Z) (V₁ ⊗ V₂)).inv ▷ assoc z₁ (z₂ ⊗ r ⊗ Z) (V₁ ⊗ V₂) ▷ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂))) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      id_whiskerRight, whiskerLeft_id, whiskerLeft_id]
  rw [cancel_struct_aux _ _ h₁]
  rotate_left
  · simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_refl',
      id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    try bicategory
  rw [cancel_struct_aux _ _ h₂]
  rotate_left
  · simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_refl',
      id_whiskerRight, Category.id_comp, Category.comp_id]
    try bicategory
  -- expand the exchange isos before normalizing
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight]
  bicategory_nf
  simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_refl',
    whiskerLeftIso_refl', id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc,
    Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight]
  bicategory_nf
  -- the four inverse pairs produced by the second exchange cancel, innermost first
  have hp0 : runitInv ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ◁ (𝟙 ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ⊗ₘ S) ◁ (assoc z₁ (z₂ ⊗ r) Z ⊗ₘ 𝟙 (V₁ ⊗ V₂)) ◁ (assocNat (𝟙 z₁) (assoc z₂ r Z) (𝟙 (V₁ ⊗ V₂))).inv ▷ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂))) ≫ runitInv ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ◁ (𝟙 ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ⊗ₘ S) ◁ (assoc z₁ (z₂ ⊗ r) Z ⊗ₘ 𝟙 (V₁ ⊗ V₂)) ◁ (assocNat (𝟙 z₁) (assoc z₂ r Z) (𝟙 (V₁ ⊗ V₂))).hom ▷ (𝟙 z₁ ⊗ₘ assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂))) = 𝟙 _ := by
    simp only [← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
  rw [cancel_struct_aux _ _ hp0]
  rotate_left
  · simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_refl',
      whiskerLeft_id, Category.id_comp, Category.comp_id]
    try bicategory
  have hp1 : runitInv ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ◁ (𝟙 ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ⊗ₘ S) ◁ (assoc z₁ (z₂ ⊗ r) Z ⊗ₘ 𝟙 (V₁ ⊗ V₂)) ◁ assoc z₁ ((z₂ ⊗ r) ⊗ Z) (V₁ ⊗ V₂) ◁ (tensorLeftComp z₁ (assoc z₂ r Z ⊗ₘ 𝟙 (V₁ ⊗ V₂)) (assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂)))).inv ≫ runitInv ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ◁ (𝟙 ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ⊗ₘ S) ◁ (assoc z₁ (z₂ ⊗ r) Z ⊗ₘ 𝟙 (V₁ ⊗ V₂)) ◁ assoc z₁ ((z₂ ⊗ r) ⊗ Z) (V₁ ⊗ V₂) ◁ (tensorLeftComp z₁ (assoc z₂ r Z ⊗ₘ 𝟙 (V₁ ⊗ V₂)) (assoc z₂ (r ⊗ Z) (V₁ ⊗ V₂) ≫ (𝟙 z₂ ⊗ₘ assoc r Z (V₁ ⊗ V₂)))).hom = 𝟙 _ := by
    simp only [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
  rw [cancel_struct_aux₂ _ _ hp1]
  rotate_left
  · simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_refl',
      whiskerLeftIso_refl', whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
    try bicategory
  have hp2 : runitInv ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ◁ (𝟙 ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ⊗ₘ S) ◁ (assoc z₁ (z₂ ⊗ r) Z ⊗ₘ 𝟙 (V₁ ⊗ V₂)) ◁ assoc z₁ ((z₂ ⊗ r) ⊗ Z) (V₁ ⊗ V₂) ◁ (tlWhisk z₁ (pentagonator z₂ r Z (V₁ ⊗ V₂))).inv ≫ runitInv ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ◁ (𝟙 ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ⊗ₘ S) ◁ (assoc z₁ (z₂ ⊗ r) Z ⊗ₘ 𝟙 (V₁ ⊗ V₂)) ◁ assoc z₁ ((z₂ ⊗ r) ⊗ Z) (V₁ ⊗ V₂) ◁ (tlWhisk z₁ (pentagonator z₂ r Z (V₁ ⊗ V₂))).hom = 𝟙 _ := by
    simp only [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
  rw [cancel_struct_aux₂ _ _ hp2]
  rotate_left
  · simp only [Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerLeft_id, Category.comp_id]
  have hp3 : runitInv ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ◁ (𝟙 ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ⊗ₘ S) ◁ (assoc z₁ (z₂ ⊗ r) Z ⊗ₘ 𝟙 (V₁ ⊗ V₂)) ◁ assoc z₁ ((z₂ ⊗ r) ⊗ Z) (V₁ ⊗ V₂) ◁ (tensorLeftComp z₁ (assoc (z₂ ⊗ r) Z (V₁ ⊗ V₂)) (assoc z₂ r (Z ⊗ V₁ ⊗ V₂))).hom ≫ runitInv ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ◁ (𝟙 ((z₁ ⊗ z₂ ⊗ r) ⊗ Z) ⊗ₘ S) ◁ (assoc z₁ (z₂ ⊗ r) Z ⊗ₘ 𝟙 (V₁ ⊗ V₂)) ◁ assoc z₁ ((z₂ ⊗ r) ⊗ Z) (V₁ ⊗ V₂) ◁ (tensorLeftComp z₁ (assoc (z₂ ⊗ r) Z (V₁ ⊗ V₂)) (assoc z₂ r (Z ⊗ V₁ ⊗ V₂))).inv = 𝟙 _ := by
    simp only [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  rw [cancel_struct_aux₂ _ _ hp3]
  rotate_left
  · simp only [Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerLeft_id, Category.comp_id]
  -- both sides now carry the same atoms in the same order
  simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_refl',
    whiskerLeftIso_refl', id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end Cattrace.MonoidalBicategory
