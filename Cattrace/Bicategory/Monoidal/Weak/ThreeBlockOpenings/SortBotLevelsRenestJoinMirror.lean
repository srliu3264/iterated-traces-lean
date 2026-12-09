import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsTailMirror

/-!
# MIRROR — Sorting the bottom opening: the join-naturality of the generic renesting (`renestGenMirror_join`)

DAG node `lem_three_block_openings_sort_bot_upper_levels_boxes` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of rj's
`SortBotLevelsRenestJoin` (2112d1c1), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; `assocInvNat q b₂ b₃ ↦ assocNat b₃ b₂ q`, `(assocEquiv B).inv` (a•) `↦ (assocEquiv B).hom` (a), `k6Gen ↦ k16Gen`, `unitBlockMerge ↦ blockUnitMerge`).
The Lean text is authoritative; the paragraph below is rj's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels` (G2; hand bc's PLAN.md §7.2 (ii), written by hand rj). Both routes of
`kappaBot_omegaBot_eq_levels` create the three-block box `(Q ⊗ 1) ⊗ ((1 ⊗ N) ⊗ (1 ⊗ M))`, but the bottom route joins the box letter
`Q ⊗ 1_{P'}` (arriving from the right, after passing the closings) in the LEFT-nested world — `innerOpenMirrorMirror`'s `blockUnitMerge (Q ⊗ 1) (1 ⊗ N)`
inside the slot and `omegaBotOpenMirrorRestMirror`'s `unitBlockMerge ((Q ⊗ 1) ⊗ (1 ⊗ N)) (1 ⊗ M)` — and renests afterwards (`tail_hom_mirror`:
`renestGenMirror cP cS cR (Q ⊗ 1) (1 ⊗ N) (1 ⊗ M)`), while the canonical route joins it RIGHT-nested (`boxQGenMirror`'s
`blockUnitMerge (Q ⊗ 1_{P'}) ((1 ⊗ N) ⊗ (1 ⊗ M))`) after `Q ⊗ 1` has passed `a` by `k16Gen`. With the letters free
(`c_i : I ⟶ A_i`, `b₂ : A₂ ⟶ B₂`, `b₃ : A₃ ⟶ B₃`, the box letter `q : A₁ ⟶ B₁`):

* `joinLeftNestedMirror q b₂ b₃ : ((U_{A₁} ⊗ b₂) ⊗ b₃) ⊙ ((q ⊗ U_{B₂}) ⊗ U_{B₃}) ≅ (q ⊗ b₂) ⊗ b₃` — the left-nested join, `compTensorLeftId` then
  `blockUnitMerge q b₂` in the first slot (the shape the bottom route's two joins take once lifted out of the slot `C'_R ⊗ (−)`).
* The box level: `assocNat_join_raw` — the pseudonaturality cell of `a` at `(q, b₂, b₃)` as the pasting of the cells at `(U_{A₁}, b₂, b₃)`
  and `(q, U_{B₂}, U_{B₃})` (`StrongTrans.naturality_iso_comp_hom` along the unitors `(λ_ q, ρ_ b₂, ρ_ b₃)`); `assocTarget_constraint_join_mirror`,
  `assocSource_constraint_join_mirror` — its two constraint parts are `tensorIdLeft` + `blockUnitMerge q (b₂ ⊗ b₃)` and `joinLeftNestedMirror q b₂ b₃`;
  `assocNat_join` / `assocNat_join_inv` — the identity between `a`'s naturality and the two joins.
* `renestGenMirror_join`: renesting at `b₁ = U_{A₁}`, then `q ⊗ U` past the created `a_{A₁,B₂,B₃}` (`k16Gen q B₂ B₃`), then the right-nested join
  `blockUnitMerge q (b₂ ⊗ b₃)` EQUALS the left-nested join `joinLeftNestedMirror q b₂ b₃` followed by the renesting at `b₁ = q`.

Namespace `Cattrace.MonoidalBicategory`; binder `[MonoidalBicategoryStruct B]` for the raw pasting, `[MonoidalBicategoryWeak B]` (that of
`blockUnitMerge`, `renestGenMirror`) for the rest.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Raw

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B] {A₁ A₂ A₃ B₁ B₂ B₃ : B} (q : A₁ ⟶ B₁) (b₂ : A₂ ⟶ B₂) (b₃ : A₃ ⟶ B₃)

/-- Mirror of `assocInvNat_join_raw` (`SortBotLevelsRenestJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `a_{(q, b₂, b₃)}` as the pasting of `a_{(U_{A₁}, b₂, b₃)}` and `a_{(q, U_{B₂}, U_{B₃})}`, raw constraints: the form of
`StrongTrans.naturality_iso_comp_hom` at `a = (assocEquiv B).inv` along `(λ_ q, ρ_ b₂, ρ_ b₃) : (U, b₂, b₃) ⊙ (q, U, U) ≅ (q, b₂, b₃)`,
the constraints of `Pseudofunctor.comp` written out (as `AssocInvSlotCompFirst.assocInvNat_comp_id_id_raw`, with all three slots composite). -/
theorem assocNat_join_raw :
    (assocNat b₃ b₂ q).hom =
      ((tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ b₃).inv ×ₘ (ρ_ b₂).inv) ×ₘ (λ_ q).inv) ≫ (tensorFun B).map₂ (((tensorFun B).mapComp (b₃ ×ₘ b₂) (𝟙 B₃ ×ₘ 𝟙 B₂)).hom ×ₘ 𝟙 (𝟙 A₁ ≫ q)) ≫ ((tensorFun B).mapComp ((b₃ ⊗ₘ b₂) ×ₘ 𝟙 A₁) ((𝟙 B₃ ⊗ₘ 𝟙 B₂) ×ₘ q)).hom) ▷ assoc B₃ B₂ B₁ ≫ (α_ _ _ _).hom ≫ ((b₃ ⊗ₘ b₂) ⊗ₘ 𝟙 A₁) ◁ (assocNat (𝟙 B₃) (𝟙 B₂) q).hom ≫ (α_ _ _ _).inv ≫ (assocNat b₃ b₂ (𝟙 A₁)).hom ▷ (𝟙 B₃ ⊗ₘ (𝟙 B₂ ⊗ₘ q)) ≫ (α_ _ _ _).hom ≫ assoc A₃ A₂ A₁ ◁ ((((tensorFun B).mapComp (b₃ ×ₘ (b₂ ⊗ₘ 𝟙 A₁)) (𝟙 B₃ ×ₘ (𝟙 B₂ ⊗ₘ q))).inv ≫ (tensorFun B).map₂ (𝟙 (b₃ ≫ 𝟙 B₃) ×ₘ ((tensorFun B).mapComp (b₂ ×ₘ 𝟙 A₁) (𝟙 B₂ ×ₘ q)).inv)) ≫ (tensorFun B).map₂ ((ρ_ b₃).hom ×ₘ (tensorFun B).map₂ ((ρ_ b₂).hom ×ₘ (λ_ q).hom))) := by
  have h :=
      (assocEquiv B).hom.naturality_iso_comp_hom (b₃ ×ₘ (b₂ ×ₘ 𝟙 A₁)) (𝟙 B₃ ×ₘ (𝟙 B₂ ×ₘ q)) ((ρ_ b₃).prod ((ρ_ b₂).prod (λ_ q)))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso ((prodAssocInv B).mapComp (b₃ ×ₘ (b₂ ×ₘ 𝟙 A₁)) (𝟙 B₃ ×ₘ (𝟙 B₂ ×ₘ q))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.refl_hom, Category.id_comp] at h
  exact h

end Raw

section Join

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {A₁ A₂ A₃ B₁ B₂ B₃ : B} (q : A₁ ⟶ B₁) (b₂ : A₂ ⟶ B₂) (b₃ : A₃ ⟶ B₃)

/-- Mirror of `joinLeftNested` (`SortBotLevelsRenestJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The left-nested join of the box letter `q` to the two-block box `(U_{A₁} ⊗ b₂) ⊗ b₃`:
`((U_{A₁} ⊗ b₂) ⊗ b₃) ⊙ ((q ⊗ U_{B₂}) ⊗ U_{B₃}) ≅ (q ⊗ b₂) ⊗ b₃` — the tensorator `compTensorLeftId b₃ (U_{A₁} ⊗ b₂) (q ⊗ U_{B₂})`
isolating the first slot, then `blockUnitMerge q b₂` in it. -/
def joinLeftNestedMirror :
    (b₃ ⊗ₘ (b₂ ⊗ₘ 𝟙 A₁)) ≫ (𝟙 B₃ ⊗ₘ (𝟙 B₂ ⊗ₘ q)) ≅
      b₃ ⊗ₘ (b₂ ⊗ₘ q) :=
  compTensorLeftId b₃ (b₂ ⊗ₘ 𝟙 A₁) (𝟙 B₂ ⊗ₘ q) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl b₃) (blockUnitMerge b₂ q))

/-- Mirror of `assocTarget_constraint_join` (`SortBotLevelsRenestJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The source constraint of `a` (the pseudofunctor `assocTarget = ⊗ ∘ (1 × ⊗)`) at `(U, b₂, b₃) ⊙ (q, U, U)` against `(q, b₂, b₃)`, read
backwards, is the unit constraint `tensorIdLeft q B₂ B₃` in the slot `U_{A₁} ⊗ (b₂ ⊗ b₃) ⊙ (−)` followed by the right-nested join
`blockUnitMerge q (b₂ ⊗ b₃)`. Componentwise in `B × B`: the first slot is `λ_ q`; the second is the unit axiom `map₂_right_unitor` of `⊗` at
`(b₂, b₃)`. -/
theorem assocTarget_constraint_join_mirror :
    ((b₃ ⊗ₘ b₂) ⊗ₘ 𝟙 A₁) ◁ (tensorIdLeft B₃ B₂ q).hom ≫ (blockUnitMerge (b₃ ⊗ₘ b₂) q).hom =
      ((tensorFun B).mapComp ((b₃ ⊗ₘ b₂) ×ₘ 𝟙 A₁) ((𝟙 B₃ ⊗ₘ 𝟙 B₂) ×ₘ q)).inv ≫ (tensorFun B).map₂ (((tensorFun B).mapComp (b₃ ×ₘ b₂) (𝟙 B₃ ×ₘ 𝟙 B₂)).inv ×ₘ 𝟙 (𝟙 A₁ ≫ q)) ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ b₃).hom ×ₘ (ρ_ b₂).hom) ×ₘ (λ_ q).hom) := by
  have c2 : ∀ {a b c : B × B} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z), (tensorFun B).map x ◁ (tensorFun B).map₂ η = ((tensorFun B).mapComp x y).inv ≫ (tensorFun B).map₂ (x ◁ η) ≫ ((tensorFun B).mapComp x z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_left]; simp
  simp only [blockUnitMerge, tensorIdLeft, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [c2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  congr 1
  simp only [← PrelaxFunctor.map₂_comp]
  congr 1
  refine Prod.ext ?_ (by simp)
  show (b₃ ⊗ₘ b₂) ◁ ((tensorFun B).mapId (B₃, B₂)).hom ≫ (ρ_ (b₃ ⊗ₘ b₂)).hom = ((tensorFun B).mapComp (b₃ ×ₘ b₂) (𝟙 B₃ ×ₘ 𝟙 B₂)).inv ≫ (tensorFun B).map₂ ((ρ_ b₃).hom ×ₘ (ρ_ b₂).hom)
  rw [← cancel_epi ((tensorFun B).mapComp (b₃ ×ₘ b₂) (𝟙 B₃ ×ₘ 𝟙 B₂)).hom, Iso.hom_inv_id_assoc]
  exact ((tensorFun B).map₂_right_unitor (b₃ ×ₘ b₂)).symm

/-- Mirror of `assocTarget_constraint_join_cancel` (`SortBotLevelsRenestJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `assocTarget_constraint_join_mirror` in the cancelling form met in `assocNat_join`: `tensorIdLeft`, `blockUnitMerge` and the raw source
constraint of `assocNat_join_raw` compose to the identity. -/
theorem assocTarget_constraint_join_cancel_mirror :
    ((b₃ ⊗ₘ b₂) ⊗ₘ 𝟙 A₁) ◁ (tensorIdLeft B₃ B₂ q).hom ≫ (blockUnitMerge (b₃ ⊗ₘ b₂) q).hom ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ b₃).inv ×ₘ (ρ_ b₂).inv) ×ₘ (λ_ q).inv) ≫ (tensorFun B).map₂ (((tensorFun B).mapComp (b₃ ×ₘ b₂) (𝟙 B₃ ×ₘ 𝟙 B₂)).hom ×ₘ 𝟙 (𝟙 A₁ ≫ q)) ≫ ((tensorFun B).mapComp ((b₃ ⊗ₘ b₂) ×ₘ 𝟙 A₁) ((𝟙 B₃ ⊗ₘ 𝟙 B₂) ×ₘ q)).hom =
      𝟙 _ := by
  rw [← Category.assoc, assocTarget_constraint_join_mirror]
  simp only [Category.assoc, ← PrelaxFunctor.map₂_comp_assoc]
  rw [Iso.inv_comp_eq_id]
  have hΘ : ((((tensorFun B).mapComp (b₃ ×ₘ b₂) (𝟙 B₃ ×ₘ 𝟙 B₂)).inv ×ₘ 𝟙 (𝟙 A₁ ≫ q)) ≫ ((tensorFun B).map₂ ((ρ_ b₃).hom ×ₘ (ρ_ b₂).hom) ×ₘ (λ_ q).hom) ≫ ((tensorFun B).map₂ ((ρ_ b₃).inv ×ₘ (ρ_ b₂).inv) ×ₘ (λ_ q).inv) ≫ (((tensorFun B).mapComp (b₃ ×ₘ b₂) (𝟙 B₃ ×ₘ 𝟙 B₂)).hom ×ₘ 𝟙 (𝟙 A₁ ≫ q)) : ((b₃ ⊗ₘ b₂) ×ₘ 𝟙 A₁) ≫ ((𝟙 B₃ ⊗ₘ 𝟙 B₂) ×ₘ q) ⟶ ((b₃ ⊗ₘ b₂) ×ₘ 𝟙 A₁) ≫ ((𝟙 B₃ ⊗ₘ 𝟙 B₂) ×ₘ q)) = 𝟙 _ := by
    refine Prod.ext ?_ (by simp)
    show ((tensorFun B).mapComp (b₃ ×ₘ b₂) (𝟙 B₃ ×ₘ 𝟙 B₂)).inv ≫ ((tensorFun B).map₂Iso (Iso.prod (ρ_ b₃) (ρ_ b₂))).hom ≫ ((tensorFun B).map₂Iso (Iso.prod (ρ_ b₃) (ρ_ b₂))).inv ≫ ((tensorFun B).mapComp (b₃ ×ₘ b₂) (𝟙 B₃ ×ₘ 𝟙 B₂)).hom = 𝟙 _
    rw [Iso.hom_inv_id_assoc, Iso.inv_hom_id]
  rw [hΘ, PrelaxFunctor.map₂_id, Category.id_comp]

/-- Mirror of `assocSource_constraint_join` (`SortBotLevelsRenestJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The target constraint of `a` (the pseudofunctor `assocSource = ⊗ ∘ (⊗ × 1)`) at `(U, b₂, b₃) ⊙ (q, U, U)` against `(q, b₂, b₃)` is the
left-nested join `joinLeftNestedMirror q b₂ b₃` (both are `⊗.mapComp⁻¹ ≫ ⊗.map₂ (−)`; the two 2-cells of `B × B` agree componentwise). -/
theorem assocSource_constraint_join_mirror :
    (((tensorFun B).mapComp (b₃ ×ₘ (b₂ ⊗ₘ 𝟙 A₁)) (𝟙 B₃ ×ₘ (𝟙 B₂ ⊗ₘ q))).inv ≫ (tensorFun B).map₂ (𝟙 (b₃ ≫ 𝟙 B₃) ×ₘ ((tensorFun B).mapComp (b₂ ×ₘ 𝟙 A₁) (𝟙 B₂ ×ₘ q)).inv)) ≫ (tensorFun B).map₂ ((ρ_ b₃).hom ×ₘ (tensorFun B).map₂ ((ρ_ b₂).hom ×ₘ (λ_ q).hom)) =
      (joinLeftNestedMirror q b₂ b₃).hom := by
  simp only [joinLeftNestedMirror, compTensorLeftId, blockUnitMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  congr 1
  simp only [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- Mirror of `assocInvNat_join` (`SortBotLevelsRenestJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The box-level identity.** `q ⊗ U` past `a_{A₁,B₂,B₃}` (`k16Gen`), the right-nested join, then `a`'s naturality at `(q, b₂, b₃)`,
equals `a`'s naturality at `(U_{A₁}, b₂, b₃)` then the left-nested join under `a_{A₁,A₂,A₃}`: `assocNat_join_raw` with its constraints
identified by `assocTarget_constraint_join_cancel_mirror` and `assocSource_constraint_join_mirror`; the two `assocNat q U U` cells of `k16Gen` and of the
raw pasting cancel. -/
theorem assocNat_join :
    ((b₃ ⊗ₘ b₂) ⊗ₘ 𝟙 A₁) ◁ (k16Gen B₃ B₂ q).hom ≫ (α_ _ _ _).inv ≫ (blockUnitMerge (b₃ ⊗ₘ b₂) q).hom ▷ assoc B₃ B₂ B₁ ≫ (assocNat b₃ b₂ q).hom =
      (α_ _ _ _).inv ≫ (assocNat b₃ b₂ (𝟙 A₁)).hom ▷ (𝟙 B₃ ⊗ₘ (𝟙 B₂ ⊗ₘ q)) ≫ (α_ _ _ _).hom ≫ assoc A₃ A₂ A₁ ◁ (joinLeftNestedMirror q b₂ b₃).hom := by
  rw [assocNat_join_raw, assocSource_constraint_join_mirror]
  simp only [k16Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  calc _ = ((b₃ ⊗ₘ b₂) ⊗ₘ 𝟙 A₁) ◁ (assocNat (𝟙 B₃) (𝟙 B₂) q).inv ≫ (α_ _ _ _).inv ≫ (((b₃ ⊗ₘ b₂) ⊗ₘ 𝟙 A₁) ◁ (tensorIdLeft B₃ B₂ q).hom ≫ (blockUnitMerge (b₃ ⊗ₘ b₂) q).hom ≫ (tensorFun B).map₂ ((tensorFun B).map₂ ((ρ_ b₃).inv ×ₘ (ρ_ b₂).inv) ×ₘ (λ_ q).inv) ≫ (tensorFun B).map₂ (((tensorFun B).mapComp (b₃ ×ₘ b₂) (𝟙 B₃ ×ₘ 𝟙 B₂)).hom ×ₘ 𝟙 (𝟙 A₁ ≫ q)) ≫ ((tensorFun B).mapComp ((b₃ ⊗ₘ b₂) ×ₘ 𝟙 A₁) ((𝟙 B₃ ⊗ₘ 𝟙 B₂) ×ₘ q)).hom) ▷ assoc B₃ B₂ B₁ ≫ (α_ _ _ _).hom ≫ ((b₃ ⊗ₘ b₂) ⊗ₘ 𝟙 A₁) ◁ (assocNat (𝟙 B₃) (𝟙 B₂) q).hom ≫ (α_ _ _ _).inv ≫ (assocNat b₃ b₂ (𝟙 A₁)).hom ▷ (𝟙 B₃ ⊗ₘ (𝟙 B₂ ⊗ₘ q)) ≫ (α_ _ _ _).hom ≫ assoc A₃ A₂ A₁ ◁ (joinLeftNestedMirror q b₂ b₃).hom := by
          bicategory
    _ = _ := by
          rw [assocTarget_constraint_join_cancel_mirror]
          simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]

/-- Mirror of `assocInvNat_join_inv` (`SortBotLevelsRenestJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `assocNat_join` in the `.inv` form the renesting cells have: `a`'s naturality at `(U_{A₁}, b₂, b₃)` inverted (left-nested box to
right-nested box with `a_{A₁,B₂,B₃}` after it), the letter past that `a` (`k16Gen`), the right-nested join — equals the left-nested join
then the inverted naturality at `(q, b₂, b₃)`. -/
theorem assocNat_join_inv :
    (assocNat b₃ b₂ (𝟙 A₁)).inv ▷ (𝟙 B₃ ⊗ₘ (𝟙 B₂ ⊗ₘ q)) ≫ (α_ _ _ _).hom ≫ ((b₃ ⊗ₘ b₂) ⊗ₘ 𝟙 A₁) ◁ (k16Gen B₃ B₂ q).hom ≫ (α_ _ _ _).inv ≫ (blockUnitMerge (b₃ ⊗ₘ b₂) q).hom ▷ assoc B₃ B₂ B₁ =
      (α_ _ _ _).hom ≫ assoc A₃ A₂ A₁ ◁ (joinLeftNestedMirror q b₂ b₃).hom ≫ (assocNat b₃ b₂ q).inv := by
  rw [← cancel_mono (assocNat b₃ b₂ q).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [assocNat_join]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]

variable (c₁ : unitObj B ⟶ A₁) (c₂ : unitObj B ⟶ A₂) (c₃ : unitObj B ⟶ A₃)

/-- Mirror of `renestGen_join` (`SortBotLevelsRenestJoin`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The join-naturality of the renesting.** The renesting at the unit box letter, `renestGenMirror c₁ c₂ c₃ (U_{A₁}) b₂ b₃`, whiskered by the
arriving letter `(q ⊗ U_{B₂}) ⊗ U_{B₃}`; then the letter past the created `a_{A₁,B₂,B₃}` (`k16Gen q B₂ B₃`, i.e. `assocNat q U U` and the
unit constraint `tensorIdLeft`); then the right-nested join `blockUnitMerge q (b₂ ⊗ b₃)` — equals the left-nested join
`joinLeftNestedMirror q b₂ b₃` under the left-nested prefix, then the renesting at `q`. Both sides are 2-cells
`R•_I ⊙ (R•_I ⊗ U) ⊙ ((c₁ ⊗ c₂) ⊗ c₃) ⊙ ((U_{A₁} ⊗ b₂) ⊗ b₃) ⊙ ((q ⊗ U) ⊗ U) ⟶ R•_I ⊙ (U ⊗ R•_I) ⊙ (c₁ ⊗ (c₂ ⊗ c₃)) ⊙ (q ⊗ (b₂ ⊗ b₃)) ⊙ a_{B₁,B₂,B₃}`.

PROOF. `renestGenMirror` is `runitInvUnitSplit`, `(assocNat c₁ c₂ c₃)⁻¹`, `(assocNat b₁ b₂ b₃)⁻¹` under their factors. The third cell with the
letter cells is the box-level identity `assocNat_join_inv` under the prefix `R•_I ⊙ (U ⊗ R•_I) ⊙ (c₁ ⊗ (c₂ ⊗ c₃))`; after it the join
`joinLeftNestedMirror` sits behind `(assocNat c₁ c₂ c₃)⁻¹` and `runitInvUnitSplit`, which act on factors disjoint from it, so two
`whisker_exchange`s move it to the front, where it is the right side's first cell; the glue is `bicategory`. -/
theorem renestGenMirror_join :
    (renestGenMirror c₁ c₂ c₃ (𝟙 A₁) b₂ b₃).hom ▷ (𝟙 B₃ ⊗ₘ (𝟙 B₂ ⊗ₘ q)) ⊗≫ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((c₃ ⊗ₘ c₂) ⊗ₘ c₁)) ◁ (((b₃ ⊗ₘ b₂) ⊗ₘ 𝟙 A₁) ◁ (k16Gen B₃ B₂ q).hom) ⊗≫ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((c₃ ⊗ₘ c₂) ⊗ₘ c₁)) ◁ ((blockUnitMerge (b₃ ⊗ₘ b₂) q).hom ▷ assoc B₃ B₂ B₁) ⊗≫ 𝟙 _ =
      𝟙 _ ⊗≫
      (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (c₃ ⊗ₘ (c₂ ⊗ₘ c₁))) ◁ (joinLeftNestedMirror q b₂ b₃).hom ⊗≫
      (renestGenMirror c₁ c₂ c₃ q b₂ b₃).hom := by
  calc _ = 𝟙 _ ⊗≫
        runitInvUnitSplit.hom ▷ ((c₃ ⊗ₘ (c₂ ⊗ₘ c₁)) ≫ (b₃ ⊗ₘ (b₂ ⊗ₘ 𝟙 A₁)) ≫ (𝟙 B₃ ⊗ₘ (𝟙 B₂ ⊗ₘ q))) ⊗≫
        (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁ ((assocNat c₃ c₂ c₁).inv ▷ ((b₃ ⊗ₘ (b₂ ⊗ₘ 𝟙 A₁)) ≫ (𝟙 B₃ ⊗ₘ (𝟙 B₂ ⊗ₘ q)))) ⊗≫
        (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((c₃ ⊗ₘ c₂) ⊗ₘ c₁)) ◁ ((assocNat b₃ b₂ (𝟙 A₁)).inv ▷ (𝟙 B₃ ⊗ₘ (𝟙 B₂ ⊗ₘ q)) ≫ (α_ _ _ _).hom ≫ ((b₃ ⊗ₘ b₂) ⊗ₘ 𝟙 A₁) ◁ (k16Gen B₃ B₂ q).hom ≫ (α_ _ _ _).inv ≫ (blockUnitMerge (b₃ ⊗ₘ b₂) q).hom ▷ assoc B₃ B₂ B₁) ⊗≫
        𝟙 _ := by
          simp only [renestGenMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
          bicategory
    -- the box level
    _ = 𝟙 _ ⊗≫
          runitInvUnitSplit.hom ▷ ((c₃ ⊗ₘ (c₂ ⊗ₘ c₁)) ≫ (b₃ ⊗ₘ (b₂ ⊗ₘ 𝟙 A₁)) ≫ (𝟙 B₃ ⊗ₘ (𝟙 B₂ ⊗ₘ q))) ⊗≫
          (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁ ((assocNat c₃ c₂ c₁).inv ▷ ((b₃ ⊗ₘ (b₂ ⊗ₘ 𝟙 A₁)) ≫ (𝟙 B₃ ⊗ₘ (𝟙 B₂ ⊗ₘ q)))) ⊗≫
          (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((c₃ ⊗ₘ c₂) ⊗ₘ c₁)) ◁ ((α_ _ _ _).hom ≫ assoc A₃ A₂ A₁ ◁ (joinLeftNestedMirror q b₂ b₃).hom ≫ (assocNat b₃ b₂ q).inv) ⊗≫
          𝟙 _ := by
          rw [assocNat_join_inv]
    -- the join past `(assocNat c₁ c₂ c₃)⁻¹` (disjoint factors)
    _ = 𝟙 _ ⊗≫
          runitInvUnitSplit.hom ▷ ((c₃ ⊗ₘ (c₂ ⊗ₘ c₁)) ≫ (b₃ ⊗ₘ (b₂ ⊗ₘ 𝟙 A₁)) ≫ (𝟙 B₃ ⊗ₘ (𝟙 B₂ ⊗ₘ q))) ⊗≫
          (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁ ((assocNat c₃ c₂ c₁).inv ▷ ((b₃ ⊗ₘ (b₂ ⊗ₘ 𝟙 A₁)) ≫ (𝟙 B₃ ⊗ₘ (𝟙 B₂ ⊗ₘ q))) ≫ (((c₃ ⊗ₘ c₂) ⊗ₘ c₁) ≫ assoc A₃ A₂ A₁) ◁ (joinLeftNestedMirror q b₂ b₃).hom) ⊗≫
          (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((c₃ ⊗ₘ c₂) ⊗ₘ c₁)) ◁ (assocNat b₃ b₂ q).inv ⊗≫
          𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫
          runitInvUnitSplit.hom ▷ ((c₃ ⊗ₘ (c₂ ⊗ₘ c₁)) ≫ (b₃ ⊗ₘ (b₂ ⊗ₘ 𝟙 A₁)) ≫ (𝟙 B₃ ⊗ₘ (𝟙 B₂ ⊗ₘ q))) ⊗≫
          (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁ ((assoc (unitObj B) (unitObj B) (unitObj B) ≫ (c₃ ⊗ₘ (c₂ ⊗ₘ c₁))) ◁ (joinLeftNestedMirror q b₂ b₃).hom ≫ (assocNat c₃ c₂ c₁).inv ▷ (b₃ ⊗ₘ (b₂ ⊗ₘ q))) ⊗≫
          (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((c₃ ⊗ₘ c₂) ⊗ₘ c₁)) ◁ (assocNat b₃ b₂ q).inv ⊗≫
          𝟙 _ := by
          rw [whisker_exchange]
    -- the join past `runitInvUnitSplit` (disjoint factors)
    _ = 𝟙 _ ⊗≫
          (runitInvUnitSplit.hom ▷ ((c₃ ⊗ₘ (c₂ ⊗ₘ c₁)) ≫ (b₃ ⊗ₘ (b₂ ⊗ₘ 𝟙 A₁)) ≫ (𝟙 B₃ ⊗ₘ (𝟙 B₂ ⊗ₘ q))) ≫ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) (unitObj B) (unitObj B)) ◁ ((c₃ ⊗ₘ (c₂ ⊗ₘ c₁)) ◁ (joinLeftNestedMirror q b₂ b₃).hom)) ⊗≫
          (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁ ((assocNat c₃ c₂ c₁).inv ▷ (b₃ ⊗ₘ (b₂ ⊗ₘ q))) ⊗≫
          (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((c₃ ⊗ₘ c₂) ⊗ₘ c₁)) ◁ (assocNat b₃ b₂ q).inv ⊗≫
          𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫
          ((runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B))) ◁ ((c₃ ⊗ₘ (c₂ ⊗ₘ c₁)) ◁ (joinLeftNestedMirror q b₂ b₃).hom) ≫ runitInvUnitSplit.hom ▷ ((c₃ ⊗ₘ (c₂ ⊗ₘ c₁)) ≫ (b₃ ⊗ₘ (b₂ ⊗ₘ q)))) ⊗≫
          (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁ ((assocNat c₃ c₂ c₁).inv ▷ (b₃ ⊗ₘ (b₂ ⊗ₘ q))) ⊗≫
          (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((c₃ ⊗ₘ c₂) ⊗ₘ c₁)) ◁ (assocNat b₃ b₂ q).inv ⊗≫
          𝟙 _ := by
          rw [whisker_exchange]
    -- the right side: `joinLeftNestedMirror` under the left-nested prefix, then `renestGenMirror` at `q`
    _ = _ := by
          simp only [renestGenMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
          bicategory

end Join

end Cattrace.MonoidalBicategory
