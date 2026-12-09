import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit

/-! # The interchange atom `icW`: naturality in the right block, and the block boundaries (`IcBlockShift`)

FROZEN statement file (G3 worker a8b00, 2026-10-27 03:25Z; a36fb's Q4/Q6 for the K1b step (3), N3 of `k1b_plan.md`) for a G2 hand;
proposed module `Cattrace.Bicategory.Monoidal.SlotUnitForms.IcBlockShift`. Five `sorry`s; landed imports only; profile: rebr/tower (the
bicategorical interchange law and the naturality of `blockInterchange`, `assoc`).

## What it is for

The generated chains write an interchange `icW' u v` with the inert strands distributed between the two blocks as the generator's
nesting letters put them (e.g. Compare1A1's f31 = `icW' (a• ⊙ (b₃₅ ▷ X₆) ⊙ a) (a• ⊙ (b₄₇ ▷ (X₈ ⊗ (X₉ ⊗ X₁₀))) ⊙ a)`: blocks `(3 5 6)` and
`(4 7 8 9 10)`), while the core statements write the same interchange with bare braid blocks and the inert strands as whiskers or rest
(`trW (icW' (braid X₃ X₅) (X₆ ◁ braid X₄ X₇)) (X₈ ⊗ (X₉ ⊗ X₁₀))`: blocks `(3 5)`, `(6 4 7)`, rest `8 9 10`). Matching them needs:
the naturality of `icW` in its RIGHT block (the twin of `icW_natural_left` / `icW_natural_left_rebrConj`, XiNormalForm l.814/880 — the
nesting letters of a block are a `rebr`, which passes the interchange by naturality), and the three block-boundary moves: an inert strand
between the blocks belongs to either block (`icW_shift_inert`), an inert rest on the right (`icW_rest_right`) or on the left
(`icW_rest_left`) of both blocks is a whisker of the interchange. All are the interchange law of `B` with the associators.

## Route

`icW u v = (blockInterchange u.eval v.eval).symm` (XiNormalForm l.145); `blockInterchange f g` is the pasting of the tensorators with
`𝟙 ⊗ g` and `f ⊗ 𝟙` (Basic.lean); its naturality in `g` is `blockInterchange_natural_right` (if landed; else by `ext` and the naturality
of the tensorator `tensorFun.map₂`), the block-boundary identities are the naturality of the associator at `(f, 𝟙 Q, g)` (`assocNat`)
with the tensorators (`tensorRightComp`, `tensorLeftComp`, `tensorIdLeft/Right`): `ext; simp only [icW, blockInterchange, …]; bicategory`
or the `Cell` calculus (`rebr_eq_cell`, `Cell.eval_unique`) for the associator bookkeeping. Parts ≤ 40 s. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The interchange is natural in its right block** (the twin of `icW_natural_left`): a cell `η : v ≅ v'` on the right block passes the
interchange. -/
theorem icW_natural_right {s s' t t' : Obj B} (u : Word s s') {v v' : Word t t'} (η : v.eval ≅ v'.eval) :
    icW u v ≪≫ wrIso (tlW s η) (Word.whiskerR u t') = wlIso (Word.whiskerR u t) (tlW s' η) ≪≫ icW u v' := by
  ext
  show (blockInterchange u.eval v.eval).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 s.eval) ×ₘ η.hom) ▷ (u.eval ⊗ₘ 𝟙 t'.eval) =
    (u.eval ⊗ₘ 𝟙 t.eval) ◁ (tensorFun B).map₂ (𝟙 (𝟙 s'.eval) ×ₘ η.hom) ≫ (blockInterchange u.eval v'.eval).inv
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact blockInterchange_natural_right u.eval η.hom

section Right

variable {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') {v v' : Word t t'} (η : v.eval ≅ v'.eval) (post : Word (s'.tensor t') b)

/-- The hom form of `icW_natural_right`, on the raw cells. -/
private theorem icbs_natural_right_hom :
    (blockInterchange u.eval v.eval).inv ≫ (tlIso s.eval η).hom ▷ (u.eval ⊗ₘ 𝟙 t'.eval) =
      (u.eval ⊗ₘ 𝟙 t.eval) ◁ (tlIso s'.eval η).hom ≫ (blockInterchange u.eval v'.eval).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact blockInterchange_natural_right u.eval η.hom

omit [SymmetricMonoidalBicategory B] in
/-- A 2-cell `θ` on the rest passes an inserted pair `u ⊙ v` on its left (pure bicategory: the interchange law). -/
private theorem icbs_r_exchL {P Q R : B} {u : P ⟶ R} {v : R ⟶ P} (e : 𝟙 P ⟶ u ≫ v) {f g : P ⟶ Q} (θ : f ⟶ g) :
    (λ_ f).inv ≫ e ▷ f ≫ (α_ u v f).hom ≫ u ◁ (v ◁ θ) = θ ≫ (λ_ g).inv ≫ e ▷ g ≫ (α_ u v g).hom := by
  calc _ = (λ_ f).inv ≫ (e ▷ f ≫ (u ≫ v) ◁ θ) ≫ (α_ u v g).hom := by bicategory
    _ = (λ_ f).inv ≫ (𝟙 P ◁ θ ≫ e ▷ g) ≫ (α_ u v g).hom := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- **The associator is compatible with the interchange of an event `f` on the first strand and an event `g` on the middle
strand, the last strand `R` inert** (the third twin of `assocNat_interchange_isModif`, `assocNat_interchange_isModif'`, by
the same proof: `IsModif.interchange` for `a` at the product square `(idNat f, (idNat g)⁻¹, idNat U_R)`, the unit constraints
`tensorIdRight f T R` on the `f`-side carried by `tensorIdRight_isModif_mid`). -/
private theorem icbs_r_assocNat_interchange_last {S S' T T' : B} (f : S ⟶ S') (g : T ⟶ T') (R : B) :
    IsModif (compNat (trComp₂₂ (blockInterchange f g).symm R)
        (assocNat f (𝟙 T') (𝟙 R) ≪≫ whiskerLeftIso (assoc S T' R) (tensorIsoR f ((tensorFun B).mapId (T', R)))))
      (compNat (assocNat f (𝟙 T) (𝟙 R) ≪≫ whiskerLeftIso (assoc S T R) (tensorIsoR f ((tensorFun B).mapId (T, R))))
        (blockInterchange f (g ⊗ₘ 𝟙 R)).symm)
      (assocNat (𝟙 S') g (𝟙 R)).hom (assocNat (𝟙 S) g (𝟙 R)).hom := by
  have eK : postNat (tensorFun B) (Iso.prod (idNat f) (idNat g).symm) = (blockInterchange f g).symm := by
    rw [blockInterchange_eq_postNat, postNat_symm']; rfl
  have eW : postNat (tensorFun B) (Iso.prod (blockInterchange f g).symm (idNat (𝟙 R))) =
      trComp₂₂ (blockInterchange f g).symm R := by
    rw [trComp₂₂_eq_whiskerNatRight, whiskerNatRight_eq_postNat]; rfl
  have eU : postNat (tensorFun B) (Iso.prod (idNat g).symm (idNat (𝟙 R))) =
      (whiskerNatRight (idNat g) (𝟙 R)).symm := by
    rw [whiskerNatRight_eq_postNat, postNat_symm']
    congr 1
    ext <;> simp only [Iso.prod_hom, Iso.prod_inv, idNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      Bicategory.unitors_equal, Bicategory.unitors_inv_equal]
  have eT := congrArg Iso.hom
    (IsModif.symm_iso_eq (θ := tensorIdRight f T' R) (θ' := tensorIdRight f T R) (tensorIdRight_isModif_mid f g R))
  rw [postNat_symm'] at eT
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at eT
  have eT' : postNat (tensorFun B) (Iso.prod (idNat f) (whiskerNatRight (idNat g) (𝟙 R)).symm) =
      whiskerRightIso (tensorIdRight f T R) (𝟙 S' ⊗ₘ (g ⊗ₘ 𝟙 R)) ≪≫ (blockInterchange f (g ⊗ₘ 𝟙 R)).symm ≪≫
        whiskerLeftIso (𝟙 S ⊗ₘ (g ⊗ₘ 𝟙 R)) (tensorIdRight f T' R).symm := by
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [← cancel_mono ((𝟙 S ⊗ₘ (g ⊗ₘ 𝟙 R)) ◁ (tensorIdRight f T' R).hom)]
    simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
    exact eT.symm
  have hA : IsModif (compNat (trComp₂₂ (blockInterchange f g).symm R) (assocNat f (𝟙 T') (𝟙 R)))
      (compNat (assocNat f (𝟙 T) (𝟙 R))
        (postNat (tensorFun B) (Iso.prod (idNat f) (whiskerNatRight (idNat g) (𝟙 R)).symm)))
      (assocNat (𝟙 S') g (𝟙 R)).hom (assocNat (𝟙 S) g (𝟙 R)).hom := by
    have h := IsModif.interchange (assocEquiv B).hom
      (Iso.prod (idNat f) (Iso.prod (idNat g).symm (idNat (𝟙 R))) :
        (f ×ₘ (𝟙 T ×ₘ 𝟙 R)) ≫ (𝟙 S' ×ₘ (g ×ₘ 𝟙 R)) ≅ (𝟙 S ×ₘ (g ×ₘ 𝟙 R)) ≫ (f ×ₘ (𝟙 T' ×ₘ 𝟙 R)))
    rw [postNat_assocSource, postNat_assocTarget, eK, eW, eU] at h
    exact h
  rw [eT', ← compNat_conj_middle, compNat_conj_last] at hA
  have h2 := hA.postWhisker (tensorIdRight f T' R)
  rw [Iso.trans_assoc, whiskerLeftIso_symm_self, Iso.trans_refl, ← compNat_conj_last] at h2
  exact h2

/-- The middle of the bookkeeping cell `icTgt u (v ▷ R) → a• ⊙ (icTgt u v ▷ R) ⊙ a`, under `a•`: `a ⊙ icTgt u (v ▷ R) → (icTgt u v ▷ R)
⊙ a` (`assocNatL`, `assocNatM` backwards, `whiskerRComp`), in `B`-vocabulary. -/
private abbrev icbs_r_midTgt {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (R : Obj B) :
    assoc s.eval t.eval R.eval ≫
        ((u.eval ⊗ₘ 𝟙 ((tensorFun B).obj (t.eval, R.eval))) ≫ (𝟙 s'.eval ⊗ₘ (v.eval ⊗ₘ 𝟙 R.eval))) ⟶
      (((u.eval ⊗ₘ 𝟙 t.eval) ≫ (𝟙 s'.eval ⊗ₘ v.eval)) ⊗ₘ 𝟙 R.eval) ≫ assoc s'.eval t'.eval R.eval :=
  (α_ _ _ _).inv ≫
    (assocNat u.eval (𝟙 t.eval) (𝟙 R.eval) ≪≫
      whiskerLeftIso (assoc _ _ _) (tensorIsoR u.eval ((tensorFun B).mapId (t.eval, R.eval)))).inv ▷ _ ≫
    (α_ _ _ _).hom ≫ _ ◁ (assocNat (𝟙 s'.eval) v.eval (𝟙 R.eval)).inv ≫ (α_ _ _ _).inv ≫
    (tensorRightComp (u.eval ⊗ₘ 𝟙 t.eval) (𝟙 s'.eval ⊗ₘ v.eval) R.eval).hom ▷ _

/-- The middle of the bookkeeping cell `icSrc u (v ▷ R) → a• ⊙ (icSrc u v ▷ R) ⊙ a`, under `a•`. -/
private abbrev icbs_r_midSrc {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (R : Obj B) :
    assoc s.eval t.eval R.eval ≫
        ((𝟙 s.eval ⊗ₘ (v.eval ⊗ₘ 𝟙 R.eval)) ≫ (u.eval ⊗ₘ 𝟙 ((tensorFun B).obj (t'.eval, R.eval)))) ⟶
      (((𝟙 s.eval ⊗ₘ v.eval) ≫ (u.eval ⊗ₘ 𝟙 t'.eval)) ⊗ₘ 𝟙 R.eval) ≫ assoc s'.eval t'.eval R.eval :=
  (α_ _ _ _).inv ≫ (assocNat (𝟙 s.eval) v.eval (𝟙 R.eval)).inv ▷ _ ≫ (α_ _ _ _).hom ≫
    _ ◁ (assocNat u.eval (𝟙 t'.eval) (𝟙 R.eval) ≪≫
      whiskerLeftIso (assoc _ _ _) (tensorIsoR u.eval ((tensorFun B).mapId (t'.eval, R.eval)))).inv ≫
    (α_ _ _ _).inv ≫ (tensorRightComp (𝟙 s.eval ⊗ₘ v.eval) (u.eval ⊗ₘ 𝟙 t'.eval) R.eval).hom ▷ _

/-- The bookkeeping cell `icTgt u (v ▷ R) → a• ⊙ (icTgt u v ▷ R) ⊙ a`: the counit of `a` inserted on the left, then
`icbs_r_midTgt` under `a•`. -/
private def icbs_r_cellTgt {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (R : Obj B) :
    Cell (icTgt u (Word.whiskerR v R))
      ((Word.assocInv s t R).comp ((Word.whiskerR (icTgt u v) R).comp (Word.assoc s' t' R))) :=
  Cell.trans (Cell.symm (Cell.idComp _))
    (Cell.trans (Cell.compR (Cell.symm (Cell.assocCounit s t R)) _)
      (Cell.trans (Cell.compAssoc _ _ _)
        (Cell.compL (Word.assocInv s t R)
          (Cell.trans (Cell.symm (Cell.compAssoc _ _ _))
            (Cell.trans (Cell.compR (Cell.symm (Cell.assocNatL u t R)) _)
              (Cell.trans (Cell.compAssoc _ _ _)
                (Cell.trans (Cell.compL _ (Cell.symm (Cell.assocNatM s' v R)))
                  (Cell.trans (Cell.symm (Cell.compAssoc _ _ _))
                    (Cell.compR (Cell.whiskerRComp (Word.whiskerR u t) (Word.whiskerL s' v) R) _)))))))))

/-- The bookkeeping cell `icSrc u (v ▷ R) → a• ⊙ (icSrc u v ▷ R) ⊙ a`. -/
private def icbs_r_cellSrc {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (R : Obj B) :
    Cell (icSrc u (Word.whiskerR v R))
      ((Word.assocInv s t R).comp ((Word.whiskerR (icSrc u v) R).comp (Word.assoc s' t' R))) :=
  Cell.trans (Cell.symm (Cell.idComp _))
    (Cell.trans (Cell.compR (Cell.symm (Cell.assocCounit s t R)) _)
      (Cell.trans (Cell.compAssoc _ _ _)
        (Cell.compL (Word.assocInv s t R)
          (Cell.trans (Cell.symm (Cell.compAssoc _ _ _))
            (Cell.trans (Cell.compR (Cell.symm (Cell.assocNatM s v R)) _)
              (Cell.trans (Cell.compAssoc _ _ _)
                (Cell.trans (Cell.compL _ (Cell.symm (Cell.assocNatL u t' R)))
                  (Cell.trans (Cell.symm (Cell.compAssoc _ _ _))
                    (Cell.compR (Cell.whiskerRComp (Word.whiskerL s v) (Word.whiskerR u t') R) _)))))))))

/-- The 2-cell of `icbs_r_cellTgt`, in `B`-vocabulary (by `rfl`). -/
private theorem icbs_r_cellTgt_eval_hom {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (R : Obj B) :
    (icbs_r_cellTgt u v R).eval.hom =
      (λ_ _).inv ≫ (assocCounit s.eval t.eval R.eval).inv ▷ _ ≫ (α_ _ _ _).hom ≫
        assocInv s.eval t.eval R.eval ◁ icbs_r_midTgt u v R := rfl

/-- The 2-cell of `icbs_r_cellSrc`, in `B`-vocabulary (by `rfl`). -/
private theorem icbs_r_cellSrc_eval_hom {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (R : Obj B) :
    (icbs_r_cellSrc u v R).eval.hom =
      (λ_ _).inv ≫ (assocCounit s.eval t.eval R.eval).inv ▷ _ ≫ (α_ _ _ _).hom ≫
        assocInv s.eval t.eval R.eval ◁ icbs_r_midSrc u v R := rfl

/-- **The key**: the associator's compatibility with the interchange when the last strand is inert, in the orientation of the
bookkeeping cells (`icbs_r_assocNat_interchange_last` transposed). -/
private theorem icbs_r_key {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (R : Obj B) :
    assoc s.eval t.eval R.eval ◁ (blockInterchange u.eval (v.eval ⊗ₘ 𝟙 R.eval)).inv ≫ icbs_r_midSrc u v R =
      icbs_r_midTgt u v R ≫ (trIso (blockInterchange u.eval v.eval).symm R.eval).hom ▷ assoc s'.eval t'.eval R.eval := by
  have hc := (icbs_r_assocNat_interchange_last u.eval v.eval R.eval).eq
  simp only [compNat_hom, trComp₂₂, trWhisk, Iso.trans_hom, Iso.symm_hom, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp] at hc
  dsimp only [icbs_r_midTgt, icbs_r_midSrc, trIso]
  simp only [Iso.trans_inv, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [← cancel_epi (((u.eval ⊗ₘ 𝟙 t.eval) ⊗ₘ 𝟙 R.eval) ◁ (assocNat (𝟙 s'.eval) v.eval (𝟙 R.eval)).hom ≫
    (α_ _ _ _).inv ≫ (assocNat u.eval (𝟙 t.eval) (𝟙 R.eval)).hom ▷ _ ≫
    (whiskerLeftIso (assoc s.eval t.eval R.eval) (tensorIsoR u.eval ((tensorFun B).mapId (t.eval, R.eval)))).hom ▷ _ ≫
    (α_ _ _ _).hom)]
  simp only [Category.assoc]
  rw [reassoc_of% hc]
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight,
    whiskerLeft_hom_inv_assoc, Category.comp_id]

/-- `icW_rest_right` in `B`-vocabulary, solved for the second bookkeeping cell: the interchange followed by the cell of
`icSrc` is the cell of `icTgt` followed by `trW (icW u v) R` under `a•`. By `icbs_r_key` and the interchange law, the created
`a• ⊙ a` pair passing the interchange (`icbs_r_exchL`). -/
private theorem icbs_r_main_hom {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (R : Obj B) :
    (blockInterchange u.eval (v.eval ⊗ₘ 𝟙 R.eval)).inv ≫
        ((λ_ _).inv ≫ (assocCounit s.eval t.eval R.eval).inv ▷ _ ≫ (α_ _ _ _).hom ≫
          assocInv s.eval t.eval R.eval ◁ icbs_r_midSrc u v R) =
      ((λ_ _).inv ≫ (assocCounit s.eval t.eval R.eval).inv ▷ _ ≫ (α_ _ _ _).hom ≫
          assocInv s.eval t.eval R.eval ◁ icbs_r_midTgt u v R) ≫
        assocInv s.eval t.eval R.eval ◁
          ((trIso (blockInterchange u.eval v.eval).symm R.eval).hom ▷ assoc s'.eval t'.eval R.eval) := by
  have ex := (reassoc_of% icbs_r_exchL (assocCounit s.eval t.eval R.eval).inv
    (blockInterchange u.eval (v.eval ⊗ₘ 𝟙 R.eval)).inv) (assocInv s.eval t.eval R.eval ◁ icbs_r_midSrc u v R)
  refine ex.symm.trans ?_
  rw [← whiskerLeft_comp, icbs_r_key, whiskerLeft_comp]
  simp only [Category.assoc]

set_option linter.unusedSimpArgs false in
/-- **The interchange is natural in its right block, in context** (the twin of `icW_natural_left_rebrConj`): the cell `η` on the right
block after the interchange is the cell before it. -/
theorem icW_natural_right_rebrConj {A M M' C : Word a b} (h₁ : A.braids = (pre.comp ((icTgt u v).comp post)).braids)
    (h₂ : (pre.comp ((icSrc u v).comp post)).braids = M.braids)
    (h₃ : M.braids = (pre.comp ((Word.whiskerL s v).comp ((Word.whiskerR u t').comp post))).braids)
    (h₄ : (pre.comp ((Word.whiskerL s v').comp ((Word.whiskerR u t').comp post))).braids = C.braids)
    (k₁ : A.braids = ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v).comp post)).braids)
    (k₂ : ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v').comp post)).braids = M'.braids)
    (k₃ : M'.braids = (pre.comp ((icTgt u v').comp post)).braids)
    (k₄ : (pre.comp ((icSrc u v').comp post)).braids = C.braids) :
    rebrConj A M (ctxIso pre (icW u v) post) h₁ h₂ ≪≫
        rebrConj M C (ctxIso pre (tlW s η) ((Word.whiskerR u t').comp post)) h₃ h₄ =
      rebrConj A M' (ctxIso (pre.comp (Word.whiskerR u t)) (tlW s' η) post) k₁ k₂ ≪≫
        rebrConj M' C (ctxIso pre (icW u v') post) k₃ k₄ := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc]
  rw [rebr_hom_trans_assoc, rebr_hom_trans_assoc, ← rebr_hom_trans_assoc A _ _ h₁ (h₁.symm.trans k₁),
    ← rebr_hom_trans _ _ _ (h₄.trans k₄.symm) k₄]
  rw [cancel_epi]
  erw [rebr_eq_cell (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.whiskerR u t) (Word.whiskerL s' v) post))
      (Cell.symm (Cell.compAssoc pre (Word.whiskerR u t) ((Word.whiskerL s' v).comp post)))) _,
    rebr_eq_cell (Cell.compL pre (Cell.compAssoc (Word.whiskerL s v) (Word.whiskerR u t') post)) _,
    rebr_eq_cell (Cell.trans (Cell.compAssoc pre (Word.whiskerR u t) ((Word.whiskerL s' v').comp post))
      (Cell.compL pre (Cell.symm (Cell.compAssoc (Word.whiskerR u t) (Word.whiskerL s' v') post)))) _,
    rebr_eq_cell (Cell.compL pre (Cell.symm (Cell.compAssoc (Word.whiskerL s v') (Word.whiskerR u t') post))) _]
  simp only [Cell.eval, ctxIso, icW, tlW, Word.eval, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  dsimp only [Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  calc _ = pre.eval ◁ (((blockInterchange u.eval v.eval).inv ≫ (tlIso s.eval η).hom ▷ (u.eval ⊗ₘ 𝟙 t'.eval)) ▷ post.eval) ≫
          (rebr (pre.comp ((icSrc u v').comp post)) C k₄).hom := by
        bicategory
    _ = _ := by
        rw [icbs_natural_right_hom]
        bicategory

end Right

omit [SymmetricMonoidalBicategory B] in
/-- A 2-cell is its whiskering by `a ⊙ a'` conjugated by the unit `e : 𝟙 ≅ a ⊙ a'` (whisker exchange and the right unitor). -/
private theorem icbs_conj_unit {P R R' : B} {X Y : P ⟶ R} (A : X ⟶ Y) {a : R ⟶ R'} {a' : R' ⟶ R} (e : 𝟙 R ≅ a ≫ a') :
    A = (ρ_ X).inv ≫ X ◁ e.hom ≫ (α_ X a a').inv ≫ (A ▷ a) ▷ a' ≫ (α_ Y a a').hom ≫ Y ◁ e.inv ≫ (ρ_ Y).hom := by
  calc A = (ρ_ X).inv ≫ (A ▷ 𝟙 R) ≫ (ρ_ Y).hom := by rw [whiskerRight_id]; simp
    _ = (ρ_ X).inv ≫ (X ◁ e.hom ≫ A ▷ (a ≫ a') ≫ Y ◁ e.inv) ≫ (ρ_ Y).hom := by
        rw [← Category.assoc (X ◁ e.hom), whisker_exchange]
        simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
    _ = _ := by rw [whiskerRight_comp]; simp only [Category.assoc]

/-- `tensorIsoR f (mapId)` of the cell `assocNatL` is the unit constraint `tensorIdRight`. -/
private theorem icbs_tensorIsoR_mapId {X X' : B} (f : X ⟶ X') (Y Z : B) :
    tensorIsoR f ((tensorFun B).mapId (Y, Z)) = tensorIdRight f Y Z := rfl

/-- `tensorIsoL (mapId)⁻¹ w` of the cell `assocNatR` is the inverse unit constraint `tensorIdLeft`. -/
private theorem icbs_tensorIsoL_mapId_symm (X Y : B) {Z W : B} (w : Z ⟶ W) :
    tensorIsoL ((tensorFun B).mapId (X, Y)).symm w = (tensorIdLeft X Y w).symm := rfl

set_option linter.unusedSimpArgs false in
/-- **An inert strand between the blocks belongs to either block**: the interchange of the blocks `(s Q)`, `t` with `u ▷ Q` on the left
is the interchange of the blocks `s`, `(Q t)` with `Q ◁ v` on the right, between the associators `a_{s,Q,t}`, `a•_{s',Q,t'}`. -/
theorem icW_shift_inert {s s' t t' : Obj B} (u : Word s s') (Q : Obj B) (v : Word t t')
    (h₁ : (icTgt (Word.whiskerR u Q) v).braids =
      ((Word.assoc s Q t).comp ((icTgt u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids)
    (h₂ : ((Word.assoc s Q t).comp ((icSrc u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids =
      (icSrc (Word.whiskerR u Q) v).braids) :
    icW (Word.whiskerR u Q) v =
      rebrConj (icTgt (Word.whiskerR u Q) v) (icSrc (Word.whiskerR u Q) v)
        (ctxIso (Word.assoc s Q t) (icW u (Word.whiskerL Q v)) (Word.assocInv s' Q t')) h₁ h₂ := by
  -- the compatibility of the associator with the interchange (`assocNat_interchange_isModif'`), solved for the interchange
  -- of `(u ⊗ U_Q, v)` whiskered by the associator
  have h := assocNat_interchange_isModif' u.eval Q.eval v.eval
  unfold IsModif compNat at h
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at h
  have key : (blockInterchange (u.eval ⊗ₘ 𝟙 Q.eval) v.eval).inv ▷ assoc s'.eval Q.eval t'.eval =
      (α_ ((u.eval ⊗ₘ 𝟙 Q.eval) ⊗ₘ 𝟙 t.eval) (𝟙 (s'.eval ⊗ Q.eval) ⊗ₘ v.eval) (assoc s'.eval Q.eval t'.eval)).hom ≫
        ((u.eval ⊗ₘ 𝟙 Q.eval) ⊗ₘ 𝟙 t.eval) ◁
          ((tensorIdLeft s'.eval Q.eval v.eval).inv ▷ assoc s'.eval Q.eval t'.eval ≫ (assocNat (𝟙 s'.eval) (𝟙 Q.eval) v.eval).hom) ≫
        (α_ ((u.eval ⊗ₘ 𝟙 Q.eval) ⊗ₘ 𝟙 t.eval) (assoc s'.eval Q.eval t.eval) (𝟙 s'.eval ⊗ₘ 𝟙 Q.eval ⊗ₘ v.eval)).inv ≫
        ((assocNat u.eval (𝟙 Q.eval) (𝟙 t.eval)).hom ≫ assoc s.eval Q.eval t.eval ◁ (tensorIdRight u.eval Q.eval t.eval).hom) ▷
          (𝟙 s'.eval ⊗ₘ 𝟙 Q.eval ⊗ₘ v.eval) ≫
        (α_ (assoc s.eval Q.eval t.eval) (u.eval ⊗ₘ 𝟙 (Q.eval ⊗ t.eval)) (𝟙 s'.eval ⊗ₘ 𝟙 Q.eval ⊗ₘ v.eval)).hom ≫
        assoc s.eval Q.eval t.eval ◁ (blockInterchange u.eval (𝟙 Q.eval ⊗ₘ v.eval)).inv ≫
        (α_ (assoc s.eval Q.eval t.eval) (𝟙 s.eval ⊗ₘ 𝟙 Q.eval ⊗ₘ v.eval) (u.eval ⊗ₘ 𝟙 (Q.eval ⊗ t'.eval))).inv ≫
        ((assocNat (𝟙 s.eval) (𝟙 Q.eval) v.eval).inv ≫ (tensorIdLeft s.eval Q.eval v.eval).hom ▷ assoc s.eval Q.eval t'.eval) ▷
          (u.eval ⊗ₘ 𝟙 (Q.eval ⊗ t'.eval)) ≫
        (α_ (𝟙 (s.eval ⊗ Q.eval) ⊗ₘ v.eval) (assoc s.eval Q.eval t'.eval) (u.eval ⊗ₘ 𝟙 (Q.eval ⊗ t'.eval))).hom ≫
        (𝟙 (s.eval ⊗ Q.eval) ⊗ₘ v.eval) ◁
          (assoc s.eval Q.eval t'.eval ◁ (tensorIdRight u.eval Q.eval t'.eval).inv ≫ (assocNat u.eval (𝟙 Q.eval) (𝟙 t'.eval)).inv) ≫
        (α_ (𝟙 (s.eval ⊗ Q.eval) ⊗ₘ v.eval) ((u.eval ⊗ₘ 𝟙 Q.eval) ⊗ₘ 𝟙 t'.eval) (assoc s'.eval Q.eval t'.eval)).inv := by
    rw [← cancel_epi (((u.eval ⊗ₘ 𝟙 Q.eval) ⊗ₘ 𝟙 t.eval) ◁
        ((assocNat (𝟙 s'.eval) (𝟙 Q.eval) v.eval).inv ≫ (tensorIdLeft s'.eval Q.eval v.eval).hom ▷ assoc s'.eval Q.eval t'.eval) ≫
        (α_ ((u.eval ⊗ₘ 𝟙 Q.eval) ⊗ₘ 𝟙 t.eval) (𝟙 (s'.eval ⊗ Q.eval) ⊗ₘ v.eval) (assoc s'.eval Q.eval t'.eval)).inv),
      ← cancel_mono ((α_ (𝟙 (s.eval ⊗ Q.eval) ⊗ₘ v.eval) ((u.eval ⊗ₘ 𝟙 Q.eval) ⊗ₘ 𝟙 t'.eval) (assoc s'.eval Q.eval t'.eval)).hom ≫
        (𝟙 (s.eval ⊗ Q.eval) ⊗ₘ v.eval) ◁
          ((assocNat u.eval (𝟙 Q.eval) (𝟙 t'.eval)).hom ≫ assoc s.eval Q.eval t'.eval ◁ (tensorIdRight u.eval Q.eval t'.eval).hom) ≫
        (α_ (𝟙 (s.eval ⊗ Q.eval) ⊗ₘ v.eval) (assoc s.eval Q.eval t'.eval) (u.eval ⊗ₘ 𝟙 (Q.eval ⊗ t'.eval))).inv)]
    simp only [Category.assoc]
    rw [h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc, hom_inv_whiskerRight_assoc,
      inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom,
      Iso.inv_hom_id, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, Category.comp_id]
  rw [rebrConj,
    rebr_eq_cell (Cell.trans (Cell.symm (Cell.compId _))
      (Cell.trans (Cell.compL _ (Cell.assocUnit s' Q t'))
      (Cell.trans (Cell.symm (Cell.compAssoc _ (Word.assoc s' Q t') (Word.assocInv s' Q t')))
      (Cell.trans (Cell.compR (Cell.compAssoc (Word.whiskerR (Word.whiskerR u Q) t) (Word.whiskerL (s'.tensor Q) v) (Word.assoc s' Q t')) _)
      (Cell.trans (Cell.compR (Cell.compL _ (Cell.assocNatR s' Q v)) _)
      (Cell.trans (Cell.compR (Cell.symm (Cell.compAssoc _ (Word.assoc s' Q t) _)) _)
      (Cell.trans (Cell.compR (Cell.compR (Cell.assocNatL u Q t) _) _)
      (Cell.trans (Cell.compR (Cell.compAssoc (Word.assoc s Q t) _ _) _)
      (Cell.compAssoc (Word.assoc s Q t) _ _))))))))) h₁,
    rebr_eq_cell (Cell.trans (Cell.symm (Cell.compAssoc (Word.assoc s Q t) _ _))
      (Cell.trans (Cell.compR (Cell.symm (Cell.compAssoc (Word.assoc s Q t) _ _)) _)
      (Cell.trans (Cell.compR (Cell.compR (Cell.symm (Cell.assocNatR s Q v)) _) _)
      (Cell.trans (Cell.compR (Cell.compAssoc _ (Word.assoc s Q t') _) _)
      (Cell.trans (Cell.compR (Cell.compL _ (Cell.symm (Cell.assocNatL u Q t'))) _)
      (Cell.trans (Cell.compR (Cell.symm (Cell.compAssoc _ _ (Word.assoc s' Q t'))) _)
      (Cell.trans (Cell.compAssoc _ (Word.assoc s' Q t') (Word.assocInv s' Q t'))
      (Cell.trans (Cell.compL _ (Cell.symm (Cell.assocUnit s' Q t')))
      (Cell.compId _))))))))) h₂]
  ext
  dsimp only [Cell.eval]
  simp only [icbs_tensorIsoR_mapId, icbs_tensorIsoL_mapId_symm]
  dsimp only [ctxIso, icW, Word.eval, Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso]
  erw [icbs_conj_unit (blockInterchange (u.eval ⊗ₘ 𝟙 Q.eval) v.eval).inv (assocUnit s'.eval Q.eval t'.eval), key]
  bicategory

set_option linter.unusedSimpArgs false in
/-- **An inert rest on the right of both blocks is a right whisker of the interchange**: the interchange of `u` with `v ▷ R` is
`trW (icW u v) R` between `a•_{s,t,R}` and `a_{s',t',R}`. -/
theorem icW_rest_right {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (R : Obj B)
    (h₁ : (icTgt u (Word.whiskerR v R)).braids =
      ((Word.assocInv s t R).comp ((Word.whiskerR (icTgt u v) R).comp (Word.assoc s' t' R))).braids)
    (h₂ : ((Word.assocInv s t R).comp ((Word.whiskerR (icSrc u v) R).comp (Word.assoc s' t' R))).braids =
      (icSrc u (Word.whiskerR v R)).braids) :
    icW u (Word.whiskerR v R) =
      rebrConj (icTgt u (Word.whiskerR v R)) (icSrc u (Word.whiskerR v R))
        (ctxIso (Word.assocInv s t R) (trW (icW u v) R) (Word.assoc s' t' R)) h₁ h₂ := by
  ext
  rw [rebrConj_hom, rebr_eq_cell (icbs_r_cellTgt u v R) h₁, rebr_eq_cell (Cell.symm (icbs_r_cellSrc u v R)) h₂,
    show (Cell.symm (icbs_r_cellSrc u v R)).eval.hom = (icbs_r_cellSrc u v R).eval.inv from rfl, ← Category.assoc,
    Iso.eq_comp_inv, icbs_r_cellTgt_eval_hom, icbs_r_cellSrc_eval_hom]
  exact icbs_r_main_hom u v R

set_option linter.unusedSimpArgs false in
/-- **An inert rest on the left of both blocks is a left whisker of the interchange**: the interchange of `Q ◁ u` with `v` is
`tlW Q (icW u v)` between `a_{Q,s,t}` and `a•_{Q,s',t'}`. -/
theorem icW_rest_left {s s' t t' : Obj B} (Q : Obj B) (u : Word s s') (v : Word t t')
    (h₁ : (icTgt (Word.whiskerL Q u) v).braids =
      ((Word.assoc Q s t).comp ((Word.whiskerL Q (icTgt u v)).comp (Word.assocInv Q s' t'))).braids)
    (h₂ : ((Word.assoc Q s t).comp ((Word.whiskerL Q (icSrc u v)).comp (Word.assocInv Q s' t'))).braids =
      (icSrc (Word.whiskerL Q u) v).braids) :
    icW (Word.whiskerL Q u) v =
      rebrConj (icTgt (Word.whiskerL Q u) v) (icSrc (Word.whiskerL Q u) v)
        (ctxIso (Word.assoc Q s t) (tlW Q (icW u v)) (Word.assocInv Q s' t')) h₁ h₂ := by
  -- the compatibility of the associator with the interchange (`assocNat_interchange_isModif`), the interchange under
  -- `U_Q ⊗ −` read through the tensorators (`tlComp₂₂_eq_whiskerNatLeft`), solved for the interchange of `(U_Q ⊗ u, v)`
  -- whiskered by the associator
  have h := assocNat_interchange_isModif Q.eval u.eval v.eval
  unfold IsModif compNat at h
  rw [← tlComp₂₂_eq_whiskerNatLeft] at h
  simp only [tlComp₂₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at h
  have key : (blockInterchange (𝟙 Q.eval ⊗ₘ u.eval) v.eval).inv ▷ assoc Q.eval s'.eval t'.eval =
      (α_ ((𝟙 Q.eval ⊗ₘ u.eval) ⊗ₘ 𝟙 t.eval) (𝟙 (Q.eval ⊗ s'.eval) ⊗ₘ v.eval) (assoc Q.eval s'.eval t'.eval)).hom ≫
        ((𝟙 Q.eval ⊗ₘ u.eval) ⊗ₘ 𝟙 t.eval) ◁
          ((tensorIdLeft Q.eval s'.eval v.eval).inv ▷ assoc Q.eval s'.eval t'.eval ≫ (assocNat (𝟙 Q.eval) (𝟙 s'.eval) v.eval).hom) ≫
        (α_ ((𝟙 Q.eval ⊗ₘ u.eval) ⊗ₘ 𝟙 t.eval) (assoc Q.eval s'.eval t.eval) (𝟙 Q.eval ⊗ₘ 𝟙 s'.eval ⊗ₘ v.eval)).inv ≫
        (assocNat (𝟙 Q.eval) u.eval (𝟙 t.eval)).hom ▷ (𝟙 Q.eval ⊗ₘ 𝟙 s'.eval ⊗ₘ v.eval) ≫
        (α_ (assoc Q.eval s.eval t.eval) (𝟙 Q.eval ⊗ₘ u.eval ⊗ₘ 𝟙 t.eval) (𝟙 Q.eval ⊗ₘ 𝟙 s'.eval ⊗ₘ v.eval)).hom ≫
        assoc Q.eval s.eval t.eval ◁
          ((tensorLeftComp Q.eval (u.eval ⊗ₘ 𝟙 t.eval) (𝟙 s'.eval ⊗ₘ v.eval)).hom ≫
            (tlWhisk Q.eval (blockInterchange u.eval v.eval).symm).hom ≫
            (tensorLeftComp Q.eval (𝟙 s.eval ⊗ₘ v.eval) (u.eval ⊗ₘ 𝟙 t'.eval)).inv) ≫
        (α_ (assoc Q.eval s.eval t.eval) (𝟙 Q.eval ⊗ₘ 𝟙 s.eval ⊗ₘ v.eval) (𝟙 Q.eval ⊗ₘ u.eval ⊗ₘ 𝟙 t'.eval)).inv ≫
        ((assocNat (𝟙 Q.eval) (𝟙 s.eval) v.eval).inv ≫ (tensorIdLeft Q.eval s.eval v.eval).hom ▷ assoc Q.eval s.eval t'.eval) ▷
          (𝟙 Q.eval ⊗ₘ u.eval ⊗ₘ 𝟙 t'.eval) ≫
        (α_ (𝟙 (Q.eval ⊗ s.eval) ⊗ₘ v.eval) (assoc Q.eval s.eval t'.eval) (𝟙 Q.eval ⊗ₘ u.eval ⊗ₘ 𝟙 t'.eval)).hom ≫
        (𝟙 (Q.eval ⊗ s.eval) ⊗ₘ v.eval) ◁ (assocNat (𝟙 Q.eval) u.eval (𝟙 t'.eval)).inv ≫
        (α_ (𝟙 (Q.eval ⊗ s.eval) ⊗ₘ v.eval) ((𝟙 Q.eval ⊗ₘ u.eval) ⊗ₘ 𝟙 t'.eval) (assoc Q.eval s'.eval t'.eval)).inv := by
    rw [← cancel_epi (((𝟙 Q.eval ⊗ₘ u.eval) ⊗ₘ 𝟙 t.eval) ◁
        ((assocNat (𝟙 Q.eval) (𝟙 s'.eval) v.eval).inv ≫ (tensorIdLeft Q.eval s'.eval v.eval).hom ▷ assoc Q.eval s'.eval t'.eval) ≫
        (α_ ((𝟙 Q.eval ⊗ₘ u.eval) ⊗ₘ 𝟙 t.eval) (𝟙 (Q.eval ⊗ s'.eval) ⊗ₘ v.eval) (assoc Q.eval s'.eval t'.eval)).inv),
      ← cancel_mono ((α_ (𝟙 (Q.eval ⊗ s.eval) ⊗ₘ v.eval) ((𝟙 Q.eval ⊗ₘ u.eval) ⊗ₘ 𝟙 t'.eval) (assoc Q.eval s'.eval t'.eval)).hom ≫
        (𝟙 (Q.eval ⊗ s.eval) ⊗ₘ v.eval) ◁ (assocNat (𝟙 Q.eval) u.eval (𝟙 t'.eval)).hom ≫
        (α_ (𝟙 (Q.eval ⊗ s.eval) ⊗ₘ v.eval) (assoc Q.eval s.eval t'.eval) (𝟙 Q.eval ⊗ₘ u.eval ⊗ₘ 𝟙 t'.eval)).inv)]
    simp only [Category.assoc]
    rw [h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc, hom_inv_whiskerRight_assoc,
      inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom,
      Iso.inv_hom_id, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, Category.comp_id]
  rw [rebrConj,
    rebr_eq_cell (Cell.trans (Cell.symm (Cell.compId _))
      (Cell.trans (Cell.compL _ (Cell.assocUnit Q s' t'))
      (Cell.trans (Cell.symm (Cell.compAssoc _ (Word.assoc Q s' t') (Word.assocInv Q s' t')))
      (Cell.trans (Cell.compR (Cell.compAssoc (Word.whiskerR (Word.whiskerL Q u) t) (Word.whiskerL (Q.tensor s') v) (Word.assoc Q s' t')) _)
      (Cell.trans (Cell.compR (Cell.compL _ (Cell.assocNatR Q s' v)) _)
      (Cell.trans (Cell.compR (Cell.symm (Cell.compAssoc _ (Word.assoc Q s' t) _)) _)
      (Cell.trans (Cell.compR (Cell.compR (Cell.assocNatM Q u t) _) _)
      (Cell.trans (Cell.compR (Cell.compAssoc (Word.assoc Q s t) _ _) _)
      (Cell.trans (Cell.compR (Cell.compL (Word.assoc Q s t) (Cell.whiskerLComp Q (Word.whiskerR u t) (Word.whiskerL s' v))) _)
      (Cell.compAssoc (Word.assoc Q s t) _ _)))))))))) h₁,
    rebr_eq_cell (Cell.trans (Cell.symm (Cell.compAssoc (Word.assoc Q s t) _ _))
      (Cell.trans (Cell.compR (Cell.compL (Word.assoc Q s t) (Cell.symm (Cell.whiskerLComp Q (Word.whiskerL s v) (Word.whiskerR u t')))) _)
      (Cell.trans (Cell.compR (Cell.symm (Cell.compAssoc (Word.assoc Q s t) _ _)) _)
      (Cell.trans (Cell.compR (Cell.compR (Cell.symm (Cell.assocNatR Q s v)) _) _)
      (Cell.trans (Cell.compR (Cell.compAssoc _ (Word.assoc Q s t') _) _)
      (Cell.trans (Cell.compR (Cell.compL _ (Cell.symm (Cell.assocNatM Q u t'))) _)
      (Cell.trans (Cell.compR (Cell.symm (Cell.compAssoc _ _ (Word.assoc Q s' t'))) _)
      (Cell.trans (Cell.compAssoc _ (Word.assoc Q s' t') (Word.assocInv Q s' t'))
      (Cell.trans (Cell.compL _ (Cell.symm (Cell.assocUnit Q s' t')))
      (Cell.compId _)))))))))) h₂]
  ext
  dsimp only [Cell.eval]
  simp only [icbs_tensorIsoL_mapId_symm]
  dsimp only [ctxIso, icW, tlW, tlWhisk, tlIso, Word.eval, Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso,
    PrelaxFunctor.map₂Iso, Iso.prod]
  dsimp only [tlWhisk, tlIso, Iso.symm, Iso.refl, PrelaxFunctor.map₂Iso, Iso.prod] at key
  erw [icbs_conj_unit (blockInterchange (𝟙 Q.eval ⊗ₘ u.eval) v.eval).inv (assocUnit Q.eval s'.eval t'.eval), key]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
