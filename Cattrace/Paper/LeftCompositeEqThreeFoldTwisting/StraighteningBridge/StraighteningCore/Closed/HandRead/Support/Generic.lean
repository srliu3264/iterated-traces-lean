import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding

/-! # Tools for the hand-stage reading lemmas (G4; shared)

Support module `….StraighteningCore.Closed.HandRead.Support.Generic` of `def_left_composite_hand_stage`. Contents:

* `ctx_change_hom`: an atom `θ` in a context `pre ◁ θ ▷ post` equals the same atom in a context with the same braids,
  conjugated by `rebr` (hom level).
* `rebrCell`: the formal cell behind `rebr` (`rebr w₁ w₂ h = (rebrCell w₁ w₂ h).eval` by `rfl`): a composite of `rebr`s and
  `Cell` generators (`Cell.assocCounit`, `Cell.idComp` for `λ_`, …) whiskered by words is definitionally a `Cell.eval`, and two
  such with the same words are equal by `Cell.eval_unique` (one `exact congrArg Iso.hom (Cell.eval_unique c c')`).
* The bricks that `SlotUnitForms.XiNormalForm` lacks, as atoms in bookkeeping contexts, `brick = rebrConj a b (ctxIso pre atom
  post)`: `hexSVarFirstW_rebrConj`, `cyclicShiftHexR4W_rebrConj` (atom XiNormalForm's `hexSW`), `wlECW_rebrConj` (the hand's
  syllepsis counit `whiskerLeftEquivCounit`, atom `tlW P (nuW X Y)`), `eq_rebrConj_bare` (any atom), `symm_eq_rebrConj_ctx`
  (inverses). With XiNormalForm's `hexSVar₁W_rebrConj`, `ybW`, `nuW`, MergeAssoc's `hexRVar₁W_rebrConj` and the `rebrConj_*`
  algebra (`rebrConj_wlIso`, `rebrConj_wrIso`, `rebrConj_trans_rebr`, `rebr_trans_rebrConj`, `rebrConj_ctx_nest`,
  `rebrConj_wl_ctx`, `rebrConj_ctx_wr`, `rebrConj_ctx'`), a square of two such bricks in contexts with the same braids is
  `simp only [...]; refine rebrConj_ctx' _ _ _ ?_ ?_ _ _ <;> rfl` (see gen_coreB3.py). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- A brick `θ` in the context `pre ⊙ _ ⊙ post` is the `rebr`-conjugate of the same brick in any other context `pre' ⊙ _ ⊙ post'`
with the same positioned braidings (hom form). -/
theorem ctx_change_hom {a m n b : Obj B} {pre pre' : Word a m} {ws wt : Word m n} (θ : ws.eval ≅ wt.eval)
    {post post' : Word n b} (hp : pre.braids = pre'.braids) (hq : post.braids = post'.braids) :
    pre.eval ◁ (θ.hom ▷ post.eval) =
      (rebr (pre.comp (ws.comp post)) (pre'.comp (ws.comp post')) (braids_ctx ws hp hq)).hom ≫
        pre'.eval ◁ (θ.hom ▷ post'.eval) ≫
        (rebr (pre'.comp (wt.comp post')) (pre.comp (wt.comp post)) (braids_ctx wt hp hq).symm).hom := by
  dsimp only [Word.eval]
  rw [rebr_ctx_hom ws hp hq, rebr_ctx_hom' wt hp hq]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, whisker_exchange, ← comp_whiskerRight_assoc, rebr_hom_trans, rebr_hom_self,
    id_whiskerRight, Category.id_comp, whisker_exchange, Category.assoc, ← whiskerLeft_comp, rebr_hom_trans, rebr_hom_self, whiskerLeft_id,
    Category.comp_id]

end BraidedMonoidalBicategory

namespace BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

/-- The formal cell behind `rebr w₁ w₂ h` (`rebr` is its `Cell.eval` by definition). -/
abbrev rebrCell {s t : Obj B} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids) : Cell w₁ w₂ :=
  (threeFoldBraid_quasistrictBookkeeping w₁ w₂ h).some

theorem rebr_eq_rebrCell {s t : Obj B} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids) :
    rebr w₁ w₂ h = (rebrCell w₁ w₂ h).eval := rfl

/-! ### The bricks of the B3 rows that `XiNormalForm` lacks, as the atom in a bookkeeping context

The atoms `hexSW`, `hexSVar₁W` (`hexSVar₁W_rebrConj`), `ybW`, `nuW` and the words `wHexSSrc`, `wHexSTgt`, `wS₁Tgt` are
`Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm`'s (G3); here `hexSVarFirst`, `cyclicShiftHexR4` and the hand's
syllepsis counit `whiskerLeftEquivCounit`.

Each brick of the hand program and of the engine is `rebrConj a b (ctxIso pre atom post)`: the atom (`hexS`, `hexR`, the
syllepsis under `U_P ⊗ _`, the Yang–Baxter `braidNat (𝟙 X) (braid Y Z)`) in a context of coherence words, framed by
bookkeeping. The explicit decompositions are proved by `bicategory` on explicit 1-cells; the bookkeeping pieces are
`rebr` by definitional unfolding of a mirroring formal cell (`rebr_eq_cell`), as in `hexRVar₁W_rebrConj`. -/

/-- A bare atom is the atom in the empty context, framed by bookkeeping. -/
theorem eq_rebrConj_bare {m n : Obj B} {w₁ w₂ : Word m n} (η : w₁.eval ≅ w₂.eval) :
    η = rebrConj w₁ w₂ (ctxIso (Word.id m) η (Word.id n)) (braids_bare_pad w₁) (braids_bare_pad w₂).symm := by
  ext
  rw [rebrConj_hom, rebr_eq_cell (Cell.trans (Cell.symm (Cell.compId w₁)) (Cell.symm (Cell.idComp (w₁.comp (Word.id n))))),
    rebr_eq_cell (Cell.trans (Cell.idComp (w₂.comp (Word.id n))) (Cell.compId w₂))]
  dsimp only [ctxIso, Cell.eval, Word.eval]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

/-- The inverse of an atom in a context is the inverse atom in the context. -/
theorem symm_eq_rebrConj_ctx {a m n b : Obj B} {x y : Word a b} {pre : Word a m} {ws wt : Word m n} {post : Word n b}
    (θ : x.eval ≅ y.eval) (η : ws.eval ≅ wt.eval) (h₁ : x.braids = (pre.comp (ws.comp post)).braids)
    (h₂ : (pre.comp (wt.comp post)).braids = y.braids)
    (h : θ = rebrConj x y (w₁ := pre.comp (ws.comp post)) (w₂ := pre.comp (wt.comp post)) (ctxIso pre η post) h₁ h₂) :
    θ.symm = rebrConj y x (w₁ := pre.comp (wt.comp post)) (w₂ := pre.comp (ws.comp post)) (ctxIso pre η.symm post)
      h₂.symm h₁.symm := by
  rw [h, rebrConj_symm, ctxIso_symm]

/-! #### The hexagon `S` and its variations `S'_1` (`hexSVarFirst`), `S_1` (`hexSVar₁`), `cyclicShiftHexR4` -/

abbrev wSF₀ (X Y Z : Obj B) : Word ((X.tensor Y).tensor Z) ((Z.tensor X).tensor Y) :=
  (Word.braid (X.tensor Y) Z).comp (Word.assocInv Z X Y)
abbrev wSF₁ (X Y Z : Obj B) : Word ((X.tensor Y).tensor Z) ((Z.tensor X).tensor Y) :=
  (Word.assoc X Y Z).comp (wHexSTgt X Y Z)
/-- `S'_1`, typed on words. -/
abbrev hexSVarFirstW (X Y Z : Obj B) : (wSF₀ X Y Z).eval ≅ (wSF₁ X Y Z).eval := hexSVarFirst X.eval Y.eval Z.eval

section Explicit
variable (X Y Z : B)

/-- The bookkeeping before the atom in `hexSVarFirst`: `F' → (a ⊙ a•) ⊙ F' → a ⊙ (a• ⊙ F')` (left unitor, unit of `a`,
associator). -/
def hexSVarFirstPre₀ : braid (X ⊗ Y) Z ≫ assocInv Z X Y ≅ assoc X Y Z ≫ hexSSrc X Y Z :=
  (λ_ _).symm ≪≫ whiskerRightIso (assocUnit X Y Z) _ ≪≫ α_ _ _ _

/-- `S'_1 = pre ; (a ◁ S ▷ 𝟙) ; (a ◁ ρ)`. -/
theorem hexSVarFirst_eq_pre_hexS :
    hexSVarFirst X Y Z =
      (hexSVarFirstPre₀ X Y Z ≪≫ whiskerLeftIso (assoc X Y Z) (ρ_ (hexSSrc X Y Z)).symm) ≪≫
        whiskerLeftIso (assoc X Y Z) (whiskerRightIso (hexS X Y Z) (𝟙 ((Z ⊗ X) ⊗ Y))) ≪≫
        whiskerLeftIso (assoc X Y Z) (ρ_ (hexSTgt X Y Z)) := by
  ext
  simp only [hexSVarFirst, hexSVarFirstPre₀, varSrcFirst, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  bicategory

/-- The bookkeeping before the atom in `hexSVar₁` and `cyclicShiftHexR4`:
`b → b ⊙ (a• ⊙ a) → (b ⊙ a•) ⊙ a → (a ⊙ S-src) ⊙ a → a ⊙ (S-src ⊙ a)`. -/
def hexSVar₁Pre : braid (X ⊗ Y) Z ≅ assoc X Y Z ≫ (hexSSrc X Y Z ≫ assoc Z X Y) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (assocCounit Z X Y).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (hexSVarFirstPre₀ X Y Z) _ ≪≫ α_ _ _ _

/-- `cyclicShiftHexR4 = pre ; (a ◁ S ▷ a) ; α⁻¹` (its target is bracketed `(a ⊙ …) ⊙ a`). -/
theorem cyclicShiftHexR4_eq_pre_hexS (R R' S S' : B) :
    cyclicShiftHexR4 R R' S S' =
      hexSVar₁Pre S' S (R' ⊗ R) ≪≫
        whiskerLeftIso (assoc S' S (R' ⊗ R)) (whiskerRightIso (hexS S' S (R' ⊗ R)) (assoc (R' ⊗ R) S' S)) ≪≫
        (α_ (assoc S' S (R' ⊗ R)) (hexSTgt S' S (R' ⊗ R)) (assoc (R' ⊗ R) S' S)).symm := by
  ext
  simp only [cyclicShiftHexR4, hexSVar₁Pre, varSrcLast, hexSVarFirstPre₀, varSrcFirst, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

end Explicit

/-- The bookkeeping before the atom of `hexSVarFirst`, as a formal cell. -/
abbrev cSF₀ (X Y Z : Obj B) : Cell (wSF₀ X Y Z) ((Word.assoc X Y Z).comp (wHexSSrc X Y Z)) :=
  Cell.trans (Cell.symm (Cell.idComp (wSF₀ X Y Z))) (Cell.trans (Cell.compR (Cell.assocUnit X Y Z) (wSF₀ X Y Z))
    (Cell.compAssoc (Word.assoc X Y Z) (Word.assocInv X Y Z) (wSF₀ X Y Z)))

theorem hexSVarFirstPre_eq_rebr (X Y Z : Obj B) :
    (hexSVarFirstPre₀ X.eval Y.eval Z.eval ≪≫ whiskerLeftIso (assoc X.eval Y.eval Z.eval) (ρ_ (hexSSrc X.eval Y.eval Z.eval)).symm) =
      rebr (wSF₀ X Y Z) ((Word.assoc X Y Z).comp ((wHexSSrc X Y Z).comp (Word.id ((Z.tensor X).tensor Y)))) :=
  (rebr_eq_cell (Cell.trans (cSF₀ X Y Z) (Cell.compL (Word.assoc X Y Z) (Cell.symm (Cell.compId (wHexSSrc X Y Z))))) rfl).symm

theorem hexSVarFirstPost_eq_rebr (X Y Z : Obj B) :
    (whiskerLeftIso (assoc X.eval Y.eval Z.eval) (ρ_ (hexSTgt X.eval Y.eval Z.eval)) :
        ((Word.assoc X Y Z).comp ((wHexSTgt X Y Z).comp (Word.id ((Z.tensor X).tensor Y)))).eval ≅ (wSF₁ X Y Z).eval) =
      rebr ((Word.assoc X Y Z).comp ((wHexSTgt X Y Z).comp (Word.id ((Z.tensor X).tensor Y)))) (wSF₁ X Y Z) :=
  (rebr_eq_cell (Cell.compL (Word.assoc X Y Z) (Cell.compId (wHexSTgt X Y Z))) rfl).symm

/-- `S'_1` is the hexagon `S` under `a_{X,Y,Z}`, framed by bookkeeping. -/
theorem hexSVarFirstW_rebrConj (X Y Z : Obj B) :
    hexSVarFirstW X Y Z =
      rebrConj (wSF₀ X Y Z) (wSF₁ X Y Z) (ctxIso (Word.assoc X Y Z) (hexSW X Y Z) (Word.id ((Z.tensor X).tensor Y))) := by
  rw [rebrConj, ← hexSVarFirstPre_eq_rebr, ← hexSVarFirstPost_eq_rebr]
  exact hexSVarFirst_eq_pre_hexS X.eval Y.eval Z.eval

abbrev cS₁ (X Y Z : Obj B) :
    Cell (Word.braid (X.tensor Y) Z) ((Word.assoc X Y Z).comp ((wHexSSrc X Y Z).comp (Word.assoc Z X Y))) :=
  Cell.trans (Cell.symm (Cell.compId (Word.braid (X.tensor Y) Z)))
    (Cell.trans (Cell.compL (Word.braid (X.tensor Y) Z) (Cell.symm (Cell.assocCounit Z X Y)))
    (Cell.trans (Cell.symm (Cell.compAssoc (Word.braid (X.tensor Y) Z) (Word.assocInv Z X Y) (Word.assoc Z X Y)))
    (Cell.trans (Cell.compR (cSF₀ X Y Z) (Word.assoc Z X Y))
      (Cell.compAssoc (Word.assoc X Y Z) (wHexSSrc X Y Z) (Word.assoc Z X Y)))))

theorem hexSVar₁Pre_eq_rebr (X Y Z : Obj B) :
    hexSVar₁Pre X.eval Y.eval Z.eval =
      rebr (Word.braid (X.tensor Y) Z) ((Word.assoc X Y Z).comp ((wHexSSrc X Y Z).comp (Word.assoc Z X Y))) :=
  (rebr_eq_cell (cS₁ X Y Z) rfl).symm

abbrev wC4Tgt (R R' S S' : Obj B) : Word ((S'.tensor S).tensor (R'.tensor R)) ((R'.tensor R).tensor (S'.tensor S)) :=
  (wSF₁ S' S (R'.tensor R)).comp (Word.assoc (R'.tensor R) S' S)
/-- The cyclic shift's `R4` hexagon, typed on words. -/
abbrev cyclicShiftHexR4W (R R' S S' : Obj B) :
    (Word.braid (S'.tensor S) (R'.tensor R)).eval ≅ (wC4Tgt R R' S S').eval :=
  cyclicShiftHexR4 R.eval R'.eval S.eval S'.eval

theorem cyclicShiftHexR4Post_eq_rebr (R R' S S' : Obj B) :
    ((α_ (assoc S'.eval S.eval (R'.eval ⊗ R.eval)) (hexSTgt S'.eval S.eval (R'.eval ⊗ R.eval))
        (assoc (R'.eval ⊗ R.eval) S'.eval S.eval)).symm :
        ((Word.assoc S' S (R'.tensor R)).comp ((wHexSTgt S' S (R'.tensor R)).comp (Word.assoc (R'.tensor R) S' S))).eval ≅
          (wC4Tgt R R' S S').eval) =
      rebr ((Word.assoc S' S (R'.tensor R)).comp ((wHexSTgt S' S (R'.tensor R)).comp (Word.assoc (R'.tensor R) S' S)))
        (wC4Tgt R R' S S') :=
  (rebr_eq_cell (Cell.symm (Cell.compAssoc (Word.assoc S' S (R'.tensor R)) (wHexSTgt S' S (R'.tensor R))
    (Word.assoc (R'.tensor R) S' S))) rfl).symm

/-- `cyclicShiftHexR4` is the hexagon `S_{S',S,R'⊗R}` under `a` and over `a`, framed by bookkeeping. -/
theorem cyclicShiftHexR4W_rebrConj (R R' S S' : Obj B) :
    cyclicShiftHexR4W R R' S S' =
      rebrConj (Word.braid (S'.tensor S) (R'.tensor R)) (wC4Tgt R R' S S')
        (ctxIso (Word.assoc S' S (R'.tensor R)) (hexSW S' S (R'.tensor R)) (Word.assoc (R'.tensor R) S' S)) := by
  rw [rebrConj, ← hexSVar₁Pre_eq_rebr, ← cyclicShiftHexR4Post_eq_rebr]
  exact cyclicShiftHexR4_eq_pre_hexS R.eval R'.eval S.eval S'.eval

/-! #### The syllepsis under `U_P ⊗ _`, and the Yang–Baxter atom -/

/-- The counit `whiskerLeftEquivCounit P (syllepsis X Y)` of the hand program, typed on words. -/
abbrev wlECW (P X Y : Obj B) :
    ((Word.whiskerL P (Word.braid X Y)).comp (Word.whiskerL P (Word.braid Y X))).eval ≅
      (Word.id (P.tensor (X.tensor Y))).eval :=
  whiskerLeftEquivCounit P.eval (syllepsis X.eval Y.eval)

theorem wlECW_eq_rebrConj_bare (P X Y : Obj B) :
    wlECW P X Y =
      rebrConj ((Word.whiskerL P (Word.braid X Y)).comp (Word.whiskerL P (Word.braid Y X))) (Word.id (P.tensor (X.tensor Y)))
        (tlW P (nuW X Y)) := by
  rw [rebrConj, ← tensorLeftComp_eq_rebr P (Word.braid X Y) (Word.braid Y X), ← mapId_eq_rebr P (X.tensor Y)]
  rfl

/-- The hand's syllepsis counit is the atom `U_P ⊗ ν` in the empty context, framed by bookkeeping. -/
theorem wlECW_rebrConj (P X Y : Obj B) :
    wlECW P X Y =
      rebrConj ((Word.whiskerL P (Word.braid X Y)).comp (Word.whiskerL P (Word.braid Y X))) (Word.id (P.tensor (X.tensor Y)))
        (ctxIso (Word.id (P.tensor (X.tensor Y))) (tlW P (nuW X Y)) (Word.id (P.tensor (X.tensor Y)))) := by
  rw [wlECW_eq_rebrConj_bare]
  conv_lhs => rw [eq_rebrConj_bare (tlW P (nuW X Y))]
  rw [rebrConj_conj]

end

end BraidedMonoidalBicategory

end Cattrace
