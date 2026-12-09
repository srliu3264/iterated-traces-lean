import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_A3_1_H1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_A3_1_H2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderFrame_Sigma

/-! # `XiCoreL_ReorderFrame_A3_1_H3`: the refinement of ONE whiskered hole factor, generic in the words (layer A, for `xL_rf_A3_1`)

G2 worker aed0 for ad64's layer A (`xL_rf_A3_1`, the recipe-fixing instance), 2026-10-27. Frame-concrete (the slot's bracketings
`xL_rIn`/`xL_rOut` at the frame's ten atoms, the hole stations between `xL_rfA3_1_sH` and `xL_rfA3_1_tH`, the bundle `xL_rf_sigma`),
word-generic: `xL_rfA3_1_factor` says that the whiskered inverse of a hole factor `rebrConj (fill Zb W) (fill Zb W') (ctxIso (fill Zb p)
(icW' (fill Zb (● ◁ u)) (fill Zb v)) (fill Zb q))` is `cast⁻¹ ≪≫ rebr ≪≫ (ten-strand factor) ≪≫ rebr ≪≫ cast`, for every ten-strand factor
whose atom is the same interchange with the bundle as three nested whiskers and whose stations and contexts have the braids of the
refined words (the hypotheses `hS hS' hp hq h₁' h₂'`, braids equalities of concrete words, are `simp` facts at each instance). Laws in order:
the station `rebr`s absorb into the factor (`rebrConj_trans_rebr_assoc`, `rebr_trans_rebrConj_assoc`); the two casts are the eval identity
(`xL_rfA3_1_castEq`, from `tbc_eval_fill_subst`, no unfolding), so the claim is a `HEq` (`xL_rfA3_1_eq_conj_eqToIso_of_heq`);
the Zb-form factor passes to the refined words (`xL_rfA3_1_rebrConj_fill_subst_heq`, `xL_rfA3_1_heq_whisker`); on refined words the
whiskering is a `rebrConj` with the nested context (`rebrConj_symm`, `ctxIso_symm`, `rebrConj_whiskerRight/Left`, `rebrConj_ctx_nest`);
the flat bundle whisker of the atom is the nested one (`xL_rfA3_1_icW'_nest₃_symm`). `xL_rfA3_1_glueW3s` glues three such factor
equations (the inverted composite), as `xL_rf_glueW4s` does four. No `sorry` of its own. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Glue

/-- Gluing 3 refinement equations of whiskered template parts (the composite inverted: parts read backwards); `xL_rf_glueW4s` for 3. -/
theorem xL_rfA3_1_glueW3s {B : Type*} [Bicategory B] {a b c e : B} {f : a ⟶ b} {g : c ⟶ e} {X0 X1 X2 X3 : b ⟶ c}
    {Y0 Y1 Y2 Y3 Z0 Z1 Z2 Z3 : a ⟶ e} {t1 : X0 ≅ X1} {t2 : X1 ≅ X2} {t3 : X2 ≅ X3}
    {c0 : Y0 ≅ f ≫ (X3 ≫ g)} {c1 : Y1 ≅ f ≫ (X2 ≫ g)} {c2 : Y2 ≅ f ≫ (X1 ≫ g)} {c3 : Y3 ≅ f ≫ (X0 ≫ g)}
    {r0 : Y0 ≅ Z0} {r1 : Y1 ≅ Z1} {r2 : Y2 ≅ Z2} {r1' : Z1 ≅ Y1} {r2' : Z2 ≅ Y2} {r3' : Z3 ≅ Y3}
    {S1 : Z0 ≅ Z1} {S2 : Z1 ≅ Z2} {S3 : Z2 ≅ Z3}
    (h1 : whiskerLeftIso f (whiskerRightIso t3.symm g) = c0.symm ≪≫ r0 ≪≫ S1 ≪≫ r1' ≪≫ c1)
    (h2 : whiskerLeftIso f (whiskerRightIso t2.symm g) = c1.symm ≪≫ r1 ≪≫ S2 ≪≫ r2' ≪≫ c2)
    (h3 : whiskerLeftIso f (whiskerRightIso t1.symm g) = c2.symm ≪≫ r2 ≪≫ S3 ≪≫ r3' ≪≫ c3)
    (k1 : r1' ≪≫ r1 = Iso.refl Z1) (k2 : r2' ≪≫ r2 = Iso.refl Z2) :
    whiskerLeftIso f (whiskerRightIso (t1 ≪≫ t2 ≪≫ t3).symm g) = c0.symm ≪≫ r0 ≪≫ (S1 ≪≫ S2 ≪≫ S3) ≪≫ r3' ≪≫ c3 := by
  have k1' : ∀ {T : a ⟶ e} (x : Z1 ≅ T), r1' ≪≫ r1 ≪≫ x = x := fun x => by rw [← Iso.trans_assoc, k1, Iso.refl_trans]
  have k2' : ∀ {T : a ⟶ e} (x : Z2 ≅ T), r2' ≪≫ r2 ≪≫ x = x := fun x => by rw [← Iso.trans_assoc, k2, Iso.refl_trans]
  simp only [Iso.trans_symm, Iso.trans_assoc, whiskerRightIso_trans', whiskerLeftIso_trans', Iso.self_symm_id_assoc, h1, h2, h3,
    k1', k2']

end Glue

section Frame

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- `wlIso` of `wrIso` is the context iso (all three are abbreviations of the same whiskering). -/
theorem xL_rfA3_1_wlIso_wrIso {a m n b : Obj B} (u : Word a m) {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (w : Word n b) :
    wlIso u (wrIso η w) = ctxIso u η w := rfl

noncomputable section

/-- The frame's bracketing in, at its ten atoms (`xL_rIn` of `XiCoreL_Cores`). -/
abbrev xL_rfA3_1_rIn (d : TwoDualizableData A) :=
  xL_rIn (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)
    (Obj.atom d.dual) (Obj.atom A)

/-- The frame's bracketing out, at its ten atoms. -/
abbrev xL_rfA3_1_rOut (d : TwoDualizableData A) :=
  xL_rOut (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)
    (Obj.atom d.dual) (Obj.atom A)

/-- The ten-strand right-nested source object `X₁ ⊗ (X₂ ⊗ … ⊗ X₁₀)` of the frame (the source of `xL_rIn`). -/
abbrev xL_rfA3_1_s₁₀ (d : TwoDualizableData A) : Obj B :=
  (Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor
    ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))

/-- The ten-strand right-nested target object `X₅ ⊗ (X₆ ⊗ (X₇ ⊗ (X₈ ⊗ (X₁ ⊗ (X₉ ⊗ (X₁₀ ⊗ (X₂ ⊗ (X₃ ⊗ X₄))))))))` (the target of `xL_rOut`). -/
abbrev xL_rfA3_1_t₁₀ (d : TwoDualizableData A) : Obj B :=
  (Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor
    ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))))))

/-- The hole-form source object of the slot stations: strands `1 2 3 4 5 8 9 10`, strand `5` the hole. -/
abbrev xL_rfA3_1_sH (d : TwoDualizableData A) : Obj (Option B) :=
  (Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom none).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))

/-- The hole-form target object of the slot stations. -/
abbrev xL_rfA3_1_tH (d : TwoDualizableData A) : Obj (Option B) :=
  (Obj.atom none).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))

/-- A hole object refined by the bundle: `Obj.fill A (a.subst σ₃)`. -/
abbrev xL_rfA3_1_refO (d : TwoDualizableData A) (a : Obj (Option B)) : Obj B := (a.subst (xL_rf_sigma d)).fill A

/-- A hole word refined by the bundle: `fill A (w.subst σ₃)`. -/
abbrev xL_rfA3_1_ref (d : TwoDualizableData A) {a a' : Obj (Option B)} (w : Word a a') :=
  (w.subst (xL_rf_sigma d)).fill A

/-- The refined hole station between the bracketings: the station words of the refinement statements. -/
abbrev xL_rfA3_1_hole (d : TwoDualizableData A) (W : Word (xL_rfA3_1_sH d) (xL_rfA3_1_tH d)) :
    Word (xL_rfA3_1_s₁₀ d) (xL_rfA3_1_t₁₀ d) :=
  (xL_rfA3_1_rIn d).comp ((xL_rfA3_1_ref d W).comp (xL_rfA3_1_rOut d))

/-- The eval identity at a hole station: the refined station evaluates to the Zb-form word whiskered (the content of the casts
`xL_rf_cast<i>`), by the eval `HEq`, without unfolding the words. -/
theorem xL_rfA3_1_castEq (d : TwoDualizableData A) (W : Word (xL_rfA3_1_sH d) (xL_rfA3_1_tH d)) :
    (xL_rfA3_1_hole d W).eval =
      (xL_rfA3_1_rIn d).eval ≫ ((Word.fill (A ⊗ (d.dual ⊗ A)) W).eval ≫ (xL_rfA3_1_rOut d).eval) := by
  have e : (xL_rfA3_1_ref d W).eval = (Word.fill (A ⊗ (d.dual ⊗ A)) W).eval :=
    eq_of_heq (tbc_eval_fill_subst (xL_rf_sigma d) A W)
  show (xL_rfA3_1_rIn d).eval ≫ ((xL_rfA3_1_ref d W).eval ≫ (xL_rfA3_1_rOut d).eval) = _
  exact congrArg (fun m => (xL_rfA3_1_rIn d).eval ≫ (m ≫ (xL_rfA3_1_rOut d).eval)) e

/-- `xL_rfA3_1_rebrConj_fill_subst_heq` for an interchange atom, stated with the atom's own words (so that the context laws
rewrite syntactically on the refined side). -/
theorem xL_rfA3_1_rebrConj_fill_subst_heq_ic (σ : Obj (Option B)) (X : B) {s t a a' b b' : Obj (Option B)} (W W' : Word s t)
    (u : Word a a') (v : Word b b') (p : Word s (a.tensor b)) (q : Word (a'.tensor b') t)
    (h₁ : (W.fill (σ.fill X).eval).braids = ((p.fill (σ.fill X).eval).comp
      ((icSrc (u.fill (σ.fill X).eval) (v.fill (σ.fill X).eval)).comp (q.fill (σ.fill X).eval))).braids)
    (h₂ : ((p.fill (σ.fill X).eval).comp ((icTgt (u.fill (σ.fill X).eval) (v.fill (σ.fill X).eval)).comp
      (q.fill (σ.fill X).eval))).braids = (W'.fill (σ.fill X).eval).braids)
    (h₁' : ((W.subst σ).fill X).braids = (((p.subst σ).fill X).comp
      ((icSrc ((u.subst σ).fill X) ((v.subst σ).fill X)).comp ((q.subst σ).fill X))).braids)
    (h₂' : (((p.subst σ).fill X).comp ((icTgt ((u.subst σ).fill X) ((v.subst σ).fill X)).comp ((q.subst σ).fill X))).braids =
      ((W'.subst σ).fill X).braids) :
    HEq (rebrConj (W.fill (σ.fill X).eval) (W'.fill (σ.fill X).eval)
          (ctxIso (p.fill (σ.fill X).eval) (icW' (u.fill (σ.fill X).eval) (v.fill (σ.fill X).eval)) (q.fill (σ.fill X).eval)) h₁ h₂)
        (rebrConj ((W.subst σ).fill X) ((W'.subst σ).fill X)
          (ctxIso ((p.subst σ).fill X) (icW' ((u.subst σ).fill X) ((v.subst σ).fill X)) ((q.subst σ).fill X)) h₁' h₂') :=
  xL_rfA3_1_rebrConj_fill_subst_heq σ X W W' p q (ws := icSrc u v) (wt := icTgt u v)
    (xL_rfA3_1_heq_icW'_fill_subst σ X u v) h₁ h₂ h₁' h₂'

/-- **The refinement of one whiskered hole factor** (inverted), generic in the hole words `W W' p q u v` and in the ten-strand factor
`rebrConj S S' (ctxIso p' (icW' (X₅ ◁ (X₆ ◁ (X₇ ◁ u₃))) v₃).symm q')` with the same atom (the bundle as three nested whiskers) and
braids-equal stations and contexts. -/
theorem xL_rfA3_1_factor (d : TwoDualizableData A) {a a' b b' : Obj (Option B)} (u : Word a a') (v : Word b b')
    {W W' : Word (xL_rfA3_1_sH d) (xL_rfA3_1_tH d)} {p : Word (xL_rfA3_1_sH d) (((Obj.atom none).tensor a).tensor b)}
    {q : Word (((Obj.atom none).tensor a').tensor b') (xL_rfA3_1_tH d)}
    {h₁ : (Word.fill (A ⊗ (d.dual ⊗ A)) W).braids =
      ((Word.fill (A ⊗ (d.dual ⊗ A)) p).comp ((icSrc ((Word.whiskerL (Obj.atom none) u).fill (A ⊗ (d.dual ⊗ A))) (v.fill (A ⊗ (d.dual ⊗ A)))).comp
        (Word.fill (A ⊗ (d.dual ⊗ A)) q))).braids}
    {h₂ : ((Word.fill (A ⊗ (d.dual ⊗ A)) p).comp ((icTgt ((Word.whiskerL (Obj.atom none) u).fill (A ⊗ (d.dual ⊗ A))) (v.fill (A ⊗ (d.dual ⊗ A)))).comp
        (Word.fill (A ⊗ (d.dual ⊗ A)) q))).braids = (Word.fill (A ⊗ (d.dual ⊗ A)) W').braids}
    (h₁' : (xL_rfA3_1_ref d W).braids =
      ((xL_rfA3_1_ref d p).comp ((icSrc (xL_rfA3_1_ref d (Word.whiskerL (Obj.atom none) u)) (xL_rfA3_1_ref d v)).comp
        (xL_rfA3_1_ref d q))).braids)
    (h₂' : ((xL_rfA3_1_ref d p).comp ((icTgt (xL_rfA3_1_ref d (Word.whiskerL (Obj.atom none) u)) (xL_rfA3_1_ref d v)).comp
        (xL_rfA3_1_ref d q))).braids = (xL_rfA3_1_ref d W').braids)
    {S S' : Word (xL_rfA3_1_s₁₀ d) (xL_rfA3_1_t₁₀ d)}
    (p' : Word (xL_rfA3_1_s₁₀ d)
      (((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (xL_rfA3_1_refO d a)))).tensor (xL_rfA3_1_refO d b)))
    (q' : Word (((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (xL_rfA3_1_refO d a')))).tensor
      (xL_rfA3_1_refO d b')) (xL_rfA3_1_t₁₀ d))
    {k₁ : S.braids = (p'.comp ((icTgt (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A)
      (xL_rfA3_1_ref d u)))) (xL_rfA3_1_ref d v)).comp q')).braids}
    {k₂ : (p'.comp ((icSrc (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A)
      (xL_rfA3_1_ref d u)))) (xL_rfA3_1_ref d v)).comp q')).braids = S'.braids}
    (hS : (xL_rfA3_1_hole d W').braids = S.braids) (hS' : S'.braids = (xL_rfA3_1_hole d W).braids)
    (hp : p'.braids = ((xL_rfA3_1_rIn d).comp (xL_rfA3_1_ref d p)).braids)
    (hq : q'.braids = ((xL_rfA3_1_ref d q).comp (xL_rfA3_1_rOut d)).braids) :
    whiskerLeftIso (xL_rfA3_1_rIn d).eval
        (whiskerRightIso (rebrConj (Word.fill (A ⊗ (d.dual ⊗ A)) W) (Word.fill (A ⊗ (d.dual ⊗ A)) W')
          (ctxIso (Word.fill (A ⊗ (d.dual ⊗ A)) p)
            (icW' ((Word.whiskerL (Obj.atom none) u).fill (A ⊗ (d.dual ⊗ A))) (v.fill (A ⊗ (d.dual ⊗ A))))
            (Word.fill (A ⊗ (d.dual ⊗ A)) q)) h₁ h₂).symm (xL_rfA3_1_rOut d).eval) =
      (eqToIso (xL_rfA3_1_castEq d W')).symm ≪≫ (rebr (xL_rfA3_1_hole d W') S hS : _ ≅ _) ≪≫
        rebrConj S S' (ctxIso p' (icW' (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A)
          (xL_rfA3_1_ref d u)))) (xL_rfA3_1_ref d v)).symm q') k₁ k₂ ≪≫
        (rebr S' (xL_rfA3_1_hole d W) hS' : _ ≅ _) ≪≫ eqToIso (xL_rfA3_1_castEq d W) := by
  rw [rebrConj_trans_rebr_assoc, rebr_trans_rebrConj_assoc]
  refine xL_rfA3_1_eq_conj_eqToIso_of_heq _ _ ?_
  refine HEq.trans (xL_rfA3_1_heq_whisker (xL_rfA3_1_rIn d).eval (xL_rfA3_1_rOut d).eval
    (eq_of_heq (tbc_eval_fill_subst (xL_rf_sigma d) A W').symm)
    (eq_of_heq (tbc_eval_fill_subst (xL_rf_sigma d) A W).symm)
    (tbc_heq_isoSymm (Obj.eval_fill_subst (xL_rf_sigma d) A _).symm (Obj.eval_fill_subst (xL_rf_sigma d) A _).symm
      (tbc_eval_fill_subst (xL_rf_sigma d) A W).symm (tbc_eval_fill_subst (xL_rf_sigma d) A W').symm
      (xL_rfA3_1_rebrConj_fill_subst_heq_ic (xL_rf_sigma d) A W W' (Word.whiskerL (Obj.atom none) u) v p q h₁ h₂ h₁' h₂'))) ?_
  refine heq_of_eq ?_
  erw [rebrConj_symm, ctxIso_symm, rebrConj_whiskerRight, rebrConj_whiskerLeft, xL_rfA3_1_wlIso_wrIso, rebrConj_ctx_nest]
  exact xL_rfA3_1_icW'_nest₃_symm (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (xL_rfA3_1_ref d u) (xL_rfA3_1_ref d v) _ _ p' q'
    hp hq _ _ _ _

end

end Frame

end TwoDualizableData

end Cattrace
