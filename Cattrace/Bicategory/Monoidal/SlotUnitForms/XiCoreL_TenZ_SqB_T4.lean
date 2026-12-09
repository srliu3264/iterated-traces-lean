import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqB_T1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_Tools2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK1bIC

/-! # `XiCoreL_TenZ_SqB_T4`: re-whiskering single atoms under `U_P ⊗ −`, hom forms with a continuation

G4 hand for `XiCoreL_TenZ_SqB`, 2026-10-30; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqB_T4`; no `sorry`.
The atoms of γ₁'s part B and of `K_A` stand in the forms the landed chains give them (`tlW X₁ (trW η (X₇ ⊗ R))`,
`tlW X₁ (tlW X₅ (tlW X₆ (trW η R)))`, `icW (X₁ ◁ b) V`); the lifted shuffle22 pair (T2) wants them as `tlW X₁ (trW η' R)`. The laws
moving a whisker across an associator (`rebrConj_tr_tr_assoc`, `rebrConj_tl_tl_assoc`, `rebrConj_tl_tr_swap`, `icW_rest_left`,
`icW_rest_right`) are lifted here under `U_P ⊗ −` (`rebrConj_lift_tlW`) and read at the hom level in any braid-equal context
(`ctxIso_hom_align_assoc`, `xL_tenZ_atom_hom`), the pattern of `xL_tenZ_tl4_hom'`:
* `xL_tenZ_B_trtr_nest_hom'`: `U_P ⊗ (η ⊗ U_{R ⊗ Q})` → `U_P ⊗ ((η ⊗ U_R) ⊗ U_Q)`; `xL_tenZ_B_trtr_flat_hom'` the other way;
* `xL_tenZ_B_tltl_tr_nest_hom'`: `U_P ⊗ (U_{P₁} ⊗ (U_{P₂} ⊗ (η ⊗ U_R)))` → `U_P ⊗ ((U_{P₁ ⊗ P₂} ⊗ η) ⊗ U_R)`;
* `xL_tenZ_B_icW_rest_left_ctx`: `icW (Q ◁ u) v` in a context is `U_Q ⊗ icW u v` (iso level, `icW_rest_left`);
* `xL_tenZ_B_icW_rest_right_hom'`: `U_P ⊗ icW u (v ▷ R)` → `U_P ⊗ (icW u v ⊗ U_R)`;
* `xL_tenZ_B_lift_tl_tr`, `xL_tenZ_B_lift_tl_tr_hom'`: any single-atom identity under the tower `U_P ⊗ (− ⊗ U_Q)` (T1's peel). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section LiftTower

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **A single-atom identity holds under the tower `U_P ⊗ (− ⊗ U_Q)`**, the contexts whiskered along, in an outer context `A`/`D`. -/
theorem xL_tenZ_B_lift_tl_tr (P Q : Obj B) {m n m' n' m₀ n₀ : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m)
    (post : Word n n₀) {ws' wt' : Word m' n'} (η' : ws'.eval ≅ wt'.eval) (pre' : Word m₀ m') (post' : Word n' n₀) {S T : Word m₀ n₀}
    {k₁ : S.braids = (pre.comp (ws.comp post)).braids} {k₂ : (pre.comp (wt.comp post)).braids = T.braids}
    {k₁' : S.braids = (pre'.comp (ws'.comp post')).braids} {k₂' : (pre'.comp (wt'.comp post')).braids = T.braids}
    (H : rebrConj S T (ctxIso pre η post) k₁ k₂ = rebrConj S T (ctxIso pre' η' post') k₁' k₂')
    {a b : Obj B} (A : Word a (P.tensor (m₀.tensor Q))) (D : Word (P.tensor (n₀.tensor Q)) b) {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerL P (Word.whiskerR S Q)).comp D)).braids)
    (h₂ : (A.comp ((Word.whiskerL P (Word.whiskerR T Q)).comp D)).braids = y.braids)
    (h₁' : x.braids = ((A.comp (Word.whiskerL P (Word.whiskerR pre Q))).comp
      ((Word.whiskerL P (Word.whiskerR ws Q)).comp ((Word.whiskerL P (Word.whiskerR post Q)).comp D))).braids)
    (h₂' : ((A.comp (Word.whiskerL P (Word.whiskerR pre Q))).comp
      ((Word.whiskerL P (Word.whiskerR wt Q)).comp ((Word.whiskerL P (Word.whiskerR post Q)).comp D))).braids = y.braids)
    (h₁'' : x.braids = ((A.comp (Word.whiskerL P (Word.whiskerR pre' Q))).comp
      ((Word.whiskerL P (Word.whiskerR ws' Q)).comp ((Word.whiskerL P (Word.whiskerR post' Q)).comp D))).braids)
    (h₂'' : ((A.comp (Word.whiskerL P (Word.whiskerR pre' Q))).comp
      ((Word.whiskerL P (Word.whiskerR wt' Q)).comp ((Word.whiskerL P (Word.whiskerR post' Q)).comp D))).braids = y.braids) :
    rebrConj x y (ctxIso (A.comp (Word.whiskerL P (Word.whiskerR pre Q))) (tlW P (trW η Q))
        ((Word.whiskerL P (Word.whiskerR post Q)).comp D)) h₁' h₂' =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P (Word.whiskerR pre' Q))) (tlW P (trW η' Q))
        ((Word.whiskerL P (Word.whiskerR post' Q)).comp D)) h₁'' h₂'' := by
  rw [← xL_tenZ_B_peel_tl_tr' P Q η pre post A D k₁ k₂ h₁ h₂ h₁' h₂', ← xL_tenZ_B_peel_tl_tr' P Q η' pre' post' A D k₁' k₂' h₁ h₂ h₁'' h₂'', H]

/-- `xL_tenZ_B_lift_tl_tr` at the hom level, the atom in any braid-equal context, with a continuation. -/
theorem xL_tenZ_B_lift_tl_tr_hom' (P Q : Obj B) {m n m' n' m₀ n₀ : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m)
    (post : Word n n₀) {ws' wt' : Word m' n'} (η' : ws'.eval ≅ wt'.eval) (pre' : Word m₀ m') (post' : Word n' n₀) {S T : Word m₀ n₀}
    {k₁ : S.braids = (pre.comp (ws.comp post)).braids} {k₂ : (pre.comp (wt.comp post)).braids = T.braids}
    {k₁' : S.braids = (pre'.comp (ws'.comp post')).braids} {k₂' : (pre'.comp (wt'.comp post')).braids = T.braids}
    (H : rebrConj S T (ctxIso pre η post) k₁ k₂ = rebrConj S T (ctxIso pre' η' post') k₁' k₂')
    {a b : Obj B} (A : Word a (P.tensor (m₀.tensor Q))) (D : Word (P.tensor (n₀.tensor Q)) b)
    (p₁ : Word a (P.tensor (m.tensor Q))) (q₁ : Word (P.tensor (n.tensor Q)) b)
    (hp : p₁.braids = (A.comp (Word.whiskerL P (Word.whiskerR pre Q))).braids)
    (hq : q₁.braids = ((Word.whiskerL P (Word.whiskerR post Q)).comp D).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((Word.whiskerL P (Word.whiskerR wt Q)).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (tlW P (trW η Q)) q₁).hom ≫ f =
      (rebr _ _ ((braids_ctx _ hp hq).trans ((xL_tenZ_B_br_tl_tr P Q pre post A D ws).symm.trans
        ((braids_compL A (braids_compR (braids_whiskerL P (braids_whiskerR (k₁.symm.trans k₁') Q)) D)).trans
          (xL_tenZ_B_br_tl_tr P Q pre' post' A D ws'))))).hom ≫
      (ctxIso (A.comp (Word.whiskerL P (Word.whiskerR pre' Q))) (tlW P (trW η' Q)) ((Word.whiskerL P (Word.whiskerR post' Q)).comp D)).hom ≫
      (rebr _ _ (((xL_tenZ_B_br_tl_tr P Q pre' post' A D wt').symm.trans
        ((braids_compL A (braids_compR (braids_whiskerL P (braids_whiskerR (k₂'.trans k₂.symm) Q)) D)).trans
          (xL_tenZ_B_br_tl_tr P Q pre post A D wt))).trans (braids_ctx _ hp hq).symm)).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (A.comp (Word.whiskerL P (Word.whiskerR pre Q))) (tlW P (trW η Q)) q₁
      ((Word.whiskerL P (Word.whiskerR post Q)).comp D) hp hq,
    xL_tenZ_atom_hom (tlW P (trW η Q)) (A.comp (Word.whiskerL P (Word.whiskerR pre Q))) ((Word.whiskerL P (Word.whiskerR post Q)).comp D)
      (tlW P (trW η' Q)) (A.comp (Word.whiskerL P (Word.whiskerR pre' Q))) ((Word.whiskerL P (Word.whiskerR post' Q)).comp D) _ _
      (xL_tenZ_B_lift_tl_tr P Q η pre post η' pre' post' H A D
        ((xL_tenZ_B_br_tl_tr P Q pre post A D ws).symm.trans (braids_compL A (braids_compR (braids_whiskerL P (braids_whiskerR k₁.symm Q)) D)))
        ((braids_compL A (braids_compR (braids_whiskerL P (braids_whiskerR k₂.symm Q)) D)).trans (xL_tenZ_B_br_tl_tr P Q pre post A D wt))
        (id rfl) (id rfl)
        ((xL_tenZ_B_br_tl_tr P Q pre post A D ws).symm.trans ((braids_compL A (braids_compR (braids_whiskerL P (braids_whiskerR (k₁.symm.trans k₁') Q)) D)).trans (xL_tenZ_B_br_tl_tr P Q pre' post' A D ws')))
        ((xL_tenZ_B_br_tl_tr P Q pre' post' A D wt').symm.trans ((braids_compL A (braids_compR (braids_whiskerL P (braids_whiskerR (k₂'.trans k₂.symm) Q)) D)).trans (xL_tenZ_B_br_tl_tr P Q pre post A D wt))))]
  simp only [Category.assoc, rebr_hom_trans_assoc]

end LiftTower

section TrTr

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
variable {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (R Q : Obj B)

omit [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] in
theorem xL_tenZ_B_br_assoc_id (n R Q : Obj B) :
    (Word.assoc n R Q).braids = ((Word.assoc n R Q).comp (Word.id (n.tensor (R.tensor Q)))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_nil]
omit [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] in
theorem xL_tenZ_B_br_assocInv_assoc (m R Q : Obj B) :
    ((Word.assocInv m R Q).comp (Word.assoc m R Q)).braids = (Word.id (m.tensor (R.tensor Q))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_nil]
omit [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] in
theorem xL_tenZ_B_br_id_comp {s t : Obj B} (w : Word s t) : ((Word.id s).comp w).braids = w.braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append]
omit [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] in
theorem xL_tenZ_B_br_comp_id {s t : Obj B} (w : Word s t) : (w.comp (Word.id t)).braids = w.braids := by
  simp only [Word.braids, Word.braidsAux, List.append_nil]
omit [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] in
theorem xL_tenZ_B_br_tltl_pre (P₁ P₂ m R : Obj B) :
    (((Word.assocInv P₁ P₂ (m.tensor R)).comp (Word.assocInv (P₁.tensor P₂) m R)).comp (Word.assoc (P₁.tensor P₂) m R)).braids =
      (Word.assocInv P₁ P₂ (m.tensor R)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_nil]

/-- `η ⊗ U_{R ⊗ Q}` in the empty context is `(η ⊗ U_R) ⊗ U_Q` between the associators (`rebrConj_tr_tr_assoc`, read backwards). -/
theorem xL_tenZ_B_trtr_nest {x y : Word (m.tensor (R.tensor Q)) (n.tensor (R.tensor Q))}
    (h₁ : x.braids = ((Word.id _).comp ((Word.whiskerR ws (R.tensor Q)).comp (Word.id _))).braids)
    (h₂ : ((Word.id _).comp ((Word.whiskerR wt (R.tensor Q)).comp (Word.id _))).braids = y.braids)
    (h₁' : x.braids = ((Word.assocInv m R Q).comp ((Word.whiskerR (Word.whiskerR ws R) Q).comp (Word.assoc n R Q))).braids)
    (h₂' : ((Word.assocInv m R Q).comp ((Word.whiskerR (Word.whiskerR wt R) Q).comp (Word.assoc n R Q))).braids = y.braids) :
    rebrConj x y (ctxIso (Word.id _) (trW η (R.tensor Q)) (Word.id _)) h₁ h₂ =
      rebrConj x y (ctxIso (Word.assocInv m R Q) (trW (trW η R) Q) (Word.assoc n R Q)) h₁' h₂' := by
  symm
  rw [rebrConj_ctx' (trW (trW η R) Q) (Word.assocInv m R Q) ((Word.assoc n R Q).comp (Word.id _)) rfl (xL_tenZ_B_br_assoc_id n R Q),
    rebrConj_tr_tr_assoc η R Q (Word.assocInv m R Q) (Word.id _),
    rebrConj_ctx' (trW η (R.tensor Q)) (pre := (Word.assocInv m R Q).comp (Word.assoc m R Q)) (Word.id _) (Word.id _)
      (xL_tenZ_B_br_assocInv_assoc m R Q) rfl]

/-- **`U_P ⊗ (η ⊗ U_{R ⊗ Q})` in any braid-equal context is `U_P ⊗ ((η ⊗ U_R) ⊗ U_Q)`** between the whiskered associators (hom level). -/
theorem xL_tenZ_B_trtr_nest_hom' (P : Obj B) {a b : Obj B} (A : Word a (P.tensor (m.tensor (R.tensor Q))))
    (D : Word (P.tensor (n.tensor (R.tensor Q))) b) (p₁ : Word a (P.tensor (m.tensor (R.tensor Q))))
    (q₁ : Word (P.tensor (n.tensor (R.tensor Q))) b) (hp : p₁.braids = A.braids) (hq : q₁.braids = D.braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((Word.whiskerL P (Word.whiskerR wt (R.tensor Q))).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (tlW P (trW η (R.tensor Q))) q₁).hom ≫ f =
      (rebr (p₁.comp ((Word.whiskerL P (Word.whiskerR ws (R.tensor Q))).comp q₁)) ((A.comp (Word.whiskerL P (Word.assocInv m R Q))).comp ((Word.whiskerL P (Word.whiskerR (Word.whiskerR ws R) Q)).comp ((Word.whiskerL P (Word.assoc n R Q)).comp D))) ((braids_ctx (Word.whiskerL P (Word.whiskerR ws (R.tensor Q))) hp hq).trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] : (A.comp ((Word.whiskerL P (Word.whiskerR ws (R.tensor Q))).comp D)).braids = ((A.comp (Word.whiskerL P (Word.assocInv m R Q))).comp ((Word.whiskerL P (Word.whiskerR (Word.whiskerR ws R) Q)).comp ((Word.whiskerL P (Word.assoc n R Q)).comp D))).braids))).hom ≫
      (ctxIso (A.comp (Word.whiskerL P (Word.assocInv m R Q))) (tlW P (trW (trW η R) Q)) ((Word.whiskerL P (Word.assoc n R Q)).comp D)).hom ≫
      (rebr ((A.comp (Word.whiskerL P (Word.assocInv m R Q))).comp ((Word.whiskerL P (Word.whiskerR (Word.whiskerR wt R) Q)).comp ((Word.whiskerL P (Word.assoc n R Q)).comp D))) (p₁.comp ((Word.whiskerL P (Word.whiskerR wt (R.tensor Q))).comp q₁)) ((by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] : ((A.comp (Word.whiskerL P (Word.assocInv m R Q))).comp ((Word.whiskerL P (Word.whiskerR (Word.whiskerR wt R) Q)).comp ((Word.whiskerL P (Word.assoc n R Q)).comp D))).braids = (A.comp ((Word.whiskerL P (Word.whiskerR wt (R.tensor Q))).comp D)).braids).trans (braids_ctx (Word.whiskerL P (Word.whiskerR wt (R.tensor Q))) hp hq).symm)).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (A.comp (Word.whiskerL P (Word.id _))) (tlW P (trW η (R.tensor Q))) q₁ ((Word.whiskerL P (Word.id _)).comp D)
      (hp.trans (by simp only [Word.braids, Word.braidsAux, List.append_nil]))
      (hq.trans (by simp only [Word.braids, Word.braidsAux, List.nil_append])),
    xL_tenZ_atom_hom (tlW P (trW η (R.tensor Q))) (A.comp (Word.whiskerL P (Word.id _))) ((Word.whiskerL P (Word.id _)).comp D)
      (tlW P (trW (trW η R) Q)) (A.comp (Word.whiskerL P (Word.assocInv m R Q))) ((Word.whiskerL P (Word.assoc n R Q)).comp D) _ _
      (rebrConj_lift_tlW P (trW η (R.tensor Q)) (Word.id _) (Word.id _) A D (trW (trW η R) Q) (Word.assocInv m R Q) (Word.assoc n R Q)
        (by simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append])
        (by simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append])
        (xL_tenZ_B_trtr_nest η R Q (id rfl) (id rfl) _ _) (id rfl) (id rfl) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))]
  simp only [Category.assoc, rebr_hom_trans_assoc]

/-- `(η ⊗ U_R) ⊗ U_Q` between the associators is `η ⊗ U_{R ⊗ Q}` in the empty context (`rebrConj_tr_tr_assoc`). -/
theorem xL_tenZ_B_trtr_flat {x y : Word (m.tensor (R.tensor Q)) (n.tensor (R.tensor Q))}
    (h₁ : x.braids = ((Word.assocInv m R Q).comp ((Word.whiskerR (Word.whiskerR ws R) Q).comp (Word.assoc n R Q))).braids)
    (h₂ : ((Word.assocInv m R Q).comp ((Word.whiskerR (Word.whiskerR wt R) Q).comp (Word.assoc n R Q))).braids = y.braids)
    (h₁' : x.braids = ((Word.id _).comp ((Word.whiskerR ws (R.tensor Q)).comp (Word.id _))).braids)
    (h₂' : ((Word.id _).comp ((Word.whiskerR wt (R.tensor Q)).comp (Word.id _))).braids = y.braids) :
    rebrConj x y (ctxIso (Word.assocInv m R Q) (trW (trW η R) Q) (Word.assoc n R Q)) h₁ h₂ =
      rebrConj x y (ctxIso (Word.id _) (trW η (R.tensor Q)) (Word.id _)) h₁' h₂' :=
  (xL_tenZ_B_trtr_nest η R Q h₁' h₂' h₁ h₂).symm

/-- **`U_P ⊗ ((η ⊗ U_R) ⊗ U_Q)` in any braid-equal context is `U_P ⊗ (η ⊗ U_{R ⊗ Q})`** (hom level), the context `(A, D)` read
at the associators. -/
theorem xL_tenZ_B_trtr_flat_hom' (P : Obj B) {a b : Obj B} (A : Word a (P.tensor (m.tensor (R.tensor Q))))
    (D : Word (P.tensor (n.tensor (R.tensor Q))) b) (p₁ : Word a (P.tensor ((m.tensor R).tensor Q)))
    (q₁ : Word (P.tensor ((n.tensor R).tensor Q)) b) (hp : p₁.braids = (A.comp (Word.whiskerL P (Word.assocInv m R Q))).braids)
    (hq : q₁.braids = ((Word.whiskerL P (Word.assoc n R Q)).comp D).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((Word.whiskerL P (Word.whiskerR (Word.whiskerR wt R) Q)).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (tlW P (trW (trW η R) Q)) q₁).hom ≫ f =
      (rebr (p₁.comp ((Word.whiskerL P (Word.whiskerR (Word.whiskerR ws R) Q)).comp q₁)) ((A.comp (Word.whiskerL P (Word.id (m.tensor (R.tensor Q))))).comp ((Word.whiskerL P (Word.whiskerR ws (R.tensor Q))).comp ((Word.whiskerL P (Word.id (n.tensor (R.tensor Q)))).comp D))) ((braids_ctx (Word.whiskerL P (Word.whiskerR (Word.whiskerR ws R) Q)) hp hq).trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] : ((A.comp (Word.whiskerL P (Word.assocInv m R Q))).comp ((Word.whiskerL P (Word.whiskerR (Word.whiskerR ws R) Q)).comp ((Word.whiskerL P (Word.assoc n R Q)).comp D))).braids = ((A.comp (Word.whiskerL P (Word.id (m.tensor (R.tensor Q))))).comp ((Word.whiskerL P (Word.whiskerR ws (R.tensor Q))).comp ((Word.whiskerL P (Word.id (n.tensor (R.tensor Q)))).comp D))).braids))).hom ≫
      (ctxIso (A.comp (Word.whiskerL P (Word.id _))) (tlW P (trW η (R.tensor Q))) ((Word.whiskerL P (Word.id _)).comp D)).hom ≫
      (rebr ((A.comp (Word.whiskerL P (Word.id (m.tensor (R.tensor Q))))).comp ((Word.whiskerL P (Word.whiskerR wt (R.tensor Q))).comp ((Word.whiskerL P (Word.id (n.tensor (R.tensor Q)))).comp D))) (p₁.comp ((Word.whiskerL P (Word.whiskerR (Word.whiskerR wt R) Q)).comp q₁)) ((by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] : ((A.comp (Word.whiskerL P (Word.id (m.tensor (R.tensor Q))))).comp ((Word.whiskerL P (Word.whiskerR wt (R.tensor Q))).comp ((Word.whiskerL P (Word.id (n.tensor (R.tensor Q)))).comp D))).braids = ((A.comp (Word.whiskerL P (Word.assocInv m R Q))).comp ((Word.whiskerL P (Word.whiskerR (Word.whiskerR wt R) Q)).comp ((Word.whiskerL P (Word.assoc n R Q)).comp D))).braids).trans (braids_ctx (Word.whiskerL P (Word.whiskerR (Word.whiskerR wt R) Q)) hp hq).symm)).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (A.comp (Word.whiskerL P (Word.assocInv m R Q))) (tlW P (trW (trW η R) Q)) q₁
      ((Word.whiskerL P (Word.assoc n R Q)).comp D) hp hq,
    xL_tenZ_atom_hom (tlW P (trW (trW η R) Q)) (A.comp (Word.whiskerL P (Word.assocInv m R Q))) ((Word.whiskerL P (Word.assoc n R Q)).comp D)
      (tlW P (trW η (R.tensor Q))) (A.comp (Word.whiskerL P (Word.id _))) ((Word.whiskerL P (Word.id _)).comp D) _ _
      (rebrConj_lift_tlW P (trW (trW η R) Q) (Word.assocInv m R Q) (Word.assoc n R Q) A D (trW η (R.tensor Q)) (Word.id _) (Word.id _)
        (by simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append])
        (by simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append])
        (xL_tenZ_B_trtr_flat η R Q (id rfl) (id rfl) _ _) (id rfl) (id rfl) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))]
  simp only [Category.assoc, rebr_hom_trans_assoc]

end TrTr

section TlTlTr

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
variable {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (P₁ P₂ R : Obj B)

/-- `U_{P₁} ⊗ (U_{P₂} ⊗ (η ⊗ U_R))` in the empty context is `(U_{P₁ ⊗ P₂} ⊗ η) ⊗ U_R` between the two associators
(`rebrConj_tl_tl_assoc`, `rebrConj_tl_tr_swap`, both read backwards). -/
theorem xL_tenZ_B_tltl_tr_nest {x y : Word (P₁.tensor (P₂.tensor (m.tensor R))) (P₁.tensor (P₂.tensor (n.tensor R)))}
    (h₁ : x.braids = ((Word.id _).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR ws R))).comp (Word.id _))).braids)
    (h₂ : ((Word.id _).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR wt R))).comp (Word.id _))).braids = y.braids)
    (h₁' : x.braids = (((Word.assocInv P₁ P₂ (m.tensor R)).comp (Word.assocInv (P₁.tensor P₂) m R)).comp
      ((Word.whiskerR (Word.whiskerL (P₁.tensor P₂) ws) R).comp ((Word.assoc (P₁.tensor P₂) n R).comp (Word.assoc P₁ P₂ (n.tensor R))))).braids)
    (h₂' : (((Word.assocInv P₁ P₂ (m.tensor R)).comp (Word.assocInv (P₁.tensor P₂) m R)).comp
      ((Word.whiskerR (Word.whiskerL (P₁.tensor P₂) wt) R).comp ((Word.assoc (P₁.tensor P₂) n R).comp (Word.assoc P₁ P₂ (n.tensor R))))).braids = y.braids) :
    rebrConj x y (ctxIso (Word.id _) (tlW P₁ (tlW P₂ (trW η R))) (Word.id _)) h₁ h₂ =
      rebrConj x y (ctxIso ((Word.assocInv P₁ P₂ (m.tensor R)).comp (Word.assocInv (P₁.tensor P₂) m R)) (trW (tlW (P₁.tensor P₂) η) R)
        ((Word.assoc (P₁.tensor P₂) n R).comp (Word.assoc P₁ P₂ (n.tensor R)))) h₁' h₂' := by
  symm
  rw [rebrConj_tl_tr_swap η (P₁.tensor P₂) R ((Word.assocInv P₁ P₂ (m.tensor R)).comp (Word.assocInv (P₁.tensor P₂) m R)) (Word.assoc P₁ P₂ (n.tensor R)),
    rebrConj_ctx' (tlW (P₁.tensor P₂) (trW η R)) (Word.assocInv P₁ P₂ (m.tensor R)) ((Word.assoc P₁ P₂ (n.tensor R)).comp (Word.id _))
      (xL_tenZ_B_br_tltl_pre P₁ P₂ m R) (xL_tenZ_B_br_assoc_id P₁ P₂ (n.tensor R)),
    rebrConj_tl_tl_assoc (trW η R) P₁ P₂ (Word.assocInv P₁ P₂ (m.tensor R)) (Word.id _),
    rebrConj_ctx' (tlW P₁ (tlW P₂ (trW η R))) (pre := (Word.assocInv P₁ P₂ (m.tensor R)).comp (Word.assoc P₁ P₂ (m.tensor R))) (Word.id _) (Word.id _)
      (xL_tenZ_B_br_assocInv_assoc P₁ P₂ (m.tensor R)) rfl]

/-- **`U_P ⊗ (U_{P₁} ⊗ (U_{P₂} ⊗ (η ⊗ U_R)))` in any braid-equal context is `U_P ⊗ ((U_{P₁ ⊗ P₂} ⊗ η) ⊗ U_R)`** between the whiskered
associators (hom level). -/
theorem xL_tenZ_B_tltl_tr_nest_hom' (P : Obj B) {a b : Obj B} (A : Word a (P.tensor (P₁.tensor (P₂.tensor (m.tensor R)))))
    (D : Word (P.tensor (P₁.tensor (P₂.tensor (n.tensor R)))) b) (p₁ : Word a (P.tensor (P₁.tensor (P₂.tensor (m.tensor R)))))
    (q₁ : Word (P.tensor (P₁.tensor (P₂.tensor (n.tensor R)))) b) (hp : p₁.braids = A.braids) (hq : q₁.braids = D.braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((Word.whiskerL P (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR wt R)))).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (tlW P (tlW P₁ (tlW P₂ (trW η R)))) q₁).hom ≫ f =
      (rebr (p₁.comp ((Word.whiskerL P (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR ws R)))).comp q₁)) ((A.comp (Word.whiskerL P ((Word.assocInv P₁ P₂ (m.tensor R)).comp (Word.assocInv (P₁.tensor P₂) m R)))).comp ((Word.whiskerL P (Word.whiskerR (Word.whiskerL (P₁.tensor P₂) ws) R)).comp ((Word.whiskerL P ((Word.assoc (P₁.tensor P₂) n R).comp (Word.assoc P₁ P₂ (n.tensor R)))).comp D))) ((braids_ctx (Word.whiskerL P (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR ws R)))) hp hq).trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] : (A.comp ((Word.whiskerL P (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR ws R)))).comp D)).braids = ((A.comp (Word.whiskerL P ((Word.assocInv P₁ P₂ (m.tensor R)).comp (Word.assocInv (P₁.tensor P₂) m R)))).comp ((Word.whiskerL P (Word.whiskerR (Word.whiskerL (P₁.tensor P₂) ws) R)).comp ((Word.whiskerL P ((Word.assoc (P₁.tensor P₂) n R).comp (Word.assoc P₁ P₂ (n.tensor R)))).comp D))).braids))).hom ≫
      (ctxIso (A.comp (Word.whiskerL P ((Word.assocInv P₁ P₂ (m.tensor R)).comp (Word.assocInv (P₁.tensor P₂) m R))))
        (tlW P (trW (tlW (P₁.tensor P₂) η) R))
        ((Word.whiskerL P ((Word.assoc (P₁.tensor P₂) n R).comp (Word.assoc P₁ P₂ (n.tensor R)))).comp D)).hom ≫
      (rebr ((A.comp (Word.whiskerL P ((Word.assocInv P₁ P₂ (m.tensor R)).comp (Word.assocInv (P₁.tensor P₂) m R)))).comp ((Word.whiskerL P (Word.whiskerR (Word.whiskerL (P₁.tensor P₂) wt) R)).comp ((Word.whiskerL P ((Word.assoc (P₁.tensor P₂) n R).comp (Word.assoc P₁ P₂ (n.tensor R)))).comp D))) (p₁.comp ((Word.whiskerL P (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR wt R)))).comp q₁)) ((by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] : ((A.comp (Word.whiskerL P ((Word.assocInv P₁ P₂ (m.tensor R)).comp (Word.assocInv (P₁.tensor P₂) m R)))).comp ((Word.whiskerL P (Word.whiskerR (Word.whiskerL (P₁.tensor P₂) wt) R)).comp ((Word.whiskerL P ((Word.assoc (P₁.tensor P₂) n R).comp (Word.assoc P₁ P₂ (n.tensor R)))).comp D))).braids = (A.comp ((Word.whiskerL P (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR wt R)))).comp D)).braids).trans (braids_ctx (Word.whiskerL P (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR wt R)))) hp hq).symm)).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (A.comp (Word.whiskerL P (Word.id _))) (tlW P (tlW P₁ (tlW P₂ (trW η R)))) q₁ ((Word.whiskerL P (Word.id _)).comp D)
      (hp.trans (by simp only [Word.braids, Word.braidsAux, List.append_nil]))
      (hq.trans (by simp only [Word.braids, Word.braidsAux, List.nil_append])),
    xL_tenZ_atom_hom (tlW P (tlW P₁ (tlW P₂ (trW η R)))) (A.comp (Word.whiskerL P (Word.id _))) ((Word.whiskerL P (Word.id _)).comp D)
      (tlW P (trW (tlW (P₁.tensor P₂) η) R))
      (A.comp (Word.whiskerL P ((Word.assocInv P₁ P₂ (m.tensor R)).comp (Word.assocInv (P₁.tensor P₂) m R))))
      ((Word.whiskerL P ((Word.assoc (P₁.tensor P₂) n R).comp (Word.assoc P₁ P₂ (n.tensor R)))).comp D) _ _
      (rebrConj_lift_tlW P (tlW P₁ (tlW P₂ (trW η R))) (Word.id _) (Word.id _) A D (trW (tlW (P₁.tensor P₂) η) R)
        ((Word.assocInv P₁ P₂ (m.tensor R)).comp (Word.assocInv (P₁.tensor P₂) m R))
        ((Word.assoc (P₁.tensor P₂) n R).comp (Word.assoc P₁ P₂ (n.tensor R)))
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.append_nil, List.nil_append])
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.append_nil, List.nil_append])
        (xL_tenZ_B_tltl_tr_nest η P₁ P₂ R (id rfl) (id rfl) _ _) (id rfl) (id rfl) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))]
  simp only [Category.assoc, rebr_hom_trans_assoc]

end TlTlTr

section IcRest

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {s s' t t' : Obj B} (u : Word s s') (v : Word t t')

/-- **`icW (Q ◁ u) v` in a context is `U_Q ⊗ icW u v`** in the context moved across the associators (`icW_rest_left`). -/
theorem xL_tenZ_B_icW_rest_left_ctx (Q : Obj B) {a b : Obj B} (pre : Word a ((Q.tensor s).tensor t)) (post : Word ((Q.tensor s').tensor t') b)
    {x y : Word a b} (h₁ : x.braids = (pre.comp ((icTgt (Word.whiskerL Q u) v).comp post)).braids)
    (h₂ : (pre.comp ((icSrc (Word.whiskerL Q u) v).comp post)).braids = y.braids)
    (h₁' : x.braids = ((pre.comp (Word.assoc Q s t)).comp ((Word.whiskerL Q (icTgt u v)).comp ((Word.assocInv Q s' t').comp post))).braids)
    (h₂' : ((pre.comp (Word.assoc Q s t)).comp ((Word.whiskerL Q (icSrc u v)).comp ((Word.assocInv Q s' t').comp post))).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW (Word.whiskerL Q u) v) post) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.assoc Q s t)) (tlW Q (icW u v)) ((Word.assocInv Q s' t').comp post)) h₁' h₂' := by
  rw [icW_rest_left Q u v (xcK1bIC_br_rl₁ Q u v) (xcK1bIC_br_rl₂ Q u v), ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

/-- `icW u (v ▷ R)` in the empty context is `icW u v ⊗ U_R` between the associators (`icW_rest_right`). -/
theorem xL_tenZ_B_icW_rest_right (R : Obj B) {x y : Word (s.tensor (t.tensor R)) (s'.tensor (t'.tensor R))}
    (h₁ : x.braids = ((Word.id _).comp ((icTgt u (Word.whiskerR v R)).comp (Word.id _))).braids)
    (h₂ : ((Word.id _).comp ((icSrc u (Word.whiskerR v R)).comp (Word.id _))).braids = y.braids)
    (h₁' : x.braids = ((Word.assocInv s t R).comp ((Word.whiskerR (icTgt u v) R).comp (Word.assoc s' t' R))).braids)
    (h₂' : ((Word.assocInv s t R).comp ((Word.whiskerR (icSrc u v) R).comp (Word.assoc s' t' R))).braids = y.braids) :
    rebrConj x y (ctxIso (Word.id _) (icW u (Word.whiskerR v R)) (Word.id _)) h₁ h₂ =
      rebrConj x y (ctxIso (Word.assocInv s t R) (trW (icW u v) R) (Word.assoc s' t' R)) h₁' h₂' := by
  rw [icW_rest_right u v R (xcK1bIC_br_rr₁ u v R) (xcK1bIC_br_rr₂ u v R), ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest,
    rebrConj_ctx' (trW (icW u v) R) (pre := (Word.id _).comp (Word.assocInv s t R)) (Word.assocInv s t R) (Word.assoc s' t' R)
      (xL_tenZ_B_br_id_comp (Word.assocInv s t R)) (xL_tenZ_B_br_comp_id (Word.assoc s' t' R))]

/-- **`U_P ⊗ icW u (v ▷ R)` in any braid-equal context is `U_P ⊗ (icW u v ⊗ U_R)`** between the whiskered associators (hom level). -/
theorem xL_tenZ_B_icW_rest_right_hom' (P R : Obj B) {a b : Obj B} (A : Word a (P.tensor (s.tensor (t.tensor R))))
    (D : Word (P.tensor (s'.tensor (t'.tensor R))) b) (p₁ : Word a (P.tensor (s.tensor (t.tensor R))))
    (q₁ : Word (P.tensor (s'.tensor (t'.tensor R))) b) (hp : p₁.braids = A.braids) (hq : q₁.braids = D.braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((Word.whiskerL P (icSrc u (Word.whiskerR v R))).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (tlW P (icW u (Word.whiskerR v R))) q₁).hom ≫ f =
      (rebr (p₁.comp ((Word.whiskerL P (icTgt u (Word.whiskerR v R))).comp q₁)) ((A.comp (Word.whiskerL P (Word.assocInv s t R))).comp ((Word.whiskerL P (Word.whiskerR (icTgt u v) R)).comp ((Word.whiskerL P (Word.assoc s' t' R)).comp D))) ((braids_ctx (Word.whiskerL P (icTgt u (Word.whiskerR v R))) hp hq).trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] : (A.comp ((Word.whiskerL P (icTgt u (Word.whiskerR v R))).comp D)).braids = ((A.comp (Word.whiskerL P (Word.assocInv s t R))).comp ((Word.whiskerL P (Word.whiskerR (icTgt u v) R)).comp ((Word.whiskerL P (Word.assoc s' t' R)).comp D))).braids))).hom ≫
      (ctxIso (A.comp (Word.whiskerL P (Word.assocInv s t R))) (tlW P (trW (icW u v) R)) ((Word.whiskerL P (Word.assoc s' t' R)).comp D)).hom ≫
      (rebr ((A.comp (Word.whiskerL P (Word.assocInv s t R))).comp ((Word.whiskerL P (Word.whiskerR (icSrc u v) R)).comp ((Word.whiskerL P (Word.assoc s' t' R)).comp D))) (p₁.comp ((Word.whiskerL P (icSrc u (Word.whiskerR v R))).comp q₁)) ((by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] : ((A.comp (Word.whiskerL P (Word.assocInv s t R))).comp ((Word.whiskerL P (Word.whiskerR (icSrc u v) R)).comp ((Word.whiskerL P (Word.assoc s' t' R)).comp D))).braids = (A.comp ((Word.whiskerL P (icSrc u (Word.whiskerR v R))).comp D)).braids).trans (braids_ctx (Word.whiskerL P (icSrc u (Word.whiskerR v R))) hp hq).symm)).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (A.comp (Word.whiskerL P (Word.id _))) (tlW P (icW u (Word.whiskerR v R))) q₁ ((Word.whiskerL P (Word.id _)).comp D)
      (hp.trans (by simp only [Word.braids, Word.braidsAux, List.append_nil]))
      (hq.trans (by simp only [Word.braids, Word.braidsAux, List.nil_append])),
    xL_tenZ_atom_hom (tlW P (icW u (Word.whiskerR v R))) (A.comp (Word.whiskerL P (Word.id _))) ((Word.whiskerL P (Word.id _)).comp D)
      (tlW P (trW (icW u v) R)) (A.comp (Word.whiskerL P (Word.assocInv s t R))) ((Word.whiskerL P (Word.assoc s' t' R)).comp D) _ _
      (rebrConj_lift_tlW P (icW u (Word.whiskerR v R)) (Word.id _) (Word.id _) A D (trW (icW u v) R) (Word.assocInv s t R) (Word.assoc s' t' R)
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.append_nil, List.nil_append])
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.append_nil, List.nil_append])
        (xL_tenZ_B_icW_rest_right u v R (id rfl) (id rfl) _ _) (id rfl) (id rfl) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))]
  simp only [Category.assoc, rebr_hom_trans_assoc]

end IcRest

end TwoDualizableData

end Cattrace
