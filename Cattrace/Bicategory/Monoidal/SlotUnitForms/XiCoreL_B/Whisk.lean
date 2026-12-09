import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_B.Lift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssocStacked
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiShuffles

/-!
# XiCoreL_B, stage 2: the two whiskered laws (G1 worker D for G3's af404)

Corollaries of `xcLB_lift_tlW`/`xcLB_lift_trW` (XiCoreL_B/Lift.lean):
* `xcLB_nest_whisk`: `(U_{P₁} ⊗ (U_{P₂} ⊗ (η ⊗ U_R))) ⊗ U_T` is `U_{P₁} ⊗ (U_{P₂} ⊗ (η ⊗ U_{R ⊗ T}))` across the bracketing
  (the stacked-whisker rules (C7), (C8) of `MergeAssocStacked` under the two left whiskers);
* `xcLB_nuSymm_whisk`: the symmetry `nu_symm_rebrConj` under `tlW P₁ (tlW P₂ (trW _ R))`.
Both are stated as `rebrConj` identities in any context, for `rw`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Nest
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
variable (P₁ P₂ R T : Obj B)

/-- The bracketing `(P₁ ⊗ (P₂ ⊗ (m ⊗ R))) ⊗ T ⟶ P₁ ⊗ (P₂ ⊗ (m ⊗ (R ⊗ T)))`, associators only. -/
abbrev xcLB_nestA (m : Obj B) : Word ((P₁.tensor (P₂.tensor (m.tensor R))).tensor T) (P₁.tensor (P₂.tensor (m.tensor (R.tensor T)))) :=
  (Word.assoc P₁ (P₂.tensor (m.tensor R)) T).comp
    ((Word.whiskerL P₁ (Word.assoc P₂ (m.tensor R) T)).comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc m R T))))

/-- The inverse bracketing `P₁ ⊗ (P₂ ⊗ (m ⊗ (R ⊗ T))) ⟶ (P₁ ⊗ (P₂ ⊗ (m ⊗ R))) ⊗ T`. -/
abbrev xcLB_nestAInv (m : Obj B) : Word (P₁.tensor (P₂.tensor (m.tensor (R.tensor T)))) ((P₁.tensor (P₂.tensor (m.tensor R))).tensor T) :=
  (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assocInv m R T))).comp
    ((Word.whiskerL P₁ (Word.assocInv P₂ (m.tensor R) T)).comp (Word.assocInv P₁ (P₂.tensor (m.tensor R)) T))

variable {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval)

/-- **Nested whiskers across the bracketing**: `trW (tlW P₁ (tlW P₂ (trW η R))) T` in a context whose post starts with the
bracketing `xcLB_nestA` is `tlW P₁ (tlW P₂ (trW η (R ⊗ T)))` in the context moved across it ((C7), (C8) lifted). -/
theorem xcLB_nest_whisk {a b : Obj B} (A : Word a ((P₁.tensor (P₂.tensor (m.tensor R))).tensor T))
    (D : Word (P₁.tensor (P₂.tensor (n.tensor (R.tensor T)))) b) {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerR (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR ws R))) T).comp ((xcLB_nestA P₁ P₂ R T n).comp D))).braids)
    (h₂ : (A.comp ((Word.whiskerR (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR wt R))) T).comp ((xcLB_nestA P₁ P₂ R T n).comp D))).braids = y.braids)
    (h₁' : x.braids = ((A.comp (xcLB_nestA P₁ P₂ R T m)).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR ws (R.tensor T)))).comp D)).braids)
    (h₂' : ((A.comp (xcLB_nestA P₁ P₂ R T m)).comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR wt (R.tensor T)))).comp D)).braids = y.braids) :
    rebrConj x y (ctxIso A (trW (tlW P₁ (tlW P₂ (trW η R))) T) ((xcLB_nestA P₁ P₂ R T n).comp D)) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (xcLB_nestA P₁ P₂ R T m)) (tlW P₁ (tlW P₂ (trW η (R.tensor T)))) D) h₁' h₂' := by
  -- the post right-nested, for (C7) at the top
  rw [rebrConj_ctx' _ A ((Word.assoc P₁ (P₂.tensor (n.tensor R)) T).comp ((Word.whiskerL P₁ (Word.assoc P₂ (n.tensor R) T)).comp
      ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc n R T))).comp D))) rfl
      (by simp only [Word.braids, Word.braidsAux, List.append_assoc])]
  rw [rebrConj_tl_tr_swap]
  -- (C7) at `P₂`, lifted through `tlW P₁`
  rw [rebrConj_ctx' _ ((A.comp (Word.assoc P₁ (P₂.tensor (m.tensor R)) T)).comp (Word.whiskerL P₁ (Word.id ((P₂.tensor (m.tensor R)).tensor T))))
      ((Word.whiskerL P₁ ((Word.assoc P₂ (n.tensor R) T).comp (Word.id (P₂.tensor ((n.tensor R).tensor T))))).comp
        ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.assoc n R T))).comp D))
      (by simp only [Word.braids, Word.braidsAux, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, List.append_nil])]
  rw [xcLB_lift_tlW P₁ (trW (tlW P₂ (trW η R)) T) (Word.id ((P₂.tensor (m.tensor R)).tensor T))
      ((Word.assoc P₂ (n.tensor R) T).comp (Word.id (P₂.tensor ((n.tensor R).tensor T)))) _ _
      (tlW P₂ (trW (trW η R) T)) ((Word.id ((P₂.tensor (m.tensor R)).tensor T)).comp (Word.assoc P₂ (m.tensor R) T))
      (Word.id (P₂.tensor ((n.tensor R).tensor T))) _ _
      (rebrConj_tl_tr_swap (trW η R) P₂ T (Word.id ((P₂.tensor (m.tensor R)).tensor T)) (Word.id (P₂.tensor ((n.tensor R).tensor T))) (id rfl) (id rfl))]
  rotate_left
  · refine h₁.trans ?_; simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append]
  · refine Eq.trans ?_ h₂; simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append]
  -- (C8), lifted through `tlW P₂` and then through `tlW P₁`
  rw [rebrConj_ctx' _ (((A.comp (Word.assoc P₁ (P₂.tensor (m.tensor R)) T)).comp
        (Word.whiskerL P₁ ((Word.id ((P₂.tensor (m.tensor R)).tensor T)).comp (Word.assoc P₂ (m.tensor R) T)))).comp
        (Word.whiskerL P₁ ((Word.id (P₂.tensor ((m.tensor R).tensor T))).comp (Word.whiskerL P₂ (Word.id ((m.tensor R).tensor T))))))
      ((Word.whiskerL P₁ ((Word.whiskerL P₂ ((Word.assoc n R T).comp (Word.id (n.tensor (R.tensor T))))).comp
        (Word.id (P₂.tensor (n.tensor (R.tensor T)))))).comp D)
      (by simp only [Word.braids, Word.braidsAux, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append])]
  rw [xcLB_lift_tlW P₁ (tlW P₂ (trW (trW η R) T))
      ((Word.id (P₂.tensor ((m.tensor R).tensor T))).comp (Word.whiskerL P₂ (Word.id ((m.tensor R).tensor T))))
      ((Word.whiskerL P₂ ((Word.assoc n R T).comp (Word.id (n.tensor (R.tensor T))))).comp (Word.id (P₂.tensor (n.tensor (R.tensor T))))) _ _
      (tlW P₂ (trW η (R.tensor T)))
      ((Word.id (P₂.tensor ((m.tensor R).tensor T))).comp (Word.whiskerL P₂ ((Word.id ((m.tensor R).tensor T)).comp (Word.assoc m R T))))
      ((Word.whiskerL P₂ (Word.id (n.tensor (R.tensor T)))).comp (Word.id (P₂.tensor (n.tensor (R.tensor T))))) _ _
      (xcLB_lift_tlW P₂ (trW (trW η R) T) (Word.id ((m.tensor R).tensor T)) ((Word.assoc n R T).comp (Word.id (n.tensor (R.tensor T))))
        (Word.id (P₂.tensor ((m.tensor R).tensor T))) (Word.id (P₂.tensor (n.tensor (R.tensor T))))
        (trW η (R.tensor T)) ((Word.id ((m.tensor R).tensor T)).comp (Word.assoc m R T)) (Word.id (n.tensor (R.tensor T))) _ _
        (rebrConj_tr_tr_assoc η R T (Word.id ((m.tensor R).tensor T)) (Word.id (n.tensor (R.tensor T))) (id rfl) (id rfl))
        (id rfl) (id rfl)
        (by simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append])
        (by simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append]))]
  rotate_left
  · refine h₁.trans ?_; simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append]
  · refine Eq.trans ?_ h₂; simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append]
  -- the identities dropped
  rw [rebrConj_ctx' _ (A.comp (xcLB_nestA P₁ P₂ R T m)) D
      (by simp only [Word.braids, Word.braidsAux, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append])]

end Nest

section NuSymm
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable (P₁ P₂ X Y R : Obj B)

/-- The crossing `b_{X,Y}` under the whiskers of the kill. -/
abbrev xcLB_kappa : Word (P₁.tensor (P₂.tensor ((X.tensor Y).tensor R))) (P₁.tensor (P₂.tensor ((Y.tensor X).tensor R))) :=
  Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR (Word.braid X Y) R))

/-- **The symmetry under the whiskers**: `ν_{X,Y}` followed by the crossing `b_{X,Y}`, all under `U_{P₁} ⊗ (U_{P₂} ⊗ (_ ⊗ U_R))`,
is the crossing followed by `ν_{Y,X}` (`nu_symm_rebrConj` lifted). -/
theorem xcLB_nuSymm_whisk {a b : Obj B} (pre : Word a (P₁.tensor (P₂.tensor ((X.tensor Y).tensor R))))
    (post : Word (P₁.tensor (P₂.tensor ((Y.tensor X).tensor R))) b) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR ((Word.braid X Y).comp (Word.braid Y X)) R))).comp
      ((xcLB_kappa P₁ P₂ X Y R).comp post))).braids)
    (h₂ : (pre.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR (Word.id (X.tensor Y)) R))).comp
      ((xcLB_kappa P₁ P₂ X Y R).comp post))).braids = y.braids)
    (h₁' : x.braids = ((pre.comp (xcLB_kappa P₁ P₂ X Y R)).comp
      ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR ((Word.braid Y X).comp (Word.braid X Y)) R))).comp post)).braids)
    (h₂' : ((pre.comp (xcLB_kappa P₁ P₂ X Y R)).comp
      ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR (Word.id (Y.tensor X)) R))).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW P₁ (tlW P₂ (trW (nuW X Y) R))) ((xcLB_kappa P₁ P₂ X Y R).comp post)) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (xcLB_kappa P₁ P₂ X Y R)) (tlW P₁ (tlW P₂ (trW (nuW Y X) R))) post) h₁' h₂' := by
  rw [rebrConj_ctx' _ (pre.comp (Word.whiskerL P₁ ((Word.id (P₂.tensor ((X.tensor Y).tensor R))).comp
        (Word.whiskerL P₂ ((Word.id ((X.tensor Y).tensor R)).comp (Word.whiskerR (Word.id (X.tensor Y)) R))))))
      ((Word.whiskerL P₁ ((Word.whiskerL P₂ ((Word.whiskerR ((Word.braid X Y).comp (Word.id (Y.tensor X))) R).comp
        (Word.id ((Y.tensor X).tensor R)))).comp (Word.id (P₂.tensor ((Y.tensor X).tensor R))))).comp post)
      (by simp only [Word.braids, Word.braidsAux, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append])]
  rw [xcLB_lift_tlW P₁ (tlW P₂ (trW (nuW X Y) R))
      ((Word.id (P₂.tensor ((X.tensor Y).tensor R))).comp (Word.whiskerL P₂ ((Word.id ((X.tensor Y).tensor R)).comp (Word.whiskerR (Word.id (X.tensor Y)) R))))
      ((Word.whiskerL P₂ ((Word.whiskerR ((Word.braid X Y).comp (Word.id (Y.tensor X))) R).comp (Word.id ((Y.tensor X).tensor R)))).comp
        (Word.id (P₂.tensor ((Y.tensor X).tensor R)))) pre post
      (tlW P₂ (trW (nuW Y X) R))
      ((Word.id (P₂.tensor ((X.tensor Y).tensor R))).comp (Word.whiskerL P₂ ((Word.id ((X.tensor Y).tensor R)).comp
        (Word.whiskerR ((Word.id (X.tensor Y)).comp (Word.braid X Y)) R))))
      ((Word.whiskerL P₂ ((Word.whiskerR (Word.id (Y.tensor X)) R).comp (Word.id ((Y.tensor X).tensor R)))).comp
        (Word.id (P₂.tensor ((Y.tensor X).tensor R)))) _ _
      (xcLB_lift_tlW P₂ (trW (nuW X Y) R)
        ((Word.id ((X.tensor Y).tensor R)).comp (Word.whiskerR (Word.id (X.tensor Y)) R))
        ((Word.whiskerR ((Word.braid X Y).comp (Word.id (Y.tensor X))) R).comp (Word.id ((Y.tensor X).tensor R)))
        (Word.id (P₂.tensor ((X.tensor Y).tensor R))) (Word.id (P₂.tensor ((Y.tensor X).tensor R)))
        (trW (nuW Y X) R)
        ((Word.id ((X.tensor Y).tensor R)).comp (Word.whiskerR ((Word.id (X.tensor Y)).comp (Word.braid X Y)) R))
        ((Word.whiskerR (Word.id (Y.tensor X)) R).comp (Word.id ((Y.tensor X).tensor R))) _ _
        (xcLB_lift_trW R (nuW X Y) (Word.id (X.tensor Y)) ((Word.braid X Y).comp (Word.id (Y.tensor X)))
          (Word.id ((X.tensor Y).tensor R)) (Word.id ((Y.tensor X).tensor R))
          (nuW Y X) ((Word.id (X.tensor Y)).comp (Word.braid X Y)) (Word.id (Y.tensor X)) _ _
          (nu_symm_rebrConj X Y (Word.id (X.tensor Y)) (Word.id (Y.tensor X)) (id rfl) (id rfl)
            (braids_nsS X Y (Word.id (X.tensor Y)) (Word.id (Y.tensor X))).symm
            (braids_nsT X Y (Word.id (X.tensor Y)) (Word.id (Y.tensor X))).symm)
          (id rfl) (id rfl)
          (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.append_nil, List.nil_append])
          (by simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append]))
        (id rfl) (id rfl)
        (by simp only [Word.braids, Word.braidsAux, List.append_assoc, List.append_nil, List.nil_append])
        (by simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append]))]
  rotate_left
  · refine h₁.trans ?_; simp only [Word.braids, Word.braidsAux, List.append_assoc, List.append_nil, List.nil_append]
  · refine Eq.trans ?_ h₂; simp only [Word.braids, Word.braidsAux, List.append_assoc, List.append_nil, List.nil_append]
  rw [rebrConj_ctx' _ (pre.comp (xcLB_kappa P₁ P₂ X Y R)) post
      (by simp only [Word.braids, Word.braidsAux, List.nil_append])
      (by simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append])]

end NuSymm

end TwoDualizableData
end Cattrace
