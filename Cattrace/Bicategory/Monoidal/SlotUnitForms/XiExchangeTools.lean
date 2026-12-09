import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm

/-!
# Exchange of two transported atoms on disjoint segments, with free contexts (XiExchangeTools)

`rebrConj_exchange` (XiNormalForm) is the whisker exchange of two transported atoms, `η : u ≅ u'` on the earlier segment and
`θ : v ≅ v'` on the later one, with each atom in its canonical context (`exS1'`, `exT1`, `exM`, `exT2'`). The generated chains
(the Ξ-squares, the K2b/K4b slot links, the `XiCoreL_Reorder` parts) carry every atom in a context of its own, `pre_k ⊙ _ ⊙ post_k`,
equal to the canonical one only in its braids. The wrappers below align the contexts (`rebrConj_ctx'`) and exchange in one step,
in both directions and under a right-nested continuation `R`, with the braid proofs assembled from the given ones.

Provenance: generalizes `XiCoreK4bSlot`'s private `xcK4b_slot_h_exch_assoc` and `XiCoreK2bSlot`'s private `xcK2b_slot_exch`
(adec, G3), stated once and publicly for the Reorder provers (G2: ad64's (R)/(X) parts, aed0's AZ, a698's CD1).

* `rebrConj_exchange_free`: `θ` (later segment) first, then `η`, free contexts = `η` first (station `exT1`), then `θ`, canonical contexts;
* `rebrConj_exchange_free'`: `η` first, then `θ`, free contexts = `θ` first (station `exM`), then `η`, canonical contexts;
* `rebrConj_exchange_free_assoc`, `rebrConj_exchange_free'_assoc`: the same under a continuation `R`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] {a m n m' n' b : Obj B} (pre : Word a m)
  {u u' : Word m n} (η : u.eval ≅ u'.eval) (mid : Word n m') {v v' : Word m' n'} (θ : v.eval ≅ v'.eval) (post : Word n' b)

/-- **Exchange of two atoms on disjoint segments, free contexts**: the atom `θ` on the later segment `v` applied first and `η` on
the earlier segment `u` second, each in a context with the braids of the canonical one (`hp₁ hq₁ hp₂ hq₂`), is `η` first (station
`exT1`), then `θ`, in the canonical contexts (`rebrConj_ctx'`, then `rebrConj_exchange` right to left). -/
theorem rebrConj_exchange_free (pre₁ : Word a m') (post₁ : Word n' b) (pre₂ : Word a m) (post₂ : Word n b)
    (hp₁ : pre₁.braids = (pre.comp (u.comp mid)).braids) (hq₁ : post₁.braids = post.braids)
    (hp₂ : pre₂.braids = pre.braids) (hq₂ : post₂.braids = (mid.comp (v'.comp post)).braids)
    {A M C : Word a b} (h₁ : A.braids = (pre₁.comp (v.comp post₁)).braids) (h₂ : (pre₁.comp (v'.comp post₁)).braids = M.braids)
    (h₃ : M.braids = (pre₂.comp (u.comp post₂)).braids) (h₄ : (pre₂.comp (u'.comp post₂)).braids = C.braids) :
    rebrConj A M (ctxIso pre₁ θ post₁) h₁ h₂ ≪≫ rebrConj M C (ctxIso pre₂ η post₂) h₃ h₄ =
      rebrConj A (exT1 pre u' mid v post) (ctxIso pre η (mid.comp (v.comp post)))
          ((h₁.trans (braids_ctx v hp₁ hq₁)).trans (braids_exW0_S1' pre u mid v post).symm) (id rfl) ≪≫
        rebrConj (exT1 pre u' mid v post) C (ctxIso (pre.comp (u'.comp mid)) θ post) (braids_exT1_S2 pre u' mid v post)
          ((braids_exT2'_Wn pre u' mid v' post).symm.trans ((braids_ctx u' hp₂ hq₂).symm.trans h₄)) := by
  rw [rebrConj_ctx' θ (pre.comp (u.comp mid)) post hp₁ hq₁, rebrConj_ctx' η pre (mid.comp (v'.comp post)) hp₂ hq₂]
  exact (rebrConj_exchange pre η mid θ post (h₁.trans (braids_ctx v hp₁ hq₁)) ((braids_ctx v' hp₁ hq₁).symm.trans h₂)
    (h₃.trans (braids_ctx u hp₂ hq₂)) ((braids_ctx u' hp₂ hq₂).symm.trans h₄)).symm

/-- `rebrConj_exchange_free` under a right-nested continuation `R`. -/
theorem rebrConj_exchange_free_assoc (pre₁ : Word a m') (post₁ : Word n' b) (pre₂ : Word a m) (post₂ : Word n b)
    (hp₁ : pre₁.braids = (pre.comp (u.comp mid)).braids) (hq₁ : post₁.braids = post.braids)
    (hp₂ : pre₂.braids = pre.braids) (hq₂ : post₂.braids = (mid.comp (v'.comp post)).braids)
    {A M C : Word a b} (h₁ : A.braids = (pre₁.comp (v.comp post₁)).braids) (h₂ : (pre₁.comp (v'.comp post₁)).braids = M.braids)
    (h₃ : M.braids = (pre₂.comp (u.comp post₂)).braids) (h₄ : (pre₂.comp (u'.comp post₂)).braids = C.braids)
    {Zc : a.eval ⟶ b.eval} (R : C.eval ≅ Zc) :
    rebrConj A M (ctxIso pre₁ θ post₁) h₁ h₂ ≪≫ (rebrConj M C (ctxIso pre₂ η post₂) h₃ h₄ ≪≫ R) =
      rebrConj A (exT1 pre u' mid v post) (ctxIso pre η (mid.comp (v.comp post)))
          ((h₁.trans (braids_ctx v hp₁ hq₁)).trans (braids_exW0_S1' pre u mid v post).symm) (id rfl) ≪≫
        (rebrConj (exT1 pre u' mid v post) C (ctxIso (pre.comp (u'.comp mid)) θ post) (braids_exT1_S2 pre u' mid v post)
          ((braids_exT2'_Wn pre u' mid v' post).symm.trans ((braids_ctx u' hp₂ hq₂).symm.trans h₄)) ≪≫ R) := by
  rw [← Iso.trans_assoc, rebrConj_exchange_free pre η mid θ post pre₁ post₁ pre₂ post₂ hp₁ hq₁ hp₂ hq₂ h₁ h₂ h₃ h₄,
    Iso.trans_assoc]

/-- **Exchange of two atoms on disjoint segments, free contexts, the other direction**: the atom `η` on the earlier segment `u`
applied first and `θ` on the later segment `v` second, each in a context with the braids of the canonical one, is `θ` first (station
`exM`), then `η`, in the canonical contexts (`rebrConj_ctx'`, the stations `rebrConj_trans_rebrConj_mid`, then `rebrConj_exchange`). -/
theorem rebrConj_exchange_free' (pre₁ : Word a m) (post₁ : Word n b) (pre₂ : Word a m') (post₂ : Word n' b)
    (hp₁ : pre₁.braids = pre.braids) (hq₁ : post₁.braids = (mid.comp (v.comp post)).braids)
    (hp₂ : pre₂.braids = (pre.comp (u'.comp mid)).braids) (hq₂ : post₂.braids = post.braids)
    {A M C : Word a b} (h₁ : A.braids = (pre₁.comp (u.comp post₁)).braids) (h₂ : (pre₁.comp (u'.comp post₁)).braids = M.braids)
    (h₃ : M.braids = (pre₂.comp (v.comp post₂)).braids) (h₄ : (pre₂.comp (v'.comp post₂)).braids = C.braids) :
    rebrConj A M (ctxIso pre₁ η post₁) h₁ h₂ ≪≫ rebrConj M C (ctxIso pre₂ θ post₂) h₃ h₄ =
      rebrConj A (exM pre u mid v' post) (ctxIso (pre.comp (u.comp mid)) θ post)
          ((h₁.trans (braids_ctx u hp₁ hq₁)).trans (braids_exW0_S1' pre u mid v post)) (id rfl) ≪≫
        rebrConj (exM pre u mid v' post) C (ctxIso pre η (mid.comp (v'.comp post))) (braids_exM_S2' pre u mid v' post)
          ((braids_exT2'_Wn pre u' mid v' post).trans ((braids_ctx v' hp₂ hq₂).symm.trans h₄)) := by
  rw [rebrConj_ctx' η pre (mid.comp (v.comp post)) hp₁ hq₁, rebrConj_ctx' θ (pre.comp (u'.comp mid)) post hp₂ hq₂,
    rebrConj_trans_rebrConj_mid _ _ _ _ _ _ (id rfl : (exT1 pre u' mid v post).braids = (exT1 pre u' mid v post).braids)
      (braids_exT1_S2 pre u' mid v post)]
  exact rebrConj_exchange pre η mid θ post _ _ _ _

/-- `rebrConj_exchange_free'` under a right-nested continuation `R`. -/
theorem rebrConj_exchange_free'_assoc (pre₁ : Word a m) (post₁ : Word n b) (pre₂ : Word a m') (post₂ : Word n' b)
    (hp₁ : pre₁.braids = pre.braids) (hq₁ : post₁.braids = (mid.comp (v.comp post)).braids)
    (hp₂ : pre₂.braids = (pre.comp (u'.comp mid)).braids) (hq₂ : post₂.braids = post.braids)
    {A M C : Word a b} (h₁ : A.braids = (pre₁.comp (u.comp post₁)).braids) (h₂ : (pre₁.comp (u'.comp post₁)).braids = M.braids)
    (h₃ : M.braids = (pre₂.comp (v.comp post₂)).braids) (h₄ : (pre₂.comp (v'.comp post₂)).braids = C.braids)
    {Zc : a.eval ⟶ b.eval} (R : C.eval ≅ Zc) :
    rebrConj A M (ctxIso pre₁ η post₁) h₁ h₂ ≪≫ (rebrConj M C (ctxIso pre₂ θ post₂) h₃ h₄ ≪≫ R) =
      rebrConj A (exM pre u mid v' post) (ctxIso (pre.comp (u.comp mid)) θ post)
          ((h₁.trans (braids_ctx u hp₁ hq₁)).trans (braids_exW0_S1' pre u mid v post)) (id rfl) ≪≫
        (rebrConj (exM pre u mid v' post) C (ctxIso pre η (mid.comp (v'.comp post))) (braids_exM_S2' pre u mid v' post)
          ((braids_exT2'_Wn pre u' mid v' post).trans ((braids_ctx v' hp₂ hq₂).symm.trans h₄)) ≪≫ R) := by
  rw [← Iso.trans_assoc, rebrConj_exchange_free' pre η mid θ post pre₁ post₁ pre₂ post₂ hp₁ hq₁ hp₂ hq₂ h₁ h₂ h₃ h₄,
    Iso.trans_assoc]

end Cattrace.BraidedMonoidalBicategory
