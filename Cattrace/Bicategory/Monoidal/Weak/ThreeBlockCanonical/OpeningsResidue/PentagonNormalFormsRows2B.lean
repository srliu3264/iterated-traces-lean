import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows2

/-!
# Residue (O), region R3, part 2B: `chiSimp` and `rebracketPostA` with the `⊗ U_s` slot opened

Node `lem_three_block_openings_residue_pentagon_normal_forms` (G2 hand lv, 2026-11-17; su's open point on PentagonNormalFormsRows, for G1 LA's
R4a). `chiSimp_tensorRight_hom`: `chiSimp v r q p t` under `− ⊗ U_s` in normal form, its two pentagon cells as the pushed 2-cells
`pentShiftRightTensorRight` / `pentVar₁TensorRight` of PentagonNormalFormsRows2 (pentagonators as `tensorRightIso₃₂`), the other cells as
`(tensorFun B).map₂ (c ×ₘ 𝟙 (𝟙 s))` atoms; `rebracketPostA_hom_normal_outer`: the landed `rebracketPostA_hom_normal` with that slot opened. The
landed statements stay as they are. Method and the `tensorRight_map₂` warning: PentagonNormalFormsRows2's module docstring. Source: Campbell–Ponto,
Figure 6.14, line 1111.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section OuterRows

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`chiSimp v r q p t` under `− ⊗ U_s`**, normal form (the cell of `rebracketPostA` whose pentagonators R4a needs outside the slot): the
definition of `chiSimp` (ShadowThreeBlockRebracket) pushed through `tensorRight s` factor by factor — the tensorator `tensorRightComp₃`, the
naturality `assocNat (a•_{v,r,q}) U U` with `tensorIdRight` and the counit `ε^a_{v,(r⊗q)⊗p,t}` as `(tensorFun B).map₂ (c ×ₘ 𝟙 (𝟙 s))` atoms, and
its two pentagon cells as the pushed 2-cells `pentShiftRightTensorRight (v ⊗ r) q p t s` (`π_{v⊗r,q,p,t}` as `tensorRightIso₃₂ … .hom`) and
`pentVar₁TensorRight v (r ⊗ q) p t s` (`π⁻¹_{v,r⊗q,p,t}` as `tensorRightIso₃₂ … .inv`) under their whiskerings; every tensorator pair that
meets its inverse cancelled. Proof: the pipeline of `pentVar₁_tensorRight_hom` with `pentShiftRight_tensorRight_hom` / `pentVar₁_tensorRight_hom`
for the two sub-cells. -/
theorem chiSimp_tensorRight_hom (v r q p t s : B) :
    (tensorFun B).map₂ ((chiSimp v r q p t).hom ×ₘ 𝟙 (𝟙 s) :
      (assocInv v ((r ⊗ q) ⊗ p) t ≫ ((assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p) ⊗ₘ 𝟙 t) ≫ assoc (v ⊗ r) (q ⊗ p) t) ×ₘ 𝟙 s ⟶
      ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫ assocInv v (r ⊗ q) (p ⊗ t) ≫ (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t)) ×ₘ 𝟙 s) =
      (tensorRightComp (assocInv v ((r ⊗ q) ⊗ p) t)
      ((assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p ⊗ₘ 𝟙 t) ≫ assoc (v ⊗ r) (q ⊗ p) t)
      s).inv ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      (tensorRightComp (assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p ⊗ₘ 𝟙 t)
      (assoc (v ⊗ r) (q ⊗ p) t) s).inv ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      (tensorFun B).map₂
      ((tensorRightComp₃ (assocInv v (r ⊗ q) p) (assocInv v r q ⊗ₘ 𝟙 p) (assoc (v ⊗ r) q p) t).inv ×ₘ
      𝟙 (𝟙 s)) ▷
      (assoc (v ⊗ r) (q ⊗ p) t ⊗ₘ 𝟙 s) ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      (tensorRightComp (assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t)
      (((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) ≫ (assoc (v ⊗ r) q p ⊗ₘ 𝟙 t)) s).inv ▷
      (assoc (v ⊗ r) (q ⊗ p) t ⊗ₘ 𝟙 s) ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      (α_ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s)
      (((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) ≫ (assoc (v ⊗ r) q p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s)
      (assoc (v ⊗ r) (q ⊗ p) t ⊗ₘ 𝟙 s)).hom ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁
      (tensorRightComp ((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) (assoc (v ⊗ r) q p ⊗ₘ 𝟙 t) s).inv ▷
      (assoc (v ⊗ r) (q ⊗ p) t ⊗ₘ 𝟙 s) ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁
      (α_ (((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ((assoc (v ⊗ r) q p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s)
      (assoc (v ⊗ r) (q ⊗ p) t ⊗ₘ 𝟙 s)).hom ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁
      (((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁
      (tensorRightComp (assoc (v ⊗ r) q p ⊗ₘ 𝟙 t) (assoc (v ⊗ r) (q ⊗ p) t) s).hom ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁
      (((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ pentShiftRightTensorRight (v ⊗ r) q p t s ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁
      (((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁
      (tensorRightComp (assoc ((v ⊗ r) ⊗ q) p t)
      (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t)) s).inv ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁
      (α_ (((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) (assoc ((v ⊗ r) ⊗ q) p t ⊗ₘ 𝟙 s)
      (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s)).inv ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁
      (tensorRightComp ((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) (assoc ((v ⊗ r) ⊗ q) p t) s).hom ▷
      (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁
      (tensorFun B).map₂ ((assocNat (assocInv v r q) (𝟙 p) (𝟙 t)).hom ×ₘ 𝟙 (𝟙 s)) ▷
      (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁
      (tensorRightComp (assoc (v ⊗ r ⊗ q) p t) (assocInv v r q ⊗ₘ 𝟙 p ⊗ₘ 𝟙 t) s).inv ▷
      (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁
      (α_ (assoc (v ⊗ r ⊗ q) p t ⊗ₘ 𝟙 s) ((assocInv v r q ⊗ₘ 𝟙 p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s)
      (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s)).hom ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁
      (assoc (v ⊗ r ⊗ q) p t ⊗ₘ 𝟙 s) ◁
      (tensorFun B).map₂ ((tensorIdRight (assocInv v r q) p t).hom ×ₘ 𝟙 (𝟙 s)) ▷
      (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁
      (assoc (v ⊗ r ⊗ q) p t ⊗ₘ 𝟙 s) ◁
      (tensorRightComp (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t))
      (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t)) s).hom ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      (α_ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) (assoc (v ⊗ r ⊗ q) p t ⊗ₘ 𝟙 s)
      ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
      assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ
      𝟙 s)).inv ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      (tensorRightComp (assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) (assoc (v ⊗ r ⊗ q) p t)
      s).hom ▷
      ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
      assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ
      𝟙 s) ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      pentVar₁TensorRight v (r ⊗ q) p t s ▷
      ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
      assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ
      𝟙 s) ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      (tensorRightComp (assoc v ((r ⊗ q) ⊗ p) t)
      ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫ assocInv v (r ⊗ q) (p ⊗ t)) s).inv ▷
      ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
      assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ
      𝟙 s) ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      (α_ (assoc v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s)
      ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫ assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s)
      ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
      assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ
      𝟙 s)).hom ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      (assoc v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      (tensorRightComp (𝟙 v ⊗ₘ assoc (r ⊗ q) p t)
      (assocInv v (r ⊗ q) (p ⊗ t)) s).inv ▷
      ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
      assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ
      𝟙 s) ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      (assoc v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      (α_ ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ⊗ₘ 𝟙 s)
      (assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s)
      ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
      assoc (v ⊗ r) q (p ⊗ t) ≫
      (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ
      𝟙 s)).hom ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      (assoc v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ⊗ₘ 𝟙 s) ◁
      (tensorRightComp (assocInv v (r ⊗ q) (p ⊗ t))
      ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
      assoc (v ⊗ r) q (p ⊗ t) ≫
      (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t))
      s).hom ≫
      (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      (assoc v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁
      (tensorRightComp (𝟙 v ⊗ₘ assoc (r ⊗ q) p t)
      (assocInv v (r ⊗ q) (p ⊗ t) ≫
      (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
      assoc (v ⊗ r) q (p ⊗ t) ≫
      (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t))
      s).hom ≫
      (α_ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s)
      (assoc v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s)
      ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫
      assocInv v (r ⊗ q) (p ⊗ t) ≫
      (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
      assoc (v ⊗ r) q (p ⊗ t) ≫
      (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ
      𝟙 s)).inv ≫
      (tensorRightComp (assocInv v ((r ⊗ q) ⊗ p) t)
      (assoc v ((r ⊗ q) ⊗ p) t) s).hom ▷
      ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫
      assocInv v (r ⊗ q) (p ⊗ t) ≫
      (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
      assoc (v ⊗ r) q (p ⊗ t) ≫
      (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ
      𝟙 s) ≫
      (tensorFun B).map₂
      ((assocCounit v ((r ⊗ q) ⊗ p) t).hom ×ₘ 𝟙 (𝟙 s)) ▷
      ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫
      assocInv v (r ⊗ q) (p ⊗ t) ≫
      (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
      assoc (v ⊗ r) q (p ⊗ t) ≫
      (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ
      𝟙 s) ≫
      ((tensorFun B).mapId (v ⊗ ((r ⊗ q) ⊗ p) ⊗ t, s)).hom ▷
      ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫
      assocInv v (r ⊗ q) (p ⊗ t) ≫
      (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
      assoc (v ⊗ r) q (p ⊗ t) ≫
      (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ
      𝟙 s) ≫
      (λ_
      ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫
      assocInv v (r ⊗ q) (p ⊗ t) ≫
      (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
      assoc (v ⊗ r) q (p ⊗ t) ≫
      (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ
      𝟙 s)).hom := by
  simp only [chiSimp, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  conv_lhs => simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight]
  repeat rw [tensorRight_map₂_comp_slot]
  repeat (first
    | rw [tensorRight_map₂_whiskerLeft_weak] | rw [tensorRight_map₂_whiskerRight_weak]
    | rw [tensorRight_map₂_associator] | rw [tensorRight_map₂_associator_inv]
    | rw [tensorRight_map₂_leftUnitor])
  rw [pentShiftRight_tensorRight_hom, pentVar₁_tensorRight_hom]
  simp only [whisker_assoc, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc]
  conv_lhs => simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  conv_lhs => simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- **`rebracketPostA` in normal form, outer** (`rebracketPostA_hom_normal` with its `⊗ U_s` slot opened by `chiSimp_tensorRight_hom`): the
tensorator `tensorLeftComp` inverted, the naturality `assocNat φ U U` with `tensorIdRight`, `π⁻¹_{v⊗r,q⊗p,t,s}`, and in place of
`(tensorFun B).map₂ (chiSimp … ×ₘ 𝟙 (𝟙 s))` the pushed cell: `tensorRightComp₃`, then `chiSimp ⊗ U_s` in normal form with its two pentagon cells
`pentShiftRightTensorRight (v ⊗ r) q p t s`, `pentVar₁TensorRight v (r ⊗ q) p t s` (pentagonators as `tensorRightIso₃₂`), then the tensorators
`tensorRightComp` / `tensorRightComp₃` of the definition. -/
theorem rebracketPostA_hom_normal_outer (v r q p t s : B) :
    (rebracketPostA v r q p t s).hom =
      (tensorLeftComp v (assocInv (r ⊗ q) (p ⊗ t) s) (assocInv (r ⊗ q) p t ⊗ₘ 𝟙 s)).inv ▷ (assocInv v (((r ⊗ q) ⊗ p) ⊗ t) s ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ≫ assoc (v ⊗ (r ⊗ q) ⊗ p) t s ≫ (assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p ⊗ₘ 𝟙 (t ⊗ s)) ≫ assoc (v ⊗ r) (q ⊗ p) (t ⊗ s)) ⊗≫ (𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s) ◁ (𝟙 v ⊗ₘ assocInv (r ⊗ q) p t ⊗ₘ 𝟙 s) ◁ assocInv v (((r ⊗ q) ⊗ p) ⊗ t) s ◁ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (assoc (v ⊗ (r ⊗ q) ⊗ p) t s ◁ (tensorIdRight (assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p) t s).inv ≫ (assocNat (assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p) (𝟙 t) (𝟙 s)).inv) ▷ assoc (v ⊗ r) (q ⊗ p) (t ⊗ s) ⊗≫ (𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s) ◁ (𝟙 v ⊗ₘ assocInv (r ⊗ q) p t ⊗ₘ 𝟙 s) ◁ assocInv v (((r ⊗ q) ⊗ p) ⊗ t) s ◁ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ ((assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ (pentagonator (v ⊗ r) (q ⊗ p) t s).inv ⊗≫ (𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s) ◁ (𝟙 v ⊗ₘ assocInv (r ⊗ q) p t ⊗ₘ 𝟙 s) ◁ assocInv v (((r ⊗ q) ⊗ p) ⊗ t) s ◁ ((tensorRightComp₃ (assocInv v ((r ⊗ q) ⊗ p) t) (assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p ⊗ₘ 𝟙 t) (assoc (v ⊗ r) (q ⊗ p) t) s).hom ≫ ((tensorRightComp (assocInv v ((r ⊗ q) ⊗ p) t) ((assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p ⊗ₘ 𝟙 t) ≫ assoc (v ⊗ r) (q ⊗ p) t) s).inv ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (tensorRightComp (assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p ⊗ₘ 𝟙 t) (assoc (v ⊗ r) (q ⊗ p) t) s).inv ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (tensorFun B).map₂ ((tensorRightComp₃ (assocInv v (r ⊗ q) p) (assocInv v r q ⊗ₘ 𝟙 p) (assoc (v ⊗ r) q p) t).inv ×ₘ 𝟙 (𝟙 s)) ▷ (assoc (v ⊗ r) (q ⊗ p) t ⊗ₘ 𝟙 s) ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (tensorRightComp (assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) (((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) ≫ (assoc (v ⊗ r) q p ⊗ₘ 𝟙 t)) s).inv ▷ (assoc (v ⊗ r) (q ⊗ p) t ⊗ₘ 𝟙 s) ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (α_ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) (((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) ≫ (assoc (v ⊗ r) q p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) (assoc (v ⊗ r) (q ⊗ p) t ⊗ₘ 𝟙 s)).hom ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ (tensorRightComp ((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) (assoc (v ⊗ r) q p ⊗ₘ 𝟙 t) s).inv ▷ (assoc (v ⊗ r) (q ⊗ p) t ⊗ₘ 𝟙 s) ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ (α_ (((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ((assoc (v ⊗ r) q p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) (assoc (v ⊗ r) (q ⊗ p) t ⊗ₘ 𝟙 s)).hom ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ (((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ (tensorRightComp (assoc (v ⊗ r) q p ⊗ₘ 𝟙 t) (assoc (v ⊗ r) (q ⊗ p) t) s).hom ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ (((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ pentShiftRightTensorRight (v ⊗ r) q p t s ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ (((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ (tensorRightComp (assoc ((v ⊗ r) ⊗ q) p t) (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t)) s).inv ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ (α_ (((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) (assoc ((v ⊗ r) ⊗ q) p t ⊗ₘ 𝟙 s) (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s)).inv ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ (tensorRightComp ((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) (assoc ((v ⊗ r) ⊗ q) p t) s).hom ▷ (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ (tensorFun B).map₂ ((assocNat (assocInv v r q) (𝟙 p) (𝟙 t)).hom ×ₘ 𝟙 (𝟙 s)) ▷ (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ (tensorRightComp (assoc (v ⊗ r ⊗ q) p t) (assocInv v r q ⊗ₘ 𝟙 p ⊗ₘ 𝟙 t) s).inv ▷ (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ (α_ (assoc (v ⊗ r ⊗ q) p t ⊗ₘ 𝟙 s) ((assocInv v r q ⊗ₘ 𝟙 p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s)).hom ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ (assoc (v ⊗ r ⊗ q) p t ⊗ₘ 𝟙 s) ◁ (tensorFun B).map₂ ((tensorIdRight (assocInv v r q) p t).hom ×ₘ 𝟙 (𝟙 s)) ▷ (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) ◁ (assoc (v ⊗ r ⊗ q) p t ⊗ₘ 𝟙 s) ◁ (tensorRightComp (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t)) s).hom ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (α_ ((assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s) (assoc (v ⊗ r ⊗ q) p t ⊗ₘ 𝟙 s) ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s)).inv ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (tensorRightComp (assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t) (assoc (v ⊗ r ⊗ q) p t) s).hom ▷ ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ pentVar₁TensorRight v (r ⊗ q) p t s ▷ ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (tensorRightComp (assoc v ((r ⊗ q) ⊗ p) t) ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫ assocInv v (r ⊗ q) (p ⊗ t)) s).inv ▷ ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (α_ (assoc v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫ assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s) ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s)).hom ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (assoc v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (tensorRightComp (𝟙 v ⊗ₘ assoc (r ⊗ q) p t) (assocInv v (r ⊗ q) (p ⊗ t)) s).inv ▷ ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (assoc v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (α_ ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ⊗ₘ 𝟙 s) (assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s) ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s)).hom ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (assoc v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ⊗ₘ 𝟙 s) ◁ (tensorRightComp (assocInv v (r ⊗ q) (p ⊗ t)) ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t)) s).hom ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (assoc v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ◁ (tensorRightComp (𝟙 v ⊗ₘ assoc (r ⊗ q) p t) (assocInv v (r ⊗ q) (p ⊗ t) ≫ (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t)) s).hom ≫ (α_ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) (assoc v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫ assocInv v (r ⊗ q) (p ⊗ t) ≫ (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s)).inv ≫ (tensorRightComp (assocInv v ((r ⊗ q) ⊗ p) t) (assoc v ((r ⊗ q) ⊗ p) t) s).hom ▷ ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫ assocInv v (r ⊗ q) (p ⊗ t) ≫ (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ (tensorFun B).map₂ ((assocCounit v ((r ⊗ q) ⊗ p) t).hom ×ₘ 𝟙 (𝟙 s)) ▷ ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫ assocInv v (r ⊗ q) (p ⊗ t) ≫ (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ ((tensorFun B).mapId (v ⊗ ((r ⊗ q) ⊗ p) ⊗ t, s)).hom ▷ ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫ assocInv v (r ⊗ q) (p ⊗ t) ≫ (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ (λ_ ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫ assocInv v (r ⊗ q) (p ⊗ t) ≫ (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s)).hom) ≫ (tensorRightComp (𝟙 v ⊗ₘ assoc (r ⊗ q) p t) (assocInv v (r ⊗ q) (p ⊗ t) ≫ (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t)) s).inv ≫ ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ⊗ₘ 𝟙 s) ◁ ((tensorRightComp (assocInv v (r ⊗ q) (p ⊗ t)) ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t)) s).inv ≫ (assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s) ◁ (tensorRightComp₃ (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) (assoc (v ⊗ r) q (p ⊗ t)) (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) s).inv)) ▷ (assoc (v ⊗ r) ((q ⊗ p) ⊗ t) s ≫ (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s)) ⊗≫ 𝟙 ((𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s) ≫ (𝟙 v ⊗ₘ assocInv (r ⊗ q) p t ⊗ₘ 𝟙 s) ≫ assocInv v (((r ⊗ q) ⊗ p) ⊗ t) s ≫ ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ⊗ₘ 𝟙 s) ≫ (assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ⊗ₘ 𝟙 s) ≫ (assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ assoc (v ⊗ r) ((q ⊗ p) ⊗ t) s ≫ (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s)) := by
  rw [rebracketPostA_hom_normal, ← chiSimp_hom_normal, chiSimp_tensorRight_hom]

end OuterRows

end Cattrace.MonoidalBicategory
