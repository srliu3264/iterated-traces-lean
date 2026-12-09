import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlideStrandNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen

/-!
# XiCoreL_LadderB2, tools: the rungs of a transport ladder (G1 worker D for G3's af404)

A template chain of `rebrConj` factors transported along a 1-cell `f` on the hole: each factor is a rung (`xL_ladderB2_factor`:
the bookkeeping cells by `rebr_transport`, the atom in context by its (a)-layer square), the rungs paste (`xL_ladderB2_trans`), and
the interchange atoms `icW'` have the EV square `xL_ladderB2_ev` (`⊗` applied to the unit laws of `compNat` in `B × B`).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The interchange is a modification between the two transports (the EV square)**: for the carries `n` along the left block
and `m` along the right block, `(U ⊗ m) ; (n ⊗ U)` and `(n ⊗ U) ; (U ⊗ m)` are related by `blockInterchange` (`⊗` applied to the
unit laws of `compNat` in `B × B`). -/
theorem xL_ladderB2_ev {P Q R S : B} {x : P ⟶ Q} {s : Q ⟶ R} {s₀ : P ⟶ S} {y : S ⟶ R} (n : x ≫ s ≅ s₀ ≫ y)
    {P' Q' R' S' : B} {x₂ : P' ⟶ Q'} {s₂ : Q' ⟶ R'} {s₂₀ : P' ⟶ S'} {y₂ : S' ⟶ R'} (m : x₂ ≫ s₂ ≅ s₂₀ ≫ y₂) :
    IsModif (compNat (whiskerNatLeft x m) (whiskerNatRight n y₂)) (compNat (whiskerNatRight n x₂) (whiskerNatLeft y m))
      (blockInterchange s s₂).hom (blockInterchange s₀ s₂₀).hom := by
  rw [whiskerNatLeft_eq_postNat, whiskerNatLeft_eq_postNat, whiskerNatRight_eq_postNat, whiskerNatRight_eq_postNat,
    blockInterchange_eq_postNat, blockInterchange_eq_postNat]
  refine IsModif.postNatSq (tensorFun B) ?_
  unfold IsModif
  exact Prod.ext ((IsModif.leftUnitor n).comp (IsModif.rightUnitor_inv n))
    ((IsModif.rightUnitor m).comp (IsModif.leftUnitor_inv m))

omit [SymmetricMonoidalBicategory B] in
/-- The `hom`s of a composite `a ≪≫ b` of modifications form a modification. -/
theorem xL_ladderB2_trans {P Q R S : B} {x : P ⟶ Q} {y : S ⟶ R} {s s' s'' : Q ⟶ R} {t t' t'' : P ⟶ S}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {n'' : x ≫ s'' ≅ t'' ≫ y} {a : s ≅ s'} {a' : t ≅ t'} {b : s' ≅ s''} {b' : t' ≅ t''}
    (h₁ : IsModif n n' a.hom a'.hom) (h₂ : IsModif n' n'' b.hom b'.hom) :
    IsModif n n'' (a ≪≫ b).hom (a' ≪≫ b').hom :=
  IsModif.comp h₁ h₂

/-- **A `rebrConj` factor of a template chain is a rung of the ladder**: the bookkeeping cells by `rebr_transport`, the atom in
its context by the given square `hcore` (the (a)-layer square at the hole), pasted with the transports of the context. -/
theorem xL_ladderB2_factor {X X' : B} (f : X ⟶ X') {a b m n : Obj (Option B)} (W C : Word a b) (pre : Word a m)
    (ws wt : Word m n) (post : Word n b) (ηX : (ws.fill X).eval ≅ (wt.fill X).eval) (ηX' : (ws.fill X').eval ≅ (wt.fill X').eval)
    (hcore : IsModif (Word.transport f ws) (Word.transport f wt) ηX'.hom ηX.hom)
    (h₁ : (W.fill X).braids = ((pre.fill X).comp ((ws.fill X).comp (post.fill X))).braids)
    (h₂ : ((pre.fill X).comp ((wt.fill X).comp (post.fill X))).braids = (C.fill X).braids)
    (h₁' : (W.fill X').braids = ((pre.fill X').comp ((ws.fill X').comp (post.fill X'))).braids)
    (h₂' : ((pre.fill X').comp ((wt.fill X').comp (post.fill X'))).braids = (C.fill X').braids) :
    IsModif (Word.transport f W) (Word.transport f C)
      (rebrConj (W.fill X') (C.fill X') (ctxIso (pre.fill X') ηX' (post.fill X')) h₁' h₂').hom
      (rebrConj (W.fill X) (C.fill X) (ctxIso (pre.fill X) ηX (post.fill X)) h₁ h₂).hom :=
  IsModif.comp (rebr_transport f W (pre.comp (ws.comp post)) h₁ h₁')
    (IsModif.comp (IsModif.whiskerLeft (Word.transport f pre) (IsModif.whiskerRight hcore (Word.transport f post)))
      (rebr_transport f (pre.comp (wt.comp post)) C h₂ h₂'))

end TwoDualizableData
end Cattrace
