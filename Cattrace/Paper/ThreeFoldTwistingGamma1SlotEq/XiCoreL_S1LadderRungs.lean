import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCarryTrHexS
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCarryTrHexR
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCarryTrSyl
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlideTailNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpNaturality
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif

/-! # `XiCoreL_S1LadderRungs`: the rungs of a transport ladder, generic in the hole-words

G2 worker a652, 2026-10-27 03:50Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1LadderRungs`. Helper module for the
(a)-layer TRANSPORT LADDERS of the left Ξ (af404's F2: `XiCoreL_LadderB1`, the s1 identity's `XiCoreL_S1Ladder`): a hole-template chain
(`XiCoreL_TmplB1_*`, `xcLS1_cellH`) is a composite of factors `rebrConj (A.fill H) (C.fill H) (ctxIso (pre.fill H) η_H (post.fill H)) h₁ h₂`
over hole-words (`Word (Option B)`, the hole `Obj.atom none` filled by `H : B`), whose atom `η_H` is one of `hexSVar₁W`, `hexRVar₁W`, `nuW`,
`icW'` (or its inverse) at filled objects, wrapped in the tensor whiskerings `tlW (P.fill H) ·`, `trW · (Q.fill H)`. A ladder along the 1-cell
`f : X ⟶ X'` on the hole is `IsModif (Word.transport f W₀) (Word.transport f Wₙ) (chain X').hom (chain X).hom`; it is the vertical pasting
(`IsModif.trans'`) of one rung per factor, and every rung is produced by the lemmas here from the landed modification laws:

* `xcLS1_ladder_rebr_isModif` — the bookkeeping `rebr` is a rung (`rebr_transport`, the accepted bookkeeping node
  `lem_3_fold_braid_compat_assoc_bookkeeping`: the only `sorry` reached by this module);
* `xcLS1_ladder_rung` — a `rebrConj` factor is a rung once its atom in context is (`rebrConj_hom`, two `rebr` rungs, `IsModif.trans'`);
* `xcLS1_ladder_hexS`, `xcLS1_ladder_hexR`, `xcLS1_ladder_syl` — the bare atom squares on hole-words (`hexSVar₁_isModif`, `hexRVar₁_isModif`,
  `syllepsis_isModif` at the 1-cells `Obj.hom f ·`; `xaTr_hexS`/`xaTr_hexR`/`xaTr_syl` are these in the context `pre`/`post`);
* `xcLS1_ladder_ic`, `xcLS1_ladder_icCtx` — **the interchange square**: `Word.transport` commutes with `icW' u v = blockInterchange u.eval v.eval`
  for ANY two hole-words `u`, `v` (one of them may contain the hole) — `blockInterchange_eq_postNat_idNat`, the product of the two unit
  squares `xcLS1_ladder_unitBefore (transport u)`, `xcLS1_ladder_unitAfter (transport v)` carried through `⊗` by `xcLS1_ladder_postNatProd`
  (`IsModif.postNatSq` with the product 1-cells written out, as `compNat_prod`); leaf-free. Serves the interchange factors of every ladder
  (`xL_ladderB1`'s B13–B16, the s1 chain's five `icW'` factors);
* `xcLS1_ladder_*_symm` — the atom squares read backwards (the merges `(hexSVar₁W …).symm` of the chains);
* `xcLS1_ladder_tlW`, `xcLS1_ladder_trW` — a rung lifts through the tensor whiskerings `tlW P`, `trW _ Q` (`Word.transport` of a whiskering is
  `⊗` of the product with the identity square, `IsModif.prod`, `IsModif.map₂`).

Recipe for a factor with atom `tlW P₁ (trW η Q)`: `xcLS1_ladder_rung f A C pre (ws := Word.whiskerL P₁ (Word.whiskerR ws₀ Q)) (wt := …) post
(IsModif.whiskerLeft (Word.transport f pre) (IsModif.whiskerRight (xcLS1_ladder_tlW f P₁ (xcLS1_ladder_trW f Q (xcLS1_ladder_hexS f X Y Z)))
(Word.transport f post))) h₁ h₂ h₁' h₂'`, with `h`s the factor's braids proofs instantiated at the two fillings (tested on the first rung of
`xL_ladderB1`: `lean/.sandbox/G2/G3handoff/xiL/ladder/test_rungB1.lean`). Axioms: standard, plus `sorryAx` through `rebr_transport` in
`xcLS1_ladder_rebr_isModif`/`xcLS1_ladder_rung` only. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The bookkeeping `rebr` between two hole-words is a modification along the transports (`rebr_transport` as `IsModif`). -/
theorem xcLS1_ladder_rebr_isModif {X X' : B} (f : X ⟶ X') {s t : Obj (Option B)} (w₁ w₂ : Word s t)
    (h : (w₁.fill X).braids = (w₂.fill X).braids) (h' : (w₁.fill X').braids = (w₂.fill X').braids) :
    IsModif (Word.transport f w₁) (Word.transport f w₂) (rebr (w₁.fill X') (w₂.fill X') h').hom
      (rebr (w₁.fill X) (w₂.fill X) h).hom :=
  rebr_transport f w₁ w₂ h h'

/-- **A `rebrConj` factor of a hole-template chain is a rung of the ladder** once its atom in context is: from the modification
axiom of `ctxIso (pre.fill ·) η (post.fill ·)` along the transports of the atom's words, the axiom of the factor
`rebrConj (A.fill ·) (C.fill ·) (ctxIso …) h₁ h₂` along the transports of the stations (`rebrConj_hom`, `rebr_transport`, `IsModif.trans'`). -/
theorem xcLS1_ladder_rung {X X' : B} (f : X ⟶ X') {s t m n : Obj (Option B)} (A C : Word s t) (pre : Word s m)
    {ws wt : Word m n} (post : Word n t)
    {ηX : (ws.fill X).eval ≅ (wt.fill X).eval} {ηX' : (ws.fill X').eval ≅ (wt.fill X').eval}
    (hη : IsModif (Word.transport f (pre.comp (ws.comp post))) (Word.transport f (pre.comp (wt.comp post)))
      (ctxIso (pre.fill X') ηX' (post.fill X')).hom (ctxIso (pre.fill X) ηX (post.fill X)).hom)
    (h₁ : (A.fill X).braids = ((pre.comp (ws.comp post)).fill X).braids)
    (h₂ : ((pre.comp (wt.comp post)).fill X).braids = (C.fill X).braids)
    (h₁' : (A.fill X').braids = ((pre.comp (ws.comp post)).fill X').braids)
    (h₂' : ((pre.comp (wt.comp post)).fill X').braids = (C.fill X').braids) :
    IsModif (Word.transport f A) (Word.transport f C)
      (rebrConj (A.fill X') (C.fill X') (ctxIso (pre.fill X') ηX' (post.fill X')) h₁' h₂').hom
      (rebrConj (A.fill X) (C.fill X) (ctxIso (pre.fill X) ηX (post.fill X)) h₁ h₂).hom := by
  exact IsModif.trans' (xcLS1_ladder_rebr_isModif f A (pre.comp (ws.comp post)) h₁ h₁')
    (IsModif.trans' hη (xcLS1_ladder_rebr_isModif f (pre.comp (wt.comp post)) C h₂ h₂'))

omit [SymmetricMonoidalBicategory B] in
/-- The identity square pasted BEFORE a square `n` is `n` pasted before the identity square, up to the unit squares (unitor
naturality). -/
theorem xcLS1_ladder_unitBefore {P Q R S : B} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} (n : x ≫ s ≅ t ≫ y) :
    IsModif (compNat (idNat x) n) (compNat n (idNat y)) (idNat s).symm.hom (idNat t).symm.hom := by
  unfold IsModif
  simp only [compNat_hom, idNat_hom, Iso.symm_hom, idNat_inv]
  bicategory

omit [SymmetricMonoidalBicategory B] in
/-- The identity square pasted AFTER a square `n` is `n` pasted after the identity square, up to the unit squares. -/
theorem xcLS1_ladder_unitAfter {P Q R S : B} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} (n : x ≫ s ≅ t ≫ y) :
    IsModif (compNat n (idNat y)) (compNat (idNat x) n) (idNat s).hom (idNat t).hom := by
  unfold IsModif
  simp only [compNat_hom, idNat_hom]
  bicategory

set_option maxHeartbeats 2000000 in
/-- `IsModif.postNatSq` for `⊗` on a product of two pastings, with the product 1-cells written out (the shape `compNat_prod` produces). -/
theorem xcLS1_ladder_postNatProd {P Q R R' S T T' U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} {s₁' : Q ⟶ R'} {s₂' : R' ⟶ S} {t₁' : P ⟶ T'} {y₁' : T' ⟶ R'} {t₂' : T' ⟶ U}
    {n₁ : x ≫ s₁ ≅ t₁ ≫ y₁} {n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y} {n₁' : x ≫ s₁' ≅ t₁' ≫ y₁'} {n₂' : y₁' ≫ s₂' ≅ t₂' ≫ y}
    {P₂ Q₂ R₂ R₂' S₂ T₂ T₂' U₂ : B} {x₂ : P₂ ⟶ Q₂} {s₁₂ : Q₂ ⟶ R₂} {s₂₂ : R₂ ⟶ S₂} {t₁₂ : P₂ ⟶ T₂} {y₁₂ : T₂ ⟶ R₂}
    {t₂₂ : T₂ ⟶ U₂} {y₂ : U₂ ⟶ S₂} {s₁₂' : Q₂ ⟶ R₂'} {s₂₂' : R₂' ⟶ S₂} {t₁₂' : P₂ ⟶ T₂'} {y₁₂' : T₂' ⟶ R₂'} {t₂₂' : T₂' ⟶ U₂}
    {m₁ : x₂ ≫ s₁₂ ≅ t₁₂ ≫ y₁₂} {m₂ : y₁₂ ≫ s₂₂ ≅ t₂₂ ≫ y₂} {m₁' : x₂ ≫ s₁₂' ≅ t₁₂' ≫ y₁₂'} {m₂' : y₁₂' ≫ s₂₂' ≅ t₂₂' ≫ y₂}
    {θa : s₁ ≫ s₂ ≅ s₁' ≫ s₂'} {θa' : t₁ ≫ t₂ ≅ t₁' ≫ t₂'} {θb : s₁₂ ≫ s₂₂ ≅ s₁₂' ≫ s₂₂'} {θb' : t₁₂ ≫ t₂₂ ≅ t₁₂' ≫ t₂₂'}
    (h : IsModif
      (compNat (x := x ×ₘ x₂) (s₁ := s₁ ×ₘ s₁₂) (s₂ := s₂ ×ₘ s₂₂) (t₁ := t₁ ×ₘ t₁₂) (y₁ := y₁ ×ₘ y₁₂) (t₂ := t₂ ×ₘ t₂₂)
        (y := y ×ₘ y₂) (Iso.prod n₁ m₁) (Iso.prod n₂ m₂))
      (compNat (x := x ×ₘ x₂) (s₁ := s₁' ×ₘ s₁₂') (s₂ := s₂' ×ₘ s₂₂') (t₁ := t₁' ×ₘ t₁₂') (y₁ := y₁' ×ₘ y₁₂') (t₂ := t₂' ×ₘ t₂₂')
        (y := y ×ₘ y₂) (Iso.prod n₁' m₁') (Iso.prod n₂' m₂'))
      (θa.hom ×ₘ θb.hom) (θa'.hom ×ₘ θb'.hom)) :
    IsModif
      (compNat (postNat (tensorFun B) (a := x ×ₘ x₂) (g' := s₁ ×ₘ s₁₂) (g := t₁ ×ₘ t₁₂) (b := y₁ ×ₘ y₁₂) (Iso.prod n₁ m₁))
        (postNat (tensorFun B) (a := y₁ ×ₘ y₁₂) (g' := s₂ ×ₘ s₂₂) (g := t₂ ×ₘ t₂₂) (b := y ×ₘ y₂) (Iso.prod n₂ m₂)))
      (compNat (postNat (tensorFun B) (a := x ×ₘ x₂) (g' := s₁' ×ₘ s₁₂') (g := t₁' ×ₘ t₁₂') (b := y₁' ×ₘ y₁₂') (Iso.prod n₁' m₁'))
        (postNat (tensorFun B) (a := y₁' ×ₘ y₁₂') (g' := s₂' ×ₘ s₂₂') (g := t₂' ×ₘ t₂₂') (b := y ×ₘ y₂) (Iso.prod n₂' m₂')))
      (postNat (tensorFun B) (a := s₁ ×ₘ s₁₂) (g' := s₂ ×ₘ s₂₂) (g := s₁' ×ₘ s₁₂') (b := s₂' ×ₘ s₂₂') (Iso.prod θa θb)).hom
      (postNat (tensorFun B) (a := t₁ ×ₘ t₁₂) (g' := t₂ ×ₘ t₂₂) (g := t₁' ×ₘ t₁₂') (b := t₂' ×ₘ t₂₂') (Iso.prod θa' θb')).hom :=
  IsModif.postNatSq (tensorFun B) (x := x ×ₘ x₂) (s₁ := s₁ ×ₘ s₁₂) (s₂ := s₂ ×ₘ s₂₂) (t₁ := t₁ ×ₘ t₁₂) (y₁ := y₁ ×ₘ y₁₂)
    (t₂ := t₂ ×ₘ t₂₂) (y := y ×ₘ y₂) (s₁' := s₁' ×ₘ s₁₂') (s₂' := s₂' ×ₘ s₂₂') (t₁' := t₁' ×ₘ t₁₂') (y₁' := y₁' ×ₘ y₁₂')
    (t₂' := t₂' ×ₘ t₂₂') (n₁ := Iso.prod n₁ m₁) (n₂ := Iso.prod n₂ m₂) (n₁' := Iso.prod n₁' m₁') (n₂' := Iso.prod n₂' m₂')
    (θ := Iso.prod θa θb) (θ' := Iso.prod θa' θb') h

/-- **`Word.transport` commutes with the interchange of two blocks on disjoint strands** (the EV square of the ladder, generic in the
two hole-words `u`, `v`): the interchanger `icW' u v = blockInterchange u.eval v.eval` is `⊗` of the product of the two unit squares
(`blockInterchange_eq_postNat_idNat`), the transports of `icSrc`/`icTgt` are `⊗` of the products of the letters' squares, and the
product of `xcLS1_ladder_unitBefore (transport u)` with `xcLS1_ladder_unitAfter (transport v)` is carried through `⊗` by
`IsModif.postNatSq`. -/
theorem xcLS1_ladder_ic {X X' : B} (f : X ⟶ X') {s s' t t' : Obj (Option B)} (u : Word s s') (v : Word t t') :
    IsModif (Word.transport f (icSrc u v)) (Word.transport f (icTgt u v))
      (icW' (u.fill X') (v.fill X')).hom (icW' (u.fill X) (v.fill X)).hom := by
  have hp := IsModif.prod (xcLS1_ladder_unitBefore (Word.transport f u)) (xcLS1_ladder_unitAfter (Word.transport f v))
  rw [← compNat_prod, ← compNat_prod] at hp
  have h := xcLS1_ladder_postNatProd hp
  rw [icW', icW', blockInterchange_eq_postNat_idNat, blockInterchange_eq_postNat_idNat]
  exact h

/-- The interchange rung in context (the shape of `xaTr_hexS`). -/
theorem xcLS1_ladder_icCtx {X X' : B} (f : X ⟶ X') {a b s s' t t' : Obj (Option B)} (u : Word s s') (v : Word t t')
    (pre : Word a (s.tensor t)) (post : Word (s'.tensor t') b) :
    IsModif (Word.transport f (pre.comp ((icSrc u v).comp post))) (Word.transport f (pre.comp ((icTgt u v).comp post)))
      (ctxIso (pre.fill X') (icW' (u.fill X') (v.fill X')) (post.fill X')).hom
      (ctxIso (pre.fill X) (icW' (u.fill X) (v.fill X)) (post.fill X)).hom :=
  IsModif.whiskerLeft (Word.transport f pre) (IsModif.whiskerRight (xcLS1_ladder_ic f u v) (Word.transport f post))

/-- A rung lifts through the tensor whiskering `tlW P` (the generated factors wrap their atoms in `tlW`/`trW` contexts): the transport of
`Word.whiskerL P w` is `whiskerNatLeft (P.hom f) (transport w) = ⊗ (prod (idNat (P.hom f)) (transport w))`, and `tlW (P.fill ·) η` is
`⊗ (prod (refl) η)`; `IsModif.prod` with the identity modification of `idNat (P.hom f)`, then `IsModif.map₂`. -/
theorem xcLS1_ladder_tlW {X X' : B} (f : X ⟶ X') (P : Obj (Option B)) {m n : Obj (Option B)} {ws wt : Word m n}
    {ηX : (ws.fill X).eval ≅ (wt.fill X).eval} {ηX' : (ws.fill X').eval ≅ (wt.fill X').eval}
    (h : IsModif (Word.transport f ws) (Word.transport f wt) ηX'.hom ηX.hom) :
    IsModif (Word.transport f (Word.whiskerL P ws)) (Word.transport f (Word.whiskerL P wt))
      (tlW (P.fill X') ηX').hom (tlW (P.fill X) ηX).hom :=
  IsModif.map₂ (tensorFun B) (IsModif.prod (IsModif.id (idNat (Obj.hom f P))) h)

/-- A rung lifts through the tensor whiskering `trW _ Q` (mirror of `xcLS1_ladder_tlW`). -/
theorem xcLS1_ladder_trW {X X' : B} (f : X ⟶ X') {m n : Obj (Option B)} {ws wt : Word m n} (Q : Obj (Option B))
    {ηX : (ws.fill X).eval ≅ (wt.fill X).eval} {ηX' : (ws.fill X').eval ≅ (wt.fill X').eval}
    (h : IsModif (Word.transport f ws) (Word.transport f wt) ηX'.hom ηX.hom) :
    IsModif (Word.transport f (Word.whiskerR ws Q)) (Word.transport f (Word.whiskerR wt Q))
      (trW ηX' (Q.fill X')).hom (trW ηX (Q.fill X)).hom :=
  IsModif.map₂ (tensorFun B) (IsModif.prod h (IsModif.id (idNat (Obj.hom f Q))))

/-- The bare atom square of a hexagon `S₁` split on hole-words (`hexSVar₁_isModif` at the 1-cells on the hole; `xaTr_hexS` without context). -/
theorem xcLS1_ladder_hexS {X X' : B} (f : X ⟶ X') (P Q R : Obj (Option B)) :
    IsModif (Word.transport f (Word.braid (P.tensor Q) R)) (Word.transport f (wS₁Tgt P Q R))
      (hexSVar₁W (P.fill X') (Q.fill X') (R.fill X')).hom (hexSVar₁W (P.fill X) (Q.fill X) (R.fill X)).hom :=
  hexSVar₁_isModif (P.hom f) (Q.hom f) (R.hom f)

/-- The bare atom square of a hexagon `R₁` split on hole-words (`hexRVar₁_isModif`; `xaTr_hexR` without context). -/
theorem xcLS1_ladder_hexR {X X' : B} (f : X ⟶ X') (P Q R : Obj (Option B)) :
    IsModif (Word.transport f (Word.braid P (Q.tensor R))) (Word.transport f (wR₁Tgt P Q R))
      (hexRVar₁W (P.fill X') (Q.fill X') (R.fill X')).hom (hexRVar₁W (P.fill X) (Q.fill X) (R.fill X)).hom :=
  hexRVar₁_isModif (P.hom f) (Q.hom f) (R.hom f)

/-- The bare atom square of a syllepsis cancellation on hole-words (`syllepsis_isModif`; `xaTr_syl` without context). -/
theorem xcLS1_ladder_syl {X X' : B} (f : X ⟶ X') (P Q : Obj (Option B)) :
    IsModif (Word.transport f ((Word.braid P Q).comp (Word.braid Q P))) (Word.transport f (Word.id (P.tensor Q)))
      (nuW (P.fill X') (Q.fill X')).hom (nuW (P.fill X) (Q.fill X)).hom :=
  syllepsis_isModif (P.hom f) (Q.hom f)

/-- The bare atom squares read backwards (the atoms `η.symm`, as the merges of the chains use them). -/
theorem xcLS1_ladder_hexS_symm {X X' : B} (f : X ⟶ X') (P Q R : Obj (Option B)) :
    IsModif (Word.transport f (wS₁Tgt P Q R)) (Word.transport f (Word.braid (P.tensor Q) R))
      (hexSVar₁W (P.fill X') (Q.fill X') (R.fill X')).symm.hom (hexSVar₁W (P.fill X) (Q.fill X) (R.fill X)).symm.hom :=
  IsModif.symm (θ := hexSVar₁W (P.fill X') (Q.fill X') (R.fill X')) (θ' := hexSVar₁W (P.fill X) (Q.fill X) (R.fill X))
    (xcLS1_ladder_hexS f P Q R)

theorem xcLS1_ladder_hexR_symm {X X' : B} (f : X ⟶ X') (P Q R : Obj (Option B)) :
    IsModif (Word.transport f (wR₁Tgt P Q R)) (Word.transport f (Word.braid P (Q.tensor R)))
      (hexRVar₁W (P.fill X') (Q.fill X') (R.fill X')).symm.hom (hexRVar₁W (P.fill X) (Q.fill X) (R.fill X)).symm.hom :=
  IsModif.symm (θ := hexRVar₁W (P.fill X') (Q.fill X') (R.fill X')) (θ' := hexRVar₁W (P.fill X) (Q.fill X) (R.fill X))
    (xcLS1_ladder_hexR f P Q R)

theorem xcLS1_ladder_syl_symm {X X' : B} (f : X ⟶ X') (P Q : Obj (Option B)) :
    IsModif (Word.transport f (Word.id (P.tensor Q))) (Word.transport f ((Word.braid P Q).comp (Word.braid Q P)))
      (nuW (P.fill X') (Q.fill X')).symm.hom (nuW (P.fill X) (Q.fill X)).symm.hom :=
  IsModif.symm (θ := nuW (P.fill X') (Q.fill X')) (θ' := nuW (P.fill X) (Q.fill X)) (xcLS1_ladder_syl f P Q)

theorem xcLS1_ladder_ic_symm {X X' : B} (f : X ⟶ X') {s s' t t' : Obj (Option B)} (u : Word s s') (v : Word t t') :
    IsModif (Word.transport f (icTgt u v)) (Word.transport f (icSrc u v))
      (icW' (u.fill X') (v.fill X')).symm.hom (icW' (u.fill X) (v.fill X)).symm.hom :=
  IsModif.symm (θ := icW' (u.fill X') (v.fill X')) (θ' := icW' (u.fill X) (v.fill X)) (xcLS1_ladder_ic f u v)
