import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitStrandEraseRebr
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1LadderRungs

/-! # `XiCoreL_S1EraseRungs1`: the rungs of an erase ladder, generic in the hole-words (structure)

G2 worker a9fa, 2026-10-27; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1EraseRungs1`. Helper module for (F)
`xcLS1_firedErase` (`XiCoreL_S1FiredErase`): the mirror of `XiCoreL_S1LadderRungs` with the unit removal `Word.eraseNat`
(`UnitStrandErase`) in place of the transport `Word.transport`. An ERASE LADDER for a hole-template chain `W₀ → … → Wₙ` of factors
`rebrConj (A.fill I) (C.fill I) (ctxIso (pre.fill I) η (post.fill I)) h₁ h₂` is
`IsModif (Word.eraseNat W₀) (Word.eraseNat Wₙ) (rebr W₀.erase Wₙ.erase).hom (chain I).hom`: on the erased side every rung is the
bookkeeping `rebr` between the erased stations (one `rebr`, folded by `rebr_hom_trans`), on the filled side the factor itself. Here:

* `xcLS1_fe_rebr_isModif` — the bookkeeping `rebr` is a rung (`rebr_eraseNat`, node `lem_rebr_erase_nat`: the only `sorry` reached by this
  module, through `UnitStrandEraseRebr`);
* `xcLS1_fe_rung` — a `rebrConj` factor is a rung once its atom in context is (two `rebr` rungs, `IsModif.trans'`, `rebr_hom_trans`);
* `xcLS1_fe_ctx` — the atom in its context `pre ⊙ _ ⊙ post`: `Word.eraseNat` of a composite IS `compNat` of the factors' squares, so
  `IsModif.whiskerLeft/whiskerRight`; the erased `rebr` in context by `rebr_compL`/`rebr_compR` (`xcLS1_fe_rebr_ctx_hom`);
* `xcLS1_fe_tlW`, `xcLS1_fe_trW` — a rung lifts through the tensor whiskerings (`Word.glueLNat false false false … = whiskerNatLeft`,
  the hole-free case, `= ⊗` of the product with the identity square: `IsModif.prod`, `IsModif.map₂`; the erased `rebr` by
  `rebr_whiskerL`/`rebr_whiskerR`). The squares are stated at the 1-cell level (`fp : Xp ⟶ ep.eval` etc.), so that a concrete
  `Word.eraseNat (Word.whiskerL P w)` unifies by evaluating `P.isHole` (`exact`), as `Word.transport` did for the transport ladder;
* `xcLS1_fe_ic` — the interchange rung for ANY two squares (the erase squares of the two blocks): `blockInterchange_eq_postNat_idNat`
  with `xcLS1_ladder_unitBefore/unitAfter/postNatProd` of the transport ladder; its erased side is the interchange of the erased blocks,
  which is the bookkeeping `rebr` by `Cell.interchange` (`xcLS1_fe_ic_rebr`) once one erased block is braid-free. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

omit [SymmetricMonoidalBicategory B] in
/-- A modification with its erased-side cell rewritten. -/
theorem xcLS1_fe_congr {P Q R S : B} {x : P ⟶ Q} {y : S ⟶ R} {s s' : Q ⟶ R} {t t' : P ⟶ S}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ θ₂ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ') (e : θ = θ₂) :
    IsModif n n' θ₂ θ' := e ▸ h

/-- Three bookkeeping cells in a row, right-nested (the shape `IsModif.trans'` produces). -/
theorem xcLS1_fe_rebr_hom₃ {s t : Obj B} (w₁ w₂ w₃ w₄ : Word s t) (h₁₂ : w₁.braids = w₂.braids) (h₂₃ : w₂.braids = w₃.braids)
    (h₃₄ : w₃.braids = w₄.braids) :
    (rebr w₁ w₂ h₁₂).hom ≫ ((rebr w₂ w₃ h₂₃).hom ≫ (rebr w₃ w₄ h₃₄).hom) = (rebr w₁ w₄ (h₁₂.trans (h₂₃.trans h₃₄))).hom := by
  rw [rebr_hom_trans, rebr_hom_trans]

/-- The bookkeeping `rebr` in a context, on the hom (`rebr_compL`, `rebr_compR`). -/
theorem xcLS1_fe_rebr_ctx_hom {a m n b : Obj B} (pre : Word a m) {ws wt : Word m n} (post : Word n b) (hE : ws.braids = wt.braids)
    (hE' : (pre.comp (ws.comp post)).braids = (pre.comp (wt.comp post)).braids) :
    (rebr (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) hE').hom = pre.eval ◁ ((rebr ws wt hE).hom ▷ post.eval) := by
  rw [rebr_compL pre _ _ (braids_compR hE post), rebr_compR ws wt post hE]; rfl

/-- The bookkeeping `rebr` between two hole-words is a modification along the unit removals (`rebr_eraseNat` as `IsModif`). -/
theorem xcLS1_fe_rebr_isModif {s t : Obj (Option B)} (w₁ w₂ : Word s t) (hp₁ : w₁.Proper) (hp₂ : w₂.Proper) (h : s.holes ≤ 1)
    (hE : (w₁.erase hp₁ h).braids = (w₂.erase hp₂ h).braids)
    (hI : (w₁.fill (unitObj B)).braids = (w₂.fill (unitObj B)).braids) :
    IsModif (Word.eraseNat w₁ hp₁ h) (Word.eraseNat w₂ hp₂ h) (rebr (w₁.erase hp₁ h) (w₂.erase hp₂ h) hE).hom
      (rebr (w₁.fill (unitObj B)) (w₂.fill (unitObj B)) hI).hom :=
  rebr_eraseNat w₁ w₂ hp₁ hp₂ h hE hI

/-- **A `rebrConj` factor of a hole-template chain is a rung of the erase ladder** once its atom in context is: two `rebr` rungs
around it (`IsModif.trans'`), the three erased `rebr`s folded into one (`xcLS1_fe_rebr_hom₃`). -/
theorem xcLS1_fe_rung {s t m n : Obj (Option B)} (A C : Word s t) (pre : Word s m) {ws wt : Word m n} (post : Word n t)
    (hA : A.Proper) (hC : C.Proper) (hP : (pre.comp (ws.comp post)).Proper) (hQ : (pre.comp (wt.comp post)).Proper)
    (h : s.holes ≤ 1) {η : (ws.fill (unitObj B)).eval ≅ (wt.fill (unitObj B)).eval}
    {hE : ((pre.comp (ws.comp post)).erase hP h).braids = ((pre.comp (wt.comp post)).erase hQ h).braids}
    (hη : IsModif (Word.eraseNat (pre.comp (ws.comp post)) hP h) (Word.eraseNat (pre.comp (wt.comp post)) hQ h)
      (rebr _ _ hE).hom (ctxIso (pre.fill (unitObj B)) η (post.fill (unitObj B))).hom)
    (h₁ : (A.fill (unitObj B)).braids = ((pre.comp (ws.comp post)).fill (unitObj B)).braids)
    (h₂ : ((pre.comp (wt.comp post)).fill (unitObj B)).braids = (C.fill (unitObj B)).braids)
    (h₁E : (A.erase hA h).braids = ((pre.comp (ws.comp post)).erase hP h).braids)
    (h₂E : ((pre.comp (wt.comp post)).erase hQ h).braids = (C.erase hC h).braids) :
    IsModif (Word.eraseNat A hA h) (Word.eraseNat C hC h) (rebr (A.erase hA h) (C.erase hC h) (h₁E.trans (hE.trans h₂E))).hom
      (rebrConj (A.fill (unitObj B)) (C.fill (unitObj B)) (ctxIso (pre.fill (unitObj B)) η (post.fill (unitObj B))) h₁ h₂).hom :=
  xcLS1_fe_congr
    (IsModif.trans' (xcLS1_fe_rebr_isModif A _ hA hP h h₁E h₁) (IsModif.trans' hη (xcLS1_fe_rebr_isModif _ C hQ hC h h₂E h₂)))
    (xcLS1_fe_rebr_hom₃ _ _ _ _ _ _ _)

/-- **The atom in its context.** `Word.eraseNat (pre ⊙ ws ⊙ post)` is `compNat` of the three squares by definition, so a rung of the
atom lifts to the context by `IsModif.whiskerLeft`/`whiskerRight`; the erased `rebr` in context is the whiskered erased `rebr`
(`xcLS1_fe_rebr_ctx_hom`). The `Proper`/`holes` proofs of the atom are free (proof irrelevance). -/
theorem xcLS1_fe_ctx {s t m n : Obj (Option B)} (pre : Word s m) {ws wt : Word m n} (post : Word n t)
    (hpre : pre.Proper) (hws : ws.Proper) (hwt : wt.Proper) (hpost : post.Proper) (h : s.holes ≤ 1) (hm : m.holes ≤ 1)
    (hn : n.holes ≤ 1) {η : (ws.fill (unitObj B)).eval ≅ (wt.fill (unitObj B)).eval}
    {hE : (ws.erase hws hm).braids = (wt.erase hwt hm).braids}
    (hatom : IsModif (Word.eraseNat ws hws hm) (Word.eraseNat wt hwt hm) (rebr _ _ hE).hom η.hom)
    (hP : (pre.comp (ws.comp post)).Proper) (hQ : (pre.comp (wt.comp post)).Proper)
    (hE' : ((pre.comp (ws.comp post)).erase hP h).braids = ((pre.comp (wt.comp post)).erase hQ h).braids) :
    IsModif (Word.eraseNat (pre.comp (ws.comp post)) hP h) (Word.eraseNat (pre.comp (wt.comp post)) hQ h)
      (rebr _ _ hE').hom (ctxIso (pre.fill (unitObj B)) η (post.fill (unitObj B))).hom :=
  xcLS1_fe_congr (IsModif.whiskerLeft (Word.eraseNat pre hpre h) (IsModif.whiskerRight hatom (Word.eraseNat post hpost hn)))
    (xcLS1_fe_rebr_ctx_hom (pre.erase hpre h) (post.erase hpost hn) hE hE').symm

/-- A rung lifts through `𝟙 p ⊗ −` when `p` is not the lone hole: `Word.glueLNat false false false fp … n = whiskerNatLeft fp n`
is `⊗` of the product with the identity square of `fp` (`IsModif.prod`, `IsModif.map₂`); the erased `rebr` by `rebr_whiskerL`. -/
theorem xcLS1_fe_tlW {Xp : B} {ep : Obj B} (fp : Xp ⟶ ep.eval) {Xs Xt : B} {es et : Obj B} {fs : Xs ⟶ es.eval} {ft : Xt ⟶ et.eval}
    {G G' : Xs ⟶ Xt} {w w' : Word es et} {n : fs ≫ w.eval ≅ G ≫ ft} {n' : fs ≫ w'.eval ≅ G' ≫ ft} {θ' : G ⟶ G'}
    {hE : w.braids = w'.braids} (h : IsModif n n' (rebr w w' hE).hom θ')
    (hE' : (Word.whiskerL ep w).braids = (Word.whiskerL ep w').braids) :
    IsModif (whiskerNatLeft fp n) (whiskerNatLeft fp n') (rebr (Word.whiskerL ep w) (Word.whiskerL ep w') hE').hom
      ((tensorFun B).map₂ (𝟙 (𝟙 Xp) ×ₘ θ')) :=
  xcLS1_fe_congr (IsModif.map₂ (tensorFun B) (IsModif.prod (IsModif.id (idNat fp)) h))
    (by rw [rebr_whiskerL ep w w' hE]; rfl)

/-- A rung lifts through `− ⊗ 𝟙 q` when `q` is not the lone hole (mirror of `xcLS1_fe_tlW`; `rebr_whiskerR`). -/
theorem xcLS1_fe_trW {Xs Xt : B} {es et : Obj B} {fs : Xs ⟶ es.eval} {ft : Xt ⟶ et.eval} {G G' : Xs ⟶ Xt} {w w' : Word es et}
    {n : fs ≫ w.eval ≅ G ≫ ft} {n' : fs ≫ w'.eval ≅ G' ≫ ft} {θ' : G ⟶ G'} {hE : w.braids = w'.braids}
    (h : IsModif n n' (rebr w w' hE).hom θ') {Xq : B} {eq : Obj B} (fq : Xq ⟶ eq.eval)
    (hE' : (Word.whiskerR w eq).braids = (Word.whiskerR w' eq).braids) :
    IsModif (whiskerNatRight n fq) (whiskerNatRight n' fq) (rebr (Word.whiskerR w eq) (Word.whiskerR w' eq) hE').hom
      ((tensorFun B).map₂ (θ' ×ₘ 𝟙 (𝟙 Xq))) :=
  xcLS1_fe_congr (IsModif.map₂ (tensorFun B) (IsModif.prod h (IsModif.id (idNat fq))))
    (by rw [rebr_whiskerR w w' eq hE]; rfl)

/-- **The interchange of two blocks is a modification along ANY two squares on the blocks** (the erase squares of the blocks here;
`xcLS1_ladder_ic` is the transport instance): `blockInterchange_eq_postNat_idNat`, the product of the two unit squares carried
through `⊗` by `xcLS1_ladder_postNatProd`. Squares `nu : x ≫ a' ≅ a ≫ x'` on the left block, `nv : y ≫ b' ≅ b ≫ y'` on the right. -/
theorem xcLS1_fe_ic {X X' Y Y' : B} {x : X ⟶ X'} {y : Y ⟶ Y'} {A A' : B} {a : X ⟶ A} {a' : X' ⟶ A'} {x' : A ⟶ A'}
    {C C' : B} {b : Y ⟶ C} {b' : Y' ⟶ C'} {y' : C ⟶ C'} (nu : x ≫ a' ≅ a ≫ x') (nv : y ≫ b' ≅ b ≫ y') :
    IsModif (compNat (whiskerNatLeft x nv) (whiskerNatRight nu y')) (compNat (whiskerNatRight nu y) (whiskerNatLeft x' nv))
      (blockInterchange a' b').hom (blockInterchange a b).hom := by
  have hp := IsModif.prod (xcLS1_ladder_unitBefore nu) (xcLS1_ladder_unitAfter nv)
  rw [← compNat_prod, ← compNat_prod] at hp
  have h := xcLS1_ladder_postNatProd hp
  rw [blockInterchange_eq_postNat_idNat, blockInterchange_eq_postNat_idNat]
  exact h

/-- The interchange of two erased blocks is the bookkeeping `rebr` once one of them is braid-free (`Cell.interchange`). -/
theorem xcLS1_fe_ic_rebr {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (hbr : u.braids = [] ∨ v.braids = [])
    (hE : (icSrc u v).braids = (icTgt u v).braids) : (rebr (icSrc u v) (icTgt u v) hE).hom = (icW' u v).hom := by
  rw [rebr_eq_cell (Cell.symm (Cell.interchange u v hbr)) hE]; rfl

/-- The interchange rung read backwards (the atoms `icW u v = (icW' u v).symm`). -/
theorem xcLS1_fe_ic_symm {X X' Y Y' : B} {x : X ⟶ X'} {y : Y ⟶ Y'} {A A' : B} {a : X ⟶ A} {a' : X' ⟶ A'} {x' : A ⟶ A'}
    {C C' : B} {b : Y ⟶ C} {b' : Y' ⟶ C'} {y' : C ⟶ C'} (nu : x ≫ a' ≅ a ≫ x') (nv : y ≫ b' ≅ b ≫ y') :
    IsModif (compNat (whiskerNatRight nu y) (whiskerNatLeft x' nv)) (compNat (whiskerNatLeft x nv) (whiskerNatRight nu y'))
      (blockInterchange a' b').inv (blockInterchange a b).inv :=
  IsModif.symm (θ := blockInterchange a' b') (θ' := blockInterchange a b) (xcLS1_fe_ic nu nv)

/-- The erased interchange read backwards is the bookkeeping `rebr` (`Cell.interchange`). -/
theorem xcLS1_fe_ic_rebr_symm {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (hbr : u.braids = [] ∨ v.braids = [])
    (hE : (icTgt u v).braids = (icSrc u v).braids) : (rebr (icTgt u v) (icSrc u v) hE).hom = (icW' u v).inv := by
  rw [rebr_eq_cell (Cell.interchange u v hbr) hE]; rfl


/-! ### Word-level forms: the concrete words are never unfolded at the use site

`Word.eraseNat`/`Word.erase` of a whiskering are `Word.glueLNat`/`glueRNat`/`glueL`/`glueR` at the Booleans `Obj.isHole` of the
objects, which are stuck on variables; the auxiliaries below take the Booleans as variables with their values as equations (`subst`
makes them literals, and the `match`es reduce), and the word-level lemmas instantiate them at `P.isHole` with `rfl`-proofs. Unifying a
CONCRETE `Word.eraseNat w` against a reduced square makes Lean unfold the structural recursion on the whole word (minutes); these
statements keep every `Word.eraseNat`/`Word.erase` of a concrete word syntactic. -/

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xcLS1_fe_proper_comp {r s t : Obj (Option B)} {g : Word r s} {k : Word s t} (hg : g.Proper) (hk : k.Proper) :
    (g.comp k).Proper := And.intro hg hk

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xcLS1_fe_proper_whiskerL (p : Obj (Option B)) {s t : Obj (Option B)} {g : Word s t} (hg : g.Proper)
    (h0 : s.isHole = false) : (Word.whiskerL p g).Proper := And.intro hg h0

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xcLS1_fe_proper_whiskerR {s t : Obj (Option B)} {g : Word s t} (hg : g.Proper) (h0 : s.isHole = false)
    (q : Obj (Option B)) : (Word.whiskerR g q).Proper := And.intro hg h0

/-- Erased braids of a composite from those of the factors (the factors' `Proper` proofs are the projections of the composite's, so
that every implicit is determined by the explicit arguments). -/
theorem xcLS1_fe_braidsE_comp {r s t : Obj (Option B)} {g₁ g₂ : Word r s} {k₁ k₂ : Word s t} (hp₁ : (g₁.comp k₁).Proper)
    (hp₂ : (g₂.comp k₂).Proper) (hr : r.holes ≤ 1) (hs : s.holes ≤ 1)
    (e₁ : (g₁.erase (And.left hp₁) hr).braids = (g₂.erase (And.left hp₂) hr).braids)
    (e₂ : (k₁.erase (And.right hp₁) hs).braids = (k₂.erase (And.right hp₂) hs).braids) :
    ((g₁.comp k₁).erase hp₁ hr).braids = ((g₂.comp k₂).erase hp₂ hr).braids :=
  (braids_compR e₁ (k₁.erase (And.right hp₁) hs)).trans (braids_compL (g₂.erase (And.left hp₂) hr) e₂)

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xcLS1_fe_glueR_braids {hs ht hq : Bool} (hst : hs = ht) (h0 : hs = false) (hq0 : hq = false) {es et : Obj B}
    {w w' : Word es et} (eq : Obj B) (e : w.braids = w'.braids) :
    (Word.glueR hs ht hq w eq hst h0).braids = (Word.glueR hs ht hq w' eq hst h0).braids := by
  subst h0; subst hst; subst hq0; exact braids_whiskerR e eq

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xcLS1_fe_glueL_braids {hp hs ht : Bool} (hst : hs = ht) (h0 : hs = false) (hp0 : hp = false) (ep : Obj B) {es et : Obj B}
    {w w' : Word es et} (e : w.braids = w'.braids) :
    (Word.glueL hp hs ht ep w hst h0).braids = (Word.glueL hp hs ht ep w' hst h0).braids := by
  subst h0; subst hst; subst hp0; exact braids_whiskerL ep e

/-- Erased braids of `− ⊗ 𝟙 Q` (`Q` not the lone hole) from those of the word. -/
theorem xcLS1_fe_braidsE_whiskerR {m n : Obj (Option B)} {ws wt : Word m n} (Q : Obj (Option B)) (hQ : Q.isHole = false)
    (hm0 : m.isHole = false) {hws : ws.Proper} {hwt : wt.Proper} {hm : m.holes ≤ 1}
    (hE : (ws.erase hws hm).braids = (wt.erase hwt hm).braids) (hws' : (Word.whiskerR ws Q).Proper)
    (hwt' : (Word.whiskerR wt Q).Proper) (hm' : (m.tensor Q).holes ≤ 1) :
    ((Word.whiskerR ws Q).erase hws' hm').braids = ((Word.whiskerR wt Q).erase hwt' hm').braids :=
  xcLS1_fe_glueR_braids (Word.isHole_eq ws) hm0 hQ Q.erase hE

/-- Erased braids of `𝟙 P ⊗ −` (`P` not the lone hole) from those of the word. -/
theorem xcLS1_fe_braidsE_whiskerL (P : Obj (Option B)) (hP : P.isHole = false) {m n : Obj (Option B)} {ws wt : Word m n}
    (hm0 : m.isHole = false) {hws : ws.Proper} {hwt : wt.Proper} {hm : m.holes ≤ 1}
    (hE : (ws.erase hws hm).braids = (wt.erase hwt hm).braids) (hws' : (Word.whiskerL P ws).Proper)
    (hwt' : (Word.whiskerL P wt).Proper) (hm' : (P.tensor m).holes ≤ 1) :
    ((Word.whiskerL P ws).erase hws' hm').braids = ((Word.whiskerL P wt).erase hwt' hm').braids :=
  xcLS1_fe_glueL_braids (Word.isHole_eq ws) hm0 hP P.erase hE

/-- `Word.glueRNat` at Booleans that are `false`: the lift `xcLS1_fe_trW` (`subst` makes the `match` reduce). -/
theorem xcLS1_fe_glueR_lift {hs ht hq : Bool} (hst : hs = ht) (h0 : hs = false) (hq0 : hq = false)
    {Xs Xt Xq : B} {es et eq : Obj B} {fs : Xs ⟶ es.eval} {ft : Xt ⟶ et.eval} {fq : Xq ⟶ eq.eval}
    {us : hs = true → (Xs ⟶ unitObj B)} {ut : ht = true → (Xt ⟶ unitObj B)} {uq : hq = true → (Xq ⟶ unitObj B)}
    {G G' : Xs ⟶ Xt} {w w' : Word es et} {n : fs ≫ w.eval ≅ G ≫ ft} {n' : fs ≫ w'.eval ≅ G' ≫ ft} {θ' : G ⟶ G'}
    {hE : w.braids = w'.braids} (h : IsModif n n' (rebr w w' hE).hom θ')
    (hE' : (Word.glueR hs ht hq w eq hst h0).braids = (Word.glueR hs ht hq w' eq hst h0).braids) :
    IsModif (Word.glueRNat hs ht hq fs ft fq us ut uq n hst h0) (Word.glueRNat hs ht hq fs ft fq us ut uq n' hst h0)
      (rebr _ _ hE').hom ((tensorFun B).map₂ (θ' ×ₘ 𝟙 (𝟙 Xq))) := by
  subst h0; subst hst; subst hq0
  exact xcLS1_fe_trW h fq hE'

/-- `Word.glueLNat` at Booleans that are `false`: the lift `xcLS1_fe_tlW`. -/
theorem xcLS1_fe_glueL_lift {hp hs ht : Bool} (hst : hs = ht) (h0 : hs = false) (hp0 : hp = false)
    {Xp Xs Xt : B} {ep es et : Obj B} {fp : Xp ⟶ ep.eval} {fs : Xs ⟶ es.eval} {ft : Xt ⟶ et.eval}
    {up : hp = true → (Xp ⟶ unitObj B)} {us : hs = true → (Xs ⟶ unitObj B)} {ut : ht = true → (Xt ⟶ unitObj B)}
    {G G' : Xs ⟶ Xt} {w w' : Word es et} {n : fs ≫ w.eval ≅ G ≫ ft} {n' : fs ≫ w'.eval ≅ G' ≫ ft} {θ' : G ⟶ G'}
    {hE : w.braids = w'.braids} (h : IsModif n n' (rebr w w' hE).hom θ')
    (hE' : (Word.glueL hp hs ht ep w hst h0).braids = (Word.glueL hp hs ht ep w' hst h0).braids) :
    IsModif (Word.glueLNat hp hs ht fp fs ft up us ut n hst h0) (Word.glueLNat hp hs ht fp fs ft up us ut n' hst h0)
      (rebr _ _ hE').hom ((tensorFun B).map₂ (𝟙 (𝟙 Xp) ×ₘ θ')) := by
  subst h0; subst hst; subst hp0
  exact xcLS1_fe_tlW fp h hE'

/-- **A rung lifts through `− ⊗ 𝟙 Q`**, at the word level (`Q` not the lone hole). -/
theorem xcLS1_fe_trW_w {m n : Obj (Option B)} {ws wt : Word m n} (Q : Obj (Option B)) (hQ : Q.isHole = false)
    (hm0 : m.isHole = false) {hws : ws.Proper} {hwt : wt.Proper} {hm : m.holes ≤ 1}
    {η : (ws.fill (unitObj B)).eval ≅ (wt.fill (unitObj B)).eval} {hE : (ws.erase hws hm).braids = (wt.erase hwt hm).braids}
    (h : IsModif (Word.eraseNat ws hws hm) (Word.eraseNat wt hwt hm) (rebr _ _ hE).hom η.hom)
    (hws' : (Word.whiskerR ws Q).Proper) (hwt' : (Word.whiskerR wt Q).Proper) (hm' : (m.tensor Q).holes ≤ 1)
    (hE' : ((Word.whiskerR ws Q).erase hws' hm').braids = ((Word.whiskerR wt Q).erase hwt' hm').braids) :
    IsModif (Word.eraseNat (Word.whiskerR ws Q) hws' hm') (Word.eraseNat (Word.whiskerR wt Q) hwt' hm')
      (rebr _ _ hE').hom (trW η (Q.fill (unitObj B))).hom :=
  xcLS1_fe_glueR_lift (Word.isHole_eq ws) hm0 hQ h hE'

/-- **A rung lifts through `𝟙 P ⊗ −`**, at the word level (`P` not the lone hole). -/
theorem xcLS1_fe_tlW_w (P : Obj (Option B)) (hP : P.isHole = false) {m n : Obj (Option B)} {ws wt : Word m n}
    (hm0 : m.isHole = false) {hws : ws.Proper} {hwt : wt.Proper} {hm : m.holes ≤ 1}
    {η : (ws.fill (unitObj B)).eval ≅ (wt.fill (unitObj B)).eval} {hE : (ws.erase hws hm).braids = (wt.erase hwt hm).braids}
    (h : IsModif (Word.eraseNat ws hws hm) (Word.eraseNat wt hwt hm) (rebr _ _ hE).hom η.hom)
    (hws' : (Word.whiskerL P ws).Proper) (hwt' : (Word.whiskerL P wt).Proper) (hm' : (P.tensor m).holes ≤ 1)
    (hE' : ((Word.whiskerL P ws).erase hws' hm').braids = ((Word.whiskerL P wt).erase hwt' hm').braids) :
    IsModif (Word.eraseNat (Word.whiskerL P ws) hws' hm') (Word.eraseNat (Word.whiskerL P wt) hwt' hm')
      (rebr _ _ hE').hom (tlW (P.fill (unitObj B)) η).hom :=
  xcLS1_fe_glueL_lift (Word.isHole_eq ws) hm0 hP h hE'

/-- The interchange rung at Booleans that are `false` (the four block endpoints are not the lone hole). -/
theorem xcLS1_fe_ic_lift {hs hs' ht ht' : Bool} (hu : hs = hs') (hv : ht = ht') (hs0 : hs = false) (ht0 : ht = false)
    {Xs Xs' Xt Xt' : B} {es es' et et' : Obj B} {fs : Xs ⟶ es.eval} {fs' : Xs' ⟶ es'.eval} {ft : Xt ⟶ et.eval} {ft' : Xt' ⟶ et'.eval}
    {us : hs = true → (Xs ⟶ unitObj B)} {us' : hs' = true → (Xs' ⟶ unitObj B)} {ut : ht = true → (Xt ⟶ unitObj B)}
    {ut' : ht' = true → (Xt' ⟶ unitObj B)} {U : Xs ⟶ Xs'} {V : Xt ⟶ Xt'} {wu : Word es es'} {wv : Word et et'}
    {nu : fs ≫ wu.eval ≅ U ≫ fs'} {nv : ft ≫ wv.eval ≅ V ≫ ft'} (hbr : wu.braids = [] ∨ wv.braids = [])
    (hE : ((Word.glueL hs ht ht' es wv hv ht0).comp (Word.glueR hs hs' ht' wu et' hu hs0)).braids =
      ((Word.glueR hs hs' ht wu et hu hs0).comp (Word.glueL hs' ht ht' es' wv hv ht0)).braids) :
    IsModif (compNat (Word.glueLNat hs ht ht' fs ft ft' us ut ut' nv hv ht0) (Word.glueRNat hs hs' ht' fs fs' ft' us us' ut' nu hu hs0))
      (compNat (Word.glueRNat hs hs' ht fs fs' ft us us' ut nu hu hs0) (Word.glueLNat hs' ht ht' fs' ft ft' us' ut ut' nv hv ht0))
      (rebr _ _ hE).hom (blockInterchange U V).hom := by
  subst hs0; subst hu; subst ht0; subst hv
  exact xcLS1_fe_congr (xcLS1_fe_ic nu nv) (xcLS1_fe_ic_rebr wu wv hbr hE).symm

/-- The interchange rung read backwards at Booleans that are `false`. -/
theorem xcLS1_fe_icS_lift {hs hs' ht ht' : Bool} (hu : hs = hs') (hv : ht = ht') (hs0 : hs = false) (ht0 : ht = false)
    {Xs Xs' Xt Xt' : B} {es es' et et' : Obj B} {fs : Xs ⟶ es.eval} {fs' : Xs' ⟶ es'.eval} {ft : Xt ⟶ et.eval} {ft' : Xt' ⟶ et'.eval}
    {us : hs = true → (Xs ⟶ unitObj B)} {us' : hs' = true → (Xs' ⟶ unitObj B)} {ut : ht = true → (Xt ⟶ unitObj B)}
    {ut' : ht' = true → (Xt' ⟶ unitObj B)} {U : Xs ⟶ Xs'} {V : Xt ⟶ Xt'} {wu : Word es es'} {wv : Word et et'}
    {nu : fs ≫ wu.eval ≅ U ≫ fs'} {nv : ft ≫ wv.eval ≅ V ≫ ft'} (hbr : wu.braids = [] ∨ wv.braids = [])
    (hE : ((Word.glueR hs hs' ht wu et hu hs0).comp (Word.glueL hs' ht ht' es' wv hv ht0)).braids =
      ((Word.glueL hs ht ht' es wv hv ht0).comp (Word.glueR hs hs' ht' wu et' hu hs0)).braids) :
    IsModif (compNat (Word.glueRNat hs hs' ht fs fs' ft us us' ut nu hu hs0) (Word.glueLNat hs' ht ht' fs' ft ft' us' ut ut' nv hv ht0))
      (compNat (Word.glueLNat hs ht ht' fs ft ft' us ut ut' nv hv ht0) (Word.glueRNat hs hs' ht' fs fs' ft' us us' ut' nu hu hs0))
      (rebr _ _ hE).hom (blockInterchange U V).inv := by
  subst hs0; subst hu; subst ht0; subst hv
  exact xcLS1_fe_congr (xcLS1_fe_ic_symm nu nv) (xcLS1_fe_ic_rebr_symm wu wv hbr hE).symm

/-- **The interchange rung** `icW' u v` at the word level: the erase squares of the two blocks, one erased block braid-free. -/
theorem xcLS1_fe_ic_w {s s' t t' : Obj (Option B)} (u : Word s s') (v : Word t t') (hs0 : s.isHole = false) (ht0 : t.isHole = false)
    (hu : u.Proper) (hv : v.Proper) (hs : s.holes ≤ 1) (ht : t.holes ≤ 1) (hbr : (u.erase hu hs).braids = [] ∨ (v.erase hv ht).braids = [])
    {hp : (icSrc u v).Proper} {hq : (icTgt u v).Proper} {hh : (s.tensor t).holes ≤ 1}
    (hE : ((icSrc u v).erase hp hh).braids = ((icTgt u v).erase hq hh).braids) :
    IsModif (Word.eraseNat (icSrc u v) hp hh) (Word.eraseNat (icTgt u v) hq hh) (rebr _ _ hE).hom
      (icW' (u.fill (unitObj B)) (v.fill (unitObj B))).hom :=
  xcLS1_fe_ic_lift (Word.isHole_eq u) (Word.isHole_eq v) hs0 ht0 hbr hE

/-- **The interchange rung read backwards** `icW u v = (icW' u v).symm` at the word level. -/
theorem xcLS1_fe_icS_w {s s' t t' : Obj (Option B)} (u : Word s s') (v : Word t t') (hs0 : s.isHole = false) (ht0 : t.isHole = false)
    (hu : u.Proper) (hv : v.Proper) (hs : s.holes ≤ 1) (ht : t.holes ≤ 1) (hbr : (u.erase hu hs).braids = [] ∨ (v.erase hv ht).braids = [])
    {hp : (icTgt u v).Proper} {hq : (icSrc u v).Proper} {hh : (s.tensor t).holes ≤ 1}
    (hE : ((icTgt u v).erase hp hh).braids = ((icSrc u v).erase hq hh).braids) :
    IsModif (Word.eraseNat (icTgt u v) hp hh) (Word.eraseNat (icSrc u v) hq hh) (rebr _ _ hE).hom
      (icW (u.fill (unitObj B)) (v.fill (unitObj B))).hom :=
  xcLS1_fe_icS_lift (Word.isHole_eq u) (Word.isHole_eq v) hs0 ht0 hbr hE

end BraidedMonoidalBicategory

end Cattrace
