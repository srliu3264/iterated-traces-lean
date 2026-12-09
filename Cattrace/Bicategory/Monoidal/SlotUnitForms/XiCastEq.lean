import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCast

/-! # `XiCastEq`: equality of Ξ chains up to casts

G2 (quasistrict desk), 2026-10-30; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCastEq` (a G2 tool module, sorry-free).
Under the quasistrict fields most atoms of a Ξ chain are casts (`IsCastIso`, `XiRebrConjCast`), but the interchangers `icW'` are not,
and the two sides of a chain equation carry them in bookkeeping contexts (`rebrConj x y (ctxIso pre η post)`) whose words differ
(the stations `x`, `y` and the contexts `pre`, `post` of the two sides are different words with the same braids). `CastEqIso e e'`
says that `e : f ≅ g` and `e' : f' ≅ g'` agree up to casts at their ends (`f = f'`, `g = g'`, `e = cast ≪≫ e' ≪≫ cast`). A chain
equation is then `CastEqIso.ext` of: dropping the cast atoms on either side (`drop_left`, `drop_right`), pairing the non-cast atoms
(`trans_trans` with the leaf `rebrConj_ctx`: the same atom up to casts, in contexts with the same braids, between stations with
the same braids), and `refl` at the end; the head writes these steps out (`xi_cast` closes the cast side conditions, `xi_braids` the
braids ones; an autoParam that fails inside `first`/`repeat` is recovered with a `sorry` rather than thrown, so no search loop). Nothing here is an instance or a simp lemma. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-- The cast closure of the Ξ atoms (`XiRebrConjCast`, `EvalIsCast`, `Quasistrict`). -/
macro "xi_cast" : tactic => `(tactic| apply_rules [BraidedMonoidalBicategory.isCast_rebrConj, BraidedMonoidalBicategory.isCast_ctxIso,
  BraidedMonoidalBicategory.isCast_tlW, BraidedMonoidalBicategory.isCast_trW, BraidedMonoidalBicategory.isCast_wlIso,
  BraidedMonoidalBicategory.isCast_wrIso, BraidedMonoidalBicategory.isCast_hexSVar₁W, BraidedMonoidalBicategory.isCast_hexRVar₁W,
  BraidedMonoidalBicategory.isCast_nuW, BraidedMonoidalBicategory.rebr_isCast, IsCastIso.trans, IsCastIso.symm,
  IsCastIso.whiskerLeftIso, IsCastIso.whiskerRightIso])

/-- The braids of two concrete words agree (the generators' proof). -/
macro "xi_braids" : tactic => `(tactic| simp only [Cattrace.BraidedMonoidalBicategory.Word.braids,
  Cattrace.BraidedMonoidalBicategory.Word.braidsAux, Cattrace.BraidedMonoidalBicategory.Obj.strands, List.append_assoc,
  List.nil_append, List.append_nil])

section CastEq
variable {B : Type u} [Bicategory.{w, v} B]

/-- Two 2-isomorphisms, between possibly different (but equal) 1-cells, that agree up to the casts at their ends. -/
def CastEqIso {X Y : B} {f g f' g' : X ⟶ Y} (e : f ≅ g) (e' : f' ≅ g') : Prop :=
  ∃ (hf : f = f') (hg : g = g'), e = eqToIso hf ≪≫ e' ≪≫ eqToIso hg.symm

theorem CastEqIso.refl {X Y : B} {f g : X ⟶ Y} (e : f ≅ g) : CastEqIso e e :=
  ⟨rfl, rfl, by simp⟩

/-- Two 2-isomorphisms of the same type that agree up to casts are equal. -/
theorem CastEqIso.ext {X Y : B} {f g : X ⟶ Y} {e e' : f ≅ g} (h : CastEqIso e e') : e = e' := by
  obtain ⟨hf, hg, he⟩ := h
  rw [he]; simp

theorem CastEqIso.symm {X Y : B} {f g f' g' : X ⟶ Y} {e : f ≅ g} {e' : f' ≅ g'} (h : CastEqIso e e') :
    CastEqIso e.symm e'.symm := by
  obtain ⟨hf, hg, he⟩ := h
  refine ⟨hg, hf, ?_⟩
  ext; simp [he]

/-- Two casts with equal sources agree up to casts. -/
theorem CastEqIso.of_casts {X Y : B} {f g f' g' : X ⟶ Y} {c : f ≅ g} {c' : f' ≅ g'} (hc : IsCastIso c) (hc' : IsCastIso c')
    (hf : f = f') : CastEqIso c c' := by
  obtain ⟨h, hh⟩ := hc
  obtain ⟨h', hh'⟩ := hc'
  refine ⟨hf, h.symm.trans (hf.trans h'), ?_⟩
  ext; simp [hh, hh']

/-- A cast at the head of the left chain can be dropped. -/
theorem CastEqIso.drop_left {X Y : B} {f g k f' k' : X ⟶ Y} {c : f ≅ g} {e : g ≅ k} {e' : f' ≅ k'}
    (h : CastEqIso e e') (hc : IsCastIso c := by xi_cast) : CastEqIso (c ≪≫ e) e' := by
  obtain ⟨hcg, hh⟩ := hc
  obtain ⟨hf, hg, he⟩ := h
  refine ⟨hcg.trans hf, hg, ?_⟩
  ext; simp [hh, he]

/-- A cast at the head of the right chain can be dropped. -/
theorem CastEqIso.drop_right {X Y : B} {f k f' g' k' : X ⟶ Y} {e : f ≅ k} {c' : f' ≅ g'} {e' : g' ≅ k'}
    (h : CastEqIso e e') (hc : IsCastIso c' := by xi_cast) : CastEqIso e (c' ≪≫ e') := by
  obtain ⟨hcg, hh⟩ := hc
  obtain ⟨hf, hg, he⟩ := h
  refine ⟨hf.trans hcg.symm, hg, ?_⟩
  ext; simp [hh, he]

/-- Composites agree up to casts when their factors do. -/
theorem CastEqIso.trans_trans {X Y : B} {f g k f' g' k' : X ⟶ Y} {e₁ : f ≅ g} {e₂ : g ≅ k} {e₁' : f' ≅ g'} {e₂' : g' ≅ k'}
    (h₁ : CastEqIso e₁ e₁') (h₂ : CastEqIso e₂ e₂') : CastEqIso (e₁ ≪≫ e₂) (e₁' ≪≫ e₂') := by
  obtain ⟨hf, hg, he⟩ := h₁
  obtain ⟨hg', hk, he'⟩ := h₂
  refine ⟨hf, hk, ?_⟩
  ext; simp [he, he']

/-- The whiskered conjugate of a cell, with casts at the ends, does not depend on the choice of the (equal) 1-cells. -/
theorem whisker_eqToHom_conj {a b c d : B} {p p' : a ⟶ b} {f g f' g' : b ⟶ c} (θ' : f' ⟶ g') (hf : f = f') (hg : g = g')
    {q q' : c ⟶ d} (hp : p = p') (hq : q = q') {x y x' y' : a ⟶ d} (c₁ : x = p ≫ f ≫ q) (c₂ : p ≫ g ≫ q = y)
    (c₁' : x' = p' ≫ f' ≫ q') (c₂' : p' ≫ g' ≫ q' = y') (ex : x = x') (ey : y = y') :
    eqToHom c₁ ≫ p ◁ ((eqToHom hf ≫ θ' ≫ eqToHom hg.symm) ▷ q) ≫ eqToHom c₂ =
      eqToHom ex ≫ eqToHom c₁' ≫ p' ◁ (θ' ▷ q') ≫ eqToHom c₂' ≫ eqToHom ey.symm := by
  subst hp hq hf hg c₁ c₂ c₁' c₂'
  simp

end CastEq

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The leaf: the same atom up to casts, in contexts with the same braids, between stations with the same braids. -/
theorem CastEqIso.rebrConj_ctx {a' m n b' : Obj B} {pre pre' : Word a' m} {ws wt ws' wt' : Word m n} {η : ws.eval ≅ wt.eval}
    {η' : ws'.eval ≅ wt'.eval} {post post' : Word n b'} {x y x' y' : Word a' b'}
    {h₁ : x.braids = (pre.comp (ws.comp post)).braids} {h₂ : (pre.comp (wt.comp post)).braids = y.braids}
    {h₁' : x'.braids = (pre'.comp (ws'.comp post')).braids} {h₂' : (pre'.comp (wt'.comp post')).braids = y'.braids}
    (hη : CastEqIso η η') (hp : pre.braids = pre'.braids := by xi_braids) (hq : post.braids = post'.braids := by xi_braids) :
    CastEqIso (rebrConj x y (ctxIso pre η post) h₁ h₂) (rebrConj x' y' (ctxIso pre' η' post') h₁' h₂') := by
  obtain ⟨hf, hg, he⟩ := hη
  have ep : pre.eval = pre'.eval := Word.eval_eq_of_braids_eq _ _ hp
  have eq : post.eval = post'.eval := Word.eval_eq_of_braids_eq _ _ hq
  obtain ⟨c₁, hc₁⟩ := rebr_isCast x _ h₁
  obtain ⟨c₂, hc₂⟩ := rebr_isCast _ y h₂
  obtain ⟨c₁', hc₁'⟩ := rebr_isCast x' _ h₁'
  obtain ⟨c₂', hc₂'⟩ := rebr_isCast _ y' h₂'
  have ex : x.eval = x'.eval := by
    refine c₁.trans (Eq.trans ?_ c₁'.symm)
    show pre.eval ≫ (ws.eval ≫ post.eval) = pre'.eval ≫ (ws'.eval ≫ post'.eval)
    rw [ep, eq, hf]
  have ey : y.eval = y'.eval := by
    refine c₂.symm.trans (Eq.trans ?_ c₂')
    show pre.eval ≫ (wt.eval ≫ post.eval) = pre'.eval ≫ (wt'.eval ≫ post'.eval)
    rw [ep, eq, hg]
  refine ⟨ex, ey, ?_⟩
  ext
  simp only [Iso.trans_hom, eqToIso.hom]
  rw [rebrConj_hom, rebrConj_hom, hc₁, hc₂, hc₁', hc₂', he]
  simp only [ctxIso, Category.assoc]
  exact whisker_eqToHom_conj η'.hom hf hg ep eq c₁ c₂ c₁' c₂' ex ey

/-- Interchangers of words with the same braids agree up to casts. -/
theorem castEqIso_icW' {s s' t t' : Obj B} {u u' : Word s s'} {v v' : Word t t'} (hu : u.braids = u'.braids := by xi_braids)
    (hv : v.braids = v'.braids := by xi_braids) : CastEqIso (icW' u v) (icW' u' v') := by
  have eu : u.eval = u'.eval := Word.eval_eq_of_braids_eq _ _ hu
  have ev : v.eval = v'.eval := Word.eval_eq_of_braids_eq _ _ hv
  have key : ∀ {X X' Y Y' : B} {p p' : X ⟶ X'} {q q' : Y ⟶ Y'} (hp : p = p') (hq : q = q'),
      CastEqIso (blockInterchange p q) (blockInterchange p' q') := by
    intro X X' Y Y' p p' q q' hp hq
    subst hp hq
    exact CastEqIso.refl _
  exact key eu ev

end BraidedMonoidalBicategory

end Cattrace
