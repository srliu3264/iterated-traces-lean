import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.Window
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.SigmaConj

/-!
# The core-instance encoding kit, layer W (module 4b): the window cell of a Σ step in standard form (Σ-std)

`SwapWindow.cellAt W hA hA'` is the carrier's `swapCellSp W` whiskered by the object casts into the hom-category of the paper words
(`paperObj` objects). For the window `Window.ofWords …` of a Σ step it is, up to casts, `eqToHom hA ◁ (((toChain p).eval ≫ β) ◁
(standardSwap I e₁ e₂ ρ ▷ (β' ≫ (toChain q).eval))) ▷ eqToHom hA'.symm` for ANY braid words `β`, `β'` with the standard-layout endpoints
(`Window.ofWords_cellAt_castConj`): the window's `permCell`s are braid words, and two braid words with the same action on a nodup
arrangement are equal (D6, `IsBraidWord.eq_of_nodup`). The per-kind lemmas of layer W put a landed brick into this form with the braid
words their nest and gap produce. Node `lem_necklace_sigma_kit_windows`; written against G2's eval_eq/nil Formal (d40796a4).
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The window cell whiskered by the object casts `hA : A = tensorStrands I.obj r.wordIn`, `hA'` into the hom-category `A ⟶ A'`
of the paper words. -/
def SwapWindow.cellAt {I : Interp r B} {ℓ : Order n} {sp : Spelling I ℓ} {i : Pos n} {sp' : Spelling I (swapPos ℓ i)}
    (W : SwapWindow sp i sp') {A A' : B} (hA : A = tensorStrands I.obj r.wordIn) (hA' : A' = tensorStrands I.obj r.wordOut) :
    (eqToHom hA ≫ sp.eval ≫ eqToHom hA'.symm) ⟶ (eqToHom hA ≫ sp'.eval ≫ eqToHom hA'.symm) :=
  eqToHom hA ◁ (swapCellSp W ▷ eqToHom hA'.symm)

/-- **Σ-std with the window's own braid words.** -/
theorem Window.ofWords_cellAt_castConj_permCell {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
    {α τ₁ τ₂ ω : List (Strand m)} (p : PWord J r.wordIn α)
    (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₁) (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₁ ω)
    (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₂) (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (he₁ : ℓ i.castSucc = e₁) (he₂ : ℓ i.succ = e₂)
    (ρ : List (Strand m)) (hα : α.Perm (windowIn (r := r) e₁ e₂ ρ)) (hω : ω.Perm (windowOut (r := r) e₁ e₂ ρ))
    (hin : (windowIn (r := r) e₁ e₂ ρ).Nodup) (hout : (windowOut (r := r) e₁ e₂ ρ).Nodup)
    (disj₁ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂) (disj₂ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁)
    {A A' : B} (hA : A = tensorStrands J.toInterp.obj r.wordIn) (hA' : A' = tensorStrands J.toInterp.obj r.wordOut) :
    CastConj
      (eqToHom hA ◁ ((((PWord.toChain p).eval ≫ permCell J.toInterp.obj hα hin) ◁
        (standardSwap J.toInterp e₁ e₂ ρ ▷ (permCell J.toInterp.obj hω.symm (hω.nodup_iff.2 hout) ≫ (PWord.toChain q).eval))) ▷
        eqToHom hA'.symm))
      (SwapWindow.cellAt (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂) hA hA') := by
  subst he₁ he₂
  show CastConj _ (eqToHom hA ◁ ((eqToHom _ ≫ (((PWord.toChain p).eval ≫ permCell J.toInterp.obj hα hin) ◁
        (standardSwap J.toInterp _ _ ρ ▷ (permCell J.toInterp.obj hω.symm (hω.nodup_iff.2 hout) ≫ (PWord.toChain q).eval))) ≫
        eqToHom _) ▷ eqToHom hA'.symm))
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
  exact CastConj.comp_left (IsCast.whiskerLeft _ ((IsCast.eqToHom _).whiskerRight _))
    (CastConj.comp_right (CastConj.refl _) (IsCast.whiskerLeft _ ((IsCast.eqToHom _).whiskerRight _)))

/-- **Σ-std.** The window cell of a Σ step is the standard swap between ANY braid words `β`, `β'` onto and from the standard layout,
under the prefix word and before the suffix word, up to casts (D6: the window's `permCell`s are those braid words). -/
theorem Window.ofWords_cellAt_castConj {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
    {α τ₁ τ₂ ω : List (Strand m)} (p : PWord J r.wordIn α)
    (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₁) (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₁ ω)
    (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₂) (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (he₁ : ℓ i.castSucc = e₁) (he₂ : ℓ i.succ = e₂)
    (ρ : List (Strand m)) (hα : α.Perm (windowIn (r := r) e₁ e₂ ρ)) (hω : ω.Perm (windowOut (r := r) e₁ e₂ ρ))
    (hin : (windowIn (r := r) e₁ e₂ ρ).Nodup) (hout : (windowOut (r := r) e₁ e₂ ρ).Nodup)
    (disj₁ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂) (disj₂ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁)
    {A A' : B} (hA : A = tensorStrands J.toInterp.obj r.wordIn) (hA' : A' = tensorStrands J.toInterp.obj r.wordOut)
    {β : tensorStrands J.toInterp.obj α ⟶ tensorStrands J.toInterp.obj (windowIn (r := r) e₁ e₂ ρ)} (hβ : IsBraidWord J.toInterp.obj β)
    {β' : tensorStrands J.toInterp.obj (windowOut (r := r) e₁ e₂ ρ) ⟶ tensorStrands J.toInterp.obj ω} (hβ' : IsBraidWord J.toInterp.obj β') :
    CastConj
      (eqToHom hA ◁ ((((PWord.toChain p).eval ≫ β) ◁ (standardSwap J.toInterp e₁ e₂ ρ ▷ (β' ≫ (PWord.toChain q).eval))) ▷ eqToHom hA'.symm))
      (SwapWindow.cellAt (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂) hA hA') := by
  have hβe : permCell J.toInterp.obj hα hin = β :=
    IsBraidWord.eq_of_nodup (hα.nodup_iff.2 hin) (permCell_isBraidWord _ _ _) hβ
  have hβ'e : permCell J.toInterp.obj hω.symm (hω.nodup_iff.2 hout) = β' :=
    IsBraidWord.eq_of_nodup hout (permCell_isBraidWord _ _ _) hβ'
  rw [← hβe, ← hβ'e]
  exact Window.ofWords_cellAt_castConj_permCell p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂ hA hA'

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
