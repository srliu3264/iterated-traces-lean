import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The pure-braid core of the saddle exchange, abstractly

Seven theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G4 hand SX,
2026-12-02). The proof of the pure-braid core (CORE) of the saddle exchange — the proposition `SXCore A A'`,
`sxCoreZeta A A' = sxCoreFrame A A'`, of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts` — is cut here into lemmas on
letters; the facts of the symmetric monoidal bicategory enter as hypotheses. The application is `sxCore`
(`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Core`), which passes the cells and discharges the hypotheses.

## The letters

1-cells `bb`, `ai`, `a`, `p`, `p'`, `q'`, `q`, `c`, `d`, `e`, `a₂`, `β`, `ai₂` between five objects `o₁`, …, `o₅`, and isomorphisms between
their composites: the opening `S : bb ⊙ ai ≅ a₂ ⊙ β ⊙ ai₂ ⊙ p'` of a crossing, the two closings `H : a ⊙ d ≅ (p ⊙ a₂ ⊙ β) ⊙ ai₂` and
`R₁ : d ≅ ai ⊙ p ⊙ a₂ ⊙ β ⊙ ai₂` of a hexagon, three squares `n₁ : q ⊙ d ≅ c ⊙ p`, `n₂ : p' ⊙ e ≅ bb ⊙ q'`, `n₃ : q' ⊙ c ≅ d ⊙ p'`, the
pairings `νp' : p' ⊙ p ≅ 𝟙`, `νp : p ⊙ p' ≅ 𝟙`, `νq : q' ⊙ q ≅ 𝟙`, `νX : bb ⊙ d ≅ 𝟙`, `νX' : e ⊙ c ≅ 𝟙`,
`σ : (β ⊙ ai₂ ⊙ p') ⊙ (p ⊙ a₂ ⊙ β) ≅ 𝟙`, and the units and counits `ηa : 𝟙 ≅ a ⊙ ai`, `εa : ai ⊙ a ≅ 𝟙`, `ηa₂ : 𝟙 ≅ a₂ ⊙ ai₂`,
`εa₂ : ai₂ ⊙ a₂ ≅ 𝟙`. The isomorphism `ζ` is the composite with the text of `sxCoreZeta` (`S`, `νp'⁻¹`, `H⁻¹`, `n₃⁻¹`, then `n₁⁻¹`, `νq`), the
isomorphism `φ` the composite with the text of `sxCoreFrame` (`νX⁻¹`, `εa⁻¹`, the first four cells of `ζ`, `νp`, `εa`, `n₂⁻¹`, `νX'`).

## The theorems

* `core_zetaForm` (step A, the Z-form): from `h2` — the squares `n₁`, `n₃` pasted and closed by `νp'` are `νq` — the 2-cell of `ζ` is
  `S ▷ p ; x ◁ νp' ; νp'⁻¹ ▷ x ; p' ◁ H⁻¹` with `x = a₂ ⊙ β ⊙ ai₂`.
* `core_frameForm` (step B, the F-form): from `h1` — `νX'` behind `p'` is the pasting of `n₂`, `n₃` closed by `νX` — and `h3` — the two ways to
  cancel in `p ⊙ p' ⊙ p` agree — the 2-cell of `φ` is: `νX⁻¹` and `εa⁻¹` inserted, `S` on the inserted crossing, `H⁻¹`, `εa`, `νX`.
* `core_hexagonClosings` (step C): if `H` is `R₁` whiskered by `a` with `a ⊙ ai` removed by `ηa⁻¹` (`h8`), then `ai ◁ H` is `εa` followed by `R₁`,
  given the zigzag `zigA` of `(ηa, εa)`.
* `core_syllepticCancel` (step D): from `h5` — "`εa₂⁻¹`, `R₁⁻¹`, `νX`" on `bb ⊙ ai ⊙ (p ⊙ a₂ ⊙ β)` is "`S`, then `σ`" — and the zigzag `zig₂id` of
  `(ηa₂, εa₂)`: `bb ◁ R₁⁻¹ ; νX` is `S`, then `σ` between `a₂` and `ai₂`, then `ηa₂⁻¹`.
* `core_assembly` (step G, on packaged cells `W`, `x`, `T`): if a cancellation `Λ` is `S` followed by a pairing `σt` (`ha`), an insertion `ι`
  is inverse to `H` followed by `σt` (`hb`), and `σt` satisfies the exchange `hZ`, then `ι ; Λ` is `S ; νp' ; νp'⁻¹ ; H⁻¹`.
* `core_zetaForm_eq_frameForm`: steps C, D, G assembled — the Z-form of step A is the F-form of step B, the exchange `hZ` of the pairing
  `σt = a₂ ◁ (σ ▷ ai₂) ; ηa₂⁻¹` being a hypothesis.
* `core_main`: `ζ = φ` as isomorphisms, given the eight relations `h1`, `h2`, `h3`, `h5`, `h8`, `zigA`, `zig₂id`, `hZ`.

**The class.** Every theorem binds `[Bicategory C]` and nothing else.

**Proof.** Each step is a chain of re-bracketings by the tactic `bicategory` around uses of its hypotheses and of the interchange law
(`whisker_exchange`, Mathlib; ten uses in the module). `core_main` is `Iso.ext` of `core_zetaForm`, `core_zetaForm_eq_frameForm` and `core_frameForm` composed.

**Source.** No document states them; they are the bookkeeping of the proof of (CORE), separated from the monoidal bicategory so that
each step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.SXCoreAbstract

/-- **Step A (the Z-form).** `ζ` is: open the given crossing (`S`), cancel `p' ⊙ p` behind (`νp'`), insert `p' ⊙ p` in front (`νp'⁻¹`),
close by the hexagon (`H⁻¹`). The last three cells of `ζ` (`n₃⁻¹`, `n₁⁻¹`, `νq`) are `d ◁ νp'` by `h2`; two interchanges. -/
theorem core_zetaForm {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ o₅ : C}
    {bb : o₁ ⟶ o₂} {ai : o₂ ⟶ o₃} {a : o₃ ⟶ o₂} {p : o₃ ⟶ o₁} {p' : o₁ ⟶ o₃} {q' : o₂ ⟶ o₄} {q : o₄ ⟶ o₂}
    {c : o₄ ⟶ o₃} {d : o₂ ⟶ o₁} {a₂ : o₁ ⟶ o₅} {β : o₅ ⟶ o₅} {ai₂ : o₅ ⟶ o₁}
    (S : bb ≫ ai ≅ a₂ ≫ β ≫ ai₂ ≫ p') (νp' : p' ≫ p ≅ 𝟙 o₁) (H : a ≫ d ≅ (p ≫ a₂ ≫ β) ≫ ai₂)
    (n₃ : q' ≫ c ≅ d ≫ p') (n₁ : q ≫ d ≅ c ≫ p) (νq : q' ≫ q ≅ 𝟙 o₂)
    (h2 : ((α_ q' q d).hom ≫ q' ◁ n₁.hom ≫ (α_ q' c p).inv ≫ n₃.hom ▷ p ≫ (α_ d p' p).hom) ≫ d ◁ νp'.hom =
      νq.hom ▷ d ≫ (λ_ d).hom ≫ (ρ_ d).inv) :
    (Iso.refl (bb ≫ (ai ≫ p)) ≪⊗≫ whiskerRightIso (S ≪⊗≫ whiskerRightIso νp'.symm (a₂ ≫ β ≫ ai₂ ≫ p') ≪⊗≫
          whiskerLeftIso p' (whiskerRightIso H.symm p') ≪⊗≫ whiskerLeftIso (p' ≫ a) n₃.symm ≪⊗≫
          Iso.refl (p' ≫ a ≫ q' ≫ c)) p ≪⊗≫
        whiskerLeftIso (p' ≫ a ≫ q') n₁.symm ≪⊗≫ whiskerLeftIso (p' ≫ a) (whiskerRightIso νq d) ≪⊗≫
        Iso.refl (p' ≫ (a ≫ d))).hom =
      𝟙 _ ⊗≫ S.hom ▷ p ⊗≫ (a₂ ≫ β ≫ ai₂) ◁ νp'.hom ⊗≫ νp'.inv ▷ (a₂ ≫ β ≫ ai₂) ⊗≫ p' ◁ H.inv ⊗≫
        𝟙 (p' ≫ (a ≫ d)) := by
  have hP : (α_ d p' p).inv ≫ n₃.inv ▷ p ≫ (α_ q' c p).hom ≫ q' ◁ n₁.inv ≫ (α_ q' q d).inv ≫ νq.hom ▷ d ≫
      (λ_ d).hom ≫ (ρ_ d).inv = d ◁ νp'.hom := by
    rw [← h2]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc,
      whiskerLeft_inv_hom_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
    BicategoricalCoherence.iso]
  calc _ = 𝟙 _ ⊗≫ S.hom ▷ p ⊗≫ νp'.inv ▷ ((a₂ ≫ β ≫ ai₂) ≫ p' ≫ p) ⊗≫ p' ◁ (H.inv ▷ (p' ≫ p)) ⊗≫
          (p' ≫ a) ◁ ((α_ d p' p).inv ≫ n₃.inv ▷ p ≫ (α_ q' c p).hom ≫ q' ◁ n₁.inv ≫ (α_ q' q d).inv ≫ νq.hom ▷ d ≫
            (λ_ d).hom ≫ (ρ_ d).inv) ⊗≫ 𝟙 (p' ≫ (a ≫ d)) := by
        simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        bicategory
    _ = 𝟙 _ ⊗≫ S.hom ▷ p ⊗≫ νp'.inv ▷ ((a₂ ≫ β ≫ ai₂) ≫ p' ≫ p) ⊗≫
          p' ◁ (H.inv ▷ (p' ≫ p) ≫ (a ≫ d) ◁ νp'.hom) ⊗≫ 𝟙 (p' ≫ (a ≫ d)) := by
        rw [hP]
        bicategory
    _ = 𝟙 _ ⊗≫ S.hom ▷ p ⊗≫ νp'.inv ▷ ((a₂ ≫ β ≫ ai₂) ≫ p' ≫ p) ⊗≫
          p' ◁ (((p ≫ a₂ ≫ β) ≫ ai₂) ◁ νp'.hom ≫ H.inv ▷ 𝟙 o₁) ⊗≫ 𝟙 (p' ≫ (a ≫ d)) := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ S.hom ▷ p ⊗≫ (νp'.inv ▷ ((a₂ ≫ β ≫ ai₂) ≫ p' ≫ p) ≫ (p' ≫ p) ◁ ((a₂ ≫ β ≫ ai₂) ◁ νp'.hom)) ⊗≫
          p' ◁ H.inv ⊗≫ 𝟙 (p' ≫ (a ≫ d)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ S.hom ▷ p ⊗≫ (𝟙 o₁ ◁ ((a₂ ≫ β ≫ ai₂) ◁ νp'.hom) ≫ νp'.inv ▷ ((a₂ ≫ β ≫ ai₂) ≫ 𝟙 o₁)) ⊗≫
          p' ◁ H.inv ⊗≫ 𝟙 (p' ≫ (a ≫ d)) := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- **Step B (the F-form).** `φ` (the abstract `sxCoreFrame`) is: insert `bb ⊙ d` behind (`νX⁻¹`), insert `ai ⊙ a` (`εa⁻¹`), open the
INSERTED crossing (`S`), close `(given p) ⊙ a₂ ⊙ β ⊙ ai₂` by the hexagon (`H⁻¹`), remove `ai ⊙ a` (`εa`), cancel `(given bb) ⊙ d` (`νX`).
`h1` (the modification axiom of the syllepsis at `p'`) turns `n₂⁻¹ ; νX'` into `n₃ ; νX`, `n₃` cancels the last cell of `Θ` after two
interchanges; `h3` (the symmetry axiom) makes "insert `p' ⊙ p` behind the given `p`, cancel `(given p) ⊙ p'`" the identity, after
one interchange with `H⁻¹`. -/
theorem core_frameForm {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ o₅ : C}
    {bb : o₁ ⟶ o₂} {ai : o₂ ⟶ o₃} {a : o₃ ⟶ o₂} {p : o₃ ⟶ o₁} {p' : o₁ ⟶ o₃} {q' : o₂ ⟶ o₄}
    {c : o₄ ⟶ o₃} {d : o₂ ⟶ o₁} {e : o₃ ⟶ o₄} {a₂ : o₁ ⟶ o₅} {β : o₅ ⟶ o₅} {ai₂ : o₅ ⟶ o₁}
    (S : bb ≫ ai ≅ a₂ ≫ β ≫ ai₂ ≫ p') (νp' : p' ≫ p ≅ 𝟙 o₁) (H : a ≫ d ≅ (p ≫ a₂ ≫ β) ≫ ai₂)
    (n₃ : q' ≫ c ≅ d ≫ p') (n₂ : p' ≫ e ≅ bb ≫ q') (νp : p ≫ p' ≅ 𝟙 o₃) (νX : bb ≫ d ≅ 𝟙 o₁)
    (νX' : e ≫ c ≅ 𝟙 o₃) (εa : ai ≫ a ≅ 𝟙 o₂)
    (h1 : p' ◁ νX'.hom ≫ (ρ_ p').hom ≫ (λ_ p').inv =
      ((α_ p' e c).inv ≫ n₂.hom ▷ c ≫ (α_ bb q' c).hom ≫ bb ◁ n₃.hom ≫ (α_ bb d p').inv) ≫ νX.hom ▷ p')
    (h3 : νp.hom ▷ p ≫ (λ_ p).hom = (α_ p p' p).hom ≫ p ◁ νp'.hom ≫ (ρ_ p).hom) :
    (Iso.refl (bb ≫ (ai ≫ p)) ≪⊗≫ whiskerLeftIso (bb ≫ ai ≫ p) νX.symm ≪⊗≫
        whiskerLeftIso (bb ≫ ai ≫ p ≫ bb) (whiskerRightIso εa.symm d) ≪⊗≫
        whiskerLeftIso (bb ≫ ai ≫ p)
          (whiskerRightIso (S ≪⊗≫ whiskerRightIso νp'.symm (a₂ ≫ β ≫ ai₂ ≫ p') ≪⊗≫
            whiskerLeftIso p' (whiskerRightIso H.symm p') ≪⊗≫ whiskerLeftIso (p' ≫ a) n₃.symm ≪⊗≫
            Iso.refl (p' ≫ a ≫ q' ≫ c)) (a ≫ d)) ≪⊗≫
        whiskerLeftIso (bb ≫ ai) (whiskerRightIso νp (a ≫ q' ≫ c ≫ a ≫ d)) ≪⊗≫
        whiskerLeftIso bb (whiskerRightIso εa (q' ≫ c ≫ a ≫ d)) ≪⊗≫
        whiskerRightIso n₂.symm (c ≫ a ≫ d) ≪⊗≫
        whiskerLeftIso p' (whiskerRightIso νX' (a ≫ d)) ≪⊗≫
        Iso.refl (p' ≫ (a ≫ d))).hom =
      𝟙 _ ⊗≫ (bb ≫ ai ≫ p) ◁ νX.inv ⊗≫ (bb ≫ ai ≫ p ≫ bb) ◁ (εa.inv ▷ d) ⊗≫
        (bb ≫ ai ≫ p) ◁ (S.hom ▷ (a ≫ d)) ⊗≫ (bb ≫ ai) ◁ (H.inv ▷ (p' ≫ a ≫ d)) ⊗≫
        bb ◁ (εa.hom ▷ (d ≫ p' ≫ a ≫ d)) ⊗≫ νX.hom ▷ (p' ≫ a ≫ d) ⊗≫ 𝟙 (p' ≫ (a ≫ d)) := by
  have h1a : p' ◁ νX'.hom ≫ (ρ_ p').hom =
      ((α_ p' e c).inv ≫ n₂.hom ▷ c ≫ (α_ bb q' c).hom ≫ bb ◁ n₃.hom ≫ (α_ bb d p').inv) ≫ νX.hom ▷ p' ≫
        (λ_ p').hom := by
    have := congrArg (· ≫ (λ_ p').hom) h1
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using this
  have h1b : bb ◁ n₃.inv ≫ (α_ bb q' c).inv ≫ n₂.inv ▷ c ≫ (α_ p' e c).hom ≫ p' ◁ νX'.hom ≫ (ρ_ p').hom =
      (α_ bb d p').inv ≫ νX.hom ▷ p' ≫ (λ_ p').hom := by
    rw [h1a]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc,
      whiskerLeft_inv_hom_assoc]
  have h3a : p ◁ νp'.inv ≫ (α_ p p' p).inv ≫ νp.hom ▷ p = (ρ_ p).hom ≫ (λ_ p).inv := by
    have := congrArg (fun t => p ◁ νp'.inv ≫ (α_ p p' p).inv ≫ t ≫ (λ_ p).inv) h3
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
      using this
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
    BicategoricalCoherence.iso]
  calc _ = 𝟙 _ ⊗≫ (bb ≫ ai ≫ p) ◁ νX.inv ⊗≫ (bb ≫ ai ≫ p ≫ bb) ◁ (εa.inv ▷ d) ⊗≫
          (bb ≫ ai ≫ p) ◁ (S.hom ▷ (a ≫ d)) ⊗≫ (bb ≫ ai ≫ p) ◁ (νp'.inv ▷ ((a₂ ≫ β ≫ ai₂) ≫ p' ≫ a ≫ d)) ⊗≫
          ((bb ≫ ai ≫ p) ≫ p') ◁ (H.inv ▷ (p' ≫ a ≫ d)) ⊗≫
          (bb ≫ ai) ◁ ((p ≫ p') ◁ (a ◁ (n₃.inv ▷ (a ≫ d))) ≫ νp.hom ▷ (a ≫ (q' ≫ c) ≫ a ≫ d)) ⊗≫
          bb ◁ (εa.hom ▷ (q' ≫ c ≫ a ≫ d)) ⊗≫ n₂.inv ▷ (c ≫ a ≫ d) ⊗≫ p' ◁ (νX'.hom ▷ (a ≫ d)) ⊗≫
          𝟙 (p' ≫ (a ≫ d)) := by
        simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        bicategory
    _ = 𝟙 _ ⊗≫ (bb ≫ ai ≫ p) ◁ νX.inv ⊗≫ (bb ≫ ai ≫ p ≫ bb) ◁ (εa.inv ▷ d) ⊗≫
          (bb ≫ ai ≫ p) ◁ (S.hom ▷ (a ≫ d)) ⊗≫ (bb ≫ ai ≫ p) ◁ (νp'.inv ▷ ((a₂ ≫ β ≫ ai₂) ≫ p' ≫ a ≫ d)) ⊗≫
          ((bb ≫ ai ≫ p) ≫ p') ◁ (H.inv ▷ (p' ≫ a ≫ d)) ⊗≫
          (bb ≫ ai) ◁ (νp.hom ▷ (a ≫ (d ≫ p') ≫ a ≫ d) ≫ 𝟙 o₃ ◁ (a ◁ (n₃.inv ▷ (a ≫ d)))) ⊗≫
          bb ◁ (εa.hom ▷ (q' ≫ c ≫ a ≫ d)) ⊗≫ n₂.inv ▷ (c ≫ a ≫ d) ⊗≫ p' ◁ (νX'.hom ▷ (a ≫ d)) ⊗≫
          𝟙 (p' ≫ (a ≫ d)) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (bb ≫ ai ≫ p) ◁ νX.inv ⊗≫ (bb ≫ ai ≫ p ≫ bb) ◁ (εa.inv ▷ d) ⊗≫
          (bb ≫ ai ≫ p) ◁ (S.hom ▷ (a ≫ d)) ⊗≫ (bb ≫ ai ≫ p) ◁ (νp'.inv ▷ ((a₂ ≫ β ≫ ai₂) ≫ p' ≫ a ≫ d)) ⊗≫
          ((bb ≫ ai ≫ p) ≫ p') ◁ (H.inv ▷ (p' ≫ a ≫ d)) ⊗≫
          (bb ≫ ai) ◁ (νp.hom ▷ (a ≫ (d ≫ p') ≫ a ≫ d)) ⊗≫
          bb ◁ ((ai ≫ a) ◁ (n₃.inv ▷ (a ≫ d)) ≫ εa.hom ▷ ((q' ≫ c) ≫ a ≫ d)) ⊗≫
          n₂.inv ▷ (c ≫ a ≫ d) ⊗≫ p' ◁ (νX'.hom ▷ (a ≫ d)) ⊗≫ 𝟙 (p' ≫ (a ≫ d)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (bb ≫ ai ≫ p) ◁ νX.inv ⊗≫ (bb ≫ ai ≫ p ≫ bb) ◁ (εa.inv ▷ d) ⊗≫
          (bb ≫ ai ≫ p) ◁ (S.hom ▷ (a ≫ d)) ⊗≫ (bb ≫ ai ≫ p) ◁ (νp'.inv ▷ ((a₂ ≫ β ≫ ai₂) ≫ p' ≫ a ≫ d)) ⊗≫
          ((bb ≫ ai ≫ p) ≫ p') ◁ (H.inv ▷ (p' ≫ a ≫ d)) ⊗≫
          (bb ≫ ai) ◁ (νp.hom ▷ (a ≫ (d ≫ p') ≫ a ≫ d)) ⊗≫
          bb ◁ (εa.hom ▷ ((d ≫ p') ≫ a ≫ d) ≫ 𝟙 o₂ ◁ (n₃.inv ▷ (a ≫ d))) ⊗≫
          n₂.inv ▷ (c ≫ a ≫ d) ⊗≫ p' ◁ (νX'.hom ▷ (a ≫ d)) ⊗≫ 𝟙 (p' ≫ (a ≫ d)) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (bb ≫ ai ≫ p) ◁ νX.inv ⊗≫ (bb ≫ ai ≫ p ≫ bb) ◁ (εa.inv ▷ d) ⊗≫
          (bb ≫ ai ≫ p) ◁ (S.hom ▷ (a ≫ d)) ⊗≫ (bb ≫ ai ≫ p) ◁ (νp'.inv ▷ ((a₂ ≫ β ≫ ai₂) ≫ p' ≫ a ≫ d)) ⊗≫
          ((bb ≫ ai ≫ p) ≫ p') ◁ (H.inv ▷ (p' ≫ a ≫ d)) ⊗≫
          (bb ≫ ai) ◁ (νp.hom ▷ (a ≫ (d ≫ p') ≫ a ≫ d)) ⊗≫
          bb ◁ (εa.hom ▷ ((d ≫ p') ≫ a ≫ d)) ⊗≫
          (bb ◁ n₃.inv ≫ (α_ bb q' c).inv ≫ n₂.inv ▷ c ≫ (α_ p' e c).hom ≫ p' ◁ νX'.hom ≫ (ρ_ p').hom) ▷ (a ≫ d) ⊗≫
          𝟙 (p' ≫ (a ≫ d)) := by
        simp only [whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (bb ≫ ai ≫ p) ◁ νX.inv ⊗≫ (bb ≫ ai ≫ p ≫ bb) ◁ (εa.inv ▷ d) ⊗≫
          (bb ≫ ai ≫ p) ◁ (S.hom ▷ (a ≫ d)) ⊗≫
          (bb ≫ ai) ◁ (p ◁ (νp'.inv ▷ ((a₂ ≫ β ≫ ai₂) ≫ p' ≫ a ≫ d))) ⊗≫
          (bb ≫ ai) ◁ ((p ≫ p') ◁ (H.inv ▷ (p' ≫ a ≫ d)) ≫ νp.hom ▷ ((a ≫ d) ≫ p' ≫ a ≫ d)) ⊗≫
          bb ◁ (εa.hom ▷ ((d ≫ p') ≫ a ≫ d)) ⊗≫ νX.hom ▷ (p' ≫ a ≫ d) ⊗≫ 𝟙 (p' ≫ (a ≫ d)) := by
        rw [h1b]
        simp only [whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (bb ≫ ai ≫ p) ◁ νX.inv ⊗≫ (bb ≫ ai ≫ p ≫ bb) ◁ (εa.inv ▷ d) ⊗≫
          (bb ≫ ai ≫ p) ◁ (S.hom ▷ (a ≫ d)) ⊗≫
          (bb ≫ ai) ◁ (p ◁ (νp'.inv ▷ ((a₂ ≫ β ≫ ai₂) ≫ p' ≫ a ≫ d))) ⊗≫
          (bb ≫ ai) ◁ (νp.hom ▷ (((p ≫ a₂ ≫ β) ≫ ai₂) ≫ p' ≫ a ≫ d) ≫ 𝟙 o₃ ◁ (H.inv ▷ (p' ≫ a ≫ d))) ⊗≫
          bb ◁ (εa.hom ▷ ((d ≫ p') ≫ a ≫ d)) ⊗≫ νX.hom ▷ (p' ≫ a ≫ d) ⊗≫ 𝟙 (p' ≫ (a ≫ d)) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (bb ≫ ai ≫ p) ◁ νX.inv ⊗≫ (bb ≫ ai ≫ p ≫ bb) ◁ (εa.inv ▷ d) ⊗≫
          (bb ≫ ai ≫ p) ◁ (S.hom ▷ (a ≫ d)) ⊗≫
          (bb ≫ ai) ◁ ((p ◁ νp'.inv ≫ (α_ p p' p).inv ≫ νp.hom ▷ p) ▷ ((a₂ ≫ β ≫ ai₂) ≫ p' ≫ a ≫ d)) ⊗≫
          (bb ≫ ai) ◁ (H.inv ▷ (p' ≫ a ≫ d)) ⊗≫
          bb ◁ (εa.hom ▷ ((d ≫ p') ≫ a ≫ d)) ⊗≫ νX.hom ▷ (p' ≫ a ≫ d) ⊗≫ 𝟙 (p' ≫ (a ≫ d)) := by
        simp only [whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = _ := by
        rw [h3a]
        bicategory

/-- **Step G (the assembly, on packaged cells).** Letters `W` (the given crossing with its `a•`), `x` (the opened crossing), `T`
(the closed hexagon side), cells `σt : (x p')(p x) ⟹ 1` (the strands' pairing), `ι : 1 ⟹ (x p') T` (the insertion of the frame
side), `Λ : W (p x) ⟹ 1` (its cancellation). If `Λ` is `S` then `σt` (`ha`), `ι` is inverse to `H` then `σt` (`hb`), and `σt`
satisfies the exchange `hZ` on `(x p')(p x)(p' p x)`, then the F-form `ι ; Λ` is the Z-form `S ; ν ; ν⁻¹ ; H⁻¹`. Two interchanges. -/
theorem core_assembly {C : Type u} [Bicategory.{w, v} C] {o₁ o₃ : C}
    {W : o₁ ⟶ o₃} {p : o₃ ⟶ o₁} {p' : o₁ ⟶ o₃} {x : o₁ ⟶ o₁} {T : o₃ ⟶ o₁}
    (S : W ≅ x ≫ p') (H : T ≅ p ≫ x) (νp' : p' ≫ p ≅ 𝟙 o₁)
    (σt : (x ≫ p') ≫ (p ≫ x) ⟶ 𝟙 o₁) (ι : 𝟙 o₁ ⟶ (x ≫ p') ≫ T) (Λ : W ≫ (p ≫ x) ⟶ 𝟙 o₁)
    (ha : Λ = S.hom ▷ (p ≫ x) ≫ σt)
    (hb : ι ≫ (x ≫ p') ◁ H.hom ≫ σt = 𝟙 (𝟙 o₁))
    (hZ : 𝟙 (((x ≫ p') ≫ (p ≫ x)) ≫ (p' ≫ p ≫ x)) ⊗≫ σt ▷ (p' ≫ p ≫ x) ⊗≫ 𝟙 (p' ≫ p ≫ x) =
      𝟙 _ ⊗≫ (x ≫ p' ≫ p) ◁ σt ⊗≫ x ◁ νp'.hom ⊗≫ νp'.inv ▷ x ⊗≫ 𝟙 (p' ≫ p ≫ x)) :
    𝟙 (W ≫ p) ⊗≫ (W ≫ p) ◁ ι ⊗≫ Λ ▷ (p' ≫ T) ⊗≫ 𝟙 (p' ≫ T) =
      𝟙 _ ⊗≫ S.hom ▷ p ⊗≫ x ◁ νp'.hom ⊗≫ νp'.inv ▷ x ⊗≫ p' ◁ H.inv ⊗≫ 𝟙 (p' ≫ T) := by
  have hH : 𝟙 (((x ≫ p') ≫ (p ≫ x)) ≫ (p' ≫ T)) ⊗≫ σt ▷ (p' ≫ T) ⊗≫ 𝟙 (p' ≫ T) =
      𝟙 _ ⊗≫ ((x ≫ p') ≫ (p ≫ x)) ◁ (p' ◁ H.hom) ⊗≫
        (𝟙 (((x ≫ p') ≫ (p ≫ x)) ≫ (p' ≫ p ≫ x)) ⊗≫ σt ▷ (p' ≫ p ≫ x) ⊗≫ 𝟙 (p' ≫ p ≫ x)) ⊗≫ p' ◁ H.inv ⊗≫
        𝟙 (p' ≫ T) := by
    symm
    calc _ = 𝟙 _ ⊗≫ (((x ≫ p') ≫ (p ≫ x)) ◁ (p' ◁ H.hom) ≫ σt ▷ (p' ≫ (p ≫ x))) ⊗≫ p' ◁ H.inv ⊗≫ 𝟙 (p' ≫ T) := by
          bicategory
      _ = 𝟙 _ ⊗≫ (σt ▷ (p' ≫ T) ≫ 𝟙 o₁ ◁ (p' ◁ H.hom)) ⊗≫ p' ◁ H.inv ⊗≫ 𝟙 (p' ≫ T) := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ σt ▷ (p' ≫ T) ⊗≫ p' ◁ (H.hom ≫ H.inv) ⊗≫ 𝟙 (p' ≫ T) := by
          simp only [whiskerLeft_comp]
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id]
          bicategory
  subst ha
  calc _ = 𝟙 _ ⊗≫ (W ◁ (p ◁ ι) ≫ S.hom ▷ (p ≫ (x ≫ p') ≫ T)) ⊗≫
          (𝟙 (((x ≫ p') ≫ (p ≫ x)) ≫ (p' ≫ T)) ⊗≫ σt ▷ (p' ≫ T) ⊗≫ 𝟙 (p' ≫ T)) ⊗≫ 𝟙 (p' ≫ T) := by
        simp only [comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (S.hom ▷ (p ≫ 𝟙 o₁) ≫ (x ≫ p') ◁ (p ◁ ι)) ⊗≫
          (𝟙 (((x ≫ p') ≫ (p ≫ x)) ≫ (p' ≫ T)) ⊗≫ σt ▷ (p' ≫ T) ⊗≫ 𝟙 (p' ≫ T)) ⊗≫ 𝟙 (p' ≫ T) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ S.hom ▷ p ⊗≫ (x ≫ p' ≫ p) ◁ ι ⊗≫ ((x ≫ p' ≫ p) ≫ (x ≫ p')) ◁ H.hom ⊗≫
          (𝟙 (((x ≫ p') ≫ (p ≫ x)) ≫ (p' ≫ p ≫ x)) ⊗≫ σt ▷ (p' ≫ p ≫ x) ⊗≫ 𝟙 (p' ≫ p ≫ x)) ⊗≫ p' ◁ H.inv ⊗≫
          𝟙 (p' ≫ T) := by
        rw [hH]
        bicategory
    _ = 𝟙 _ ⊗≫ S.hom ▷ p ⊗≫ (x ≫ p' ≫ p) ◁ (ι ≫ (x ≫ p') ◁ H.hom ≫ σt) ⊗≫ x ◁ νp'.hom ⊗≫ νp'.inv ▷ x ⊗≫
          p' ◁ H.inv ⊗≫ 𝟙 (p' ≫ T) := by
        rw [hZ]
        simp only [whiskerLeft_comp]
        bicategory
    _ = _ := by
        rw [hb]
        bicategory

/-- **Step C (the two closings of the hexagon).** If `H` is `R₁` whiskered by `a` with `a ⊙ ai` removed by `ηa⁻¹` (`h8`: the shape of
`SXGlueR`), then `ai ◁ H` is `εa` followed by `R₁`: one interchange and the zigzag `zigA` of `a ⊣ ai`. -/
theorem core_hexagonClosings {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₅ : C}
    {ai : o₂ ⟶ o₃} {a : o₃ ⟶ o₂} {p : o₃ ⟶ o₁} {d : o₂ ⟶ o₁} {a₂ : o₁ ⟶ o₅} {β : o₅ ⟶ o₅} {ai₂ : o₅ ⟶ o₁}
    (ηa : 𝟙 o₃ ≅ a ≫ ai) (εa : ai ≫ a ≅ 𝟙 o₂)
    (zigA : ai ◁ ηa.hom ≫ (α_ ai a ai).inv ≫ εa.hom ▷ ai = (ρ_ ai).hom ≫ (λ_ ai).inv)
    (H : a ≫ d ≅ (p ≫ a₂ ≫ β) ≫ ai₂) (R₁ : d ≅ ai ≫ p ≫ a₂ ≫ β ≫ ai₂)
    (h8 : H = whiskerLeftIso a R₁ ≪⊗≫ whiskerRightIso ηa.symm (p ≫ a₂ ≫ β ≫ ai₂) ≪⊗≫
      Iso.refl ((p ≫ a₂ ≫ β) ≫ ai₂)) :
    𝟙 (ai ≫ a ≫ d) ⊗≫ ai ◁ H.hom ⊗≫ 𝟙 (ai ≫ p ≫ a₂ ≫ β ≫ ai₂) = 𝟙 _ ⊗≫ εa.hom ▷ d ⊗≫ R₁.hom := by
  have zigA' : εa.hom ▷ ai = (α_ ai a ai).hom ≫ ai ◁ ηa.inv ≫ (ρ_ ai).hom ≫ (λ_ ai).inv := by
    rw [← zigA]
    simp only [whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc]
  subst h8
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
    BicategoricalCoherence.iso]
  calc _ = 𝟙 _ ⊗≫ (ai ≫ a) ◁ R₁.hom ⊗≫
          ((α_ ai a ai).hom ≫ ai ◁ ηa.inv ≫ (ρ_ ai).hom ≫ (λ_ ai).inv) ▷ (p ≫ a₂ ≫ β ≫ ai₂) ⊗≫
          𝟙 (ai ≫ p ≫ a₂ ≫ β ≫ ai₂) := by
        simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        bicategory
    _ = 𝟙 _ ⊗≫ ((ai ≫ a) ◁ R₁.hom ≫ εa.hom ▷ (ai ≫ p ≫ a₂ ≫ β ≫ ai₂)) ⊗≫ 𝟙 (ai ≫ p ≫ a₂ ≫ β ≫ ai₂) := by
        rw [← zigA']
        bicategory
    _ = 𝟙 _ ⊗≫ (εa.hom ▷ d ≫ 𝟙 o₂ ◁ R₁.hom) ⊗≫ 𝟙 (ai ≫ p ≫ a₂ ≫ β ≫ ai₂) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **Step D (the sylleptic lemma without its trailing associator).** From `h5` (the shape of the landed
`syllepsis_hexS_counit_form_varFirst`): "close the strands by `R₁⁻¹`, cancel by `νX`" on `bb ⊙ ai ⊙ p ⊙ a₂ ⊙ β ⊙ ai₂` is "open the
given crossing by `S`, cancel the strands by `σ`, remove `a₂ ⊙ ai₂` by `ηa₂⁻¹`": `h5` whiskered by `ai₂`, one interchange, the zigzag
of `a₂ ⊣ ai₂` (`zig₂id`). -/
theorem core_syllepticCancel {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₅ : C}
    {bb : o₁ ⟶ o₂} {ai : o₂ ⟶ o₃} {p : o₃ ⟶ o₁} {p' : o₁ ⟶ o₃} {d : o₂ ⟶ o₁}
    {a₂ : o₁ ⟶ o₅} {β : o₅ ⟶ o₅} {ai₂ : o₅ ⟶ o₁}
    (S : bb ≫ ai ≅ a₂ ≫ β ≫ ai₂ ≫ p') (R₁ : d ≅ ai ≫ p ≫ a₂ ≫ β ≫ ai₂) (νX : bb ≫ d ≅ 𝟙 o₁)
    (εa₂ : ai₂ ≫ a₂ ≅ 𝟙 o₅) (ηa₂ : 𝟙 o₁ ≅ a₂ ≫ ai₂) (σ : (β ≫ ai₂ ≫ p') ≫ (p ≫ a₂ ≫ β) ≅ 𝟙 o₅)
    (zig₂id : (λ_ ai₂).inv ≫ εa₂.inv ▷ ai₂ ≫ (α_ ai₂ a₂ ai₂).hom ≫ ai₂ ◁ ηa₂.inv ≫ (ρ_ ai₂).hom = 𝟙 ai₂)
    (h5 : 𝟙 (bb ≫ ai ≫ (p ≫ a₂ ≫ β)) ⊗≫ (bb ≫ ai ≫ (p ≫ a₂ ≫ β)) ◁ εa₂.inv ⊗≫ bb ◁ (R₁.inv ▷ a₂) ⊗≫
        νX.hom ▷ a₂ ⊗≫ 𝟙 a₂ =
      𝟙 _ ⊗≫ S.hom ▷ (p ≫ a₂ ≫ β) ⊗≫ a₂ ◁ σ.hom ⊗≫ 𝟙 a₂) :
    𝟙 ((bb ≫ ai) ≫ (p ≫ (a₂ ≫ β ≫ ai₂))) ⊗≫ (bb ◁ R₁.inv ≫ νX.hom) =
      𝟙 _ ⊗≫ S.hom ▷ (p ≫ (a₂ ≫ β ≫ ai₂)) ⊗≫ a₂ ◁ (σ.hom ▷ ai₂) ⊗≫ ηa₂.inv := by
  symm
  calc _ = 𝟙 _ ⊗≫ (𝟙 (bb ≫ ai ≫ (p ≫ a₂ ≫ β)) ⊗≫ S.hom ▷ (p ≫ a₂ ≫ β) ⊗≫ a₂ ◁ σ.hom ⊗≫ 𝟙 a₂) ▷ ai₂ ⊗≫
          ηa₂.inv := by
        simp only [comp_whiskerRight, bicategoricalComp, Category.assoc]
        bicategory
    _ = 𝟙 _ ⊗≫ (bb ≫ ai ≫ (p ≫ a₂ ≫ β)) ◁ (εa₂.inv ▷ ai₂) ⊗≫
          ((bb ◁ R₁.inv ≫ νX.hom) ▷ (a₂ ≫ ai₂) ≫ 𝟙 o₁ ◁ ηa₂.inv) ⊗≫ 𝟙 (𝟙 o₁) := by
        rw [← h5]
        simp only [comp_whiskerRight, bicategoricalComp, Category.assoc]
        bicategory
    _ = 𝟙 _ ⊗≫ (bb ≫ ai ≫ (p ≫ a₂ ≫ β)) ◁ (εa₂.inv ▷ ai₂) ⊗≫
          ((bb ≫ ai ≫ p ≫ a₂ ≫ β ≫ ai₂) ◁ ηa₂.inv ≫ (bb ◁ R₁.inv ≫ νX.hom) ▷ 𝟙 o₁) ⊗≫ 𝟙 (𝟙 o₁) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (bb ≫ ai ≫ (p ≫ a₂ ≫ β)) ◁
            ((λ_ ai₂).inv ≫ εa₂.inv ▷ ai₂ ≫ (α_ ai₂ a₂ ai₂).hom ≫ ai₂ ◁ ηa₂.inv ≫ (ρ_ ai₂).hom) ⊗≫
          (bb ◁ R₁.inv ≫ νX.hom) := by
        simp only [whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = _ := by
        rw [zig₂id]
        bicategory

/-- **The Z-form is the F-form** (steps C, D, G assembled; the exchange `hZ` of the strands' pairing is a hypothesis: `core_pairingExchange`).
`ι` (insert `bb ⊙ d`, insert `ai ⊙ a`, open the inserted crossing) is inverse to "`H`, then the pairing `σt`" (`hb`, from C and D);
the cancellation `Λ = bb ◁ R₁⁻¹ ; νX` is "`S`, then `σt`" (`ha` = D); then `core_assembly`. -/
theorem core_zetaForm_eq_frameForm {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₅ : C}
    {bb : o₁ ⟶ o₂} {ai : o₂ ⟶ o₃} {a : o₃ ⟶ o₂} {p : o₃ ⟶ o₁} {p' : o₁ ⟶ o₃}
    {d : o₂ ⟶ o₁} {a₂ : o₁ ⟶ o₅} {β : o₅ ⟶ o₅} {ai₂ : o₅ ⟶ o₁}
    (S : bb ≫ ai ≅ a₂ ≫ β ≫ ai₂ ≫ p') (νp' : p' ≫ p ≅ 𝟙 o₁) (H : a ≫ d ≅ (p ≫ a₂ ≫ β) ≫ ai₂)
    (νX : bb ≫ d ≅ 𝟙 o₁) (εa : ai ≫ a ≅ 𝟙 o₂) (ηa : 𝟙 o₃ ≅ a ≫ ai) (εa₂ : ai₂ ≫ a₂ ≅ 𝟙 o₅)
    (ηa₂ : 𝟙 o₁ ≅ a₂ ≫ ai₂) (R₁ : d ≅ ai ≫ p ≫ a₂ ≫ β ≫ ai₂) (σ : (β ≫ ai₂ ≫ p') ≫ (p ≫ a₂ ≫ β) ≅ 𝟙 o₅)
    (h5 : 𝟙 (bb ≫ ai ≫ (p ≫ a₂ ≫ β)) ⊗≫ (bb ≫ ai ≫ (p ≫ a₂ ≫ β)) ◁ εa₂.inv ⊗≫ bb ◁ (R₁.inv ▷ a₂) ⊗≫
        νX.hom ▷ a₂ ⊗≫ 𝟙 a₂ =
      𝟙 _ ⊗≫ S.hom ▷ (p ≫ a₂ ≫ β) ⊗≫ a₂ ◁ σ.hom ⊗≫ 𝟙 a₂)
    (h8 : H = whiskerLeftIso a R₁ ≪⊗≫ whiskerRightIso ηa.symm (p ≫ a₂ ≫ β ≫ ai₂) ≪⊗≫
      Iso.refl ((p ≫ a₂ ≫ β) ≫ ai₂))
    (zigA : ai ◁ ηa.hom ≫ (α_ ai a ai).inv ≫ εa.hom ▷ ai = (ρ_ ai).hom ≫ (λ_ ai).inv)
    (zig₂id : (λ_ ai₂).inv ≫ εa₂.inv ▷ ai₂ ≫ (α_ ai₂ a₂ ai₂).hom ≫ ai₂ ◁ ηa₂.inv ≫ (ρ_ ai₂).hom = 𝟙 ai₂)
    (hZ : ∀ σt : ((a₂ ≫ β ≫ ai₂) ≫ p') ≫ (p ≫ (a₂ ≫ β ≫ ai₂)) ⟶ 𝟙 o₁,
      σt = 𝟙 _ ⊗≫ a₂ ◁ (σ.hom ▷ ai₂) ⊗≫ ηa₂.inv →
      𝟙 ((((a₂ ≫ β ≫ ai₂) ≫ p') ≫ (p ≫ (a₂ ≫ β ≫ ai₂))) ≫ (p' ≫ p ≫ (a₂ ≫ β ≫ ai₂))) ⊗≫
          σt ▷ (p' ≫ p ≫ (a₂ ≫ β ≫ ai₂)) ⊗≫ 𝟙 (p' ≫ p ≫ (a₂ ≫ β ≫ ai₂)) =
        𝟙 _ ⊗≫ ((a₂ ≫ β ≫ ai₂) ≫ p' ≫ p) ◁ σt ⊗≫ (a₂ ≫ β ≫ ai₂) ◁ νp'.hom ⊗≫ νp'.inv ▷ (a₂ ≫ β ≫ ai₂) ⊗≫
          𝟙 (p' ≫ p ≫ (a₂ ≫ β ≫ ai₂))) :
    𝟙 (bb ≫ (ai ≫ p)) ⊗≫ S.hom ▷ p ⊗≫ (a₂ ≫ β ≫ ai₂) ◁ νp'.hom ⊗≫ νp'.inv ▷ (a₂ ≫ β ≫ ai₂) ⊗≫ p' ◁ H.inv ⊗≫
        𝟙 (p' ≫ (a ≫ d)) =
      𝟙 _ ⊗≫ (bb ≫ ai ≫ p) ◁ νX.inv ⊗≫ (bb ≫ ai ≫ p ≫ bb) ◁ (εa.inv ▷ d) ⊗≫
        (bb ≫ ai ≫ p) ◁ (S.hom ▷ (a ≫ d)) ⊗≫ (bb ≫ ai) ◁ (H.inv ▷ (p' ≫ a ≫ d)) ⊗≫
        bb ◁ (εa.hom ▷ (d ≫ p' ≫ a ≫ d)) ⊗≫ νX.hom ▷ (p' ≫ a ≫ d) ⊗≫ 𝟙 (p' ≫ (a ≫ d)) := by
  obtain ⟨S', hS'⟩ : ∃ S' : bb ≫ ai ≅ (a₂ ≫ β ≫ ai₂) ≫ p',
      S'.hom = S.hom ≫ a₂ ◁ (α_ β ai₂ p').inv ≫ (α_ a₂ (β ≫ ai₂) p').inv :=
    ⟨S ≪≫ whiskerLeftIso a₂ (α_ β ai₂ p').symm ≪≫ (α_ a₂ (β ≫ ai₂) p').symm, rfl⟩
  obtain ⟨H', hH', hH'i⟩ : ∃ H' : a ≫ d ≅ p ≫ (a₂ ≫ β ≫ ai₂),
      H'.hom = H.hom ≫ (α_ p (a₂ ≫ β) ai₂).hom ≫ p ◁ (α_ a₂ β ai₂).hom ∧
        H'.inv = p ◁ (α_ a₂ β ai₂).inv ≫ (α_ p (a₂ ≫ β) ai₂).inv ≫ H.inv :=
    ⟨H ≪≫ α_ p (a₂ ≫ β) ai₂ ≪≫ whiskerLeftIso p (α_ a₂ β ai₂), rfl, by
      simp only [Iso.trans_inv, whiskerLeftIso_inv, Category.assoc]⟩
  obtain ⟨σt, hσt⟩ : ∃ σt : ((a₂ ≫ β ≫ ai₂) ≫ p') ≫ (p ≫ (a₂ ≫ β ≫ ai₂)) ⟶ 𝟙 o₁,
      σt = 𝟙 _ ⊗≫ a₂ ◁ (σ.hom ▷ ai₂) ⊗≫ ηa₂.inv := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (bb ≫ ai) ≫ (p ≫ (a₂ ≫ β ≫ ai₂)) ⟶ 𝟙 o₁,
      Λ = 𝟙 ((bb ≫ ai) ≫ (p ≫ (a₂ ≫ β ≫ ai₂))) ⊗≫ (bb ◁ R₁.inv ≫ νX.hom) := ⟨_, rfl⟩
  obtain ⟨ι, hι⟩ : ∃ ι : 𝟙 o₁ ⟶ ((a₂ ≫ β ≫ ai₂) ≫ p') ≫ (a ≫ d),
      ι = νX.inv ⊗≫ bb ◁ (εa.inv ▷ d) ⊗≫ S.hom ▷ (a ≫ d) ⊗≫ 𝟙 (((a₂ ≫ β ≫ ai₂) ≫ p') ≫ (a ≫ d)) := ⟨_, rfl⟩
  have hC := core_hexagonClosings ηa εa zigA H R₁ h8
  have hD := core_syllepticCancel S R₁ νX εa₂ ηa₂ σ zig₂id h5
  have hCinv : 𝟙 (ai ≫ p ≫ a₂ ≫ β ≫ ai₂) ⊗≫ ai ◁ H.inv ⊗≫ εa.hom ▷ d ⊗≫ 𝟙 d = R₁.inv := by
    rw [← cancel_mono R₁.hom, Iso.inv_hom_id]
    calc _ = 𝟙 (ai ≫ p ≫ a₂ ≫ β ≫ ai₂) ⊗≫ ai ◁ H.inv ⊗≫ (𝟙 (ai ≫ a ≫ d) ⊗≫ εa.hom ▷ d ⊗≫ R₁.hom) := by
          bicategory
      _ = 𝟙 (ai ≫ p ≫ a₂ ≫ β ≫ ai₂) ⊗≫ ai ◁ (H.inv ≫ H.hom) ⊗≫ 𝟙 (ai ≫ p ≫ a₂ ≫ β ≫ ai₂) := by
          rw [← hC]
          simp only [whiskerLeft_comp]
          bicategory
      _ = _ := by
          rw [Iso.inv_hom_id]
          bicategory
  have ha : Λ = S'.hom ▷ (p ≫ (a₂ ≫ β ≫ ai₂)) ≫ σt := by
    rw [hΛ, hD, hS', hσt]
    simp only [comp_whiskerRight, Category.assoc]
    bicategory
  have hb : ι ≫ ((a₂ ≫ β ≫ ai₂) ≫ p') ◁ H'.hom ≫ σt = 𝟙 (𝟙 o₁) := by
    have hσΛ : (S.hom ≫ a₂ ◁ (α_ β ai₂ p').inv ≫ (α_ a₂ (β ≫ ai₂) p').inv) ▷ (p ≫ (a₂ ≫ β ≫ ai₂)) ≫ σt =
        𝟙 ((bb ≫ ai) ≫ (p ≫ (a₂ ≫ β ≫ ai₂))) ⊗≫ (bb ◁ R₁.inv ≫ νX.hom) := by
      rw [← hS', ← ha, hΛ]
    calc _ = νX.inv ⊗≫ bb ◁ (εa.inv ▷ d) ⊗≫ (S.hom ▷ (a ≫ d) ≫ (a₂ ≫ β ≫ ai₂ ≫ p') ◁ H.hom) ⊗≫ σt := by
          rw [hι, hH']
          simp only [whiskerLeft_comp, Category.assoc]
          bicategory
      _ = νX.inv ⊗≫ bb ◁ (εa.inv ▷ d) ⊗≫ ((bb ≫ ai) ◁ H.hom ≫ S.hom ▷ ((p ≫ a₂ ≫ β) ≫ ai₂)) ⊗≫ σt := by
          rw [← whisker_exchange]
      _ = νX.inv ⊗≫ bb ◁ (εa.inv ▷ d ⊗≫ (𝟙 (ai ≫ a ≫ d) ⊗≫ ai ◁ H.hom ⊗≫ 𝟙 (ai ≫ p ≫ a₂ ≫ β ≫ ai₂))) ⊗≫
            ((S.hom ≫ a₂ ◁ (α_ β ai₂ p').inv ≫ (α_ a₂ (β ≫ ai₂) p').inv) ▷ (p ≫ (a₂ ≫ β ≫ ai₂)) ≫ σt) := by
          simp only [comp_whiskerRight, whiskerLeft_comp, bicategoricalComp, Category.assoc]
          bicategory
      _ = νX.inv ⊗≫ bb ◁ ((εa.inv ≫ εa.hom) ▷ d) ⊗≫ bb ◁ (R₁.hom ≫ R₁.inv) ⊗≫ νX.hom := by
          rw [hC, hσΛ]
          simp only [comp_whiskerRight, whiskerLeft_comp, bicategoricalComp, Category.assoc]
          bicategory
      _ = νX.inv ≫ νX.hom := by
          rw [Iso.inv_hom_id, Iso.hom_inv_id]
          bicategory
      _ = _ := Iso.inv_hom_id _
  have hG := core_assembly S' H' νp' σt ι Λ ha hb (by
    have h := hZ σt hσt
    refine Eq.trans ?_ (Eq.trans h ?_) <;> bicategory)
  refine Eq.trans ?_ ((congrArg (fun t => (α_ bb ai p).inv ≫ t) hG.symm).trans ?_)
  · rw [hS', hH'i]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    bicategory
  · calc _ = 𝟙 _ ⊗≫ (bb ≫ ai ≫ p) ◁ νX.inv ⊗≫ (bb ≫ ai ≫ p ≫ bb) ◁ (εa.inv ▷ d) ⊗≫
            (bb ≫ ai ≫ p) ◁ (S.hom ▷ (a ≫ d)) ⊗≫
            bb ◁ ((𝟙 (ai ≫ p ≫ a₂ ≫ β ≫ ai₂) ⊗≫ ai ◁ H.inv ⊗≫ εa.hom ▷ d ⊗≫ 𝟙 d) ▷ (p' ≫ a ≫ d)) ⊗≫
            νX.hom ▷ (p' ≫ a ≫ d) ⊗≫ 𝟙 (p' ≫ (a ≫ d)) := by
          rw [hι, hΛ, hCinv]
          simp only [comp_whiskerRight, whiskerLeft_comp, bicategoricalComp, Category.assoc]
          bicategory
      _ = _ := by
          simp only [comp_whiskerRight, whiskerLeft_comp, bicategoricalComp, Category.assoc]
          bicategory

/-- **The core, abstractly**: the isomorphism `ζ` (the text of `sxCoreZeta`) is the isomorphism `φ` (the text of `sxCoreFrame`),
given the eight relations `h1`, `h2`, `h3`, `h5`, `h8`, `zigA`, `zig₂id`, `hZ` (`core_zetaForm`, `core_zetaForm_eq_frameForm`, `core_frameForm`). -/
theorem core_main {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ o₅ : C}
    {bb : o₁ ⟶ o₂} {ai : o₂ ⟶ o₃} {a : o₃ ⟶ o₂} {p : o₃ ⟶ o₁} {p' : o₁ ⟶ o₃} {q' : o₂ ⟶ o₄} {q : o₄ ⟶ o₂}
    {c : o₄ ⟶ o₃} {d : o₂ ⟶ o₁} {e : o₃ ⟶ o₄} {a₂ : o₁ ⟶ o₅} {β : o₅ ⟶ o₅} {ai₂ : o₅ ⟶ o₁}
    (S : bb ≫ ai ≅ a₂ ≫ β ≫ ai₂ ≫ p') (νp' : p' ≫ p ≅ 𝟙 o₁) (H : a ≫ d ≅ (p ≫ a₂ ≫ β) ≫ ai₂)
    (n₃ : q' ≫ c ≅ d ≫ p') (n₁ : q ≫ d ≅ c ≫ p) (n₂ : p' ≫ e ≅ bb ≫ q') (νq : q' ≫ q ≅ 𝟙 o₂)
    (νp : p ≫ p' ≅ 𝟙 o₃) (νX : bb ≫ d ≅ 𝟙 o₁) (νX' : e ≫ c ≅ 𝟙 o₃)
    (εa : ai ≫ a ≅ 𝟙 o₂) (ηa : 𝟙 o₃ ≅ a ≫ ai) (εa₂ : ai₂ ≫ a₂ ≅ 𝟙 o₅) (ηa₂ : 𝟙 o₁ ≅ a₂ ≫ ai₂)
    (R₁ : d ≅ ai ≫ p ≫ a₂ ≫ β ≫ ai₂) (σ : (β ≫ ai₂ ≫ p') ≫ (p ≫ a₂ ≫ β) ≅ 𝟙 o₅)
    (h1 : p' ◁ νX'.hom ≫ (ρ_ p').hom ≫ (λ_ p').inv =
      ((α_ p' e c).inv ≫ n₂.hom ▷ c ≫ (α_ bb q' c).hom ≫ bb ◁ n₃.hom ≫ (α_ bb d p').inv) ≫ νX.hom ▷ p')
    (h2 : ((α_ q' q d).hom ≫ q' ◁ n₁.hom ≫ (α_ q' c p).inv ≫ n₃.hom ▷ p ≫ (α_ d p' p).hom) ≫ d ◁ νp'.hom =
      νq.hom ▷ d ≫ (λ_ d).hom ≫ (ρ_ d).inv)
    (h3 : νp.hom ▷ p ≫ (λ_ p).hom = (α_ p p' p).hom ≫ p ◁ νp'.hom ≫ (ρ_ p).hom)
    (h5 : 𝟙 (bb ≫ ai ≫ (p ≫ a₂ ≫ β)) ⊗≫ (bb ≫ ai ≫ (p ≫ a₂ ≫ β)) ◁ εa₂.inv ⊗≫ bb ◁ (R₁.inv ▷ a₂) ⊗≫
        νX.hom ▷ a₂ ⊗≫ 𝟙 a₂ =
      𝟙 _ ⊗≫ S.hom ▷ (p ≫ a₂ ≫ β) ⊗≫ a₂ ◁ σ.hom ⊗≫ 𝟙 a₂)
    (h8 : H = whiskerLeftIso a R₁ ≪⊗≫ whiskerRightIso ηa.symm (p ≫ a₂ ≫ β ≫ ai₂) ≪⊗≫
      Iso.refl ((p ≫ a₂ ≫ β) ≫ ai₂))
    (zigA : ai ◁ ηa.hom ≫ (α_ ai a ai).inv ≫ εa.hom ▷ ai = (ρ_ ai).hom ≫ (λ_ ai).inv)
    (zig₂id : (λ_ ai₂).inv ≫ εa₂.inv ▷ ai₂ ≫ (α_ ai₂ a₂ ai₂).hom ≫ ai₂ ◁ ηa₂.inv ≫ (ρ_ ai₂).hom = 𝟙 ai₂)
    (hZ : ∀ σt : ((a₂ ≫ β ≫ ai₂) ≫ p') ≫ (p ≫ (a₂ ≫ β ≫ ai₂)) ⟶ 𝟙 o₁,
      σt = 𝟙 _ ⊗≫ a₂ ◁ (σ.hom ▷ ai₂) ⊗≫ ηa₂.inv →
      𝟙 ((((a₂ ≫ β ≫ ai₂) ≫ p') ≫ (p ≫ (a₂ ≫ β ≫ ai₂))) ≫ (p' ≫ p ≫ (a₂ ≫ β ≫ ai₂))) ⊗≫
          σt ▷ (p' ≫ p ≫ (a₂ ≫ β ≫ ai₂)) ⊗≫ 𝟙 (p' ≫ p ≫ (a₂ ≫ β ≫ ai₂)) =
        𝟙 _ ⊗≫ ((a₂ ≫ β ≫ ai₂) ≫ p' ≫ p) ◁ σt ⊗≫ (a₂ ≫ β ≫ ai₂) ◁ νp'.hom ⊗≫ νp'.inv ▷ (a₂ ≫ β ≫ ai₂) ⊗≫
          𝟙 (p' ≫ p ≫ (a₂ ≫ β ≫ ai₂))) :
    Iso.refl (bb ≫ (ai ≫ p)) ≪⊗≫ whiskerRightIso (S ≪⊗≫ whiskerRightIso νp'.symm (a₂ ≫ β ≫ ai₂ ≫ p') ≪⊗≫
          whiskerLeftIso p' (whiskerRightIso H.symm p') ≪⊗≫ whiskerLeftIso (p' ≫ a) n₃.symm ≪⊗≫
          Iso.refl (p' ≫ a ≫ q' ≫ c)) p ≪⊗≫
        whiskerLeftIso (p' ≫ a ≫ q') n₁.symm ≪⊗≫ whiskerLeftIso (p' ≫ a) (whiskerRightIso νq d) ≪⊗≫
        Iso.refl (p' ≫ (a ≫ d)) =
      Iso.refl (bb ≫ (ai ≫ p)) ≪⊗≫ whiskerLeftIso (bb ≫ ai ≫ p) νX.symm ≪⊗≫
        whiskerLeftIso (bb ≫ ai ≫ p ≫ bb) (whiskerRightIso εa.symm d) ≪⊗≫
        whiskerLeftIso (bb ≫ ai ≫ p)
          (whiskerRightIso (S ≪⊗≫ whiskerRightIso νp'.symm (a₂ ≫ β ≫ ai₂ ≫ p') ≪⊗≫
            whiskerLeftIso p' (whiskerRightIso H.symm p') ≪⊗≫ whiskerLeftIso (p' ≫ a) n₃.symm ≪⊗≫
            Iso.refl (p' ≫ a ≫ q' ≫ c)) (a ≫ d)) ≪⊗≫
        whiskerLeftIso (bb ≫ ai) (whiskerRightIso νp (a ≫ q' ≫ c ≫ a ≫ d)) ≪⊗≫
        whiskerLeftIso bb (whiskerRightIso εa (q' ≫ c ≫ a ≫ d)) ≪⊗≫
        whiskerRightIso n₂.symm (c ≫ a ≫ d) ≪⊗≫
        whiskerLeftIso p' (whiskerRightIso νX' (a ≫ d)) ≪⊗≫
        Iso.refl (p' ≫ (a ≫ d)) :=
  Iso.ext ((core_zetaForm S νp' H n₃ n₁ νq h2).trans
    ((core_zetaForm_eq_frameForm S νp' H νX εa ηa εa₂ ηa₂ R₁ σ h5 h8 zigA zig₂id hZ).trans
      (core_frameForm S νp' H n₃ n₂ νp νX νX' εa h1 h3).symm))

end Cattrace.SXCoreAbstract
