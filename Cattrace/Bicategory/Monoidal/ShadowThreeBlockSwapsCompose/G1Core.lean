import Cattrace.Bicategory.Monoidal.Quasistrict

-- TRIAL-6 PATCH (maintainer, 2026-11-13): under the in-place generalization set (coord/changes/weak_generalization.md)
-- the cast-kit proofs of this family elaborate through the weak-class projections and exceed the default heartbeats
-- (whnf / tactic-execution timeouts at 200000 in G1Compose, G1ComposeMirror, G1TransportTopMirror, G1TransportBotMirror).
-- Proof budget only; declaration-level `set_option … in` lines keep their own values; no statement changes.
set_option maxHeartbeats 4000000

/-!
# The generic core of `T^{top}_1 = T^{bot}_1 ; T^{bot}_2` (G1, lem_shadow_three_block_swaps_compose_lower)

Two lemmas over an arbitrary strict bicategory, stated on the erased normal form `eqToHom ≫ atom ≫ eqToHom ≫ atom ≫ …`
of a 2-cell chain (every cast an `eqToHom`, every non-cast atom `L ◁ (A ▷ R)` with its whiskering contexts):

* `stbs_exch`: far commutation of a deep atom and a shallow atom (the interchange law of the bicategory with the
  casts of the strict associativity written out); every context is a variable with its spelling as an equation, so the
  lemma rewrites a goal in any association.
* `stbs_core`: the six bottom atoms `A1`–`A6` of `T^{bot}_1 ; T^{bot}_2` sorted into their three level pairs by three far
  commutations and replaced level by level by the top atoms `T1`–`T3` through the level hypotheses `levC`, `levB`, `levE`
  (instances of `G1Intrinsic`'s level identity). All 1-cells are variables; the cast facts enter as the 1-cell equations
  `hW₀`, `hW₀'` (the unit words are identities), `hsh₁`, `hsh₂` (the strand cells of G2's `swapBotBlock`), `hV*` (the top
  words equal the composite bottom words). `G1Compose` instantiates it on the erased sides.
-/
universe w v u
open CategoryTheory Bicategory

namespace Cattrace

section Core
variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

theorem stbs_exch {a b c₀ c d z : C} (u : a ⟶ b) {g₁ g₂ : c ⟶ d} {q : d ⟶ z} (A : g₁ ⟶ g₂)
    {s₀ s₀' : b ⟶ c₀} (B : s₀ ⟶ s₀') (y : c₀ ⟶ c) {L₁ L₂ : a ⟶ c} {R₁ R₂ : c₀ ⟶ z}
    (hL₁ : L₁ = u ≫ (s₀ ≫ y)) (hL₂ : L₂ = u ≫ (s₀' ≫ y)) (hR₁ : R₁ = y ≫ (g₁ ≫ q)) (hR₂ : R₂ = y ≫ (g₂ ≫ q))
    (h₁ : L₁ ≫ (g₂ ≫ q) = u ≫ (s₀ ≫ R₂)) (h₂ : L₁ ≫ (g₁ ≫ q) = u ≫ (s₀ ≫ R₁))
    (h₃ : u ≫ (s₀' ≫ R₁) = L₂ ≫ (g₁ ≫ q)) (h₄ : L₂ ≫ (g₂ ≫ q) = u ≫ (s₀' ≫ R₂))
    {T : a ⟶ z} (t : u ≫ (s₀' ≫ R₂) ⟶ T) :
    L₁ ◁ (A ▷ q) ≫ eqToHom h₁ ≫ u ◁ (B ▷ R₂) ≫ t =
      eqToHom h₂ ≫ u ◁ (B ▷ R₁) ≫ eqToHom h₃ ≫ L₂ ◁ (A ▷ q) ≫ eqToHom h₄ ≫ t := by
  subst hL₁ hL₂ hR₁ hR₂
  simp only [comp_whiskerLeft, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp,
    whiskerLeft_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  conv_lhs => rw [← whiskerLeft_comp_assoc, whisker_exchange, whiskerLeft_comp_assoc]

/-- The generic core of `T^{top}_1 = T^{bot}_1 ; T^{bot}_2`: the erased normal forms of the two sides, with the six
bottom atoms `A1`-`A6`, the three top atoms `T1`-`T3`, every 1-cell a variable. The six-atom chain is sorted into its
three level pairs by three far commutations (`stbs_exch`), and each pair is replaced by the top atom through the level
hypotheses `levC`, `levB`, `levE` (instances of `stbs_level`). -/
theorem stbs_core {a₀ a₁ p c₁ c₂ c₃ b₁ b₂ b₃ e₁ e₂ e₃ s₁ s₂ z : C}
    (pre₁ : a₀ ⟶ a₁) (pre₂ : a₁ ⟶ p) (C₁ : p ⟶ c₁) (C₂ : p ⟶ c₂) (C₃ : p ⟶ c₃)
    (B₁ : c₁ ⟶ b₁) (B₂ : c₂ ⟶ b₂) (B₃ : c₃ ⟶ b₃) (sh₁ : b₁ ⟶ e₁) (sh₂ : b₂ ⟶ e₂) (sh₃ : b₃ ⟶ e₃)
    (E₁ : e₁ ⟶ s₁) (E₂ : e₂ ⟶ s₁) (E₃ : e₃ ⟶ s₁) (suf₁ : s₁ ⟶ s₂) (suf₂ : s₂ ⟶ z)
    {W₀ : p ⟶ p} {W₀' : s₁ ⟶ s₁} {WC : c₂ ⟶ c₁} {WC' : c₃ ⟶ c₂} {WB : b₂ ⟶ b₁} {WB' : b₃ ⟶ b₂}
    {WE : e₂ ⟶ e₁} {WE' : e₃ ⟶ e₂} {V₀ : p ⟶ p} {V₀' : s₁ ⟶ s₁} {VC : c₃ ⟶ c₁} {VB : b₃ ⟶ b₁} {VE : e₃ ⟶ e₁}
    (A1 : W₀ ≫ C₁ ⟶ C₂ ≫ WC) (A2 : WC ≫ B₁ ⟶ B₂ ≫ WB) (A3 : WE ≫ E₁ ⟶ E₂ ≫ W₀')
    (A4 : W₀ ≫ C₂ ⟶ C₃ ≫ WC') (A5 : WC' ≫ B₂ ⟶ B₃ ≫ WB') (A6 : WE' ≫ E₂ ⟶ E₃ ≫ W₀')
    (T1 : V₀ ≫ C₁ ⟶ C₃ ≫ VC) (T2 : VC ≫ B₁ ⟶ B₃ ≫ VB) (T3 : VE ≫ E₁ ⟶ E₃ ≫ V₀')
    (hW₀ : W₀ = 𝟙 p) (hW₀' : W₀' = 𝟙 s₁) (hsh₁ : WB ≫ sh₁ = sh₂ ≫ WE) (hsh₂ : WB' ≫ sh₂ = sh₃ ≫ WE')
    (hV₀ : V₀ = 𝟙 p) (hV₀' : V₀' = 𝟙 s₁) (hVC : VC = WC' ≫ WC) (hVB : VB = WB' ≫ WB) (hVE : VE = WE' ≫ WE)
    (levC : ∀ {T : a₀ ⟶ z}
      (k₁ : (pre₁ ≫ pre₂) ≫ ((C₂ ≫ WC) ≫ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))) =
        (pre₁ ≫ pre₂) ≫ ((W₀ ≫ C₂) ≫ (WC ≫ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))))))
      (k₂ : (pre₁ ≫ pre₂) ≫ ((W₀ ≫ C₁) ≫ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))) =
        (pre₁ ≫ pre₂) ≫ ((V₀ ≫ C₁) ≫ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))))
      (k₃ : (pre₁ ≫ pre₂) ≫ ((C₃ ≫ VC) ≫ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))) =
        (pre₁ ≫ pre₂) ≫ ((C₃ ≫ WC') ≫ (WC ≫ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))))))
      (t : (pre₁ ≫ pre₂) ≫ ((C₃ ≫ WC') ≫ (WC ≫ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))))) ⟶ T),
      (pre₁ ≫ pre₂) ◁ (A1 ▷ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))) ≫ eqToHom k₁ ≫
        (pre₁ ≫ pre₂) ◁ (A4 ▷ (WC ≫ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))))) ≫ t =
      eqToHom k₂ ≫ (pre₁ ≫ pre₂) ◁ (T1 ▷ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))) ≫ eqToHom k₃ ≫ t)
    (levB : ∀ {T : a₀ ⟶ z}
      (k₁ : (pre₁ ≫ (pre₂ ≫ (C₃ ≫ WC'))) ≫ ((B₂ ≫ WB) ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))) =
        (pre₁ ≫ (pre₂ ≫ C₃)) ≫ ((WC' ≫ B₂) ≫ (WB ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))))
      (k₂ : (pre₁ ≫ (pre₂ ≫ (C₃ ≫ WC'))) ≫ ((WC ≫ B₁) ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))) =
        (pre₁ ≫ (pre₂ ≫ C₃)) ≫ ((VC ≫ B₁) ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))))
      (k₃ : (pre₁ ≫ (pre₂ ≫ C₃)) ≫ ((B₃ ≫ VB) ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))) =
        (pre₁ ≫ (pre₂ ≫ C₃)) ≫ ((B₃ ≫ WB') ≫ (WB ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))))
      (t : (pre₁ ≫ (pre₂ ≫ C₃)) ≫ ((B₃ ≫ WB') ≫ (WB ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))) ⟶ T),
      (pre₁ ≫ (pre₂ ≫ (C₃ ≫ WC'))) ◁ (A2 ▷ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))) ≫ eqToHom k₁ ≫
        (pre₁ ≫ (pre₂ ≫ C₃)) ◁ (A5 ▷ (WB ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))) ≫ t =
      eqToHom k₂ ≫ (pre₁ ≫ (pre₂ ≫ C₃)) ◁ (T2 ▷ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))) ≫ eqToHom k₃ ≫ t)
    (levE : ∀ {T : a₀ ⟶ z}
      (k₁ : (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ (sh₃ ≫ WE'))))) ≫ ((E₂ ≫ W₀') ≫ (suf₁ ≫ suf₂)) =
        (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ sh₃)))) ≫ ((WE' ≫ E₂) ≫ (suf₁ ≫ suf₂)))
      (k₂ : (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ (sh₃ ≫ WE'))))) ≫ ((WE ≫ E₁) ≫ (suf₁ ≫ suf₂)) =
        (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ sh₃)))) ≫ ((VE ≫ E₁) ≫ (suf₁ ≫ suf₂)))
      (k₃ : (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ sh₃)))) ≫ ((E₃ ≫ V₀') ≫ (suf₁ ≫ suf₂)) =
        (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ sh₃)))) ≫ ((E₃ ≫ W₀') ≫ (suf₁ ≫ suf₂)))
      (t : (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ sh₃)))) ≫ ((E₃ ≫ W₀') ≫ (suf₁ ≫ suf₂)) ⟶ T),
      (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ (sh₃ ≫ WE'))))) ◁ (A3 ▷ (suf₁ ≫ suf₂)) ≫ eqToHom k₁ ≫
        (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ sh₃)))) ◁ (A6 ▷ (suf₁ ≫ suf₂)) ≫ t =
      eqToHom k₂ ≫ (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ sh₃)))) ◁ (T3 ▷ (suf₁ ≫ suf₂)) ≫ eqToHom k₃ ≫ t)
    (r₀ : pre₁ ≫ (pre₂ ≫ (C₁ ≫ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))))) =
      (pre₁ ≫ pre₂) ≫ ((W₀ ≫ C₁) ≫ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))))
    (r₁ : (pre₁ ≫ pre₂) ≫ ((C₂ ≫ WC) ≫ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))) =
      (pre₁ ≫ (pre₂ ≫ C₂)) ≫ ((WC ≫ B₁) ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))))
    (r₂ : (pre₁ ≫ (pre₂ ≫ C₂)) ≫ ((B₂ ≫ WB) ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))) =
      (pre₁ ≫ (pre₂ ≫ (C₂ ≫ (B₂ ≫ sh₂)))) ≫ ((WE ≫ E₁) ≫ (suf₁ ≫ suf₂)))
    (r₃ : (pre₁ ≫ (pre₂ ≫ (C₂ ≫ (B₂ ≫ sh₂)))) ≫ ((E₂ ≫ W₀') ≫ (suf₁ ≫ suf₂)) =
      (pre₁ ≫ pre₂) ≫ ((W₀ ≫ C₂) ≫ (B₂ ≫ (sh₂ ≫ (E₂ ≫ (suf₁ ≫ suf₂))))))
    (r₄ : (pre₁ ≫ pre₂) ≫ ((C₃ ≫ WC') ≫ (B₂ ≫ (sh₂ ≫ (E₂ ≫ (suf₁ ≫ suf₂))))) =
      (pre₁ ≫ (pre₂ ≫ C₃)) ≫ ((WC' ≫ B₂) ≫ (sh₂ ≫ (E₂ ≫ (suf₁ ≫ suf₂)))))
    (r₅ : (pre₁ ≫ (pre₂ ≫ C₃)) ≫ ((B₃ ≫ WB') ≫ (sh₂ ≫ (E₂ ≫ (suf₁ ≫ suf₂)))) =
      (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ sh₃)))) ≫ ((WE' ≫ E₂) ≫ (suf₁ ≫ suf₂)))
    (r₆ : (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ sh₃)))) ≫ ((E₃ ≫ W₀') ≫ (suf₁ ≫ suf₂)) =
      pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ (sh₃ ≫ (E₃ ≫ (suf₁ ≫ suf₂)))))))
    (l₀ : pre₁ ≫ (pre₂ ≫ (C₁ ≫ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))))) =
      (pre₁ ≫ pre₂) ≫ ((V₀ ≫ C₁) ≫ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))))
    (l₁ : (pre₁ ≫ pre₂) ≫ ((C₃ ≫ VC) ≫ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))) =
      (pre₁ ≫ (pre₂ ≫ C₃)) ≫ ((VC ≫ B₁) ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))))
    (l₂ : (pre₁ ≫ (pre₂ ≫ C₃)) ≫ ((B₃ ≫ VB) ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))) =
      (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ sh₃)))) ≫ ((VE ≫ E₁) ≫ (suf₁ ≫ suf₂)))
    (l₃ : (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ sh₃)))) ≫ ((E₃ ≫ V₀') ≫ (suf₁ ≫ suf₂)) =
      pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ (sh₃ ≫ (E₃ ≫ (suf₁ ≫ suf₂))))))) :
    eqToHom r₀ ≫ (pre₁ ≫ pre₂) ◁ (A1 ▷ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))) ≫
      eqToHom r₁ ≫ (pre₁ ≫ (pre₂ ≫ C₂)) ◁ (A2 ▷ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))) ≫
      eqToHom r₂ ≫ (pre₁ ≫ (pre₂ ≫ (C₂ ≫ (B₂ ≫ sh₂)))) ◁ (A3 ▷ (suf₁ ≫ suf₂)) ≫
      eqToHom r₃ ≫ (pre₁ ≫ pre₂) ◁ (A4 ▷ (B₂ ≫ (sh₂ ≫ (E₂ ≫ (suf₁ ≫ suf₂))))) ≫
      eqToHom r₄ ≫ (pre₁ ≫ (pre₂ ≫ C₃)) ◁ (A5 ▷ (sh₂ ≫ (E₂ ≫ (suf₁ ≫ suf₂)))) ≫
      eqToHom r₅ ≫ (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ sh₃)))) ◁ (A6 ▷ (suf₁ ≫ suf₂)) ≫ eqToHom r₆ =
    eqToHom l₀ ≫ (pre₁ ≫ pre₂) ◁ (T1 ▷ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))) ≫
      eqToHom l₁ ≫ (pre₁ ≫ (pre₂ ≫ C₃)) ◁ (T2 ▷ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))) ≫
      eqToHom l₂ ≫ (pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ sh₃)))) ◁ (T3 ▷ (suf₁ ≫ suf₂)) ≫ eqToHom l₃ := by
  subst hW₀ hW₀' hV₀ hV₀' hVC hVB hVE
  -- exchange 1: `A4` (the second swap's C-cell) past `A3` (the first swap's E-cell)
  rw [stbs_exch (pre₁ ≫ pre₂) A3 A4 (B₂ ≫ sh₂) (L₂ := pre₁ ≫ (pre₂ ≫ (C₃ ≫ (WC' ≫ (B₂ ≫ sh₂)))))
    (R₁ := B₂ ≫ (sh₂ ≫ ((WE ≫ E₁) ≫ (suf₁ ≫ suf₂))))]
  rotate_left
  all_goals try simp only [Bicategory.Strict.assoc, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id, hsh₁, hsh₂,
    reassoc_of% hsh₁, reassoc_of% hsh₂]
  simp only [eqToHom_trans_assoc]
  -- exchange 2: `A4` past `A2` (the first swap's box cell)
  rw [stbs_exch (pre₁ ≫ pre₂) A2 A4 (𝟙 c₂) (L₂ := pre₁ ≫ (pre₂ ≫ (C₃ ≫ WC')))
    (R₁ := WC ≫ (B₁ ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂)))))]
  rotate_left
  all_goals try simp only [Bicategory.Strict.assoc, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id, hsh₁, hsh₂,
    reassoc_of% hsh₁, reassoc_of% hsh₂]
  simp only [eqToHom_trans_assoc]
  -- exchange 3: `A5` (the second swap's box cell) past `A3`
  rw [stbs_exch (pre₁ ≫ (pre₂ ≫ C₃)) A3 A5 sh₂ (L₂ := pre₁ ≫ (pre₂ ≫ (C₃ ≫ (B₃ ≫ (sh₃ ≫ WE')))))
    (R₁ := WB ≫ (sh₁ ≫ (E₁ ≫ (suf₁ ≫ suf₂))))]
  rotate_left
  all_goals try simp only [Bicategory.Strict.assoc, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id, hsh₁, hsh₂,
    reassoc_of% hsh₁, reassoc_of% hsh₂]
  simp only [eqToHom_trans_assoc]
  -- the three levels
  rw [levC, levB, levE]
  rotate_left
  all_goals try simp only [Bicategory.Strict.assoc, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id, hsh₁, hsh₂,
    reassoc_of% hsh₁, reassoc_of% hsh₂]
  simp only [eqToHom_trans_assoc, eqToHom_trans]

end Core
end Cattrace
