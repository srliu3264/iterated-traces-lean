import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1CoreB

-- TRIAL-6 PATCH (maintainer, 2026-11-13): under the in-place generalization set (coord/changes/weak_generalization.md)
-- the cast-kit proofs of this family elaborate through the weak-class projections and exceed the default heartbeats
-- (whnf / tactic-execution timeouts at 200000 in G1Compose, G1ComposeMirror, G1TransportTopMirror, G1TransportBotMirror).
-- Proof budget only; declaration-level `set_option … in` lines keep their own values; no statement changes.
set_option maxHeartbeats 4000000

/-!
# The generic right side of the mirror (A) (G1, lem_shadow_three_block_swaps_compose_upper)

The sorting core for the right side `ω°^{bot}_1 ; T°^{bot}_1` of the mirror transport (A), the mirror of the lower hand's
(B) right side (`stbs_rhsB_core` of `G1CoreB`): the opening's six cells `R1 R2 R3 R4 R5 R6` and the intrinsic swap's three
level cells `T1 T2 T3` (arbitrary 2-cells whiskered by the associators), sorted into the upper chain `R1 R2 R3 R4 T1 T2` and
the lower chain `R5 R6 T3` by four far commutations. The one difference from the lower's core: on the mirror the unit
prefix of the opening's cells `R3`-`R6` (`U ⊗ runitInv`, the right-nested `ω°^{bot}` word) and that of the necklace's level
cells `T1`-`T3` (`runitInv ⊗ U`, the left-nested mirrored necklace) are different 1-cells, `p₂` and `q₂`, so the junction
fact `hUp` carries the two prefixes: `p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ Pr))) = q₂ ≫ (S₆ ≫ (as₃ ≫ (bx₃ ≫ E)))`. The left side of
the mirror (A) fits the lower's `stbs_lhsB_core` as it is (its two prefixes agree), and is imported.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

section CoreBMirror
variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- **The generic right side of the mirror (A).** `stbs_rhsB_core` with the level cells `T1 T2 T3` under their own unit
prefix `q₂` (the opening's cells `R3`-`R6` keep `p₂`); `hUp` relates the two prefixes, `hLow` and `h'` are the lower's. -/
theorem stbsm_rhsB_core {a i x₁ y' w j z x₂ i₂ x₃ x₄ x₅ x₅' x₄' v i₂' x₃'' x₃''' y₃ w₃ j₃ x₆ y₃' y₆ w₆ w₆' : C}
    {p : a ⟶ i} {cRS : i ⟶ x₁} {MG MG' : x₁ ⟶ y'} {P : y' ⟶ w} {ERS : w ⟶ j} {l : j ⟶ z}
    (R1 : MG ⟶ MG') {cV₀ cV : i ⟶ x₂} {M' : x₂ ⟶ y'} (R2 : cV₀ ⟶ cV)
    {p₂ : i ⟶ i₂} {cRPS : i₂ ⟶ x₃} {bx : x₃ ⟶ x₄} {ia : x₄ ⟶ x₅} {ifr : x₅ ⟶ x₂} {M'' : x₅ ⟶ x₅'} {ifr' : x₅' ⟶ y'}
    (R3 : ifr ≫ M' ⟶ M'' ≫ ifr') {M''' : x₄ ⟶ x₄'} {ia' : x₄' ⟶ x₅'} {Mbx : x₃ ⟶ x₄'} (R4 : bx ≫ M''' ⟶ Mbx)
    {Pr : x₅' ⟶ v} {vf : v ⟶ w} {eSv eSV : v ⟶ j} (R5 : vf ≫ ERS ⟶ eSv) (R6 : eSv ⟶ eSV)
    {q₂ : i ⟶ i₂'} {S₆ T₆ : i₂' ⟶ x₃''} (T1 : S₆ ⟶ T₆) {as₃ : x₃'' ⟶ x₃'''} {bx₃ : x₃''' ⟶ y₃} {cST : y₃ ⟶ w₃} {E₃ : w₃ ⟶ j₃}
    {il : j₃ ⟶ j} {cRPS₃ : i₂' ⟶ x₆} {S₇ T₇ : x₆ ⟶ y₃'} (T2 : S₇ ⟶ T₇) {as₄ : y₃' ⟶ y₃}
    {Mbx₃ : x₆ ⟶ y₆} {cST' : y₆ ⟶ w₆} {S₈ T₈ : w₆ ⟶ w₆'} (T3 : S₈ ⟶ T₈) {asI : w₆' ⟶ j₃}
    (E : y₃ ⟶ v)
    {Φ : a ⟶ z}
    {h₁ : p ≫ (cRS ≫ (MG' ≫ (P ≫ (ERS ≫ l)))) = p ≫ (cV₀ ≫ (M' ≫ (P ≫ (ERS ≫ l))))}
    {h₂ : p ≫ (cV ≫ (M' ≫ (P ≫ (ERS ≫ l)))) = p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ (ia ≫ ((ifr ≫ M') ≫ (P ≫ (ERS ≫ l)))))))}
    {h₃ : p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ (ia ≫ ((M'' ≫ ifr') ≫ (P ≫ (ERS ≫ l))))))) =
      p ≫ (p₂ ≫ (cRPS ≫ ((bx ≫ M''') ≫ (ia' ≫ (ifr' ≫ (P ≫ (ERS ≫ l)))))))}
    {h₄ : p ≫ (p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ (ifr' ≫ (P ≫ (ERS ≫ l))))))) =
      p ≫ (p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ (Pr ≫ ((vf ≫ ERS) ≫ l))))))}
    {h₅ : p ≫ (p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ (Pr ≫ (eSV ≫ l)))))) =
      (p ≫ q₂) ≫ ((S₆ ≫ as₃) ≫ (bx₃ ≫ (cST ≫ (E₃ ≫ (il ≫ l)))))}
    {h₆ : (p ≫ q₂) ≫ ((T₆ ≫ as₃) ≫ (bx₃ ≫ (cST ≫ (E₃ ≫ (il ≫ l))))) =
      (p ≫ (q₂ ≫ cRPS₃)) ≫ ((S₇ ≫ as₄) ≫ (cST ≫ (E₃ ≫ (il ≫ l))))}
    {h₇ : (p ≫ (q₂ ≫ cRPS₃)) ≫ ((T₇ ≫ as₄) ≫ (cST ≫ (E₃ ≫ (il ≫ l)))) =
      (p ≫ (q₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ≫ ((S₈ ≫ asI) ≫ (il ≫ l))}
    {h₈ : (p ≫ (q₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ≫ ((T₈ ≫ asI) ≫ (il ≫ l)) = Φ}
    (hUp : p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ Pr))) = q₂ ≫ (S₆ ≫ (as₃ ≫ (bx₃ ≫ E))))
    (hLow : cST ≫ (E₃ ≫ (il ≫ l)) = E ≫ (eSV ≫ l)) (h' : T₆ ≫ (as₃ ≫ bx₃) = cRPS₃ ≫ (S₇ ≫ as₄)) :
    p ◁ (cRS ◁ (R1 ▷ (P ≫ (ERS ≫ l)))) ≫ eqToHom h₁ ≫ p ◁ (R2 ▷ (M' ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom h₂ ≫
      p ◁ (p₂ ◁ (cRPS ◁ (bx ◁ (ia ◁ (R3 ▷ (P ≫ (ERS ≫ l))))))) ≫ eqToHom h₃ ≫
      p ◁ (p₂ ◁ (cRPS ◁ (R4 ▷ (ia' ≫ (ifr' ≫ (P ≫ (ERS ≫ l))))))) ≫ eqToHom h₄ ≫
      p ◁ (p₂ ◁ (cRPS ◁ (Mbx ◁ (ia' ◁ (Pr ◁ (R5 ▷ l)))))) ≫ p ◁ (p₂ ◁ (cRPS ◁ (Mbx ◁ (ia' ◁ (Pr ◁ (R6 ▷ l)))))) ≫
      eqToHom h₅ ≫ (p ≫ q₂) ◁ ((T1 ▷ as₃) ▷ (bx₃ ≫ (cST ≫ (E₃ ≫ (il ≫ l))))) ≫ eqToHom h₆ ≫
      (p ≫ (q₂ ≫ cRPS₃)) ◁ ((T2 ▷ as₄) ▷ (cST ≫ (E₃ ≫ (il ≫ l)))) ≫ eqToHom h₇ ≫
      (p ≫ (q₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ◁ ((T3 ▷ asI) ▷ (il ≫ l)) ≫ eqToHom h₈ =
    (eqToHom (show p ≫ (cRS ≫ (MG ≫ (P ≫ (ERS ≫ l)))) = (p ≫ cRS) ≫ (MG ≫ (P ≫ (ERS ≫ l))) by simp only [Category.assoc]) ≫
      (p ≫ cRS) ◁ (R1 ▷ (P ≫ (ERS ≫ l))) ≫
      eqToHom (show (p ≫ cRS) ≫ (MG' ≫ (P ≫ (ERS ≫ l))) = p ≫ (cV₀ ≫ (M' ≫ (P ≫ (ERS ≫ l)))) by
        simpa only [Category.assoc] using h₁) ≫
      p ◁ (R2 ▷ (M' ≫ (P ≫ (ERS ≫ l)))) ≫
      eqToHom (show p ≫ (cV ≫ (M' ≫ (P ≫ (ERS ≫ l)))) = (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ≫ ((ifr ≫ M') ≫ (P ≫ (ERS ≫ l))) by
        simpa only [Category.assoc] using h₂) ≫
      (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ◁ (R3 ▷ (P ≫ (ERS ≫ l))) ≫
      eqToHom (show (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ≫ ((M'' ≫ ifr') ≫ (P ≫ (ERS ≫ l))) =
          (p ≫ (p₂ ≫ cRPS)) ≫ ((bx ≫ M''') ≫ (ia' ≫ (ifr' ≫ (P ≫ (ERS ≫ l))))) by simpa only [Category.assoc] using h₃) ≫
      (p ≫ (p₂ ≫ cRPS)) ◁ (R4 ▷ (ia' ≫ (ifr' ≫ (P ≫ (ERS ≫ l))))) ≫
      eqToHom (show (p ≫ (p₂ ≫ cRPS)) ≫ (Mbx ≫ (ia' ≫ (ifr' ≫ (P ≫ (ERS ≫ l))))) =
          (p ≫ q₂) ≫ ((S₆ ≫ as₃) ≫ (bx₃ ≫ (E ≫ ((vf ≫ ERS) ≫ l)))) by
        simp only [Category.assoc] at h₄ ⊢; rw [h₄, ← reassoc_of% hUp]) ≫
      (p ≫ q₂) ◁ ((T1 ▷ as₃) ▷ (bx₃ ≫ (E ≫ ((vf ≫ ERS) ≫ l)))) ≫
      eqToHom (show (p ≫ q₂) ≫ ((T₆ ≫ as₃) ≫ (bx₃ ≫ (E ≫ ((vf ≫ ERS) ≫ l)))) =
          (p ≫ (q₂ ≫ cRPS₃)) ≫ ((S₇ ≫ as₄) ≫ (E ≫ ((vf ≫ ERS) ≫ l))) by simp only [Category.assoc, reassoc_of% h']) ≫
      (p ≫ (q₂ ≫ cRPS₃)) ◁ ((T2 ▷ as₄) ▷ (E ≫ ((vf ≫ ERS) ≫ l)))) ≫
    (eqToHom (show (p ≫ (q₂ ≫ cRPS₃)) ≫ ((T₇ ≫ as₄) ≫ (E ≫ ((vf ≫ ERS) ≫ l))) =
          (p ≫ (q₂ ≫ (cRPS₃ ≫ (T₇ ≫ (as₄ ≫ E))))) ≫ ((vf ≫ ERS) ≫ l) by simp only [Category.assoc]) ≫
      (p ≫ (q₂ ≫ (cRPS₃ ≫ (T₇ ≫ (as₄ ≫ E))))) ◁ (R5 ▷ l) ≫ (p ≫ (q₂ ≫ (cRPS₃ ≫ (T₇ ≫ (as₄ ≫ E))))) ◁ (R6 ▷ l) ≫
      eqToHom (show (p ≫ (q₂ ≫ (cRPS₃ ≫ (T₇ ≫ (as₄ ≫ E))))) ≫ (eSV ≫ l) =
          (p ≫ (q₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ≫ ((S₈ ≫ asI) ≫ (il ≫ l)) by
        simp only [Category.assoc] at h₇ ⊢; rw [← h₇, hLow]) ≫
      (p ≫ (q₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ◁ ((T3 ▷ asI) ▷ (il ≫ l)) ≫ eqToHom h₈) := by
  conv_lhs =>
    simp only [stbs_nest, whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
      whiskerLeft_comp, whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [stbs_exch (p ≫ q₂) R6 (T1 ▷ as₃) (bx₃ ≫ E) (L₂ := p ≫ (q₂ ≫ (T₆ ≫ (as₃ ≫ (bx₃ ≫ E)))))
    (R₁ := bx₃ ≫ (E ≫ (eSv ≫ l)))]
  rotate_left; all_goals try simp only [Category.assoc, hLow, hUp]
  try simp only [eqToHom_trans_assoc]
  rw [stbs_exch (p ≫ q₂) R5 (T1 ▷ as₃) (bx₃ ≫ E) (L₂ := p ≫ (q₂ ≫ (T₆ ≫ (as₃ ≫ (bx₃ ≫ E)))))
    (R₁ := bx₃ ≫ (E ≫ ((vf ≫ ERS) ≫ l)))]
  rotate_left; all_goals try simp only [Category.assoc, hUp]
  try simp only [eqToHom_trans_assoc]
  rw [stbs_exch (p ≫ (q₂ ≫ cRPS₃)) R6 (T2 ▷ as₄) E (L₂ := p ≫ (q₂ ≫ (cRPS₃ ≫ (T₇ ≫ (as₄ ≫ E)))))
    (R₁ := E ≫ (eSv ≫ l))]
  rotate_left; all_goals try simp only [Category.assoc, hLow, reassoc_of% h']
  try simp only [eqToHom_trans_assoc]
  rw [stbs_exch (p ≫ (q₂ ≫ cRPS₃)) R5 (T2 ▷ as₄) E (L₂ := p ≫ (q₂ ≫ (cRPS₃ ≫ (T₇ ≫ (as₄ ≫ E)))))
    (R₁ := E ≫ ((vf ≫ ERS) ≫ l))]
  rotate_left; all_goals try simp only [Category.assoc, reassoc_of% h']
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end CoreBMirror

end Cattrace
