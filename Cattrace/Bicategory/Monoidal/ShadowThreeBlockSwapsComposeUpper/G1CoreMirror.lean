import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1CoreA

-- TRIAL-6 PATCH (maintainer, 2026-11-13): under the in-place generalization set (coord/changes/weak_generalization.md)
-- the cast-kit proofs of this family elaborate through the weak-class projections and exceed the default heartbeats
-- (whnf / tactic-execution timeouts at 200000 in G1Compose, G1ComposeMirror, G1TransportTopMirror, G1TransportBotMirror).
-- Proof budget only; declaration-level `set_option … in` lines keep their own values; no statement changes.
set_option maxHeartbeats 4000000

/-!
# The generic assembly of the transports, right side with opaque swap atoms (G1, lem_shadow_three_block_swaps_compose_upper)

A variant of the lower hand's `stbs_rhsA_core` (`Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1CoreA`) over an
arbitrary strict bicategory. The erased calculus is not mirror-symmetric in which tensorator cells are Σ's (`tensorIdCompRight`,
`compTensorLeftId`, `blockUnitMerge` are casts, `tensorIdCompLeft`, `compTensorRightId`, `unitBlockMerge` are Σ's, on both
sides), so the mirrored openings erase to the patterns of the OTHER lower opening: `ω°^{top}` to the lower `ω^{bot}`'s, `ω°^{bot}`
to the lower `ω^{top}`'s. Hence the upper transport (B°), `σ°^{top}_1 ; ω°^{bot}_3 = ω°^{top}_1 ; T°^{top}_1`, is sorted by the
lower's (A) cores — the left side by `stbs_lhsA_core` as it is — except that the three level cells of the intrinsic swap are the
mirror top cells, erased to `(a ◁ (braidNat⁻¹ ▷ a)) ▷ a•` (`stbsm_tgtNat_inv_eq`) where `stbs_rhsA_core` expects `braidNat⁻¹ ▷ a`
with the braid word shared between consecutive atoms. `stbsm_rhsA_core` states the right side of (A) with the three swap atoms
`B6`, `B7`, `B8` as arbitrary 2-cells in their whiskering contexts (the far commutations treat them opaquely: `stbs_exch` takes any
2-cell), so that both the simple and the wrapped erased level cells instantiate it. Side-free.
-/
universe w v u
open CategoryTheory Bicategory

namespace Cattrace

section CoreMirror
variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- The right side of (A) sorted (upper chain, cast, lower chain), with the three intrinsic-swap atoms `B6 : S₆ ⟶ T₆`,
`B7 : S₇ ⟶ T₇`, `B8 : S₈ ⟶ T₈` opaque. Variant of `stbs_rhsA_core`; its hypotheses `hUp`, `h'` carry the swap words `S₆`, `T₆`,
`S₇` as wholes. -/
theorem stbsm_rhsA_core {a i x₁' y₂ y w j z i₂' x₃' x₄'' x₅'' x₅''' x₄''' v' i₂ x₃''' y₃ w₃ j₃ x₆ y₆ w₆ : C}
    {p : a ⟶ i} {cSR : i ⟶ x₁'} {Gi : x₁' ⟶ y₂} {vC VC : i ⟶ y₂} {iM : y₂ ⟶ y} {P : y ⟶ w} {ERS : w ⟶ j} {l : j ⟶ z}
    (B1 : cSR ≫ Gi ⟶ vC) (B2 : vC ⟶ VC)
    {q₂ : i ⟶ i₂'} {cPSR : i₂' ⟶ x₃'} {rest' : x₃' ⟶ y₂} {vC₃ : i₂' ⟶ y₂} (B3 : vC₃ ⟶ cPSR ≫ rest')
    {bx' : x₃' ⟶ x₄''} {ia'' : x₄'' ⟶ x₅''} {fr' : x₅'' ⟶ y₂} {iM' : x₅'' ⟶ x₅'''} {fr'' : x₅''' ⟶ y} (B4 : fr' ≫ iM ⟶ iM' ≫ fr'')
    {bxM : x₃' ⟶ x₄'''} {ia''' : x₄''' ⟶ x₅'''} {Pb : x₅''' ⟶ v'} {vEs VEs : v' ⟶ j} (B5 : vEs ⟶ VEs)
    {p₂ : i ⟶ i₂} {S₆ T₆ : i₂ ⟶ x₃'''} (B6 : S₆ ⟶ T₆)
    {bx₃ : x₃''' ⟶ y₃} {cST : y₃ ⟶ w₃} {E₃ : w₃ ⟶ j₃} {il : j₃ ⟶ j}
    {cRPS₃ : i₂ ⟶ x₆} {S₇ T₇ : x₆ ⟶ y₃} (B7 : S₇ ⟶ T₇)
    {Mbx₃ : x₆ ⟶ y₆} {cST' : y₆ ⟶ w₆} {S₈ T₈ : w₆ ⟶ j₃} (B8 : S₈ ⟶ T₈)
    (E : y₃ ⟶ x₅''')
    {W₀ Φ : a ⟶ z}
    {g₀ : W₀ = p ≫ ((cSR ≫ Gi) ≫ (iM ≫ (P ≫ (ERS ≫ l))))}
    {g₁ : p ≫ (VC ≫ (iM ≫ (P ≫ (ERS ≫ l)))) = p ≫ (q₂ ≫ (vC₃ ≫ (iM ≫ (P ≫ (ERS ≫ l)))))}
    {g₂ : p ≫ (q₂ ≫ ((cPSR ≫ rest') ≫ (iM ≫ (P ≫ (ERS ≫ l))))) =
      p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ (ia'' ≫ ((fr' ≫ iM) ≫ (P ≫ (ERS ≫ l)))))))}
    {g₃ : p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ (ia'' ≫ ((iM' ≫ fr'') ≫ (P ≫ (ERS ≫ l))))))) =
      p ≫ (q₂ ≫ (cPSR ≫ (bxM ≫ (ia''' ≫ (Pb ≫ (vEs ≫ l))))))}
    {g₄ : p ≫ (q₂ ≫ (cPSR ≫ (bxM ≫ (ia''' ≫ (Pb ≫ (VEs ≫ l)))))) =
      (p ≫ p₂) ≫ (S₆ ≫ (bx₃ ≫ (cST ≫ (E₃ ≫ (il ≫ l)))))}
    {g₅ : (p ≫ p₂) ≫ (T₆ ≫ (bx₃ ≫ (cST ≫ (E₃ ≫ (il ≫ l))))) =
      (p ≫ (p₂ ≫ cRPS₃)) ≫ (S₇ ≫ (cST ≫ (E₃ ≫ (il ≫ l))))}
    {g₆ : (p ≫ (p₂ ≫ cRPS₃)) ≫ (T₇ ≫ (cST ≫ (E₃ ≫ (il ≫ l)))) =
      (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ≫ (S₈ ≫ (il ≫ l))}
    {g₇ : (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ≫ (T₈ ≫ (il ≫ l)) = Φ}
    (hUp : q₂ ≫ (cPSR ≫ (bxM ≫ ia''')) = p₂ ≫ (S₆ ≫ (bx₃ ≫ E)))
    (hLow : cST ≫ (E₃ ≫ (il ≫ l)) = E ≫ (Pb ≫ (VEs ≫ l))) (h' : T₆ ≫ bx₃ = cRPS₃ ≫ S₇) :
    eqToHom g₀ ≫ p ◁ (B1 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ p ◁ (B2 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom g₁ ≫
      p ◁ (q₂ ◁ (B3 ▷ (iM ≫ (P ≫ (ERS ≫ l))))) ≫ eqToHom g₂ ≫
      p ◁ (q₂ ◁ (cPSR ◁ (bx' ◁ (ia'' ◁ (B4 ▷ (P ≫ (ERS ≫ l))))))) ≫ eqToHom g₃ ≫
      p ◁ (q₂ ◁ (cPSR ◁ (bxM ◁ (ia''' ◁ (Pb ◁ (B5 ▷ l)))))) ≫ eqToHom g₄ ≫
      (p ≫ p₂) ◁ (B6 ▷ (bx₃ ≫ (cST ≫ (E₃ ≫ (il ≫ l))))) ≫ eqToHom g₅ ≫
      (p ≫ (p₂ ≫ cRPS₃)) ◁ (B7 ▷ (cST ≫ (E₃ ≫ (il ≫ l)))) ≫ eqToHom g₆ ≫
      (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ◁ (B8 ▷ (il ≫ l)) ≫ eqToHom g₇ =
    (eqToHom g₀ ≫ p ◁ (B1 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ p ◁ (B2 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫
      eqToHom (show p ≫ (VC ≫ (iM ≫ (P ≫ (ERS ≫ l)))) = (p ≫ q₂) ≫ (vC₃ ≫ (iM ≫ (P ≫ (ERS ≫ l)))) by
        simpa only [Category.assoc] using g₁) ≫
      (p ≫ q₂) ◁ (B3 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫
      eqToHom (show (p ≫ q₂) ≫ ((cPSR ≫ rest') ≫ (iM ≫ (P ≫ (ERS ≫ l)))) =
          (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ≫ ((fr' ≫ iM) ≫ (P ≫ (ERS ≫ l))) by simpa only [Category.assoc] using g₂) ≫
      (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ◁ (B4 ▷ (P ≫ (ERS ≫ l))) ≫
      eqToHom (show (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ≫ ((iM' ≫ fr'') ≫ (P ≫ (ERS ≫ l))) =
          (p ≫ p₂) ≫ (S₆ ≫ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))) by
        simp only [Category.assoc] at g₃ ⊢; rw [g₃, ← reassoc_of% hUp]) ≫
      (p ≫ p₂) ◁ (B6 ▷ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))) ≫
      eqToHom (show (p ≫ p₂) ≫ (T₆ ≫ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))) =
          (p ≫ (p₂ ≫ cRPS₃)) ≫ (S₇ ≫ ((E ≫ Pb) ≫ (vEs ≫ l))) by
        simp only [Category.assoc, reassoc_of% h']) ≫
      (p ≫ (p₂ ≫ cRPS₃)) ◁ (B7 ▷ ((E ≫ Pb) ≫ (vEs ≫ l)))) ≫
    (eqToHom (show (p ≫ (p₂ ≫ cRPS₃)) ≫ (T₇ ≫ ((E ≫ Pb) ≫ (vEs ≫ l))) =
          (p ≫ (p₂ ≫ (cRPS₃ ≫ (T₇ ≫ (E ≫ Pb))))) ≫ (vEs ≫ l) by simp only [Category.assoc]) ≫
      (p ≫ (p₂ ≫ (cRPS₃ ≫ (T₇ ≫ (E ≫ Pb))))) ◁ (B5 ▷ l) ≫
      eqToHom (show (p ≫ (p₂ ≫ (cRPS₃ ≫ (T₇ ≫ (E ≫ Pb))))) ≫ (VEs ≫ l) =
          (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ≫ (S₈ ≫ (il ≫ l)) by
        simp only [Category.assoc] at g₆ ⊢; rw [← g₆, hLow]) ≫
      (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ◁ (B8 ▷ (il ≫ l)) ≫ eqToHom g₇) := by
  conv_lhs =>
    simp only [stbs_nest, whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
      whiskerLeft_comp, whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [stbs_exch (p ≫ p₂) B5 B6 (bx₃ ≫ (E ≫ Pb)) (L₂ := p ≫ (p₂ ≫ (T₆ ≫ (bx₃ ≫ (E ≫ Pb)))))
    (R₁ := (bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))]
  rotate_left; all_goals try simp only [Category.assoc, hLow, reassoc_of% hUp]
  try simp only [eqToHom_trans_assoc]
  rw [stbs_exch (p ≫ (p₂ ≫ cRPS₃)) B5 B7 (E ≫ Pb) (L₂ := p ≫ (p₂ ≫ (cRPS₃ ≫ (T₇ ≫ (E ≫ Pb)))))
    (R₁ := (E ≫ Pb) ≫ (vEs ≫ l))]
  rotate_left; all_goals try simp only [Category.assoc, hLow, reassoc_of% h']
  simp only [eqToHom_trans_assoc]

end CoreMirror

end Cattrace
