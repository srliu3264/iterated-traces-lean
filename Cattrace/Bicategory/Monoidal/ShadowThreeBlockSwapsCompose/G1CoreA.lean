import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1Core

-- TRIAL-6 PATCH (maintainer, 2026-11-13): under the in-place generalization set (coord/changes/weak_generalization.md)
-- the cast-kit proofs of this family elaborate through the weak-class projections and exceed the default heartbeats
-- (whnf / tactic-execution timeouts at 200000 in G1Compose, G1ComposeMirror, G1TransportTopMirror, G1TransportBotMirror).
-- Proof budget only; declaration-level `set_option … in` lines keep their own values; no statement changes.
set_option maxHeartbeats 4000000

/-!
# The generic assembly of transport (A), `Σ^{bot}_j = T^{bot}_j` (G1, lem_shadow_three_block_swaps_compose_lower)

Over an arbitrary strict bicategory, on the erased normal forms of the two sides of `σ^{bot}_j ; ω^{top}_{j+1} =
ω^{bot}_j ; T^{bot}_j` (every cast an `eqToHom`, every other cell an atom `L ◁ (A ▷ R)` in its whiskering context; the
inner opening `W` and the closing `W'` are atoms too, kept opaque):

* `stbs_nest`: nested left whiskerings flattened to one context.
* `stbs_lhsA_core`: the left side `σ ; Open' ; Close'`, nine atoms, sorted by four far commutations (`stbs_exch`) into its
  upper chain (the swap's C- and box-level cells `A1`, `A2`, the opening's `A4`-`A7`) followed by its lower chain (the
  swap's E-level cell `A3`, the closing's `A8`, `A9`); the strictness facts enter as the 1-cell equations `hbl`, `h₄'`-`h₆'`.
* `stbs_rhsA_core`: the right side `Open ; Close ; T`, eight atoms, two far commutations (the closing's `B5` past the
  intrinsic swap's C- and box-level cells `B6`, `B7`), with the 1-cell equations `hUp`, `hLow` (the rebracketing casts split
  into their upper and lower parts along the cast letter `E`) and `h'`.
* `stbs_glue`: the two sides agree when their upper chains agree up to the cast between the junction words and their
  lower chains agree up to the same cast — the two local identities of `G1UpperA` and `G1LowerA`.

Side-free: the upper node's mirror hand instantiates the same lemmas on the mirrored cells.
-/
universe w v u
open CategoryTheory Bicategory

namespace Cattrace

section CoreA
variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- Nested left whiskering flattened: `f ◁ (g ◁ η) = cast ≫ (f ≫ g) ◁ η ≫ cast` (strict bicategory). -/
theorem stbs_nest {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ⟶ h') :
    f ◁ (g ◁ η) = eqToHom (Bicategory.Strict.assoc f g h).symm ≫ (f ≫ g) ◁ η ≫ eqToHom (Bicategory.Strict.assoc f g h') := by
  simp only [comp_whiskerLeft, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans, Category.comp_id]

/-- The left side of (A) sorted: upper chain, cast, lower chain. -/
theorem stbs_lhsA_core {a i x₁ x₁' y y' w w' j z x₂ i₂ x₃ x₄ x₅ x₅' x₄' v : C}
    {p : a ⟶ i} {bI : i ⟶ i} {cSR : i ⟶ x₁'} {cRS : i ⟶ x₁} {b₁ : x₁ ⟶ x₁'} {GM : x₁' ⟶ y} {MG : x₁ ⟶ y'} {b₂ : y' ⟶ y}
    {P : y ⟶ w} {P' : y' ⟶ w'} {b' : w' ⟶ w} {ERS : w ⟶ j} {ESR : w' ⟶ j} {bJ : j ⟶ j} {l : j ⟶ z}
    (A1 : bI ≫ cSR ⟶ cRS ≫ b₁) (A2 : b₁ ≫ GM ⟶ MG ≫ b₂) (A3 : b' ≫ ERS ⟶ ESR ≫ bJ)
    {MG' : x₁ ⟶ y'} (A4 : MG ⟶ MG') {cV₀ cV : i ⟶ x₂} {M' : x₂ ⟶ y'} (A5 : cV₀ ⟶ cV)
    {p₂ : i ⟶ i₂} {cRPS : i₂ ⟶ x₃} {bx : x₃ ⟶ x₄} {ia : x₄ ⟶ x₅} {ifr : x₅ ⟶ x₂} {M'' : x₅ ⟶ x₅'} {ifr' : x₅' ⟶ y'}
    (A6 : ifr ≫ M' ⟶ M'' ≫ ifr') {M''' : x₄ ⟶ x₄'} {ia' : x₄' ⟶ x₅'} {Mbx : x₃ ⟶ x₄'} (A7 : bx ≫ M''' ⟶ Mbx)
    {Pr : x₅' ⟶ v} {vf : v ⟶ w'} {eSv eSV : v ⟶ j} (A8 : vf ≫ ESR ⟶ eSv) (A9 : eSv ⟶ eSV)
    {W₀ Φ : a ⟶ z}
    {h₀ : W₀ = (p ≫ (bI ≫ cSR)) ≫ (GM ≫ (P ≫ (ERS ≫ l)))}
    {h₁ : (p ≫ (cRS ≫ b₁)) ≫ (GM ≫ (P ≫ (ERS ≫ l))) = p ≫ (cRS ≫ ((b₁ ≫ GM) ≫ (P ≫ (ERS ≫ l))))}
    {h₂ : p ≫ (cRS ≫ ((MG ≫ b₂) ≫ (P ≫ (ERS ≫ l)))) = p ≫ (cRS ≫ (MG ≫ (P' ≫ ((b' ≫ ERS) ≫ l))))}
    {h₃ : p ≫ (cRS ≫ (MG ≫ (P' ≫ ((ESR ≫ bJ) ≫ l)))) = p ≫ (cRS ≫ (MG ≫ (P' ≫ (ESR ≫ l))))}
    {h₄ : p ≫ (cRS ≫ (MG' ≫ (P' ≫ (ESR ≫ l)))) = p ≫ (cV₀ ≫ (M' ≫ (P' ≫ (ESR ≫ l))))}
    {h₅ : p ≫ (cV ≫ (M' ≫ (P' ≫ (ESR ≫ l)))) = p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ (ia ≫ ((ifr ≫ M') ≫ (P' ≫ (ESR ≫ l)))))))}
    {h₆ : p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ (ia ≫ ((M'' ≫ ifr') ≫ (P' ≫ (ESR ≫ l))))))) =
      p ≫ (p₂ ≫ (cRPS ≫ ((bx ≫ M''') ≫ (ia' ≫ (ifr' ≫ (P' ≫ (ESR ≫ l)))))))}
    {h₇ : p ≫ (p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ (ifr' ≫ (P' ≫ (ESR ≫ l))))))) =
      p ≫ (p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ (Pr ≫ ((vf ≫ ESR) ≫ l))))))}
    {h₈ : p ≫ (p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ (Pr ≫ (eSV ≫ l)))))) = Φ}
    (hbl : bJ ≫ l = l) (h₄' : cRS ≫ MG' = cV₀ ≫ M') (h₅' : cV = p₂ ≫ (cRPS ≫ (bx ≫ (ia ≫ ifr)))) (h₆' : ia ≫ M'' = M''' ≫ ia') :
    eqToHom h₀ ≫ (p ◁ A1) ▷ (GM ≫ (P ≫ (ERS ≫ l))) ≫ eqToHom h₁ ≫ p ◁ (cRS ◁ (A2 ▷ (P ≫ (ERS ≫ l)))) ≫ eqToHom h₂ ≫
      p ◁ (cRS ◁ (MG ◁ (P' ◁ (A3 ▷ l)))) ≫ eqToHom h₃ ≫ p ◁ (cRS ◁ (A4 ▷ (P' ≫ (ESR ≫ l)))) ≫ eqToHom h₄ ≫
      p ◁ (A5 ▷ (M' ≫ (P' ≫ (ESR ≫ l)))) ≫ eqToHom h₅ ≫ p ◁ (p₂ ◁ (cRPS ◁ (bx ◁ (ia ◁ (A6 ▷ (P' ≫ (ESR ≫ l))))))) ≫
      eqToHom h₆ ≫ p ◁ (p₂ ◁ (cRPS ◁ (A7 ▷ (ia' ≫ (ifr' ≫ (P' ≫ (ESR ≫ l))))))) ≫ eqToHom h₇ ≫
      p ◁ (p₂ ◁ (cRPS ◁ (Mbx ◁ (ia' ◁ (Pr ◁ (A8 ▷ l)))))) ≫ p ◁ (p₂ ◁ (cRPS ◁ (Mbx ◁ (ia' ◁ (Pr ◁ (A9 ▷ l)))))) ≫
      eqToHom h₈ =
    (eqToHom (show W₀ = p ≫ ((bI ≫ cSR) ≫ (GM ≫ (P ≫ (ERS ≫ l)))) by rw [h₀]; simp only [Category.assoc]) ≫
      p ◁ (A1 ▷ (GM ≫ (P ≫ (ERS ≫ l)))) ≫
      eqToHom (show p ≫ ((cRS ≫ b₁) ≫ (GM ≫ (P ≫ (ERS ≫ l)))) = (p ≫ cRS) ≫ ((b₁ ≫ GM) ≫ (P ≫ (ERS ≫ l))) by
        simp only [Category.assoc]) ≫
      (p ≫ cRS) ◁ (A2 ▷ (P ≫ (ERS ≫ l))) ≫
      eqToHom (show (p ≫ cRS) ≫ ((MG ≫ b₂) ≫ (P ≫ (ERS ≫ l))) = (p ≫ cRS) ≫ (MG ≫ (P' ≫ ((b' ≫ ERS) ≫ l))) by
        simpa only [Category.assoc] using h₂) ≫
      (p ≫ cRS) ◁ (A4 ▷ (P' ≫ ((b' ≫ ERS) ≫ l))) ≫
      eqToHom (show (p ≫ cRS) ≫ (MG' ≫ (P' ≫ ((b' ≫ ERS) ≫ l))) = p ≫ (cV₀ ≫ ((M' ≫ P') ≫ ((b' ≫ ERS) ≫ l))) by
        simp only [Category.assoc, reassoc_of% h₄']) ≫
      p ◁ (A5 ▷ ((M' ≫ P') ≫ ((b' ≫ ERS) ≫ l))) ≫
      eqToHom (show p ≫ (cV ≫ ((M' ≫ P') ≫ ((b' ≫ ERS) ≫ l))) =
          (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ≫ ((ifr ≫ M') ≫ (P' ≫ ((b' ≫ ERS) ≫ l))) by
        simp only [Category.assoc, h₅']) ≫
      (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ◁ (A6 ▷ (P' ≫ ((b' ≫ ERS) ≫ l))) ≫
      eqToHom (show (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ≫ ((M'' ≫ ifr') ≫ (P' ≫ ((b' ≫ ERS) ≫ l))) =
          (p ≫ (p₂ ≫ cRPS)) ≫ ((bx ≫ M''') ≫ ((ia' ≫ (ifr' ≫ P')) ≫ ((b' ≫ ERS) ≫ l))) by
        simp only [Category.assoc, reassoc_of% h₆']) ≫
      (p ≫ (p₂ ≫ cRPS)) ◁ (A7 ▷ ((ia' ≫ (ifr' ≫ P')) ≫ ((b' ≫ ERS) ≫ l)))) ≫
    (eqToHom (show (p ≫ (p₂ ≫ cRPS)) ≫ (Mbx ≫ ((ia' ≫ (ifr' ≫ P')) ≫ ((b' ≫ ERS) ≫ l))) =
          (p ≫ (p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ (ifr' ≫ P')))))) ≫ ((b' ≫ ERS) ≫ l) by simp only [Category.assoc]) ≫
      (p ≫ (p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ (ifr' ≫ P')))))) ◁ (A3 ▷ l) ≫
      eqToHom (show (p ≫ (p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ (ifr' ≫ P')))))) ≫ ((ESR ≫ bJ) ≫ l) =
          (p ≫ (p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ Pr))))) ≫ ((vf ≫ ESR) ≫ l) by
        simp only [Category.assoc, hbl]; simpa only [Category.assoc] using h₇) ≫
      (p ≫ (p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ Pr))))) ◁ (A8 ▷ l) ≫
      (p ≫ (p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ Pr))))) ◁ (A9 ▷ l) ≫
      eqToHom (show (p ≫ (p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ Pr))))) ≫ (eSV ≫ l) = Φ by simpa only [Category.assoc] using h₈)) := by
  conv_lhs =>
    simp only [stbs_nest, whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
      whiskerLeft_comp, whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [stbs_exch (p ≫ cRS) A3 A4 P' (L₂ := p ≫ (cRS ≫ (MG' ≫ P'))) (R₁ := P' ≫ ((b' ≫ ERS) ≫ l))]
  rotate_left; all_goals try simp only [Category.assoc, hbl]
  try simp only [eqToHom_trans_assoc]
  rw [stbs_exch p A3 A5 (M' ≫ P') (L₂ := p ≫ (cV ≫ (M' ≫ P'))) (R₁ := (M' ≫ P') ≫ ((b' ≫ ERS) ≫ l))]
  rotate_left; all_goals try simp only [Category.assoc, hbl, reassoc_of% h₄']
  try simp only [eqToHom_trans_assoc]
  rw [stbs_exch (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) A3 A6 P' (L₂ := p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ (ia ≫ (M'' ≫ (ifr' ≫ P')))))))
    (R₁ := P' ≫ ((b' ≫ ERS) ≫ l))]
  rotate_left; all_goals try simp only [Category.assoc, hbl, h₅']
  try simp only [eqToHom_trans_assoc]
  rw [stbs_exch (p ≫ (p₂ ≫ cRPS)) A3 A7 (ia' ≫ (ifr' ≫ P')) (L₂ := p ≫ (p₂ ≫ (cRPS ≫ (Mbx ≫ (ia' ≫ (ifr' ≫ P'))))))
    (R₁ := (ia' ≫ (ifr' ≫ P')) ≫ ((b' ≫ ERS) ≫ l))]
  rotate_left; all_goals try simp only [Category.assoc, hbl, reassoc_of% h₆']
  simp only [eqToHom_trans_assoc]

/-- The right side of (A) sorted: upper chain, cast, lower chain. -/
theorem stbs_rhsA_core {a i x₁' y₂ y w j z i₂' x₃' x₄'' x₅'' x₅''' x₄''' v' i₂ i₃ x₃'' x₃''' x₆ y₃ w₃ j₃ y₃' y₆ w₆ w₆' j₃' : C}
    {p : a ⟶ i} {cSR : i ⟶ x₁'} {Gi : x₁' ⟶ y₂} {vC VC : i ⟶ y₂} {iM : y₂ ⟶ y} {P : y ⟶ w} {ERS : w ⟶ j} {l : j ⟶ z}
    (B1 : cSR ≫ Gi ⟶ vC) (B2 : vC ⟶ VC)
    {q₂ : i ⟶ i₂'} {cPSR : i₂' ⟶ x₃'} {rest' : x₃' ⟶ y₂} {vC₃ : i₂' ⟶ y₂} (B3 : vC₃ ⟶ cPSR ≫ rest')
    {bx' : x₃' ⟶ x₄''} {ia'' : x₄'' ⟶ x₅''} {fr' : x₅'' ⟶ y₂} {iM' : x₅'' ⟶ x₅'''} {fr'' : x₅''' ⟶ y} (B4 : fr' ≫ iM ⟶ iM' ≫ fr'')
    {bxM : x₃' ⟶ x₄'''} {ia''' : x₄''' ⟶ x₅'''} {Pb : x₅''' ⟶ v'} {vEs VEs : v' ⟶ j} (B5 : vEs ⟶ VEs)
    {p₂ : i ⟶ i₂} {bI₃ : i₂ ⟶ i₃} {cPSR₃ : i₃ ⟶ x₃''} {as₃ : x₃'' ⟶ x₃'''} {cRPS₃ : i₂ ⟶ x₆} {br₃ : x₆ ⟶ x₃''}
    (B6 : bI₃ ≫ cPSR₃ ⟶ cRPS₃ ≫ br₃)
    {bx₃ : x₃''' ⟶ y₃} {cST : y₃ ⟶ w₃} {E₃ : w₃ ⟶ j₃} {il : j₃ ⟶ j}
    {bxM₃ : x₃'' ⟶ y₃'} {as₄ : y₃' ⟶ y₃} {Mbx₃ : x₆ ⟶ y₆} {br₅ : y₆ ⟶ y₃'} (B7 : br₃ ≫ bxM₃ ⟶ Mbx₃ ≫ br₅)
    {cST' : y₆ ⟶ w₆} {brE : w₆ ⟶ w₆'} {E₃' : w₆' ⟶ j₃'} {asI : j₃' ⟶ j₃} {E₆ : w₆ ⟶ j₃} {brI : j₃ ⟶ j₃'} (B8 : brE ≫ E₃' ⟶ E₆ ≫ brI)
    (E : y₃ ⟶ x₅''')
    {W₀ Φ : a ⟶ z}
    {g₀ : W₀ = p ≫ ((cSR ≫ Gi) ≫ (iM ≫ (P ≫ (ERS ≫ l))))}
    {g₁ : p ≫ (VC ≫ (iM ≫ (P ≫ (ERS ≫ l)))) = p ≫ (q₂ ≫ (vC₃ ≫ (iM ≫ (P ≫ (ERS ≫ l)))))}
    {g₂ : p ≫ (q₂ ≫ ((cPSR ≫ rest') ≫ (iM ≫ (P ≫ (ERS ≫ l))))) =
      p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ (ia'' ≫ ((fr' ≫ iM) ≫ (P ≫ (ERS ≫ l)))))))}
    {g₃ : p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ (ia'' ≫ ((iM' ≫ fr'') ≫ (P ≫ (ERS ≫ l))))))) =
      p ≫ (q₂ ≫ (cPSR ≫ (bxM ≫ (ia''' ≫ (Pb ≫ (vEs ≫ l))))))}
    {g₄ : p ≫ (q₂ ≫ (cPSR ≫ (bxM ≫ (ia''' ≫ (Pb ≫ (VEs ≫ l)))))) =
      (p ≫ p₂) ≫ (((bI₃ ≫ cPSR₃) ≫ as₃) ≫ (bx₃ ≫ (cST ≫ (E₃ ≫ (il ≫ l)))))}
    {g₅ : (p ≫ p₂) ≫ (((cRPS₃ ≫ br₃) ≫ as₃) ≫ (bx₃ ≫ (cST ≫ (E₃ ≫ (il ≫ l))))) =
      (p ≫ (p₂ ≫ cRPS₃)) ≫ (((br₃ ≫ bxM₃) ≫ as₄) ≫ (cST ≫ (E₃ ≫ (il ≫ l))))}
    {g₆ : (p ≫ (p₂ ≫ cRPS₃)) ≫ (((Mbx₃ ≫ br₅) ≫ as₄) ≫ (cST ≫ (E₃ ≫ (il ≫ l)))) =
      (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ≫ (((brE ≫ E₃') ≫ asI) ≫ (il ≫ l))}
    {g₇ : (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ≫ (((E₆ ≫ brI) ≫ asI) ≫ (il ≫ l)) = Φ}
    (hUp : q₂ ≫ (cPSR ≫ (bxM ≫ ia''')) = p₂ ≫ (bI₃ ≫ (cPSR₃ ≫ (as₃ ≫ (bx₃ ≫ E)))))
    (hLow : cST ≫ (E₃ ≫ (il ≫ l)) = E ≫ (Pb ≫ (VEs ≫ l))) (h' : as₃ ≫ bx₃ = bxM₃ ≫ as₄) :
    eqToHom g₀ ≫ p ◁ (B1 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ p ◁ (B2 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom g₁ ≫
      p ◁ (q₂ ◁ (B3 ▷ (iM ≫ (P ≫ (ERS ≫ l))))) ≫ eqToHom g₂ ≫
      p ◁ (q₂ ◁ (cPSR ◁ (bx' ◁ (ia'' ◁ (B4 ▷ (P ≫ (ERS ≫ l))))))) ≫ eqToHom g₃ ≫
      p ◁ (q₂ ◁ (cPSR ◁ (bxM ◁ (ia''' ◁ (Pb ◁ (B5 ▷ l)))))) ≫ eqToHom g₄ ≫
      (p ≫ p₂) ◁ ((B6 ▷ as₃) ▷ (bx₃ ≫ (cST ≫ (E₃ ≫ (il ≫ l))))) ≫ eqToHom g₅ ≫
      (p ≫ (p₂ ≫ cRPS₃)) ◁ ((B7 ▷ as₄) ▷ (cST ≫ (E₃ ≫ (il ≫ l)))) ≫ eqToHom g₆ ≫
      (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ◁ ((B8 ▷ asI) ▷ (il ≫ l)) ≫ eqToHom g₇ =
    (eqToHom g₀ ≫ p ◁ (B1 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ p ◁ (B2 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫
      eqToHom (show p ≫ (VC ≫ (iM ≫ (P ≫ (ERS ≫ l)))) = (p ≫ q₂) ≫ (vC₃ ≫ (iM ≫ (P ≫ (ERS ≫ l)))) by
        simpa only [Category.assoc] using g₁) ≫
      (p ≫ q₂) ◁ (B3 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫
      eqToHom (show (p ≫ q₂) ≫ ((cPSR ≫ rest') ≫ (iM ≫ (P ≫ (ERS ≫ l)))) =
          (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ≫ ((fr' ≫ iM) ≫ (P ≫ (ERS ≫ l))) by simpa only [Category.assoc] using g₂) ≫
      (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ◁ (B4 ▷ (P ≫ (ERS ≫ l))) ≫
      eqToHom (show (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ≫ ((iM' ≫ fr'') ≫ (P ≫ (ERS ≫ l))) =
          (p ≫ p₂) ≫ (((bI₃ ≫ cPSR₃) ≫ as₃) ≫ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))) by
        simp only [Category.assoc] at g₃ ⊢; rw [g₃, ← reassoc_of% hUp]) ≫
      (p ≫ p₂) ◁ ((B6 ▷ as₃) ▷ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))) ≫
      eqToHom (show (p ≫ p₂) ≫ (((cRPS₃ ≫ br₃) ≫ as₃) ≫ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))) =
          (p ≫ (p₂ ≫ cRPS₃)) ≫ (((br₃ ≫ bxM₃) ≫ as₄) ≫ ((E ≫ Pb) ≫ (vEs ≫ l))) by
        simp only [Category.assoc, reassoc_of% h']) ≫
      (p ≫ (p₂ ≫ cRPS₃)) ◁ ((B7 ▷ as₄) ▷ ((E ≫ Pb) ≫ (vEs ≫ l)))) ≫
    (eqToHom (show (p ≫ (p₂ ≫ cRPS₃)) ≫ (((Mbx₃ ≫ br₅) ≫ as₄) ≫ ((E ≫ Pb) ≫ (vEs ≫ l))) =
          (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ (br₅ ≫ (as₄ ≫ (E ≫ Pb))))))) ≫ (vEs ≫ l) by simp only [Category.assoc]) ≫
      (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ (br₅ ≫ (as₄ ≫ (E ≫ Pb))))))) ◁ (B5 ▷ l) ≫
      eqToHom (show (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ (br₅ ≫ (as₄ ≫ (E ≫ Pb))))))) ≫ (VEs ≫ l) =
          (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ≫ (((brE ≫ E₃') ≫ asI) ≫ (il ≫ l)) by
        simp only [Category.assoc] at g₆ ⊢; rw [← g₆, hLow]) ≫
      (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ◁ ((B8 ▷ asI) ▷ (il ≫ l)) ≫ eqToHom g₇) := by
  conv_lhs =>
    simp only [stbs_nest, whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
      whiskerLeft_comp, whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [stbs_exch (p ≫ p₂) B5 (B6 ▷ as₃) (bx₃ ≫ (E ≫ Pb)) (L₂ := p ≫ (p₂ ≫ (cRPS₃ ≫ (br₃ ≫ (as₃ ≫ (bx₃ ≫ (E ≫ Pb)))))))
    (R₁ := (bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))]
  rotate_left; all_goals try simp only [Category.assoc, hLow, reassoc_of% hUp]
  try simp only [eqToHom_trans_assoc]
  rw [stbs_exch (p ≫ (p₂ ≫ cRPS₃)) B5 (B7 ▷ as₄) (E ≫ Pb) (L₂ := p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ (br₅ ≫ (as₄ ≫ (E ≫ Pb)))))))
    (R₁ := (E ≫ Pb) ≫ (vEs ≫ l))]
  rotate_left; all_goals try simp only [Category.assoc, hLow, reassoc_of% h']
  simp only [eqToHom_trans_assoc]

omit [Bicategory.Strict C] in
/-- Gluing the two sides from their upper and lower halves: the upper chains agree up to the cast `j` between their end
words, the lower chains up to the cast `j'` between their start words. -/
theorem stbs_glue {a z : C} {W₀ Φ X X' Y Y' : a ⟶ z} {UL : W₀ ⟶ X} {LL : X' ⟶ Φ} {UR : W₀ ⟶ Y} {LR : Y' ⟶ Φ}
    (k : X = X') (k' : Y = Y') (j : Y = X) (j' : X' = Y') (hU : UL = UR ≫ eqToHom j) (hL : LL = eqToHom j' ≫ LR) :
    UL ≫ eqToHom k ≫ LL = UR ≫ eqToHom k' ≫ LR := by
  rw [hU, hL]; simp only [Category.assoc, eqToHom_trans_assoc]

end CoreA

end Cattrace
