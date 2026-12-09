import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1CoreA

-- TRIAL-6 PATCH (maintainer, 2026-11-13): under the in-place generalization set (coord/changes/weak_generalization.md)
-- the cast-kit proofs of this family elaborate through the weak-class projections and exceed the default heartbeats
-- (whnf / tactic-execution timeouts at 200000 in G1Compose, G1ComposeMirror, G1TransportTopMirror, G1TransportBotMirror).
-- Proof budget only; declaration-level `set_option … in` lines keep their own values; no statement changes.
set_option maxHeartbeats 4000000

/-!
# The generic cores of transport (B) (G1, lem_shadow_three_block_swaps_compose_lower)

`σ^{top}_1 ; ω^{bot}_3 = ω^{top}_1 ; T^{top}_1` erases (every structure cell a cast except the interchangers and the
pseudonaturality cells of the braiding; the openings `innerOpen`, `closeOpen` opaque) to two chains of whiskered atoms. The
left side carries the swap's three cells and `ω^{bot}`'s five, the right side `ω^{top}`'s six and the intrinsic swap's three
level cells. The two theorems below state these shapes over an arbitrary strict bicategory, every 1-cell a variable and every
atom an arbitrary 2-cell (in particular the three `T` atoms), and sort each side into an upper chain (C and box level) and a
lower chain (E level) by far commutations (`stbs_exch`), so that the two local identities and the junction facts close the
transport (`stbs_glue`). They are side-free: the mirror hand's (A) has these shapes.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

section CoreB
variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- **The generic left side of (B).** The erased `σ^{top}_1 ; ω^{bot}_3`: the swap's three cells `A1 A2 A3` (C, box, E
level) and the opening's five `A4 W A6 A7 W'` (as `stbs_rhsA_core`'s `B1`-`B5`), sorted into the upper chain
`A1 A2 A4 W A6 A7` and the lower chain `A3 W'` by four far commutations. Every 1-cell is a variable; `hbl`, `hGM`,
`hVC`, `hrest` are the 1-cell facts the commutations need. -/
theorem stbs_lhsB_core {a i x₁ x₁' y y' y₂ w w' j z i₂' x₃' x₄'' x₅'' x₅''' x₄''' v' : C}
    {p : a ⟶ i} {bI : i ⟶ i} {cSR : i ⟶ x₁'} {cRS : i ⟶ x₁} {b₁ : x₁ ⟶ x₁'} {GM : x₁' ⟶ y} {MG : x₁ ⟶ y'} {b₂ : y' ⟶ y}
    {P : y ⟶ w} {P' : y' ⟶ w'} {b' : w' ⟶ w} {ERS : w ⟶ j} {ESR : w' ⟶ j} {bJ : j ⟶ j} {l : j ⟶ z}
    (A1 : bI ≫ cSR ⟶ cRS ≫ b₁) (A2 : b₁ ≫ GM ⟶ MG ≫ b₂) (A3 : b' ≫ ERS ⟶ ESR ≫ bJ)
    {Gi : x₁ ⟶ y₂} {iM : y₂ ⟶ y'} {vC VC : i ⟶ y₂} (A4 : cRS ≫ Gi ⟶ vC) (W : vC ⟶ VC)
    {q₂ : i ⟶ i₂'} {cPSR : i₂' ⟶ x₃'} {rest' : x₃' ⟶ y₂} {vC₃ : i₂' ⟶ y₂} (A6 : vC₃ ⟶ cPSR ≫ rest')
    {bx' : x₃' ⟶ x₄''} {ia'' : x₄'' ⟶ x₅''} {fr' : x₅'' ⟶ y₂} {iM' : x₅'' ⟶ x₅'''} {fr'' : x₅''' ⟶ y'} (A7 : fr' ≫ iM ⟶ iM' ≫ fr'')
    {bxM : x₃' ⟶ x₄'''} {ia''' : x₄''' ⟶ x₅'''} {Pb : x₅''' ⟶ v'} {vEs VEs : v' ⟶ j} (W' : vEs ⟶ VEs)
    {W₀ Φ : a ⟶ z}
    {h₀ : W₀ = (p ≫ (bI ≫ cSR)) ≫ (GM ≫ (P ≫ (ERS ≫ l)))}
    {h₁ : (p ≫ (cRS ≫ b₁)) ≫ (GM ≫ (P ≫ (ERS ≫ l))) = p ≫ (cRS ≫ ((b₁ ≫ GM) ≫ (P ≫ (ERS ≫ l))))}
    {h₂ : p ≫ (cRS ≫ ((MG ≫ b₂) ≫ (P ≫ (ERS ≫ l)))) = p ≫ (cRS ≫ (MG ≫ (P' ≫ ((b' ≫ ERS) ≫ l))))}
    {h₃ : p ≫ (cRS ≫ (MG ≫ (P' ≫ ((ESR ≫ bJ) ≫ l)))) = p ≫ ((cRS ≫ Gi) ≫ (iM ≫ (P' ≫ (ESR ≫ l))))}
    {g₁ : p ≫ (VC ≫ (iM ≫ (P' ≫ (ESR ≫ l)))) = p ≫ (q₂ ≫ (vC₃ ≫ (iM ≫ (P' ≫ (ESR ≫ l)))))}
    {g₂ : p ≫ (q₂ ≫ ((cPSR ≫ rest') ≫ (iM ≫ (P' ≫ (ESR ≫ l))))) =
      p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ (ia'' ≫ ((fr' ≫ iM) ≫ (P' ≫ (ESR ≫ l)))))))}
    {g₃ : p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ (ia'' ≫ ((iM' ≫ fr'') ≫ (P' ≫ (ESR ≫ l))))))) =
      p ≫ (q₂ ≫ (cPSR ≫ (bxM ≫ (ia''' ≫ (Pb ≫ (vEs ≫ l))))))}
    {g₄ : p ≫ (q₂ ≫ (cPSR ≫ (bxM ≫ (ia''' ≫ (Pb ≫ (VEs ≫ l)))))) = Φ}
    (hbl : bJ ≫ l = l) (hGM : MG = Gi ≫ iM) (hVC : VC = q₂ ≫ vC₃) (hrest : rest' = bx' ≫ (ia'' ≫ fr')) :
    eqToHom h₀ ≫ (p ◁ A1) ▷ (GM ≫ (P ≫ (ERS ≫ l))) ≫ eqToHom h₁ ≫ p ◁ (cRS ◁ (A2 ▷ (P ≫ (ERS ≫ l)))) ≫ eqToHom h₂ ≫
      p ◁ (cRS ◁ (MG ◁ (P' ◁ (A3 ▷ l)))) ≫ eqToHom h₃ ≫ p ◁ (A4 ▷ (iM ≫ (P' ≫ (ESR ≫ l)))) ≫
      p ◁ (W ▷ (iM ≫ (P' ≫ (ESR ≫ l)))) ≫ eqToHom g₁ ≫ p ◁ (q₂ ◁ (A6 ▷ (iM ≫ (P' ≫ (ESR ≫ l))))) ≫ eqToHom g₂ ≫
      p ◁ (q₂ ◁ (cPSR ◁ (bx' ◁ (ia'' ◁ (A7 ▷ (P' ≫ (ESR ≫ l))))))) ≫ eqToHom g₃ ≫
      p ◁ (q₂ ◁ (cPSR ◁ (bxM ◁ (ia''' ◁ (Pb ◁ (W' ▷ l)))))) ≫ eqToHom g₄ =
    (eqToHom (show W₀ = p ≫ ((bI ≫ cSR) ≫ (GM ≫ (P ≫ (ERS ≫ l)))) by rw [h₀]; simp only [Category.assoc]) ≫
      p ◁ (A1 ▷ (GM ≫ (P ≫ (ERS ≫ l)))) ≫
      eqToHom (show p ≫ ((cRS ≫ b₁) ≫ (GM ≫ (P ≫ (ERS ≫ l)))) = (p ≫ cRS) ≫ ((b₁ ≫ GM) ≫ (P ≫ (ERS ≫ l))) by
        simp only [Category.assoc]) ≫
      (p ≫ cRS) ◁ (A2 ▷ (P ≫ (ERS ≫ l))) ≫
      eqToHom (show (p ≫ cRS) ≫ ((MG ≫ b₂) ≫ (P ≫ (ERS ≫ l))) = p ≫ ((cRS ≫ Gi) ≫ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) by
        simp only [Category.assoc] at h₂ ⊢; rw [h₂, hGM]; simp only [Category.assoc]) ≫
      p ◁ (A4 ▷ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) ≫ p ◁ (W ▷ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) ≫
      eqToHom (show p ≫ (VC ≫ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) = (p ≫ q₂) ≫ (vC₃ ≫ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) by
        simp only [Category.assoc, hVC]) ≫
      (p ≫ q₂) ◁ (A6 ▷ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) ≫
      eqToHom (show (p ≫ q₂) ≫ ((cPSR ≫ rest') ≫ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) =
          (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ≫ ((fr' ≫ iM) ≫ (P' ≫ ((b' ≫ ERS) ≫ l))) by
        simp only [Category.assoc, hrest]) ≫
      (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ◁ (A7 ▷ (P' ≫ ((b' ≫ ERS) ≫ l)))) ≫
    (eqToHom (show (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ≫ ((iM' ≫ fr'') ≫ (P' ≫ ((b' ≫ ERS) ≫ l))) =
          (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ (ia'' ≫ (iM' ≫ (fr'' ≫ P'))))))) ≫ ((b' ≫ ERS) ≫ l) by simp only [Category.assoc]) ≫
      (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ (ia'' ≫ (iM' ≫ (fr'' ≫ P'))))))) ◁ (A3 ▷ l) ≫
      eqToHom (show (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ (ia'' ≫ (iM' ≫ (fr'' ≫ P'))))))) ≫ ((ESR ≫ bJ) ≫ l) =
          (p ≫ (q₂ ≫ (cPSR ≫ (bxM ≫ (ia''' ≫ Pb))))) ≫ (vEs ≫ l) by
        simp only [Category.assoc, hbl]; simpa only [Category.assoc] using g₃) ≫
      (p ≫ (q₂ ≫ (cPSR ≫ (bxM ≫ (ia''' ≫ Pb))))) ◁ (W' ▷ l) ≫
      eqToHom (show (p ≫ (q₂ ≫ (cPSR ≫ (bxM ≫ (ia''' ≫ Pb))))) ≫ (VEs ≫ l) = Φ by simpa only [Category.assoc] using g₄)) := by
  conv_lhs =>
    simp only [stbs_nest, whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
      whiskerLeft_comp, whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [stbs_exch p A3 A4 (iM ≫ P') (L₂ := p ≫ (vC ≫ (iM ≫ P'))) (R₁ := iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))]
  rotate_left; all_goals try simp only [Category.assoc, hbl, hGM]
  try simp only [eqToHom_trans_assoc]
  rw [stbs_exch p A3 W (iM ≫ P') (L₂ := p ≫ (VC ≫ (iM ≫ P'))) (R₁ := iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))]
  rotate_left; all_goals try simp only [Category.assoc, hbl]
  try simp only [eqToHom_trans_assoc]
  rw [stbs_exch (p ≫ q₂) A3 A6 (iM ≫ P') (L₂ := p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ (ia'' ≫ (fr' ≫ (iM ≫ P')))))))
    (R₁ := iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))]
  rotate_left; all_goals try simp only [Category.assoc, hbl, hVC, hrest]
  try simp only [eqToHom_trans_assoc]
  rw [stbs_exch (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) A3 A7 P' (L₂ := p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ (ia'' ≫ (iM' ≫ (fr'' ≫ P')))))))
    (R₁ := P' ≫ ((b' ≫ ERS) ≫ l))]
  rotate_left; all_goals try simp only [Category.assoc, hbl]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **The generic right side of (B).** The erased `ω^{top}_1 ; T^{top}_1`: the opening's six cells `R1 R2 R3 R4 R5 R6`
(as `stbs_lhsA_core`'s `A4`-`A9`) and the intrinsic swap's three level cells `T1 T2 T3` (arbitrary 2-cells, whiskered by the
associators `as₃ as₄ asI`), sorted into the upper chain `R1 R2 R3 R4 T1 T2` and the lower chain `R5 R6 T3` by four far
commutations. `hUp`, `hLow`, `h'` are the 1-cell facts at the junctions. -/
theorem stbs_rhsB_core {a i x₁ y' w j z x₂ i₂ x₃ x₄ x₅ x₅' x₄' v x₃'' x₃''' y₃ w₃ j₃ x₆ y₃' y₆ w₆ w₆' : C}
    {p : a ⟶ i} {cRS : i ⟶ x₁} {MG MG' : x₁ ⟶ y'} {P : y' ⟶ w} {ERS : w ⟶ j} {l : j ⟶ z}
    (R1 : MG ⟶ MG') {cV₀ cV : i ⟶ x₂} {M' : x₂ ⟶ y'} (R2 : cV₀ ⟶ cV)
    {p₂ : i ⟶ i₂} {cRPS : i₂ ⟶ x₃} {bx : x₃ ⟶ x₄} {ia : x₄ ⟶ x₅} {ifr : x₅ ⟶ x₂} {M'' : x₅ ⟶ x₅'} {ifr' : x₅' ⟶ y'}
    (R3 : ifr ≫ M' ⟶ M'' ≫ ifr') {M''' : x₄ ⟶ x₄'} {ia' : x₄' ⟶ x₅'} {Mbx : x₃ ⟶ x₄'} (R4 : bx ≫ M''' ⟶ Mbx)
    {Pr : x₅' ⟶ v} {vf : v ⟶ w} {eSv eSV : v ⟶ j} (R5 : vf ≫ ERS ⟶ eSv) (R6 : eSv ⟶ eSV)
    {S₆ T₆ : i₂ ⟶ x₃''} (T1 : S₆ ⟶ T₆) {as₃ : x₃'' ⟶ x₃'''} {bx₃ : x₃''' ⟶ y₃} {cST : y₃ ⟶ w₃} {E₃ : w₃ ⟶ j₃} {il : j₃ ⟶ j}
    {cRPS₃ : i₂ ⟶ x₆} {S₇ T₇ : x₆ ⟶ y₃'} (T2 : S₇ ⟶ T₇) {as₄ : y₃' ⟶ y₃}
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
      (p ≫ p₂) ≫ ((S₆ ≫ as₃) ≫ (bx₃ ≫ (cST ≫ (E₃ ≫ (il ≫ l)))))}
    {h₆ : (p ≫ p₂) ≫ ((T₆ ≫ as₃) ≫ (bx₃ ≫ (cST ≫ (E₃ ≫ (il ≫ l))))) =
      (p ≫ (p₂ ≫ cRPS₃)) ≫ ((S₇ ≫ as₄) ≫ (cST ≫ (E₃ ≫ (il ≫ l))))}
    {h₇ : (p ≫ (p₂ ≫ cRPS₃)) ≫ ((T₇ ≫ as₄) ≫ (cST ≫ (E₃ ≫ (il ≫ l)))) =
      (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ≫ ((S₈ ≫ asI) ≫ (il ≫ l))}
    {h₈ : (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ≫ ((T₈ ≫ asI) ≫ (il ≫ l)) = Φ}
    (hUp : cRPS ≫ (Mbx ≫ (ia' ≫ Pr)) = S₆ ≫ (as₃ ≫ (bx₃ ≫ E)))
    (hLow : cST ≫ (E₃ ≫ (il ≫ l)) = E ≫ (eSV ≫ l)) (h' : T₆ ≫ (as₃ ≫ bx₃) = cRPS₃ ≫ (S₇ ≫ as₄)) :
    p ◁ (cRS ◁ (R1 ▷ (P ≫ (ERS ≫ l)))) ≫ eqToHom h₁ ≫ p ◁ (R2 ▷ (M' ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom h₂ ≫
      p ◁ (p₂ ◁ (cRPS ◁ (bx ◁ (ia ◁ (R3 ▷ (P ≫ (ERS ≫ l))))))) ≫ eqToHom h₃ ≫
      p ◁ (p₂ ◁ (cRPS ◁ (R4 ▷ (ia' ≫ (ifr' ≫ (P ≫ (ERS ≫ l))))))) ≫ eqToHom h₄ ≫
      p ◁ (p₂ ◁ (cRPS ◁ (Mbx ◁ (ia' ◁ (Pr ◁ (R5 ▷ l)))))) ≫ p ◁ (p₂ ◁ (cRPS ◁ (Mbx ◁ (ia' ◁ (Pr ◁ (R6 ▷ l)))))) ≫
      eqToHom h₅ ≫ (p ≫ p₂) ◁ ((T1 ▷ as₃) ▷ (bx₃ ≫ (cST ≫ (E₃ ≫ (il ≫ l))))) ≫ eqToHom h₆ ≫
      (p ≫ (p₂ ≫ cRPS₃)) ◁ ((T2 ▷ as₄) ▷ (cST ≫ (E₃ ≫ (il ≫ l)))) ≫ eqToHom h₇ ≫
      (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ◁ ((T3 ▷ asI) ▷ (il ≫ l)) ≫ eqToHom h₈ =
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
          (p ≫ p₂) ≫ ((S₆ ≫ as₃) ≫ (bx₃ ≫ (E ≫ ((vf ≫ ERS) ≫ l)))) by
        simp only [Category.assoc] at h₄ ⊢; rw [h₄, reassoc_of% hUp]) ≫
      (p ≫ p₂) ◁ ((T1 ▷ as₃) ▷ (bx₃ ≫ (E ≫ ((vf ≫ ERS) ≫ l)))) ≫
      eqToHom (show (p ≫ p₂) ≫ ((T₆ ≫ as₃) ≫ (bx₃ ≫ (E ≫ ((vf ≫ ERS) ≫ l)))) =
          (p ≫ (p₂ ≫ cRPS₃)) ≫ ((S₇ ≫ as₄) ≫ (E ≫ ((vf ≫ ERS) ≫ l))) by simp only [Category.assoc, reassoc_of% h']) ≫
      (p ≫ (p₂ ≫ cRPS₃)) ◁ ((T2 ▷ as₄) ▷ (E ≫ ((vf ≫ ERS) ≫ l)))) ≫
    (eqToHom (show (p ≫ (p₂ ≫ cRPS₃)) ≫ ((T₇ ≫ as₄) ≫ (E ≫ ((vf ≫ ERS) ≫ l))) =
          (p ≫ (p₂ ≫ (cRPS₃ ≫ (T₇ ≫ (as₄ ≫ E))))) ≫ ((vf ≫ ERS) ≫ l) by simp only [Category.assoc]) ≫
      (p ≫ (p₂ ≫ (cRPS₃ ≫ (T₇ ≫ (as₄ ≫ E))))) ◁ (R5 ▷ l) ≫ (p ≫ (p₂ ≫ (cRPS₃ ≫ (T₇ ≫ (as₄ ≫ E))))) ◁ (R6 ▷ l) ≫
      eqToHom (show (p ≫ (p₂ ≫ (cRPS₃ ≫ (T₇ ≫ (as₄ ≫ E))))) ≫ (eSV ≫ l) =
          (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ≫ ((S₈ ≫ asI) ≫ (il ≫ l)) by
        simp only [Category.assoc] at h₇ ⊢; rw [← h₇, hLow]) ≫
      (p ≫ (p₂ ≫ (cRPS₃ ≫ (Mbx₃ ≫ cST')))) ◁ ((T3 ▷ asI) ▷ (il ≫ l)) ≫ eqToHom h₈) := by
  conv_lhs =>
    simp only [stbs_nest, whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
      whiskerLeft_comp, whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [stbs_exch (p ≫ p₂) R6 (T1 ▷ as₃) (bx₃ ≫ E) (L₂ := p ≫ (p₂ ≫ (T₆ ≫ (as₃ ≫ (bx₃ ≫ E)))))
    (R₁ := bx₃ ≫ (E ≫ (eSv ≫ l)))]
  rotate_left; all_goals try simp only [Category.assoc, hLow, hUp]
  try simp only [eqToHom_trans_assoc]
  rw [stbs_exch (p ≫ p₂) R5 (T1 ▷ as₃) (bx₃ ≫ E) (L₂ := p ≫ (p₂ ≫ (T₆ ≫ (as₃ ≫ (bx₃ ≫ E)))))
    (R₁ := bx₃ ≫ (E ≫ ((vf ≫ ERS) ≫ l)))]
  rotate_left; all_goals try simp only [Category.assoc, hUp]
  try simp only [eqToHom_trans_assoc]
  rw [stbs_exch (p ≫ (p₂ ≫ cRPS₃)) R6 (T2 ▷ as₄) E (L₂ := p ≫ (p₂ ≫ (cRPS₃ ≫ (T₇ ≫ (as₄ ≫ E)))))
    (R₁ := E ≫ (eSv ≫ l))]
  rotate_left; all_goals try simp only [Category.assoc, hLow, reassoc_of% h']
  try simp only [eqToHom_trans_assoc]
  rw [stbs_exch (p ≫ (p₂ ≫ cRPS₃)) R5 (T2 ▷ as₄) E (L₂ := p ≫ (p₂ ≫ (cRPS₃ ≫ (T₇ ≫ (as₄ ≫ E)))))
    (R₁ := E ≫ ((vf ≫ ERS) ≫ l))]
  rotate_left; all_goals try simp only [Category.assoc, reassoc_of% h']
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end CoreB

end Cattrace
