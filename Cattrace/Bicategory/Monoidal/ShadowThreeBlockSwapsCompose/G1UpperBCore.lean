import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1UpperA

/-!
# The generic core of the upper identity of transport (B) (G1, lem_shadow_three_block_swaps_compose_lower)

The C- and box-level half of `σ^{top}_1 ; ω^{bot}_3 = ω^{top}_1 ; T^{top}_1` assembled from three phases over an arbitrary
strict bicategory, every 1-cell a variable and every atom an arbitrary 2-cell (`G1UpperB` proves the phases on the lower
side; the mirror hand's (A) has the same shape).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

section Generic
variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- **The generic upper assembly (i_B).** The upper chains of the two erased sides of `σ^{top}_1 ; ω^{bot}_3 = ω^{top}_1 ;
T^{top}_1` (as `stbs_lhsB_core`/`stbs_rhsB_core` produce them) agree up to the junction cast `jj`, given the three phases:
`hA1`, the swap's C- and box-level cells and `ω^{bot}`'s `compTensorRightId` equal `ω^{top}`'s `unitBlockMerge⁻¹` followed by
the compound cell `KU` (the pseudonaturality of the braiding at the compound letter `c_R ⊙ (G ⊗ 1)` and `c_P`); `hN`, the
inner opening crosses `KU` by the 2-cell naturality of the braiding (`KU'` the compound cell at the opened word); `hA3`,
`KU'` followed by `ω^{bot}`'s `compTensorRightId⁻¹` and interchanger equals `ω^{top}`'s interchanger and `unitBlockMerge`
followed by the intrinsic swap's two level cells `T1`, `T2` (arbitrary 2-cells, whiskered by `as₃`, `as₄`, under their own
prefix `t₂ : i ⟶ i₂''`, while `ω^{top}`'s cells `R1`-`R4` have the prefix `p₂ : i ⟶ i₂`). The casts inside each phase are universally quantified,
so the instances are stated without writing their types; `hbI`, `hbV`, `hΘ` are the 1-cell facts (the unit braid, the braid
past `Q ⊗ 1`, Θ). Side-free: the mirror hand's (A) has this shape. -/
theorem stbs_upperB_core {a i x₁ x₁' y y' y₂ w w' j z x₂ i₂ x₃ x₄ x₅ x₅' x₄' i₂' x₃' x₄'' x₅'' x₅''' i₂'' x₃'' x₃''' y₃ v x₆ y₃' : C}
    -- the left side's letters (as in `stbs_lhsB_core`)
    {p : a ⟶ i} {bI : i ⟶ i} {cSR : i ⟶ x₁'} {cRS : i ⟶ x₁} {b₁ : x₁ ⟶ x₁'} {GM : x₁' ⟶ y} {MG : x₁ ⟶ y'} {b₂ : y' ⟶ y}
    {P : y ⟶ w} {P' : y' ⟶ w'} {b' : w' ⟶ w} {ERS : w ⟶ j} {l : j ⟶ z}
    (A1 : bI ≫ cSR ⟶ cRS ≫ b₁) (A2 : b₁ ≫ GM ⟶ MG ≫ b₂)
    {Gi : x₁ ⟶ y₂} {iM : y₂ ⟶ y'} {vC VC : i ⟶ y₂} (A4 : cRS ≫ Gi ⟶ vC) (W : vC ⟶ VC)
    {q₂ : i ⟶ i₂'} {cPSR : i₂' ⟶ x₃'} {rest' : x₃' ⟶ y₂} {vC₃ : i₂' ⟶ y₂} (A6 : vC₃ ⟶ cPSR ≫ rest')
    {bx' : x₃' ⟶ x₄''} {ia'' : x₄'' ⟶ x₅''} {fr' : x₅'' ⟶ y₂} {iM' : x₅'' ⟶ x₅'''} {fr'' : x₅''' ⟶ y'} (A7 : fr' ≫ iM ⟶ iM' ≫ fr'')
    -- the right side's letters (as in `stbs_rhsB_core`)
    {GM' : x₁' ⟶ y} (R1 : GM ⟶ GM') {cV₀ cV : i ⟶ x₂} {M' : x₂ ⟶ y} (R2 : cV₀ ⟶ cV)
    {p₂ : i ⟶ i₂} {cRPS : i₂ ⟶ x₃} {bx : x₃ ⟶ x₄} {ia : x₄ ⟶ x₅} {ifr : x₅ ⟶ x₂} {M'' : x₅ ⟶ x₅'} {ifr' : x₅' ⟶ y}
    (R3 : ifr ≫ M' ⟶ M'' ≫ ifr') {M''' : x₄ ⟶ x₄'} {ia' : x₄' ⟶ x₅'} {Mbx : x₃ ⟶ x₄'} (R4 : bx ≫ M''' ⟶ Mbx)
    {t₂ : i ⟶ i₂''} {S₆ T₆ : i₂'' ⟶ x₃''} (T1 : S₆ ⟶ T₆) {as₃ : x₃'' ⟶ x₃'''} {bx₃ : x₃''' ⟶ y₃} {E : y₃ ⟶ v} {vf : v ⟶ w}
    {cRPS₃ : i₂'' ⟶ x₆} {S₇ T₇ : x₆ ⟶ y₃'} (T2 : S₇ ⟶ T₇) {as₄ : y₃' ⟶ y₃}
    -- the compound cells
    {bV : y₂ ⟶ x₂} (KU : bI ≫ cV₀ ⟶ vC ≫ bV) (KU' : bI ≫ cV ⟶ VC ≫ bV)
    -- the three phases
    (hA1 : ∀ (c₁ : p ≫ ((cRS ≫ b₁) ≫ (GM ≫ (P ≫ (ERS ≫ l)))) = (p ≫ cRS) ≫ ((b₁ ≫ GM) ≫ (P ≫ (ERS ≫ l))))
      (c₂ : (p ≫ cRS) ≫ ((MG ≫ b₂) ≫ (P ≫ (ERS ≫ l))) = p ≫ ((cRS ≫ Gi) ≫ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))))
      (e₀ : p ≫ ((bI ≫ cSR) ≫ (GM ≫ (P ≫ (ERS ≫ l)))) = (p ≫ cSR) ≫ (GM ≫ (P ≫ (ERS ≫ l))))
      (c₃ : (p ≫ cSR) ≫ (GM' ≫ (P ≫ (ERS ≫ l))) = p ≫ ((bI ≫ cV₀) ≫ (M' ≫ (P ≫ (ERS ≫ l)))))
      (e₁ : p ≫ ((vC ≫ bV) ≫ (M' ≫ (P ≫ (ERS ≫ l)))) = p ≫ (vC ≫ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l))))),
      p ◁ (A1 ▷ (GM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom c₁ ≫ (p ≫ cRS) ◁ (A2 ▷ (P ≫ (ERS ≫ l))) ≫ eqToHom c₂ ≫
          p ◁ (A4 ▷ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) =
        eqToHom e₀ ≫ (p ≫ cSR) ◁ (R1 ▷ (P ≫ (ERS ≫ l))) ≫ eqToHom c₃ ≫ p ◁ (KU ▷ (M' ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom e₁)
    (hN : bI ◁ R2 ≫ KU' = KU ≫ W ▷ bV)
    (hA3 : ∀ (e₀ : p ≫ ((VC ≫ bV) ≫ (M' ≫ (P ≫ (ERS ≫ l)))) = (p ≫ q₂) ≫ (vC₃ ≫ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))))
      (c₅ : (p ≫ q₂) ≫ ((cPSR ≫ rest') ≫ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) =
        (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ≫ ((fr' ≫ iM) ≫ (P' ≫ ((b' ≫ ERS) ≫ l))))
      (f₀ : p ≫ ((bI ≫ cV) ≫ (M' ≫ (P ≫ (ERS ≫ l)))) = (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ≫ ((ifr ≫ M') ≫ (P ≫ (ERS ≫ l))))
      (g₃ : (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ≫ ((M'' ≫ ifr') ≫ (P ≫ (ERS ≫ l))) =
        (p ≫ (p₂ ≫ cRPS)) ≫ ((bx ≫ M''') ≫ (ia' ≫ (ifr' ≫ (P ≫ (ERS ≫ l))))))
      (g₄ : (p ≫ (p₂ ≫ cRPS)) ≫ (Mbx ≫ (ia' ≫ (ifr' ≫ (P ≫ (ERS ≫ l))))) =
        (p ≫ t₂) ≫ ((S₆ ≫ as₃) ≫ (bx₃ ≫ (E ≫ ((vf ≫ ERS) ≫ l)))))
      (g₅ : (p ≫ t₂) ≫ ((T₆ ≫ as₃) ≫ (bx₃ ≫ (E ≫ ((vf ≫ ERS) ≫ l)))) =
        (p ≫ (t₂ ≫ cRPS₃)) ≫ ((S₇ ≫ as₄) ≫ (E ≫ ((vf ≫ ERS) ≫ l))))
      (jj : (p ≫ (t₂ ≫ cRPS₃)) ≫ ((T₇ ≫ as₄) ≫ (E ≫ ((vf ≫ ERS) ≫ l))) =
        (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ≫ ((iM' ≫ fr'') ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))),
      p ◁ (KU' ▷ (M' ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom e₀ ≫ (p ≫ q₂) ◁ (A6 ▷ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) ≫ eqToHom c₅ ≫
          (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ◁ (A7 ▷ (P' ≫ ((b' ≫ ERS) ≫ l))) =
        eqToHom f₀ ≫ (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ◁ (R3 ▷ (P ≫ (ERS ≫ l))) ≫ eqToHom g₃ ≫
          (p ≫ (p₂ ≫ cRPS)) ◁ (R4 ▷ (ia' ≫ (ifr' ≫ (P ≫ (ERS ≫ l))))) ≫ eqToHom g₄ ≫
          (p ≫ t₂) ◁ ((T1 ▷ as₃) ▷ (bx₃ ≫ (E ≫ ((vf ≫ ERS) ≫ l)))) ≫ eqToHom g₅ ≫
          (p ≫ (t₂ ≫ cRPS₃)) ◁ ((T2 ▷ as₄) ▷ (E ≫ ((vf ≫ ERS) ≫ l))) ≫ eqToHom jj)
    -- 1-cell facts
    (hbI : bI = 𝟙 i) (hbV : bV ≫ M' = iM ≫ b₂) (hΘ : b₂ ≫ P = P' ≫ b')
    -- the casts of the two chains
    {W₀ : a ⟶ z}
    {K₀ : W₀ = p ≫ ((bI ≫ cSR) ≫ (GM ≫ (P ≫ (ERS ≫ l))))}
    {K₁ : p ≫ ((cRS ≫ b₁) ≫ (GM ≫ (P ≫ (ERS ≫ l)))) = (p ≫ cRS) ≫ ((b₁ ≫ GM) ≫ (P ≫ (ERS ≫ l)))}
    {K₂ : (p ≫ cRS) ≫ ((MG ≫ b₂) ≫ (P ≫ (ERS ≫ l))) = p ≫ ((cRS ≫ Gi) ≫ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l))))}
    {K₃ : p ≫ (VC ≫ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) = (p ≫ q₂) ≫ (vC₃ ≫ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l))))}
    {K₄ : (p ≫ q₂) ≫ ((cPSR ≫ rest') ≫ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) =
      (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ≫ ((fr' ≫ iM) ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))}
    {G₀ : W₀ = (p ≫ cSR) ≫ (GM ≫ (P ≫ (ERS ≫ l)))}
    {G₁ : (p ≫ cSR) ≫ (GM' ≫ (P ≫ (ERS ≫ l))) = p ≫ (cV₀ ≫ (M' ≫ (P ≫ (ERS ≫ l))))}
    {G₂ : p ≫ (cV ≫ (M' ≫ (P ≫ (ERS ≫ l)))) = (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ≫ ((ifr ≫ M') ≫ (P ≫ (ERS ≫ l)))}
    {G₃ : (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ≫ ((M'' ≫ ifr') ≫ (P ≫ (ERS ≫ l))) =
      (p ≫ (p₂ ≫ cRPS)) ≫ ((bx ≫ M''') ≫ (ia' ≫ (ifr' ≫ (P ≫ (ERS ≫ l)))))}
    {G₄ : (p ≫ (p₂ ≫ cRPS)) ≫ (Mbx ≫ (ia' ≫ (ifr' ≫ (P ≫ (ERS ≫ l))))) =
      (p ≫ t₂) ≫ ((S₆ ≫ as₃) ≫ (bx₃ ≫ (E ≫ ((vf ≫ ERS) ≫ l))))}
    {G₅ : (p ≫ t₂) ≫ ((T₆ ≫ as₃) ≫ (bx₃ ≫ (E ≫ ((vf ≫ ERS) ≫ l)))) =
      (p ≫ (t₂ ≫ cRPS₃)) ≫ ((S₇ ≫ as₄) ≫ (E ≫ ((vf ≫ ERS) ≫ l)))}
    {jj : (p ≫ (t₂ ≫ cRPS₃)) ≫ ((T₇ ≫ as₄) ≫ (E ≫ ((vf ≫ ERS) ≫ l))) =
      (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ≫ ((iM' ≫ fr'') ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))} :
    (eqToHom K₀ ≫ p ◁ (A1 ▷ (GM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom K₁ ≫ (p ≫ cRS) ◁ (A2 ▷ (P ≫ (ERS ≫ l))) ≫
      eqToHom K₂ ≫ p ◁ (A4 ▷ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) ≫ p ◁ (W ▷ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) ≫
      eqToHom K₃ ≫ (p ≫ q₂) ◁ (A6 ▷ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) ≫ eqToHom K₄ ≫
      (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ◁ (A7 ▷ (P' ≫ ((b' ≫ ERS) ≫ l)))) =
    (eqToHom G₀ ≫ (p ≫ cSR) ◁ (R1 ▷ (P ≫ (ERS ≫ l))) ≫ eqToHom G₁ ≫ p ◁ (R2 ▷ (M' ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom G₂ ≫
      (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ◁ (R3 ▷ (P ≫ (ERS ≫ l))) ≫ eqToHom G₃ ≫
      (p ≫ (p₂ ≫ cRPS)) ◁ (R4 ▷ (ia' ≫ (ifr' ≫ (P ≫ (ERS ≫ l))))) ≫ eqToHom G₄ ≫
      (p ≫ t₂) ◁ ((T1 ▷ as₃) ▷ (bx₃ ≫ (E ≫ ((vf ≫ ERS) ≫ l)))) ≫ eqToHom G₅ ≫
      (p ≫ (t₂ ≫ cRPS₃)) ◁ ((T2 ▷ as₄) ▷ (E ≫ ((vf ≫ ERS) ≫ l)))) ≫ eqToHom jj := by
  subst hbI
  have e₀ : p ≫ ((𝟙 i ≫ cSR) ≫ (GM ≫ (P ≫ (ERS ≫ l)))) = (p ≫ cSR) ≫ (GM ≫ (P ≫ (ERS ≫ l))) := by
    simp only [Category.id_comp, Category.assoc]
  have c₃ : (p ≫ cSR) ≫ (GM' ≫ (P ≫ (ERS ≫ l))) = p ≫ ((𝟙 i ≫ cV₀) ≫ (M' ≫ (P ≫ (ERS ≫ l)))) := by
    simpa only [Category.id_comp] using G₁
  have e₁ : p ≫ ((vC ≫ bV) ≫ (M' ≫ (P ≫ (ERS ≫ l)))) = p ≫ (vC ≫ (iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))) := by
    simp only [Category.assoc, reassoc_of% hbV, reassoc_of% hΘ]
  have hs₅ : bV ≫ (M' ≫ (P ≫ (ERS ≫ l))) = iM ≫ (P' ≫ ((b' ≫ ERS) ≫ l)) := by
    simp only [Category.assoc, reassoc_of% hbV, reassoc_of% hΘ]
  have f₀ : p ≫ ((𝟙 i ≫ cV) ≫ (M' ≫ (P ≫ (ERS ≫ l)))) = (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ≫ ((ifr ≫ M') ≫ (P ≫ (ERS ≫ l))) := by
    simpa only [Category.id_comp] using G₂
  rw [reassoc_of% (hA1 K₁ K₂ e₀ c₃ e₁)]
  simp only [Category.assoc, eqToHom_trans_assoc]
  have hN' := congrArg (fun θ => p ◁ (θ ▷ (M' ≫ (P ≫ (ERS ≫ l))))) hN
  simp only [whiskerLeft_comp, comp_whiskerRight, id_whiskerLeft, whiskerLeft_eqToHom, eqToHom_whiskerRight, stbs_wr_assoc,
    stbs_wr_congr W hs₅, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hN'
  rw [eq_comm] at hN'
  simp only [← Category.assoc] at hN'
  rw [comp_eqToHom_iff] at hN'
  simp only [Category.assoc] at hN'
  rw [reassoc_of% hN']
  simp only [eqToHom_trans_assoc]
  rw [hA3 _ K₄ f₀ G₃ G₄ G₅ jj]
  simp only [eqToHom_trans_assoc]

end Generic

end Cattrace
