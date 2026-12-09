import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1LowerA
import Cattrace.Paper.ShadowThreeBlockOpening.Dictionary

/-!
# Transport (A), the upper identity (G1, lem_shadow_three_block_swaps_compose_lower)

The C- and box-level half of `σ^{bot}_1 ; ω^{top}_2 = ω^{bot}_1 ; T^{bot}_1` (node steps S2, S4, S5): three phases.
(A1) The swap's (s1), (s2) and `ω^{top}_2`'s `unitBlockMerge⁻¹` equal `ω^{bot}_1`'s `compTensorRightId` followed by the
pseudonaturality cell of the braiding at `c_R` and the compound letter `c_S ⊙ (G ⊗ 1)` (`G = N ⊙ T_P ⊙ Q`): (s2) and
`unitBlockMerge⁻¹` cancel (Lemma 2.29 in its `▷ b` reading), the interchanger of `G ⊗ 1` with `c_R` appears once on each
side (GM2). (A2) The inner opening `innerOpen dS dP N Q` crosses the compound cell by the 2-cell naturality of the braiding
(`braidNat_natural_inv`). (A3) The compound cell at the opened word splits (GM2) into the interchangers of `c_R` with its
letters — `ω^{bot}_1`'s `compTensorRightId⁻¹` and `T^{bot}_1`'s C-level cell — while `ω^{top}_2`'s two interchangers of
`M ⊗ 1` slide through the braid (F') into `ω^{bot}_1`'s `blockInterchange⁻¹` and `T^{bot}_1`'s box-level cell, after one far
commutation. `stbs_upperA_core` assembles the phases over an arbitrary strict bicategory; `stbs_upA_phase1`,
`stbs_upA_phase3` are the instances, `stbs_upA_*` the 1-cell facts.
-/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic
variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- **The generic upper assembly (i).** The upper chains of the two erased sides of `σ^{bot}_j ; ω^{top}_{j+1} = ω^{bot}_j ;
T^{bot}_j` (as `stbs_lhsA_core`/`stbs_rhsA_core` produce them) agree up to the junction cast `jj`, given the three phases:
`hA1`, the swap's C- and box-level cells and the opening's `unitBlockMerge⁻¹` equal `compTensorRightId` followed by the
compound cell `KU` (the pseudonaturality of the braiding at `c_R` and the compound letter `c_S ⊙ (G ⊗ 1)`); `hN`, the inner
opening crosses `KU` by the 2-cell naturality of the braiding (`KU'` the compound cell at the opened word); `hA3`, `KU'`
followed by the opening's two interchangers equals the mirrored distribution, interchanger and the intrinsic swap's two
cells. The casts inside each phase are universally quantified, so the instances are stated without writing their types;
`hGM`, `hbI`, `hbV`, `hMG'`, `hΘ` are the 1-cell facts (the box letter split, the unit braid, the braid past `M ⊗ 1`,
`compTensorLeftId`'s equation, Θ). -/
theorem stbs_upperA_core {a i x₁ x₁' y y' w w' j z x₂ x₂' i₂ x₃ x₄ x₅ x₅' x₄' i₂' x₃' x₄'' x₅'' x₅''' i₃ x₃'' x₃''' x₆ y₃ y₃' y₆ v' : C}
    -- the left side's letters (as in `stbs_lhsA_core`)
    {p : a ⟶ i} {bI : i ⟶ i} {cSR : i ⟶ x₁'} {cRS : i ⟶ x₁} {b₁ : x₁ ⟶ x₁'} {GM : x₁' ⟶ y} {MG : x₁ ⟶ y'} {b₂ : y' ⟶ y}
    {P : y ⟶ w} {P' : y' ⟶ w'} {b' : w' ⟶ w} {ERS : w ⟶ j} {l : j ⟶ z}
    (A1 : bI ≫ cSR ⟶ cRS ≫ b₁) (A2 : b₁ ≫ GM ⟶ MG ≫ b₂)
    {MG' : x₁ ⟶ y'} (A4 : MG ⟶ MG') {cV₀ cV : i ⟶ x₂} {M' : x₂ ⟶ y'} (A5 : cV₀ ⟶ cV)
    {p₂ : i ⟶ i₂} {cRPS : i₂ ⟶ x₃} {bx : x₃ ⟶ x₄} {ia : x₄ ⟶ x₅} {ifr : x₅ ⟶ x₂} {M'' : x₅ ⟶ x₅'} {ifr' : x₅' ⟶ y'}
    (A6 : ifr ≫ M' ⟶ M'' ≫ ifr') {M''' : x₄ ⟶ x₄'} {ia' : x₄' ⟶ x₅'} {Mbx : x₃ ⟶ x₄'} (A7 : bx ≫ M''' ⟶ Mbx)
    -- the right side's letters (as in `stbs_rhsA_core`)
    {Gi : x₁' ⟶ x₂'} {vC VC : i ⟶ x₂'} {iM : x₂' ⟶ y} (B1 : cSR ≫ Gi ⟶ vC) (B2 : vC ⟶ VC)
    {q₂ : i ⟶ i₂'} {cPSR : i₂' ⟶ x₃'} {rest' : x₃' ⟶ x₂'} {vC₃ : i₂' ⟶ x₂'} (B3 : vC₃ ⟶ cPSR ≫ rest')
    {bx' : x₃' ⟶ x₄''} {ia'' : x₄'' ⟶ x₅''} {fr' : x₅'' ⟶ x₂'} {iM' : x₅'' ⟶ x₅'''} {fr'' : x₅''' ⟶ y} (B4 : fr' ≫ iM ⟶ iM' ≫ fr'')
    {bI₃ : i₂ ⟶ i₃} {cPSR₃ : i₃ ⟶ x₃''} {as₃ : x₃'' ⟶ x₃'''} {cRPS₃ : i₂ ⟶ x₆} {br₃ : x₆ ⟶ x₃''} (B6 : bI₃ ≫ cPSR₃ ⟶ cRPS₃ ≫ br₃)
    {bx₃ : x₃''' ⟶ y₃} {bxM₃ : x₃'' ⟶ y₃'} {as₄ : y₃' ⟶ y₃} {Mbx₃ : x₆ ⟶ y₆} {br₅ : y₆ ⟶ y₃'} (B7 : br₃ ≫ bxM₃ ⟶ Mbx₃ ≫ br₅)
    {E : y₃ ⟶ x₅'''} {Pb : x₅''' ⟶ v'} {vEs : v' ⟶ j}
    -- the compound cells
    {bV : x₂ ⟶ x₂'} (KU : bI ≫ vC ⟶ cV₀ ≫ bV) (KU' : bI ≫ VC ⟶ cV ≫ bV)
    -- the three phases
    (hA1 : ∀ (c₁ : p ≫ ((cRS ≫ b₁) ≫ (GM ≫ (P ≫ (ERS ≫ l)))) = (p ≫ cRS) ≫ ((b₁ ≫ GM) ≫ (P ≫ (ERS ≫ l))))
      (c₂ : (p ≫ cRS) ≫ ((MG ≫ b₂) ≫ (P ≫ (ERS ≫ l))) = (p ≫ cRS) ≫ (MG ≫ (P' ≫ ((b' ≫ ERS) ≫ l))))
      (e₀ : p ≫ ((bI ≫ cSR) ≫ (GM ≫ (P ≫ (ERS ≫ l)))) = p ≫ ((cSR ≫ Gi) ≫ (iM ≫ (P ≫ (ERS ≫ l)))))
      (c₃ : p ≫ (vC ≫ (iM ≫ (P ≫ (ERS ≫ l)))) = p ≫ ((bI ≫ vC) ≫ (iM ≫ (P ≫ (ERS ≫ l)))))
      (e₁ : p ≫ ((cV₀ ≫ bV) ≫ (iM ≫ (P ≫ (ERS ≫ l)))) = (p ≫ cRS) ≫ (MG' ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))),
      p ◁ (A1 ▷ (GM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom c₁ ≫ (p ≫ cRS) ◁ (A2 ▷ (P ≫ (ERS ≫ l))) ≫ eqToHom c₂ ≫
          (p ≫ cRS) ◁ (A4 ▷ (P' ≫ ((b' ≫ ERS) ≫ l))) =
        eqToHom e₀ ≫ p ◁ (B1 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom c₃ ≫ p ◁ (KU ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom e₁)
    (hN : bI ◁ B2 ≫ KU' = KU ≫ A5 ▷ bV)
    (hA3 : ∀ (e₀ : p ≫ ((cV ≫ bV) ≫ (iM ≫ (P ≫ (ERS ≫ l)))) =
        (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ≫ ((ifr ≫ M') ≫ (P' ≫ ((b' ≫ ERS) ≫ l))))
      (c₅ : (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ≫ ((M'' ≫ ifr') ≫ (P' ≫ ((b' ≫ ERS) ≫ l))) =
        (p ≫ (p₂ ≫ cRPS)) ≫ ((bx ≫ M''') ≫ ((ia' ≫ (ifr' ≫ P')) ≫ ((b' ≫ ERS) ≫ l))))
      (f₀ : p ≫ ((bI ≫ VC) ≫ (iM ≫ (P ≫ (ERS ≫ l)))) = (p ≫ q₂) ≫ (vC₃ ≫ (iM ≫ (P ≫ (ERS ≫ l)))))
      (g₂ : (p ≫ q₂) ≫ ((cPSR ≫ rest') ≫ (iM ≫ (P ≫ (ERS ≫ l)))) =
        (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ≫ ((fr' ≫ iM) ≫ (P ≫ (ERS ≫ l))))
      (g₃ : (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ≫ ((iM' ≫ fr'') ≫ (P ≫ (ERS ≫ l))) =
        (p ≫ p₂) ≫ (((bI₃ ≫ cPSR₃) ≫ as₃) ≫ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))))
      (g₄ : (p ≫ p₂) ≫ (((cRPS₃ ≫ br₃) ≫ as₃) ≫ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))) =
        (p ≫ (p₂ ≫ cRPS₃)) ≫ (((br₃ ≫ bxM₃) ≫ as₄) ≫ ((E ≫ Pb) ≫ (vEs ≫ l))))
      (jj : (p ≫ (p₂ ≫ cRPS₃)) ≫ (((Mbx₃ ≫ br₅) ≫ as₄) ≫ ((E ≫ Pb) ≫ (vEs ≫ l))) =
        (p ≫ (p₂ ≫ cRPS)) ≫ (Mbx ≫ ((ia' ≫ (ifr' ≫ P')) ≫ ((b' ≫ ERS) ≫ l)))),
      p ◁ (KU' ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom e₀ ≫
          (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ◁ (A6 ▷ (P' ≫ ((b' ≫ ERS) ≫ l))) ≫ eqToHom c₅ ≫
          (p ≫ (p₂ ≫ cRPS)) ◁ (A7 ▷ ((ia' ≫ (ifr' ≫ P')) ≫ ((b' ≫ ERS) ≫ l))) =
        eqToHom f₀ ≫ (p ≫ q₂) ◁ (B3 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom g₂ ≫
          (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ◁ (B4 ▷ (P ≫ (ERS ≫ l))) ≫ eqToHom g₃ ≫
          (p ≫ p₂) ◁ ((B6 ▷ as₃) ▷ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))) ≫ eqToHom g₄ ≫
          (p ≫ (p₂ ≫ cRPS₃)) ◁ ((B7 ▷ as₄) ▷ ((E ≫ Pb) ≫ (vEs ≫ l))) ≫ eqToHom jj)
    -- 1-cell facts
    (hGM : GM = Gi ≫ iM) (hbI : bI = 𝟙 i) (hbV : bV ≫ iM = M' ≫ b₂) (hMG' : cRS ≫ MG' = cV₀ ≫ M') (hΘ : b₂ ≫ P = P' ≫ b')
    -- the casts of the two chains
    {W₀ : a ⟶ z}
    {K₀ : W₀ = p ≫ ((bI ≫ cSR) ≫ (GM ≫ (P ≫ (ERS ≫ l))))}
    {K₁ : p ≫ ((cRS ≫ b₁) ≫ (GM ≫ (P ≫ (ERS ≫ l)))) = (p ≫ cRS) ≫ ((b₁ ≫ GM) ≫ (P ≫ (ERS ≫ l)))}
    {K₂ : (p ≫ cRS) ≫ ((MG ≫ b₂) ≫ (P ≫ (ERS ≫ l))) = (p ≫ cRS) ≫ (MG ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))}
    {K₃ : (p ≫ cRS) ≫ (MG' ≫ (P' ≫ ((b' ≫ ERS) ≫ l))) = p ≫ (cV₀ ≫ ((M' ≫ P') ≫ ((b' ≫ ERS) ≫ l)))}
    {K₄ : p ≫ (cV ≫ ((M' ≫ P') ≫ ((b' ≫ ERS) ≫ l))) =
      (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ≫ ((ifr ≫ M') ≫ (P' ≫ ((b' ≫ ERS) ≫ l)))}
    {K₅ : (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ≫ ((M'' ≫ ifr') ≫ (P' ≫ ((b' ≫ ERS) ≫ l))) =
      (p ≫ (p₂ ≫ cRPS)) ≫ ((bx ≫ M''') ≫ ((ia' ≫ (ifr' ≫ P')) ≫ ((b' ≫ ERS) ≫ l)))}
    {G₀ : W₀ = p ≫ ((cSR ≫ Gi) ≫ (iM ≫ (P ≫ (ERS ≫ l))))}
    {G₁ : p ≫ (VC ≫ (iM ≫ (P ≫ (ERS ≫ l)))) = (p ≫ q₂) ≫ (vC₃ ≫ (iM ≫ (P ≫ (ERS ≫ l))))}
    {G₂ : (p ≫ q₂) ≫ ((cPSR ≫ rest') ≫ (iM ≫ (P ≫ (ERS ≫ l)))) =
      (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ≫ ((fr' ≫ iM) ≫ (P ≫ (ERS ≫ l)))}
    {G₃ : (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ≫ ((iM' ≫ fr'') ≫ (P ≫ (ERS ≫ l))) =
      (p ≫ p₂) ≫ (((bI₃ ≫ cPSR₃) ≫ as₃) ≫ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l)))}
    {G₄ : (p ≫ p₂) ≫ (((cRPS₃ ≫ br₃) ≫ as₃) ≫ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))) =
      (p ≫ (p₂ ≫ cRPS₃)) ≫ (((br₃ ≫ bxM₃) ≫ as₄) ≫ ((E ≫ Pb) ≫ (vEs ≫ l)))}
    {jj : (p ≫ (p₂ ≫ cRPS₃)) ≫ (((Mbx₃ ≫ br₅) ≫ as₄) ≫ ((E ≫ Pb) ≫ (vEs ≫ l))) =
      (p ≫ (p₂ ≫ cRPS)) ≫ (Mbx ≫ ((ia' ≫ (ifr' ≫ P')) ≫ ((b' ≫ ERS) ≫ l)))} :
    (eqToHom K₀ ≫ p ◁ (A1 ▷ (GM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom K₁ ≫ (p ≫ cRS) ◁ (A2 ▷ (P ≫ (ERS ≫ l))) ≫
      eqToHom K₂ ≫ (p ≫ cRS) ◁ (A4 ▷ (P' ≫ ((b' ≫ ERS) ≫ l))) ≫ eqToHom K₃ ≫
      p ◁ (A5 ▷ ((M' ≫ P') ≫ ((b' ≫ ERS) ≫ l))) ≫ eqToHom K₄ ≫
      (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ◁ (A6 ▷ (P' ≫ ((b' ≫ ERS) ≫ l))) ≫ eqToHom K₅ ≫
      (p ≫ (p₂ ≫ cRPS)) ◁ (A7 ▷ ((ia' ≫ (ifr' ≫ P')) ≫ ((b' ≫ ERS) ≫ l)))) =
    (eqToHom G₀ ≫ p ◁ (B1 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ p ◁ (B2 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom G₁ ≫
      (p ≫ q₂) ◁ (B3 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom G₂ ≫
      (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ◁ (B4 ▷ (P ≫ (ERS ≫ l))) ≫ eqToHom G₃ ≫
      (p ≫ p₂) ◁ ((B6 ▷ as₃) ▷ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))) ≫ eqToHom G₄ ≫
      (p ≫ (p₂ ≫ cRPS₃)) ◁ ((B7 ▷ as₄) ▷ ((E ≫ Pb) ≫ (vEs ≫ l)))) ≫ eqToHom jj := by
  subst hbI hGM
  have e₀ : p ≫ ((𝟙 i ≫ cSR) ≫ ((Gi ≫ iM) ≫ (P ≫ (ERS ≫ l)))) = p ≫ ((cSR ≫ Gi) ≫ (iM ≫ (P ≫ (ERS ≫ l)))) := by
    simp only [Category.id_comp, Category.assoc]
  have c₃ : p ≫ (vC ≫ (iM ≫ (P ≫ (ERS ≫ l)))) = p ≫ ((𝟙 i ≫ vC) ≫ (iM ≫ (P ≫ (ERS ≫ l)))) := by
    simp only [Category.id_comp]
  have e₁ : p ≫ ((cV₀ ≫ bV) ≫ (iM ≫ (P ≫ (ERS ≫ l)))) = (p ≫ cRS) ≫ (MG' ≫ (P' ≫ ((b' ≫ ERS) ≫ l))) := by
    simp only [Category.assoc, reassoc_of% hbV, reassoc_of% hΘ, reassoc_of% hMG']
  have hs₅ : bV ≫ (iM ≫ (P ≫ (ERS ≫ l))) = (M' ≫ P') ≫ ((b' ≫ ERS) ≫ l) := by
    simp only [Category.assoc, reassoc_of% hbV, reassoc_of% hΘ]
  have f₀ : p ≫ ((𝟙 i ≫ VC) ≫ (iM ≫ (P ≫ (ERS ≫ l)))) = (p ≫ q₂) ≫ (vC₃ ≫ (iM ≫ (P ≫ (ERS ≫ l)))) := by
    simpa only [Category.id_comp] using G₁
  rw [reassoc_of% (hA1 K₁ K₂ e₀ c₃ e₁)]
  simp only [Category.assoc, eqToHom_trans_assoc]
  -- the naturality, whiskered to the chain's level
  have hN' := congrArg (fun θ => p ◁ (θ ▷ (iM ≫ (P ≫ (ERS ≫ l))))) hN
  simp only [whiskerLeft_comp, comp_whiskerRight, id_whiskerLeft, whiskerLeft_eqToHom, eqToHom_whiskerRight, stbs_wr_assoc,
    stbs_wr_congr A5 hs₅, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hN'
  rw [eq_comm] at hN'
  simp only [← Category.assoc] at hN'
  rw [comp_eqToHom_iff] at hN'
  simp only [Category.assoc] at hN'
  rw [reassoc_of% hN']
  simp only [eqToHom_trans_assoc]
  rw [hA3 _ K₅ f₀ G₂ G₃ G₄ jj]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

omit [Bicategory.Strict C] in
/-- An iso and its inverse, whiskered into the same context, cancel. -/
theorem stbs_cancel {a b c d : C} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ≅ g') (s : c ⟶ d) {e : a ⟶ d}
    (θ : f ≫ (g ≫ s) ⟶ e) : f ◁ (η.hom ▷ s) ≫ f ◁ (η.inv ▷ s) ≫ θ = θ := by
  rw [← Category.assoc, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id,
    Category.id_comp]

omit [Bicategory.Strict C] in
/-- **Phase (A1), generic.** After erasure the first phase has one atom `ζ` (the swap's `Σ_{c_S ⊗ 1, c_R}⁻¹`) on both sides
and a cancelling pair on each: `Y` (`Σ_{M ⊗ 1, G ⊗ 1}`, from (s2) and `unitBlockMerge⁻¹`) on the left, `X` (`Σ_{G ⊗ 1, c_R}`,
from `compTensorRightId` and the compound cell) on the right; the suffixes and contexts agree as 1-cells. -/
theorem stbs_upA1_core {a b c d b₂ c₂ b₃ c₃ : C}
    (p : a ⟶ b) {z z' : b ⟶ c} (ζ : z ⟶ z') {sA sB : c ⟶ d} (hs : sA = sB)
    (q : a ⟶ b₂) {y y' : b₂ ⟶ c₂} (Y : y ≅ y') {s₂ s₄ : c₂ ⟶ d} (h₂ : s₂ = s₄)
    {r r' : a ⟶ b₃} (hr : r = r') {x x' : b₃ ⟶ c₃} (X : x ≅ x') (t : c₃ ⟶ d)
    {W Φ : a ⟶ d} {e₀ : W = p ≫ (z ≫ sA)} {k₁ : p ≫ (z' ≫ sA) = q ≫ (y ≫ s₂)} {k₂ : q ≫ (y' ≫ s₂) = q ≫ (y' ≫ s₄)}
    {e₁ : q ≫ (y ≫ s₄) = Φ} {f₀ : W = r ≫ (x ≫ t)} {j₁ : r ≫ (x' ≫ t) = r' ≫ (x' ≫ t)} {j₂ : r' ≫ (x ≫ t) = p ≫ (z ≫ sB)}
    {f₁ : p ≫ (z' ≫ sB) = Φ} :
    eqToHom e₀ ≫ p ◁ (ζ ▷ sA) ≫ eqToHom k₁ ≫ q ◁ (Y.hom ▷ s₂) ≫ eqToHom k₂ ≫ q ◁ (Y.inv ▷ s₄) ≫ eqToHom e₁ =
      eqToHom f₀ ≫ r ◁ (X.hom ▷ t) ≫ eqToHom j₁ ≫ r' ◁ (X.inv ▷ t) ≫ eqToHom j₂ ≫ p ◁ (ζ ▷ sB) ≫ eqToHom f₁ := by
  subst hs h₂ hr
  simp only [eqToHom_refl, Category.id_comp, stbs_cancel, eqToHom_trans, eqToHom_trans_assoc]

/-- **Phase (A3), generic.** After erasure and the two braid slides the third phase has five atoms on both sides, in the
orders `Z1 Z2 Z3 Y1 Y2` and `Z1 Z2 Y1 Z3 Y2` (`Z` the interchangers with `c_R` of the letters `blockClose ⊗ 1`, `(Q ⊗ 1) ⊗
(N ⊗ 1)`, `c_P ⊗ c_S`; `Y` those of `M ⊗ 1` with the first two): one far commutation of `Z3` and `Y1` (`stbs_exch`) and
equal 1-cells. -/
theorem stbs_upA3_core {a b₁ c₁ b₂ c₂ b c₀ c d z d₂ e₂ : C}
    {u₁ u₁' : a ⟶ b₁} {z₁ z₁' : b₁ ⟶ c₁} (Z1 : z₁ ⟶ z₁') (s₁ : c₁ ⟶ z) (hu₁ : u₁ = u₁')
    {u₂ u₂' : a ⟶ b₂} {z₂ z₂' : b₂ ⟶ c₂} (Z2 : z₂ ⟶ z₂') (s₂ : c₂ ⟶ z) (hu₂ : u₂ = u₂')
    {u₃ u₃' : a ⟶ b} (hu₃ : u₃ = u₃') {s₀ s₀' : b ⟶ c₀} (Z3 : s₀ ⟶ s₀') (y : c₀ ⟶ c) {g₁ g₂ : c ⟶ d} (Y1 : g₁ ⟶ g₂)
    (q : d ⟶ z) {v₁ : a ⟶ c} (hv₁ : v₁ = u₃' ≫ (s₀ ≫ y)) {w₁ : a ⟶ c} (hw₁ : w₁ = u₃' ≫ (s₀' ≫ y))
    {s₃ : c₀ ⟶ z} (hs₃ : s₃ = y ≫ (g₁ ≫ q)) {s₃' : c₀ ⟶ z} (hs₃' : s₃' = y ≫ (g₂ ≫ q))
    {w₂ v₂ : a ⟶ d₂} (hw₂ : w₂ = v₂) {m₁ m₂ : d₂ ⟶ e₂} (Y2 : m₁ ⟶ m₂) {t₂' t₂ : e₂ ⟶ z} (ht₂ : t₂' = t₂)
    {W Φ : a ⟶ z} {e₀ : W = u₁ ≫ (z₁ ≫ s₁)} {k₁ : u₁ ≫ (z₁' ≫ s₁) = u₂ ≫ (z₂ ≫ s₂)}
    {k₂ : u₂ ≫ (z₂' ≫ s₂) = u₃ ≫ (s₀ ≫ s₃)} {k₃ : u₃ ≫ (s₀' ≫ s₃) = w₁ ≫ (g₁ ≫ q)}
    {k₄ : w₁ ≫ (g₂ ≫ q) = w₂ ≫ (m₁ ≫ t₂')} {k₅ : w₂ ≫ (m₂ ≫ t₂') = Φ}
    {f₀ : W = u₁' ≫ (z₁ ≫ s₁)} {j₁ : u₁' ≫ (z₁' ≫ s₁) = u₂' ≫ (z₂ ≫ s₂)} {j₂ : u₂' ≫ (z₂' ≫ s₂) = v₁ ≫ (g₁ ≫ q)}
    {j₃ : v₁ ≫ (g₂ ≫ q) = u₃' ≫ (s₀ ≫ s₃')} {j₄ : u₃' ≫ (s₀' ≫ s₃') = v₂ ≫ (m₁ ≫ t₂)} {j₅ : v₂ ≫ (m₂ ≫ t₂) = Φ} :
    eqToHom e₀ ≫ u₁ ◁ (Z1 ▷ s₁) ≫ eqToHom k₁ ≫ u₂ ◁ (Z2 ▷ s₂) ≫ eqToHom k₂ ≫ u₃ ◁ (Z3 ▷ s₃) ≫ eqToHom k₃ ≫
        w₁ ◁ (Y1 ▷ q) ≫ eqToHom k₄ ≫ w₂ ◁ (Y2 ▷ t₂') ≫ eqToHom k₅ =
      eqToHom f₀ ≫ u₁' ◁ (Z1 ▷ s₁) ≫ eqToHom j₁ ≫ u₂' ◁ (Z2 ▷ s₂) ≫ eqToHom j₂ ≫ v₁ ◁ (Y1 ▷ q) ≫ eqToHom j₃ ≫
        u₃' ◁ (Z3 ▷ s₃') ≫ eqToHom j₄ ≫ v₂ ◁ (Y2 ▷ t₂) ≫ eqToHom j₅ := by
  subst hu₁ hu₂ hu₃ hv₁ hw₁ hs₃ hs₃' hw₂ ht₂
  rw [stbs_exch u₃ Y1 Z3 y rfl rfl rfl rfl]
  · simp only [Category.assoc, eqToHom_trans_assoc]
  all_goals simp only [Category.assoc]

end Generic

namespace BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
open MonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

section Dictionary
variable {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y')

/-- The `▷ b` reading of Lemma 2.29: `b_{(f,g)}⁻¹` is the interchanger `Σ_{f,g}` before the braid, between casts
(`braidNat_eq_interchanger_whiskerRight` with T1). -/
theorem stbs_braidNat_inv_eq' :
    (braidNat f g).inv =
      eqToHom (split_comp_braid_eq_braid_comp_tensorHom f g).symm ≫ (blockInterchange f g).hom ▷ braid X' Y' ≫
        eqToHom (tensorHom_comp_braid_split' f g).symm := by
  rw [braidNat_eq_interchanger_whiskerRight]
  simp [blockInterchange_hom_eq_interchanger_inv]

end Dictionary

section Slide
variable {X X' Y Y' Z : B} (f : X ⟶ X') (g : Y ⟶ Y') (k : Y' ⊗ X' ⟶ Z)

/-- The source 1-cells of the two sides of the slide `stbs_slide`. -/
theorem stbs_slide_src :
    ((𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y')) ≫ (braid X' Y' ≫ k) = braid X Y ≫ (((g ⊗ₘ 𝟙 X) ≫ (𝟙 Y' ⊗ₘ f)) ≫ k) := by
  simp only [Category.assoc, reassoc_of% (braid_comp_interchanger_target f g)]
/-- The target 1-cells of the two sides of the slide `stbs_slide`. -/
theorem stbs_slide_tgt :
    braid X Y ≫ (((𝟙 Y ⊗ₘ f) ≫ (g ⊗ₘ 𝟙 X')) ≫ k) = ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g)) ≫ (braid X' Y' ≫ k) := by
  simp only [Category.assoc, reassoc_of% (interchanger_source_comp_braid f g)]

/-- (F') with a suffix: `Σ_{f,g} ▷ (b ≫ k) = cast ≫ b ◁ (Σ_{g,f}⁻¹ ▷ k) ≫ cast` (`interchanger_inv_whiskerRight_braid`
in the `blockInterchange` spelling). -/
theorem stbs_slide :
    (blockInterchange f g).hom ▷ (braid X' Y' ≫ k) =
      eqToHom (stbs_slide_src f g k) ≫ braid X Y ◁ ((blockInterchange g f).inv ▷ k) ≫ eqToHom (stbs_slide_tgt f g k) := by
  have h := interchanger_inv_whiskerRight_braid f g
  have h' : (interchanger g f).hom = (blockInterchange g f).inv := by rw [blockInterchange_eq_interchanger_symm]; rfl
  rw [← blockInterchange_hom_eq_interchanger_inv, h'] at h
  rw [whiskerRight_comp, h]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, comp_whiskerRight, eqToHom_whiskerRight,
    whisker_assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- The slide under a context, in the erased normal form: the braid joins the context. -/
theorem stbs_slide_ctx {A : B} (p : A ⟶ X ⊗ Y) :
    p ◁ ((blockInterchange f g).hom ▷ (braid X' Y' ≫ k)) =
      eqToHom (by rw [stbs_slide_src f g k]; simp only [Category.assoc]) ≫
        (p ≫ braid X Y) ◁ ((blockInterchange g f).inv ▷ k) ≫
        eqToHom (by rw [← stbs_slide_tgt f g k]; simp only [Category.assoc]) := by
  rw [stbs_slide f g k]
  simp only [whiskerLeft_comp, whiskerLeft_eqToHom, stbs_nest, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
end Slide

end BraidedMonoidalBicategory

namespace ShadowDatum

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
open MonoidalBicategory BraidedMonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
variable {R S P : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)


/-- The two routes `b ≫ cS R` and `cS S ≫ b` of the swap (Θ, `isCast_cyclicShiftBraid`), spelled out. -/
theorem stbs_upA_theta :
    braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫
        (braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫
          assoc (dR.dual ⊗ R) dS.dual S) ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
      assocInv (S ⊗ dR.dual) R dS.dual ≫
        (braid ((S ⊗ dR.dual) ⊗ R) dS.dual ≫ assocInv dS.dual (S ⊗ dR.dual) R ≫ (assocInv dS.dual S dR.dual ⊗ₘ 𝟙 R) ≫
          assoc (dS.dual ⊗ S) dR.dual R) ≫ (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev)) ≫ lunit (unitObj B) := by
  have h := (isCast_cyclicShiftBraid R dR.dual S dS.dual).choose
  simp only [cyclicShift, Category.assoc] at h ⊢
  rw [reassoc_of% h]

/-- The suffix of `Σ_{M ⊗ 1, (Q ⊗ 1) ⊗ (N ⊗ 1)}` in (A3), with the braid pulled to the front (Θ, then QS.2 twice). -/
theorem stbs_upA_suf7 :
    (𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) ≫
        ((𝟙 (S ⊗ dR.dual) ⊗ₘ (dP.blockClose R ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual) ≫
          (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev)) ≫ lunit (unitObj B) =
      braid (S ⊗ dR.dual) ((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        ((dP.blockClose R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫
          lunit (unitObj B) := by
  have hΘ := (isCast_cyclicShiftBraid R dR.dual S dS.dual).choose
  have h₁ := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := S ⊗ dR.dual) (dP.blockClose R ⊗ₘ 𝟙 dS.dual)
  have h₂ := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := S ⊗ dR.dual) (assocInv (R ⊗ dP.dual) P dS.dual)
  generalize cyclicShift S dS.dual R dR.dual = PS at hΘ ⊢
  generalize cyclicShift R dR.dual S dS.dual = PR at hΘ ⊢
  simp only [Category.assoc]
  rw [← reassoc_of% hΘ, reassoc_of% h₁, reassoc_of% h₂]

/-- The strand shift of the first strand (`isCast_strandShiftFirst`) as a 1-cell equation. -/
theorem stbs_upA_sf :
    ((dP.blockClose R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual =
      cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ≫ ((𝟙 dR.dual ⊗ₘ dP.blockClose R) ⊗ₘ 𝟙 (dS.dual ⊗ S)) :=
  (isCast_strandShiftFirst R dR.dual S dS.dual ((R ⊗ dP.dual) ⊗ P) (dP.blockClose R)).choose

/-- T5 at the closed first block (`isCast_tensorIdCompRight`) as a 1-cell equation. -/
theorem stbs_upA_tr :
    ((𝟙 dR.dual ⊗ₘ dP.blockClose R) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (dR.ev ⊗ₘ dS.ev) =
      ((𝟙 dR.dual ⊗ₘ dP.blockClose R) ≫ dR.ev) ⊗ₘ dS.ev :=
  (isCast_tensorIdCompRight dS.ev (𝟙 dR.dual ⊗ₘ dP.blockClose R) dR.ev).choose

/-- The suffix of `Σ_{(Q ⊗ 1) ⊗ (N ⊗ 1), M ⊗ 1}⁻¹` on the two sides of (A3). -/
theorem stbs_upA_t2 :
    (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((dP.blockClose R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
      assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫
        (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ≫
        (((𝟙 dR.dual ⊗ₘ dP.blockClose R) ≫ dR.ev) ⊗ₘ dS.ev) ≫ lunit (unitObj B) := by
  have hsf := stbs_upA_sf dR dS dP
  have htr := stbs_upA_tr dR dS dP
  have h2 := assoc_comp_assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)
  generalize cyclicShift R dR.dual S dS.dual = PR at hsf ⊢
  generalize cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual = PX at hsf ⊢
  rw [reassoc_of% h2, reassoc_of% hsf, reassoc_of% htr]

/-- The suffix of `Σ_{c_P ⊗ c_S, c_R}⁻¹` on the right side of (A3), as the far commutation needs it. -/
theorem stbs_upA_s3' :
    assoc (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
        ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫
          cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual) ≫
        (((𝟙 dR.dual ⊗ₘ dP.blockClose R) ≫ dR.ev) ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
      ((((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫
        (((𝟙 (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((dP.blockClose R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫
          (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) := by
  have hsf := stbs_upA_sf dR dS dP
  have htr := stbs_upA_tr dR dS dP
  have ha := tensorHom_assoc_comp_assoc (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)
  have h2 := assoc_comp_assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)
  have hc : (𝟙 ((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) =
      (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (𝟙 (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) :=
    (isCast_blockInterchange_assocInv_fst (R ⊗ dP.dual) P dS.dual (M ⊗ₘ 𝟙 dR.dual)).choose
  generalize cyclicShift R dR.dual S dS.dual = PR at hsf ⊢
  generalize cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual = PX at hsf ⊢
  simp only [Category.assoc]
  rw [← reassoc_of% ha, reassoc_of% h2, tensorHom_eq_comp ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) (M ⊗ₘ 𝟙 dR.dual),
    Category.assoc, reassoc_of% hc, reassoc_of% hsf, reassoc_of% htr]

/-- **Phase (A1).** The swap's (s1) (`Σ_{c_S ⊗ 1, c_R}⁻¹` under the braid), (s2) at `M ⊗ 1` and `G ⊗ 1` and `ω^{top}_2`'s
`unitBlockMerge⁻¹` equal `ω^{bot}_1`'s `compTensorRightId` followed by the compound cell `b_{(c_R, c_S ⊙ (G ⊗ 1))}⁻¹`
(`KU`), between the junction casts: (s2) and `unitBlockMerge⁻¹` cancel (Lemma 2.29 in its `▷ b` reading), the two
interchangers of `G ⊗ 1` with `c_R` of the right side cancel (GM2 splits `KU` at `c_S`), and one `Σ_{c_S ⊗ 1, c_R}⁻¹`
remains on each side (`stbs_upA1_core`). -/
theorem stbs_upA_phase1 :
    ∀
        (c₁ :
          lunitInv (unitObj B) ≫
              ((dR.coev ⊗ₘ dS.coev) ≫ braid (R ⊗ dR.dual) (S ⊗ dS.dual)) ≫
                ((N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) ≫
              (braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ ((N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual)) ≫
                cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))
        (c₂ :
          (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) ≫
              (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual)) ≫
                cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) ≫
              ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ≫
                cyclicShift S dS.dual R dR.dual ≫
                  (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev)) ≫ lunit (unitObj B))
        (e₀ :
          lunitInv (unitObj B) ≫
              (braid (unitObj B) (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev)) ≫
                ((N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
            lunitInv (unitObj B) ≫
              ((dS.coev ⊗ₘ dR.coev) ≫ ((N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 ((R ⊗ dR.dual)))) ≫
                (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))
        (c₃ :
          lunitInv (unitObj B) ≫
              ((dS.coev ≫ (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (dR.coev)) ≫
                (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
            lunitInv (unitObj B) ≫
              (braid (unitObj B) (unitObj B) ≫ ((dS.coev ≫ (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (dR.coev))) ≫
                (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))
        (e₁ :
          lunitInv (unitObj B) ≫
              ((dR.coev ⊗ₘ dS.coev ≫ (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual)) ≫ braid ((R ⊗ dR.dual)) (R ⊗ dS.dual)) ≫
                (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) ≫
              ((𝟙 (R ⊗ dR.dual) ⊗ₘ N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (R ⊗ dS.dual))) ≫
                cyclicShift S dS.dual R dR.dual ≫
                  (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev)) ≫ lunit (unitObj B)),
        lunitInv (unitObj B) ◁
              (braidNat dR.coev dS.coev).inv ▷
                (((N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
            eqToHom c₁ ≫
              (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) ◁
                  (braidNat (M ⊗ₘ 𝟙 dR.dual) (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual)).inv ▷
                    (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
                eqToHom c₂ ≫
                  (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev)) ◁
                    (unitBlockMerge (M ⊗ₘ 𝟙 dR.dual) (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual)).inv ▷
                      (cyclicShift S dS.dual R dR.dual ≫
                        (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev)) ≫ lunit (unitObj B)) =
          eqToHom e₀ ≫
            lunitInv (unitObj B) ◁
                (compTensorRightId dR.coev dS.coev (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual)).hom ▷
                  ((𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                    cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
              eqToHom c₃ ≫
                lunitInv (unitObj B) ◁
                    (braidNat dR.coev (dS.coev ≫ (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual))).inv ▷
                      ((𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
                  eqToHom e₁ := by
  intro c₁ c₂ e₀ c₃ e₁
  rw [stbs_braidNat_inv_eq' (M ⊗ₘ 𝟙 dR.dual), unitBlockMerge_inv_eq_sigma, stbs_braidNat_inv_eq dR.coev dS.coev,
    compTensorRightId_hom_eq, stbs_braidNat_inv_eq dR.coev, stbs_blockInterchange_comp_left_inv]
  simp only [(isCast_tensorRightComp _ _ _).eq_eqToHom, (isCast_tensorRightComp _ _ _).inv.eq_eqToHom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, stbs_nest,
    whisker_assoc, stbs_wr_assoc, stbs_wr_ctx_assoc, ShadowSide.pair]
  refine stbs_upA1_core _ _ ?hs _ _ (stbs_upA_theta dR dS) ?hr _ _
  case hs =>
    generalize cyclicShift R dR.dual S dS.dual = cS
    rw [tensorHom_eq_comp (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual), Category.assoc]
  case hr => rw [braid_unit_unit, Category.id_comp]

/-- **Phase (A3).** The compound cell at the opened word, `b_{(c_R, W)}⁻¹` with `W` the five letters of
`innerOpen`, followed by `ω^{top}_2`'s interchangers `Σ_{M ⊗ 1, blockClose ⊗ 1}` and `Σ_{M ⊗ 1, (Q ⊗ 1) ⊗ (N ⊗ 1)}`, equals
`ω^{bot}_1`'s `compTensorRightId⁻¹` and `blockInterchange⁻¹` followed by `T^{bot}_1`'s C- and box-level cells: GM2 splits
`b_{(c_R, W)}⁻¹` into the interchangers of `c_R` with the letters (two of them casts), the two interchangers of `M ⊗ 1`
slide through the braid (F', `stbs_slide_ctx`) after Θ and QS.2 put the braid in front of their suffixes, and one far
commutation (`stbs_upA3_core`) orders the five atoms alike. -/
theorem stbs_upA_phase3 :
    ∀
        (e₀ :
          lunitInv (unitObj B) ≫
              ((dR.coev ⊗ₘ
                    lunitInv (unitObj B) ≫
                      (dP.coev ⊗ₘ dS.coev) ≫
                        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                          assocInv (R ⊗ dP.dual) P dS.dual ≫ (dP.blockClose R ⊗ₘ 𝟙 dS.dual)) ≫
                  braid ((R ⊗ dR.dual)) (R ⊗ dS.dual)) ≫
                (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫
                (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
                  (dR.coev ⊗ₘ dP.coev ⊗ₘ dS.coev) ≫
                    (𝟙 (R ⊗ dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                      (𝟙 (R ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual)) ≫
              ((𝟙 (R ⊗ dR.dual) ⊗ₘ dP.blockClose R ⊗ₘ 𝟙 dS.dual) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (R ⊗ dS.dual))) ≫
                cyclicShift S dS.dual R dR.dual ≫
                  (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev)) ≫ lunit (unitObj B))
        (c₅ :
          (lunitInv (unitObj B) ≫
                (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
                  (dR.coev ⊗ₘ dP.coev ⊗ₘ dS.coev) ≫
                    (𝟙 (R ⊗ dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                      (𝟙 (R ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual)) ≫
              (((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual)) ≫
                  (𝟙 (S ⊗ dR.dual) ⊗ₘ dP.blockClose R ⊗ₘ 𝟙 dS.dual)) ≫
                cyclicShift S dS.dual R dR.dual ≫
                  (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev)) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dR.coev ⊗ₘ dP.coev ⊗ₘ dS.coev)) ≫
              ((𝟙 (R ⊗ dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                  ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 ((R ⊗ dP.dual) ⊗ P ⊗ dS.dual))) ≫
                ((𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) ≫
                    (𝟙 (S ⊗ dR.dual) ⊗ₘ dP.blockClose R ⊗ₘ 𝟙 dS.dual) ≫ cyclicShift S dS.dual R dR.dual) ≫
                  (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev)) ≫ lunit (unitObj B))
        (f₀ :
          lunitInv (unitObj B) ≫
              (braid (unitObj B) (unitObj B) ≫
                  (tensorFun B).map
                    (lunitInv (unitObj B) ≫
                        (dP.coev ⊗ₘ dS.coev) ≫
                          ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                            assocInv (R ⊗ dP.dual) P dS.dual ≫ (dP.blockClose R ⊗ₘ 𝟙 dS.dual),
                      dR.coev)) ≫
                (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫
              ((dP.coev ⊗ₘ dS.coev) ≫
                    ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                      assocInv (R ⊗ dP.dual) P dS.dual ≫ (dP.blockClose R ⊗ₘ 𝟙 dS.dual) ⊗ₘ
                  dR.coev) ≫
                (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))
        (g₂ :
          (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫
              (((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
                  (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                      assocInv (R ⊗ dP.dual) P dS.dual ≫ (dP.blockClose R ⊗ₘ 𝟙 dS.dual) ⊗ₘ
                    𝟙 ((R ⊗ dR.dual)))) ≫
                (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫
                (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
                  ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
                    (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫
                      (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫
              (((dP.blockClose R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual)) ≫
                cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))
        (g₃ :
          (lunitInv (unitObj B) ≫
                (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
                  ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
                    (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫
                      (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫
              ((𝟙 (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  ((dP.blockClose R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫
                cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) ≫
              ((braid (unitObj B) (unitObj B ⊗ unitObj B) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev)) ≫
                  assoc ((P ⊗ dP.dual)) ((S ⊗ dS.dual))
                    ((R ⊗ dR.dual))) ≫
                (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                    (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫
                        (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫
                      cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual) ≫
                  ((𝟙 dR.dual ⊗ₘ dP.blockClose R) ≫ dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))
        (g₄ :
          (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) ≫
              (((dR.coev ⊗ₘ dP.coev ⊗ₘ dS.coev) ≫
                    braid ((R ⊗ dR.dual))
                      ((P ⊗ dP.dual) ⊗ (S ⊗ dS.dual))) ≫
                  assoc ((P ⊗ dP.dual)) ((S ⊗ dS.dual))
                    ((R ⊗ dR.dual))) ≫
                (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                    (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫
                        (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫
                      cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual) ≫
                  ((𝟙 dR.dual ⊗ₘ dP.blockClose R) ≫ dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dR.coev ⊗ₘ dP.coev ⊗ₘ dS.coev)) ≫
              ((braid ((R ⊗ dR.dual))
                      ((P ⊗ dP.dual) ⊗ (S ⊗ dS.dual)) ≫
                    (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual)) ≫
                  assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ≫
                ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫
                      (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫
                    cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual) ≫
                  ((𝟙 dR.dual ⊗ₘ dP.blockClose R) ≫ dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))
        (jj :
          (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dR.coev ⊗ₘ dP.coev ⊗ₘ dS.coev)) ≫
              ((((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                    braid (S ⊗ dR.dual) ((R ⊗ dP.dual) ⊗ P ⊗ dS.dual)) ≫
                  assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ≫
                ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫
                      (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫
                    cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual) ≫
                  ((𝟙 dR.dual ⊗ₘ dP.blockClose R) ≫ dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dR.coev ⊗ₘ dP.coev ⊗ₘ dS.coev)) ≫
              ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                ((𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) ≫
                    (𝟙 (S ⊗ dR.dual) ⊗ₘ dP.blockClose R ⊗ₘ 𝟙 dS.dual) ≫ cyclicShift S dS.dual R dR.dual) ≫
                  (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev)) ≫ lunit (unitObj B)),
        lunitInv (unitObj B) ◁
              (braidNat dR.coev
                    (lunitInv (unitObj B) ≫
                      (dP.coev ⊗ₘ dS.coev) ≫
                        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                          assocInv (R ⊗ dP.dual) P dS.dual ≫ (dP.blockClose R ⊗ₘ 𝟙 dS.dual))).inv ▷
                ((𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
            eqToHom e₀ ≫
              (lunitInv (unitObj B) ≫
                    (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
                      (dR.coev ⊗ₘ dP.coev ⊗ₘ dS.coev) ≫
                        (𝟙 (R ⊗ dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                          (𝟙 (R ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual)) ◁
                  (blockInterchange (M ⊗ₘ 𝟙 dR.dual) (dP.blockClose R ⊗ₘ 𝟙 dS.dual)).hom ▷
                    (cyclicShift S dS.dual R dR.dual ≫
                      (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev)) ≫ lunit (unitObj B)) ≫
                eqToHom c₅ ≫
                  (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dR.coev ⊗ₘ dP.coev ⊗ₘ dS.coev)) ◁
                    (unitBlockMerge (M ⊗ₘ 𝟙 dR.dual) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual)).hom ▷
                      (((𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) ≫
                          (𝟙 (S ⊗ dR.dual) ⊗ₘ dP.blockClose R ⊗ₘ 𝟙 dS.dual) ≫ cyclicShift S dS.dual R dR.dual) ≫
                        (braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev)) ≫ lunit (unitObj B)) =
          eqToHom f₀ ≫
            (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁
                (compTensorRightId dR.coev (dP.coev ⊗ₘ dS.coev)
                      (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                        assocInv (R ⊗ dP.dual) P dS.dual ≫ (dP.blockClose R ⊗ₘ 𝟙 dS.dual))).inv ▷
                  ((𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                    cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
              eqToHom g₂ ≫
                (lunitInv (unitObj B) ≫
                      (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
                        ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
                          (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫
                            (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁
                    (blockInterchange (dP.blockClose R ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv ▷
                      (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
                  eqToHom g₃ ≫
                    (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) ◁
                        (braidNat dR.coev (dP.coev ⊗ₘ dS.coev)).inv ▷
                            assoc ((P ⊗ dP.dual)) ((S ⊗ dS.dual))
                              ((R ⊗ dR.dual)) ▷
                          ((((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                              (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫
                                  (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫
                                cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual) ≫
                            ((𝟙 dR.dual ⊗ₘ dP.blockClose R) ≫ dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
                      eqToHom g₄ ≫
                        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dR.coev ⊗ₘ dP.coev ⊗ₘ dS.coev)) ◁
                            (braidNat (M ⊗ₘ 𝟙 dR.dual) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual)).inv ▷
                                assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ▷
                              (((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫
                                    (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫
                                  cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual) ≫
                                ((𝟙 dR.dual ⊗ₘ dP.blockClose R) ≫ dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
                          eqToHom jj := by
  intro e₀ c₅ f₀ g₂ g₃ g₄ jj
  rw [stbs_braidNat_inv_eq dR.coev, compTensorRightId_inv_eq_sigma, stbs_braidNat_inv_eq dR.coev (dP.coev ⊗ₘ dS.coev),
    stbs_braidNat_inv_eq (M ⊗ₘ 𝟙 dR.dual), unitBlockMerge_hom_eq]
  simp only [stbs_blockInterchange_comp_left_inv, (isCast_tensorRightComp _ _ _).eq_eqToHom,
    (isCast_tensorRightComp _ _ _).inv.eq_eqToHom, (isCast_blockInterchange_lunitInv_fst _ _).inv.eq_eqToHom,
    (isCast_blockInterchange_assocInv_fst _ _ _ _).inv.eq_eqToHom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, stbs_nest,
    whisker_assoc, stbs_wr_assoc, stbs_wl_ctx_assoc, stbs_wr_ctx_assoc, ShadowSide.pair]
  simp only [stbs_wr_congr (blockInterchange (M ⊗ₘ 𝟙 dR.dual) (dP.blockClose R ⊗ₘ 𝟙 dS.dual)).hom
      (stbs_upA_theta dR dS).symm,
    stbs_wr_congr (blockInterchange (M ⊗ₘ 𝟙 dR.dual) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))).hom
      (stbs_upA_suf7 dR dS dP),
    whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  simp only [stbs_slide_ctx (M ⊗ₘ 𝟙 dR.dual) (dP.blockClose R ⊗ₘ 𝟙 dS.dual),
    stbs_slide_ctx (M ⊗ₘ 𝟙 dR.dual) ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)), Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans]
  refine stbs_upA3_core _ _ ?hu₁ _ _ ?hu₂ ?hu₃ _
    ((((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)))
    _ _ ?hv₁ ?hw₁ ?hs₃ ?hs₃' ?hw₂ _ ?ht₂
  case hu₁ => rw [braid_unit_unit, Category.id_comp]
  case hu₂ => rw [braid_unit_unit, Category.id_comp]
  case hu₃ =>
    simp only [lunitInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, braid_unit_fst,
      eqToHom_trans]
  case hv₁ =>
    rw [tensorHom_eq_comp (dP.coev ⊗ₘ dS.coev) dR.coev]
    simp only [Category.assoc, lunitInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, braid_unit_fst,
      eqToHom_trans_assoc, eqToHom_trans]
  case hw₁ =>
    have h₁ := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := R ⊗ dR.dual) (assocInv (R ⊗ dP.dual) P dS.dual)
    have h₂ := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := R ⊗ dR.dual)
      ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))
    have h₃ := tensorHom_comp_braid_split dR.coev (dP.coev ⊗ₘ dS.coev)
    simp only [Category.assoc, h₁, reassoc_of% h₂, reassoc_of% h₃]
  case hs₃ =>
    rw [comp_tensorHom_id ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)), comp_tensorHom_id (assocInv (R ⊗ dP.dual) P dS.dual)]
    simp only [cyclicShift, Category.assoc]
  case hw₂ => simp only [Category.assoc]
  case hs₃' =>
    have h := stbs_upA_s3' dR dS dP M N Q
    simp only [cyclicShift, Category.assoc] at h ⊢
    exact h
  case ht₂ =>
    have h := stbs_upA_t2 dR dS dP
    simp only [cyclicShift, Category.assoc] at h ⊢
    exact h

end ShadowDatum

end Cattrace
