import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1LowerTopMirror
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1UpperA
import Cattrace.Paper.ShadowThreeBlockOpening.Dictionary
import Cattrace.Paper.ThreeBlockCyclicShiftCompatMirrorCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.Quasistrict

/-!
# The upper transport of `Σ°^{top}`, the upper identity (G1, lem_shadow_three_block_swaps_compose_upper)

The C- and box-level half of `σ°^{top}_1 ; ω°^{bot}_3 = ω°^{top}_1 ; T°^{top}_1` (node steps S2°, S4°, S5°), the mirror of the
lower hand's `G1UpperA` (its identity (i) for `σ^{bot}_1 ; ω^{top}_2 = ω^{bot}_1 ; T^{bot}_1`), in three phases: (A1°) the
swap's (s1°), (s2°) and `ω°^{bot}_3`'s `unitBlockMerge⁻¹` equal `ω°^{top}_1`'s `compTensorRightId` followed by the
pseudonaturality cell of the braiding at `C'_P` and the compound letter `C'_R ⊙ (U ⊗ G)` (`G = M ⊙ T_S ⊙ N`); (A2°) the inner
opening `innerOpenMirror dR dS M N` crosses it (`braidNat_natural_inv`); (A3°) the compound cell at the opened word splits
(GM2) into the interchangers of `C'_P` with its letters — `ω°^{top}_1`'s `compTensorRightId⁻¹` and `T°^{top}_1`'s C-level
cell — while `ω°^{bot}_3`'s two interchangers of `U ⊗ Q` slide through the braid (F') into `ω°^{top}_1`'s
`blockInterchange⁻¹` and `T°^{top}_1`'s box-level cell, after one far commutation. `stbsm_upperT_core` is the lower's
`stbs_upperA_core` with the intrinsic swap's two cells opaque (`B6 : S₆ ⟶ T₆`, `B7 : S₇ ⟶ T₇` in their contexts: the upper
cells are the wrapped `(a ◁ (b ▷ a)) ▷ a•`); the lower's generic phase cores `stbs_upA1_core`, `stbs_upA3_core`, its braided
helpers and G2's Σ-rows `unitBlockMerge_inv_eq_sigma`, `compTensorRightId_inv_eq_sigma` are side-free and imported.
-/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic
variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- **The generic upper assembly (i), intrinsic-swap cells opaque.** The lower's `stbs_upperA_core` with `B6 : S₆ ⟶ T₆`,
`B7 : S₇ ⟶ T₇` arbitrary 2-cells in the contexts `(p ≫ q₂) ◁ (B6 ▷ …)`, `(p ≫ (q₂ ≫ cRPS₃)) ◁ (B7 ▷ …)` under the
right side's own prefix `q₂` (as `stbsm_rhsA_core` leaves them; the mirrored necklace is left-nested where `ω°^{bot}`'s words
are right-nested); the three phases `hA1`, `hN`, `hA3` and the 1-cell facts as there. -/
theorem stbsm_upperT_core {a i x₁ x₁' y y' w w' j z x₂ x₂' i₂ x₃ x₄ x₅ x₅' x₄' i₂' x₃' x₄'' x₅'' x₅''' x₃''' x₆ y₃ v' : C}
    {p : a ⟶ i} {bI : i ⟶ i} {cSR : i ⟶ x₁'} {cRS : i ⟶ x₁} {b₁ : x₁ ⟶ x₁'} {GM : x₁' ⟶ y} {MG : x₁ ⟶ y'} {b₂ : y' ⟶ y}
    {P : y ⟶ w} {P' : y' ⟶ w'} {b' : w' ⟶ w} {ERS : w ⟶ j} {l : j ⟶ z}
    (A1 : bI ≫ cSR ⟶ cRS ≫ b₁) (A2 : b₁ ≫ GM ⟶ MG ≫ b₂)
    {MG' : x₁ ⟶ y'} (A4 : MG ⟶ MG') {cV₀ cV : i ⟶ x₂} {M' : x₂ ⟶ y'} (A5 : cV₀ ⟶ cV)
    {p₂ : i ⟶ i₂} {cRPS : i₂ ⟶ x₃} {bx : x₃ ⟶ x₄} {ia : x₄ ⟶ x₅} {ifr : x₅ ⟶ x₂} {M'' : x₅ ⟶ x₅'} {ifr' : x₅' ⟶ y'}
    (A6 : ifr ≫ M' ⟶ M'' ≫ ifr') {M''' : x₄ ⟶ x₄'} {ia' : x₄' ⟶ x₅'} {Mbx : x₃ ⟶ x₄'} (A7 : bx ≫ M''' ⟶ Mbx)
    {Gi : x₁' ⟶ x₂'} {vC VC : i ⟶ x₂'} {iM : x₂' ⟶ y} (B1 : cSR ≫ Gi ⟶ vC) (B2 : vC ⟶ VC)
    {q₂ : i ⟶ i₂'} {cPSR : i₂' ⟶ x₃'} {rest' : x₃' ⟶ x₂'} {vC₃ : i₂' ⟶ x₂'} (B3 : vC₃ ⟶ cPSR ≫ rest')
    {bx' : x₃' ⟶ x₄''} {ia'' : x₄'' ⟶ x₅''} {fr' : x₅'' ⟶ x₂'} {iM' : x₅'' ⟶ x₅'''} {fr'' : x₅''' ⟶ y} (B4 : fr' ≫ iM ⟶ iM' ≫ fr'')
    {S₆ T₆ : i₂' ⟶ x₃'''} (B6 : S₆ ⟶ T₆) {bx₃ : x₃''' ⟶ y₃} {cRPS₃ : i₂' ⟶ x₆} {S₇ T₇ : x₆ ⟶ y₃} (B7 : S₇ ⟶ T₇)
    {E : y₃ ⟶ x₅'''} {Pb : x₅''' ⟶ v'} {vEs : v' ⟶ j}
    {bV : x₂ ⟶ x₂'} (KU : bI ≫ vC ⟶ cV₀ ≫ bV) (KU' : bI ≫ VC ⟶ cV ≫ bV)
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
        (p ≫ q₂) ≫ (S₆ ≫ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))))
      (g₄ : (p ≫ q₂) ≫ (T₆ ≫ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))) = (p ≫ (q₂ ≫ cRPS₃)) ≫ (S₇ ≫ ((E ≫ Pb) ≫ (vEs ≫ l))))
      (jj : (p ≫ (q₂ ≫ cRPS₃)) ≫ (T₇ ≫ ((E ≫ Pb) ≫ (vEs ≫ l))) =
        (p ≫ (p₂ ≫ cRPS)) ≫ (Mbx ≫ ((ia' ≫ (ifr' ≫ P')) ≫ ((b' ≫ ERS) ≫ l)))),
      p ◁ (KU' ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom e₀ ≫
          (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ◁ (A6 ▷ (P' ≫ ((b' ≫ ERS) ≫ l))) ≫ eqToHom c₅ ≫
          (p ≫ (p₂ ≫ cRPS)) ◁ (A7 ▷ ((ia' ≫ (ifr' ≫ P')) ≫ ((b' ≫ ERS) ≫ l))) =
        eqToHom f₀ ≫ (p ≫ q₂) ◁ (B3 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom g₂ ≫
          (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ◁ (B4 ▷ (P ≫ (ERS ≫ l))) ≫ eqToHom g₃ ≫
          (p ≫ q₂) ◁ (B6 ▷ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))) ≫ eqToHom g₄ ≫
          (p ≫ (q₂ ≫ cRPS₃)) ◁ (B7 ▷ ((E ≫ Pb) ≫ (vEs ≫ l))) ≫ eqToHom jj)
    (hGM : GM = Gi ≫ iM) (hbI : bI = 𝟙 i) (hbV : bV ≫ iM = M' ≫ b₂) (hMG' : cRS ≫ MG' = cV₀ ≫ M') (hΘ : b₂ ≫ P = P' ≫ b')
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
      (p ≫ q₂) ≫ (S₆ ≫ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l)))}
    {G₄ : (p ≫ q₂) ≫ (T₆ ≫ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))) = (p ≫ (q₂ ≫ cRPS₃)) ≫ (S₇ ≫ ((E ≫ Pb) ≫ (vEs ≫ l)))}
    {jj : (p ≫ (q₂ ≫ cRPS₃)) ≫ (T₇ ≫ ((E ≫ Pb) ≫ (vEs ≫ l))) =
      (p ≫ (p₂ ≫ cRPS)) ≫ (Mbx ≫ ((ia' ≫ (ifr' ≫ P')) ≫ ((b' ≫ ERS) ≫ l)))} :
    (eqToHom K₀ ≫ p ◁ (A1 ▷ (GM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom K₁ ≫ (p ≫ cRS) ◁ (A2 ▷ (P ≫ (ERS ≫ l))) ≫
      eqToHom K₂ ≫ (p ≫ cRS) ◁ (A4 ▷ (P' ≫ ((b' ≫ ERS) ≫ l))) ≫ eqToHom K₃ ≫
      p ◁ (A5 ▷ ((M' ≫ P') ≫ ((b' ≫ ERS) ≫ l))) ≫ eqToHom K₄ ≫
      (p ≫ (p₂ ≫ (cRPS ≫ (bx ≫ ia)))) ◁ (A6 ▷ (P' ≫ ((b' ≫ ERS) ≫ l))) ≫ eqToHom K₅ ≫
      (p ≫ (p₂ ≫ cRPS)) ◁ (A7 ▷ ((ia' ≫ (ifr' ≫ P')) ≫ ((b' ≫ ERS) ≫ l)))) =
    (eqToHom G₀ ≫ p ◁ (B1 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ p ◁ (B2 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom G₁ ≫
      (p ≫ q₂) ◁ (B3 ▷ (iM ≫ (P ≫ (ERS ≫ l)))) ≫ eqToHom G₂ ≫
      (p ≫ (q₂ ≫ (cPSR ≫ (bx' ≫ ia'')))) ◁ (B4 ▷ (P ≫ (ERS ≫ l))) ≫ eqToHom G₃ ≫
      (p ≫ q₂) ◁ (B6 ▷ ((bx₃ ≫ (E ≫ Pb)) ≫ (vEs ≫ l))) ≫ eqToHom G₄ ≫
      (p ≫ (q₂ ≫ cRPS₃)) ◁ (B7 ▷ ((E ≫ Pb) ≫ (vEs ≫ l)))) ≫ eqToHom jj := by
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

end Generic

namespace ShadowDatum

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
open MonoidalBicategory BraidedMonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
variable {R S P : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- Θ^{mir}: the two routes `b ≫ P^{mir}_{R,P}` and `P^{mir}_{P,R} ≫ b` of the swap, spelled out. Mirror of `stbs_upA_theta`. -/
theorem stbsm_upT_theta :
    braid (dP.dual ⊗ R) (dR.dual ⊗ P) ≫
        assoc dR.dual P (dP.dual ⊗ R) ≫
          (braid dR.dual (P ⊗ (dP.dual ⊗ R)) ≫ assoc P (dP.dual ⊗ R) dR.dual ≫ (𝟙 P ⊗ₘ assoc dP.dual R dR.dual) ≫
            assocInv P dP.dual (R ⊗ dR.dual)) ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
      assoc dP.dual R (dR.dual ⊗ P) ≫
        (braid dP.dual (R ⊗ (dR.dual ⊗ P)) ≫ assoc R (dR.dual ⊗ P) dP.dual ≫ (𝟙 R ⊗ₘ assoc dR.dual P dP.dual) ≫
          assocInv R dR.dual (P ⊗ dP.dual)) ≫ (braid (R ⊗ dR.dual) (P ⊗ dP.dual) ≫ (dP.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B) := by
  have h := (isCast_cyclicShiftMirrorBraid R dR.dual P dP.dual).choose
  simp only [cyclicShiftMirror, Category.assoc] at h ⊢
  rw [reassoc_of% h]

/-- The suffix of `Σ_{U ⊗ Q, (U ⊗ M) ⊗ (U ⊗ N)}` in (A3°), with the braid pulled to the front (Θ^{mir}, then QS.2 twice).
Mirror of `stbs_upA_suf7`. -/
theorem stbsm_upT_suf7 :
    (𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫
        ((𝟙 (dP.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ≫ cyclicShiftMirror P dP.dual R dR.dual) ≫
          (braid (R ⊗ dR.dual) (P ⊗ dP.dual) ≫ (dP.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B) =
      braid (dP.dual ⊗ R) ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ P)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
        ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫
          (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) := by
  have hΘ := (isCast_cyclicShiftMirrorBraid R dR.dual P dP.dual).choose
  have h₁ := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := dP.dual ⊗ R) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)
  have h₂ := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := dP.dual ⊗ R) (assoc dR.dual S (dS.dual ⊗ P))
  generalize cyclicShiftMirror P dP.dual R dR.dual = PP at hΘ ⊢
  generalize cyclicShiftMirror R dR.dual P dP.dual = PR at hΘ ⊢
  simp only [Category.assoc]
  rw [← reassoc_of% hΘ, reassoc_of% h₁, reassoc_of% h₂]

/-- Strand shift of `P^{mir}_{R,P}` in its second strand at the closed block `blockCloseMirror dS P`
(`isCast_strandShiftSecondMirror`). Mirror of `stbs_upA_sf`. -/
theorem stbsm_upT_sf :
    ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual P dP.dual =
      cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual ≫ ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) :=
  (isCast_strandShiftSecondMirror R dR.dual P dP.dual (S ⊗ (dS.dual ⊗ P)) (blockCloseMirror dS P)).choose

/-- T5 at the closed second block (`isCast_tensorIdCompRight`) as a 1-cell equation. Mirror of `stbs_upA_tr`. -/
theorem stbsm_upT_tr :
    ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (dP.ev ⊗ₘ dR.ev) =
      ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ≫ dP.ev) ⊗ₘ dR.ev :=
  (isCast_tensorIdCompRight dR.ev (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) dP.ev).choose

/-- The suffix of `Σ°_{1 ⊗ Q, (1 ⊗ M) ⊗ (1 ⊗ N)}⁻¹` on the two sides of (A3°). Mirror of `stbs_upA_t2`. -/
theorem stbsm_upT_t2 :
    (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
        cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
      assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ≫
        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual ≫
        (((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ≫ dP.ev) ⊗ₘ dR.ev) ≫ runit (unitObj B) := by
  have hsf := stbsm_upT_sf dR dS dP
  have htr := stbsm_upT_tr dR dS dP
  have h2 := assoc_comp_assocInv (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)
  generalize cyclicShiftMirror R dR.dual P dP.dual = PR at hsf ⊢
  generalize cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual = PX at hsf ⊢
  rw [reassoc_of% h2, reassoc_of% hsf, reassoc_of% htr]

/-- The suffix of `Σ°_{c_P, c_R ⊗ c_S}⁻¹` on the right side of (A3°), as the far commutation needs it.
Mirror of `stbs_upA_s3'`. -/
theorem stbsm_upT_s3' :
    assoc (dR.dual ⊗ R) (dS.dual ⊗ S) (dP.dual ⊗ P) ≫ assocInv (dR.dual ⊗ R) (dS.dual ⊗ S) (dP.dual ⊗ P) ≫
        (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
          ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual) ≫
            (((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ≫ dP.ev) ⊗ₘ dR.ev) ≫ runit (unitObj B) =
      ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫
        ((𝟙 (dR.dual ⊗ (S ⊗ (dS.dual ⊗ P))) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
            ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫
          cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) := by
  have hsf := stbsm_upT_sf dR dS dP
  have htr := stbsm_upT_tr dR dS dP
  have h2 := assoc_comp_assocInv (dR.dual ⊗ R) (dS.dual ⊗ S) (dP.dual ⊗ P)
  have hc : (𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ P)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) =
      (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ (S ⊗ (dS.dual ⊗ P))) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) :=
    (Cattrace.isCast_blockInterchange_assoc_fst dR.dual S (dS.dual ⊗ P) (𝟙 dP.dual ⊗ₘ Q)).choose
  generalize cyclicShiftMirror R dR.dual P dP.dual = PR at hsf ⊢
  generalize cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual = PX at hsf ⊢
  simp only [Category.assoc]
  rw [reassoc_of% h2, tensorHom_eq_comp ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (𝟙 dP.dual ⊗ₘ Q),
    Category.assoc, reassoc_of% hc, reassoc_of% hsf, reassoc_of% htr]

/-- **Phase (A1°).** The swap's (s1°) (`Σ°_{c_P, c_R}⁻¹` under the braid), (s2°) at `U ⊗ G` and `U ⊗ Q` and `ω°^{bot}_3`'s
`unitBlockMerge⁻¹` equal `ω°^{top}_1`'s `compTensorRightId` followed by the compound cell `b_{(c_P, c_R ⊙ (U ⊗ G))}⁻¹`
(`KU`), between the junction casts: (s2°) and `unitBlockMerge⁻¹` cancel (Lemma 2.29 in its `▷ b` reading), the two
interchangers of `U ⊗ G` with `c_P` of the right side cancel (GM2 splits `KU` at `c_R`), and one `Σ°_{c_P, c_R}⁻¹` remains
on each side (`stbs_upA1_core`). Mirror of `stbs_upA_phase1`. -/
theorem stbsm_upT_phase1 : ∀
    (c₁ :
      runitInv (unitObj B) ≫
          ((dP.coev ⊗ₘ dR.coev) ≫ braid (dP.dual ⊗ P) (dR.dual ⊗ R)) ≫
            ((𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        (runitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev)) ≫
          (braid (dP.dual ⊗ P) (dR.dual ⊗ R) ≫ ((𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q)) ≫
            cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (c₂ :
      (runitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev)) ≫
          (((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ 𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ≫ braid (dP.dual ⊗ R) (dR.dual ⊗ P)) ≫
            cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        (runitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev)) ≫
          ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ 𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ≫
            cyclicShiftMirror P dP.dual R dR.dual ≫
              (braid (R ⊗ dR.dual) (P ⊗ dP.dual) ≫ (dP.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B))
    (e₀ :
      runitInv (unitObj B) ≫
          (braid (unitObj B) (unitObj B) ≫ (dR.coev ⊗ₘ dP.coev)) ≫
            ((𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        runitInv (unitObj B) ≫
          ((dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 (ShadowSide.upper.pair P dP.dual))) ≫
            (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (c₃ :
      runitInv (unitObj B) ≫
          (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ dP.coev) ≫
            (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        runitInv (unitObj B) ≫
          (braid (unitObj B) (unitObj B) ≫ (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ dP.coev)) ≫
            (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (e₁ :
      runitInv (unitObj B) ≫
          ((dP.coev ⊗ₘ dR.coev ≫ (𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N)) ≫ braid (ShadowSide.upper.pair P dP.dual) (dR.dual ⊗ P)) ≫
            (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        (runitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev)) ≫
          ((𝟙 (dP.dual ⊗ P) ⊗ₘ 𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ 𝟙 (dR.dual ⊗ P))) ≫
            cyclicShiftMirror P dP.dual R dR.dual ≫
              (braid (R ⊗ dR.dual) (P ⊗ dP.dual) ≫ (dP.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B)),
    runitInv (unitObj B) ◁
          (braidNat dP.coev dR.coev).inv ▷
            (((𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
        eqToHom c₁ ≫
          (runitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev)) ◁
              (braidNat (𝟙 dP.dual ⊗ₘ Q) (𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N)).inv ▷
                (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
            eqToHom c₂ ≫
              (runitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev)) ◁
                (unitBlockMerge (𝟙 dP.dual ⊗ₘ Q) (𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N)).inv ▷
                  (cyclicShiftMirror P dP.dual R dR.dual ≫
                    (braid (R ⊗ dR.dual) (P ⊗ dP.dual) ≫ (dP.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B)) =
      eqToHom e₀ ≫
        runitInv (unitObj B) ◁
            (compTensorRightId dP.coev dR.coev (𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N)).hom ▷
              ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
          eqToHom c₃ ≫
            runitInv (unitObj B) ◁
                (braidNat dP.coev (dR.coev ≫ (𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N))).inv ▷
                  ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                    cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
              eqToHom e₁ := by
  intro c₁ c₂ e₀ c₃ e₁
  rw [stbs_braidNat_inv_eq' (𝟙 dP.dual ⊗ₘ Q), unitBlockMerge_inv_eq_sigma, stbs_braidNat_inv_eq dP.coev dR.coev,
    compTensorRightId_hom_eq, stbs_braidNat_inv_eq dP.coev, stbs_blockInterchange_comp_left_inv]
  simp only [(isCast_tensorRightComp _ _ _).eq_eqToHom, (isCast_tensorRightComp _ _ _).inv.eq_eqToHom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, stbs_nest,
    whisker_assoc, stbs_wr_assoc, stbs_wr_ctx_assoc, ShadowSide.pair]
  refine stbs_upA1_core _ _ ?hs _ _ (stbsm_upT_theta dR dP) ?hr _ _
  case hs =>
    generalize cyclicShiftMirror R dR.dual P dP.dual = cS
    rw [tensorHom_eq_comp (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) (𝟙 dP.dual ⊗ₘ Q), Category.assoc]
  case hr => rw [braid_unit_unit, Category.id_comp]

/-- **Phase (A3°).** At the opened word `c_R ⊗ c_S ⊙ ((U ⊗ M) ⊗ (U ⊗ N)) ⊙ a ⊙ (U ⊗ F)`, the compound cell `KU'` splits (GM2)
into the interchangers of `c_P` with its four letters: `ω°^{top}_1`'s `compTensorRightId⁻¹` and `Σ°_{c_P, c_R ⊗ c_S}⁻¹`
(`T°^{top}_1`'s C-level cell), and the two interchangers of `U ⊗ Q` with the boxes and with `U ⊗ F`, which slide through
the braid (F') into `ω°^{top}_1`'s `blockInterchange⁻¹` and `T°^{top}_1`'s box-level cell after one far commutation
(`stbs_upA3_core`, with Θ^{mir} and the suffix of (s7°)). Mirror of `stbs_upA_phase3`. -/
theorem stbsm_upT_phase3 : ∀
    (e₀ :
      runitInv (unitObj B) ≫
          ((dP.coev ⊗ₘ
                runitInv (unitObj B) ≫
                  (dR.coev ⊗ₘ dS.coev) ≫
                    ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫
                      assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) ≫
              braid (ShadowSide.upper.pair P dP.dual) (dR.dual ⊗ P)) ≫
            (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        (runitInv (unitObj B) ≫
            (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫
              (dP.coev ⊗ₘ dR.coev ⊗ₘ dS.coev) ≫
                (𝟙 (dP.dual ⊗ P) ⊗ₘ (𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫
                  (𝟙 (dP.dual ⊗ P) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P))) ≫
          ((𝟙 (dP.dual ⊗ P) ⊗ₘ 𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ 𝟙 (dR.dual ⊗ P))) ≫
            cyclicShiftMirror P dP.dual R dR.dual ≫
              (braid (R ⊗ dR.dual) (P ⊗ dP.dual) ≫ (dP.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B))
    (c₅ :
      (runitInv (unitObj B) ≫
            (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫
              (dP.coev ⊗ₘ dR.coev ⊗ₘ dS.coev) ≫
                (𝟙 (dP.dual ⊗ P) ⊗ₘ (𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫
                  (𝟙 (dP.dual ⊗ P) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P))) ≫
          (((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ 𝟙 (dR.dual ⊗ S ⊗ dS.dual ⊗ P)) ≫
              (𝟙 (dP.dual ⊗ R) ⊗ₘ 𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) ≫
            cyclicShiftMirror P dP.dual R dR.dual ≫
              (braid (R ⊗ dR.dual) (P ⊗ dP.dual) ≫ (dP.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B) =
        (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ dR.coev ⊗ₘ dS.coev)) ≫
          ((𝟙 (dP.dual ⊗ P) ⊗ₘ (𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫
              ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ 𝟙 ((dR.dual ⊗ S) ⊗ dS.dual ⊗ P))) ≫
            ((𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫
                (𝟙 (dP.dual ⊗ R) ⊗ₘ 𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) ≫ cyclicShiftMirror P dP.dual R dR.dual) ≫
              (braid (R ⊗ dR.dual) (P ⊗ dP.dual) ≫ (dP.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B))
    (f₀ :
      runitInv (unitObj B) ≫
          (braid (unitObj B) (unitObj B) ≫
              (runitInv (unitObj B) ≫
                  (dR.coev ⊗ₘ dS.coev) ≫
                    ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫
                      assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) ⊗ₘ
                dP.coev)) ≫
            (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫
          ((dR.coev ⊗ₘ dS.coev) ≫
                ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫
                  assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) ⊗ₘ
              dP.coev) ≫
            (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (g₂ :
      (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫
          (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
              (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫
                  assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) ⊗ₘ
                𝟙 (ShadowSide.upper.pair P dP.dual))) ≫
            (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        (runitInv (unitObj B) ≫
            (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
              ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
                (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
                  (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫
          (((𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q)) ≫
            cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (g₃ :
      (runitInv (unitObj B) ≫
            (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
              ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
                (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
                  (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫
          ((𝟙 (dR.dual ⊗ S ⊗ dS.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              ((𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫
            cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫
          ((assoc (unitObj B) (unitObj B) (unitObj B) ≫
                (braid (unitObj B) (unitObj B ⊗ unitObj B) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) ≫
                  assoc (ShadowSide.upper.pair R dR.dual) (ShadowSide.upper.pair S dS.dual)
                    (ShadowSide.upper.pair P dP.dual)) ≫
              assocInv (ShadowSide.upper.pair R dR.dual) (ShadowSide.upper.pair S dS.dual)
                (ShadowSide.upper.pair P dP.dual)) ≫
            ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
                  cyclicShiftMirror R dR.dual (S ⊗ dS.dual ⊗ P) dP.dual) ≫
              ((dS.blockCloseMirror P ⊗ₘ 𝟙 dP.dual) ≫ dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (g₄ :
      (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫
          ((assoc (unitObj B) (unitObj B) (unitObj B) ≫
                ((dP.coev ⊗ₘ dR.coev ⊗ₘ dS.coev) ≫
                    braid (ShadowSide.upper.pair P dP.dual)
                      (ShadowSide.upper.pair R dR.dual ⊗ ShadowSide.upper.pair S dS.dual)) ≫
                  assoc (ShadowSide.upper.pair R dR.dual) (ShadowSide.upper.pair S dS.dual)
                    (ShadowSide.upper.pair P dP.dual)) ≫
              assocInv (ShadowSide.upper.pair R dR.dual) (ShadowSide.upper.pair S dS.dual)
                (ShadowSide.upper.pair P dP.dual)) ≫
            ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
                  cyclicShiftMirror R dR.dual (S ⊗ dS.dual ⊗ P) dP.dual) ≫
              ((dS.blockCloseMirror P ⊗ₘ 𝟙 dP.dual) ≫ dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev)) ≫
          ((assoc (dP.dual ⊗ P) (dR.dual ⊗ R) (dS.dual ⊗ S) ≫
                (braid (dP.dual ⊗ P) ((dR.dual ⊗ R) ⊗ dS.dual ⊗ S) ≫
                    (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q)) ≫
                  assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫
              assocInv (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫
            ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
                cyclicShiftMirror R dR.dual (S ⊗ dS.dual ⊗ P) dP.dual) ≫
              ((dS.blockCloseMirror P ⊗ₘ 𝟙 dP.dual) ≫ dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))
    (jj :
      (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev)) ≫
          ((assoc (dP.dual ⊗ P) (dR.dual ⊗ R) (dS.dual ⊗ S) ≫
                (((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ (𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫
                    braid (dP.dual ⊗ R) ((dR.dual ⊗ S) ⊗ dS.dual ⊗ P)) ≫
                  assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫
              assocInv (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫
            ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
                cyclicShiftMirror R dR.dual (S ⊗ dS.dual ⊗ P) dP.dual) ≫
              ((dS.blockCloseMirror P ⊗ₘ 𝟙 dP.dual) ≫ dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
        (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ dR.coev ⊗ₘ dS.coev)) ≫
          ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ (𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫
            ((𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫
                (𝟙 (dP.dual ⊗ R) ⊗ₘ 𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) ≫ cyclicShiftMirror P dP.dual R dR.dual) ≫
              (braid (R ⊗ dR.dual) (P ⊗ dP.dual) ≫ (dP.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B)),
    runitInv (unitObj B) ◁
          (braidNat dP.coev
                (runitInv (unitObj B) ≫
                  (dR.coev ⊗ₘ dS.coev) ≫
                    ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫
                      assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P))).inv ▷
            ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
              cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
        eqToHom e₀ ≫
          (runitInv (unitObj B) ≫
                (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫
                  (dP.coev ⊗ₘ dR.coev ⊗ₘ dS.coev) ≫
                    (𝟙 (dP.dual ⊗ P) ⊗ₘ (𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫
                      (𝟙 (dP.dual ⊗ P) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P))) ◁
              (blockInterchange (𝟙 dP.dual ⊗ₘ Q) (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)).hom ▷
                (cyclicShiftMirror P dP.dual R dR.dual ≫
                  (braid (R ⊗ dR.dual) (P ⊗ dP.dual) ≫ (dP.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B)) ≫
            eqToHom c₅ ≫
              (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ dR.coev ⊗ₘ dS.coev)) ◁
                (unitBlockMerge (𝟙 dP.dual ⊗ₘ Q) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N)).hom ▷
                  (((𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫
                      (𝟙 (dP.dual ⊗ R) ⊗ₘ 𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) ≫ cyclicShiftMirror P dP.dual R dR.dual) ≫
                    (braid (R ⊗ dR.dual) (P ⊗ dP.dual) ≫ (dP.ev ⊗ₘ dR.ev)) ≫ runit (unitObj B)) =
      eqToHom f₀ ≫
        (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁
            (compTensorRightId dP.coev (dR.coev ⊗ₘ dS.coev)
                  (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫
                    assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P))).inv ▷
              ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
          eqToHom g₂ ≫
            (runitInv (unitObj B) ≫
                  (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
                    ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
                      (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫
                        (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ◁
                (blockInterchange (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) (𝟙 dP.dual ⊗ₘ Q)).inv ▷
                  (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
              eqToHom g₃ ≫
                (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁
                    (assoc (unitObj B) (unitObj B) (unitObj B) ◁
                          (braidNat dP.coev (dR.coev ⊗ₘ dS.coev)).inv ▷
                            assoc (ShadowSide.upper.pair R dR.dual) (ShadowSide.upper.pair S dS.dual)
                              (ShadowSide.upper.pair P dP.dual)) ▷
                        assocInv (ShadowSide.upper.pair R dR.dual) (ShadowSide.upper.pair S dS.dual)
                          (ShadowSide.upper.pair P dP.dual) ▷
                      (((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫
                          (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
                            cyclicShiftMirror R dR.dual (S ⊗ dS.dual ⊗ P) dP.dual) ≫
                        ((dS.blockCloseMirror P ⊗ₘ 𝟙 dP.dual) ≫ dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
                  eqToHom g₄ ≫
                    (runitInv (unitObj B) ≫
                          (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev)) ◁
                        (assoc (dP.dual ⊗ P) (dR.dual ⊗ R) (dS.dual ⊗ S) ◁
                              (braidNat (𝟙 dP.dual ⊗ₘ Q) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N)).inv ▷
                                assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ▷
                            assocInv (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R) ▷
                          (((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫
                              cyclicShiftMirror R dR.dual (S ⊗ dS.dual ⊗ P) dP.dual) ≫
                            ((dS.blockCloseMirror P ⊗ₘ 𝟙 dP.dual) ≫ dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫
                      eqToHom jj := by
  intro e₀ c₅ f₀ g₂ g₃ g₄ jj
  rw [stbs_braidNat_inv_eq dP.coev, compTensorRightId_inv_eq_sigma, stbs_braidNat_inv_eq dP.coev (dR.coev ⊗ₘ dS.coev),
    stbs_braidNat_inv_eq (𝟙 dP.dual ⊗ₘ Q), unitBlockMerge_hom_eq]
  simp only [stbs_blockInterchange_comp_left_inv, (isCast_tensorRightComp _ _ _).eq_eqToHom,
    (isCast_tensorRightComp _ _ _).inv.eq_eqToHom, (isCast_blockInterchange_runitInv_fst _ _).inv.eq_eqToHom,
    (Cattrace.isCast_blockInterchange_assoc_fst _ _ _ _).inv.eq_eqToHom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, stbs_nest,
    whisker_assoc, stbs_wr_assoc, stbs_wl_ctx_assoc, stbs_wr_ctx_assoc, ShadowSide.pair]
  simp only [stbs_wr_congr (blockInterchange (𝟙 dP.dual ⊗ₘ Q) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)).hom
      (stbsm_upT_theta dR dP).symm,
    stbs_wr_congr (blockInterchange (𝟙 dP.dual ⊗ₘ Q) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))).hom
      (stbsm_upT_suf7 dR dS dP),
    whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  simp only [stbs_slide_ctx (𝟙 dP.dual ⊗ₘ Q) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P),
    stbs_slide_ctx (𝟙 dP.dual ⊗ₘ Q) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)), Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans]
  refine stbs_upA3_core _ _ ?hu₁ _ _ ?hu₂ ?hu₃ _
    ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)))
    _ _ ?hv₁ ?hw₁ ?hs₃ ?hs₃' ?hw₂ _ ?ht₂
  case hu₁ => rw [braid_unit_unit, Category.id_comp]
  case hu₂ => rw [braid_unit_unit, Category.id_comp]
  case hu₃ =>
    simp only [runitInv_eqToHom, eqToHom_tensorHom_id, assoc_eqToHom, braid_unit_fst, eqToHom_trans]
  case hv₁ =>
    rw [tensorHom_eq_comp (dR.coev ⊗ₘ dS.coev) dP.coev]
    simp only [Category.assoc, runitInv_eqToHom, eqToHom_tensorHom_id, assoc_eqToHom, braid_unit_fst,
      eqToHom_trans_assoc, eqToHom_trans]
  case hw₁ =>
    have h₁ := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := dP.dual ⊗ P) (assoc dR.dual S (dS.dual ⊗ P))
    have h₂ := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := dP.dual ⊗ P)
      ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
    have h₃ := tensorHom_comp_braid_split dP.coev (dR.coev ⊗ₘ dS.coev)
    simp only [Category.assoc, h₁, reassoc_of% h₂, reassoc_of% h₃]
    simp only [runitInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, assoc_eqToHom, eqToHom_trans_assoc]
  case hs₃ =>
    rw [comp_tensorHom_id ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)), comp_tensorHom_id (assoc dR.dual S (dS.dual ⊗ P))]
    simp only [cyclicShiftMirror, Category.assoc]
  case hw₂ =>
    simp only [Category.assoc]
    rw [reassoc_of% (tensorHom_assoc_comp_assoc dP.coev dR.coev dS.coev)]
    simp only [runitInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, assoc_eqToHom, eqToHom_trans_assoc]
  case hs₃' =>
    have h := stbsm_upT_s3' dR dS dP M N Q
    simp only [cyclicShiftMirror, Category.assoc] at h ⊢
    exact h
  case ht₂ =>
    have h := stbsm_upT_t2 dR dS dP
    simp only [cyclicShiftMirror, Category.assoc] at h ⊢
    exact h

end ShadowDatum

end Cattrace
