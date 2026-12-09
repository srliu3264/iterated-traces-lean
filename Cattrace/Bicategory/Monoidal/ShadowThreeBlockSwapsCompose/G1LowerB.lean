import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1UpperA
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1CoreB
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1TransportA
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidFaces

/-!
# Transport (B), the lower identity (G1, lem_shadow_three_block_swaps_compose_lower)

The E-level half of `σ^{top}_1 ; ω^{bot}_3 = ω^{top}_1 ; T^{top}_1`: the swap's (s4) followed by `ω^{bot}`'s closing
`closeOpen` on the first factor equals `ω^{top}`'s `tensorIdCompLeft`, the closing on the second factor and the intrinsic
swap's E-level cell. As in (A): the join (`tensorIdCompLeft` with the pseudonaturality cell of the braiding at the compound
letter `(U ⊗ f') ⊙ E'_P` is (s4), GM2 on the right), the naturality of the braiding carries the closing across, and the
split (the cell at the closed 5-letter word is the intrinsic swap's E-level cell, GM2 on the right four times).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

section Generic
variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- **The generic lower identity (ii_B).** The swap's E-level cell `A3` followed by the closing `W'f` (first factor) equals
the opening's `R5` (tensorIdCompLeft), the closing `R6` (second factor) and the intrinsic swap's E-level cell `T3`, given:
the join `hJ` (`R5` followed by the pseudonaturality cell `K` at the compound letter is `A3`, between casts), the naturality
`hN` (`R6` crosses `K` into `K'` and `W'f`), the split `hD` (`T3` is `K'` between casts), and the 1-cell facts `hbl`, `hctx`
(the T-side context is the W-side context followed by the braid `b''`; the join is stated in that form), `hX3`, `hli`. -/
theorem stbs_lowerB_core {a x₀ y y' j z v v' w₆ j₃ j₃' : C}
    {p : a ⟶ x₀} {XA : x₀ ⟶ y} {b' : y ⟶ y'} {ERS : y' ⟶ j} {ESR : y ⟶ j} {bJ : j ⟶ j} {l : j ⟶ z}
    (A3 : b' ≫ ERS ⟶ ESR ≫ bJ)
    {XW : x₀ ⟶ v} {vEs' VEs' : v ⟶ j} (W'f : vEs' ⟶ VEs')
    {XT : x₀ ⟶ v'} {vf : v' ⟶ y'} {eSv eSV : v' ⟶ j} (R5 : vf ≫ ERS ⟶ eSv) (R6 : eSv ⟶ eSV)
    {b'' : v ⟶ v'} (K : b'' ≫ eSv ⟶ vEs' ≫ bJ) (K' : b'' ≫ eSV ⟶ VEs' ≫ bJ)
    {X3 : x₀ ⟶ w₆} {ir : v ⟶ w₆} {S₃ T₃ : w₆ ⟶ j₃'} (T3 : S₃ ⟶ T₃) {asI : j₃' ⟶ j₃} {il : j₃ ⟶ j} {li : j₃' ⟶ j}
    {c : (XW ≫ b'') ≫ (eSv ≫ l) = XW ≫ ((b'' ≫ eSv) ≫ l)}
    (hJ : CastConj ((XW ≫ b'') ◁ (R5 ▷ l) ≫ eqToHom c ≫ XW ◁ (K ▷ l)) (XA ◁ (A3 ▷ l)))
    (hN : b'' ◁ R6 ≫ K' = K ≫ W'f ▷ bJ)
    (hD : CastConj (ir ◁ (T3 ▷ li)) K')
    (hbl : bJ ≫ l = l) (hctx : XT = XW ≫ b'') (hX3 : X3 = XW ≫ ir) (hli : li = asI ≫ il)
    {Φ : a ⟶ z}
    {k₁ : (p ≫ XA) ≫ ((ESR ≫ bJ) ≫ l) = (p ≫ XW) ≫ (vEs' ≫ l)} {k₂ : (p ≫ XW) ≫ (VEs' ≫ l) = Φ}
    {j' : (p ≫ XA) ≫ ((b' ≫ ERS) ≫ l) = (p ≫ XT) ≫ ((vf ≫ ERS) ≫ l)}
    {k₃ : (p ≫ XT) ≫ (eSV ≫ l) = (p ≫ X3) ≫ ((S₃ ≫ asI) ≫ (il ≫ l))}
    {k₄ : (p ≫ X3) ≫ ((T₃ ≫ asI) ≫ (il ≫ l)) = Φ} :
    (p ≫ XA) ◁ (A3 ▷ l) ≫ eqToHom k₁ ≫ (p ≫ XW) ◁ (W'f ▷ l) ≫ eqToHom k₂ =
      eqToHom j' ≫ (p ≫ XT) ◁ (R5 ▷ l) ≫ (p ≫ XT) ◁ (R6 ▷ l) ≫ eqToHom k₃ ≫
        (p ≫ X3) ◁ ((T3 ▷ asI) ▷ (il ≫ l)) ≫ eqToHom k₄ := by
  subst hX3 hli hctx
  obtain ⟨p', q', hD⟩ := hD
  obtain ⟨c₂, c₃, hJ⟩ := hJ
  have h₁ := congrArg (fun θ => p ◁ θ) hJ
  have h₂ := congrArg (fun θ => p ◁ (XW ◁ (θ ▷ l))) hN
  have h₃ := congrArg (fun θ => p ◁ (XW ◁ (θ ▷ l))) hD
  simp only [whiskerLeft_comp, whiskerLeft_eqToHom, comp_whiskerRight, eqToHom_whiskerRight, stbs_nest, whisker_assoc,
    stbs_wr_assoc, stbs_wr_congr W'f hbl, stbs_wr_ctx_assoc, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at h₁ h₂ h₃ ⊢
  -- h₁ : A3-whisker = cast ≫ R5 ≫ cast ≫ K ≫ cast
  rw [eqToHom_comp_iff] at h₁
  simp only [← Category.assoc] at h₁
  rw [comp_eqToHom_iff] at h₁
  simp only [Category.assoc, eqToHom_trans] at h₁
  -- h₂ : K ≫ cast ≫ W'f = cast ≫ R6 ≫ cast ≫ K' ≫ cast
  rw [eqToHom_comp_iff] at h₂
  simp only [eqToHom_trans_assoc] at h₂
  rw [eq_comm, eqToHom_comp_iff] at h₂
  simp only [← Category.assoc] at h₂
  rw [comp_eqToHom_iff] at h₂
  simp only [Category.assoc, eqToHom_trans] at h₂
  -- h₃ : K'-whisker = cast ≫ T3-whisker ≫ cast
  rw [eqToHom_comp_iff] at h₃
  simp only [← Category.assoc] at h₃
  rw [comp_eqToHom_iff] at h₃
  simp only [Category.assoc, eqToHom_trans] at h₃
  rw [reassoc_of% h₁]
  simp only [eqToHom_trans_assoc]
  rw [reassoc_of% h₂]
  simp only [eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [h₃]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

end Generic

section Monoidal
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]
open MonoidalBicategory

/-- `blockInterchange f (g₁ ≫ g₂)` inverted, componentwise (the inverse of `blockInterchange_comp_right_hom`). -/
theorem stbs_blockInterchange_comp_right_inv {X X' Y Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y'') :
    (blockInterchange f (g₁ ≫ g₂)).inv =
      (f ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp X' g₁ g₂).inv ≫ (α_ (f ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ g₁) (𝟙 X' ⊗ₘ g₂)).inv ≫
        (blockInterchange f g₁).inv ▷ (𝟙 X' ⊗ₘ g₂) ≫ (α_ (𝟙 X ⊗ₘ g₁) (f ⊗ₘ 𝟙 Y') (𝟙 X' ⊗ₘ g₂)).hom ≫
        (𝟙 X ⊗ₘ g₁) ◁ (blockInterchange f g₂).inv ≫ (α_ (𝟙 X ⊗ₘ g₁) (𝟙 X ⊗ₘ g₂) (f ⊗ₘ 𝟙 Y'')).inv ≫
        (tensorLeftComp X g₁ g₂).hom ▷ (f ⊗ₘ 𝟙 Y'') := by
  have h : blockInterchange f (g₁ ≫ g₂) =
      whiskerRightIso (tensorLeftComp X g₁ g₂).symm (f ⊗ₘ 𝟙 Y'') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ g₁) (blockInterchange f g₂) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (blockInterchange f g₁) (𝟙 X' ⊗ₘ g₂) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (f ⊗ₘ 𝟙 Y) (tensorLeftComp X' g₁ g₂) :=
    Iso.ext (by simpa using blockInterchange_comp_right_hom f g₁ g₂)
  rw [h]; simp

end Monoidal

namespace ShadowDatum

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
open MonoidalBicategory BraidedMonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
variable {R S P : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- **The split (ii_B).** The pseudonaturality cell of the braiding at the closed 5-letter word of `closeOpen dP dS` and
`E'_R` is the cell at `(E'_P ⊗ E'_S, E'_R)` under `a•`, whiskered by `rebr ⊗ U` and `a`, between casts: GM2 on the right
four times, the interchangers at the cast letters are casts. -/
theorem stbs_lowB_split :
    CastConj (((stbs_rebr dP dS ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫ assoc (dP.dual ⊗ P) (dS.dual ⊗ S) (dR.dual ⊗ R)) ◁
        ((assocInv (dP.dual ⊗ P) (dS.dual ⊗ S) (dR.dual ⊗ R) ◁
            ((braidNat (dP.ev ⊗ₘ dS.ev) dR.ev).inv ▷ assocInv (unitObj B) (unitObj B) (unitObj B))) ▷
          (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)))))
      (braidNat (assocInv dP.dual (P ⊗ dS.dual) S ≫ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫
        (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) dR.ev).inv := by
  have hr : stbs_rebr dP dS = eqToHom (by simp only [tensorObj_assoc]) := by
    simp only [stbs_rebr, assocInv_eqToHom, assoc_eqToHom, eqToHom_tensorHom_id, eqToHom_trans]
  have hbr := BraidedMonoidalBicategoryHexStruct.braid_natural_id_snd (Y := dR.dual ⊗ R) (stbs_rebr dP dS)
  have hrR : (𝟙 (dR.dual ⊗ R) ⊗ₘ stbs_rebr dP dS) ≫ (dR.ev ⊗ₘ 𝟙 _) = (dR.ev ⊗ₘ 𝟙 _) ≫ (𝟙 (unitObj B) ⊗ₘ stbs_rebr dP dS) := by
    rw [hr]; exact (isCast_blockInterchange_eqToHom_snd dR.ev _).choose
  have hL := (isCast_blockInterchange_lunit_fst (unitObj B) dR.ev).choose
  have e₁ := (isCast_blockInterchange_assocInv_snd dR.ev dP.dual (P ⊗ dS.dual) S).choose
  have e₂ := (stbs_isCast_blockInterchange_assocInv_tensorId_snd dR.ev dP.dual P dS.dual S).choose
  have e₃ := (isCast_blockInterchange_assoc_snd dR.ev (dP.dual ⊗ P) dS.dual S).choose
  have ha := assoc_comp_assocInv (dP.dual ⊗ P) (dS.dual ⊗ S) (dR.dual ⊗ R)
  have ha' := assocInv_comp_assoc (unitObj B) (unitObj B) (unitObj B)
  have hbI : braid (unitObj B ⊗ unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) = lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B) := by
    simp only [braid_tensorObj_unit_fst, braid_unit_unit, lunit_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom,
      Category.id_comp, eqToHom_trans]
  rw [stbs_braidNat_inv_eq, stbs_braidNat_inv_eq, stbs_blockInterchange_comp_right_inv, stbs_blockInterchange_comp_right_inv,
    stbs_blockInterchange_comp_right_inv, stbs_blockInterchange_comp_right_inv]
  simp only [(isCast_blockInterchange_assocInv_snd _ _ _ _).inv.eq_eqToHom, (isCast_blockInterchange_assoc_snd _ _ _ _).inv.eq_eqToHom,
    (stbs_isCast_blockInterchange_assocInv_tensorId_snd _ _ _ _ _).inv.eq_eqToHom, (isCast_blockInterchange_lunit_snd _ _).inv.eq_eqToHom,
    (isCast_tensorLeftComp _ _ _).eq_eqToHom, (isCast_tensorLeftComp _ _ _).inv.eq_eqToHom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, stbs_nest,
    whisker_assoc, stbs_wr_assoc, stbs_wl_ctx_assoc, ShadowSide.pair]
  refine ⟨?_, ?_, ?_⟩
  · rw [tensorHom_eq_comp dR.ev (assocInv dP.dual (P ⊗ dS.dual) S ≫ _), tensorHom_eq_comp dR.ev (dP.ev ⊗ₘ dS.ev)]
    simp only [Category.assoc, reassoc_of% ha, reassoc_of% ha']
    rw [reassoc_of% hbr]
    simp only [id_tensorHom_comp, stbs_rebr, Category.assoc, reassoc_of% e₁, reassoc_of% e₂, reassoc_of% e₃, ShadowSide.pair]
  · rw [tensorHom_eq_comp (assocInv dP.dual (P ⊗ dS.dual) S ≫ _) dR.ev]
    simp only [comp_tensorHom_id, tensorHom_eq_comp (dP.ev ⊗ₘ dS.ev) dR.ev, Category.assoc, reassoc_of% ha, reassoc_of% ha',
      braid_unit_unit, Category.comp_id, hbI, hL, ShadowSide.pair]
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    refine stbs_one _ ?_ ?_ _ _ _ _
    · simp only [reassoc_of% ha]
      rw [hbr]
      simp only [stbs_rebr, id_tensorHom_comp]
    · simp only [reassoc_of% ha']


/-- The lower junction of (B): `cyclicShiftThree` in its second-strand form, the closing word distributed. -/
theorem stbs_trB_hLow : cyclicShiftThree R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫
      lunit (unitObj B) =
    ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual) ≫
      (dR.ev ⊗ₘ (assocInv dP.dual (P ⊗ dS.dual) S ≫ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫
        (dP.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≫ lunit (unitObj B) := by
  have e₁ := (isCast_blockInterchange_assocInv_snd dR.ev dP.dual (P ⊗ dS.dual) S).choose
  have e₂ := (stbs_isCast_blockInterchange_assocInv_tensorId_snd dR.ev dP.dual P dS.dual S).choose
  have e₃ := (isCast_blockInterchange_assoc_snd dR.ev (dP.dual ⊗ P) dS.dual S).choose
  simp only [cyclicShiftThree]
  generalize cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual = PR
  rw [tensorHom_eq_comp dR.ev (assocInv dP.dual (P ⊗ dS.dual) S ≫ _), tensorHom_eq_comp dR.ev (dP.ev ⊗ₘ dS.ev)]
  simp only [id_tensorHom_comp, Category.assoc, reassoc_of% e₁, reassoc_of% e₂, reassoc_of% e₃, ShadowSide.pair]


variable (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `U_I ⊗ L•_I` then `a•_{I,I,I}` is `L•_I ⊗ U_I` (unit casts). -/
theorem stbs_lowB_hu : (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ assocInv (unitObj B) (unitObj B) (unitObj B) =
    lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B) := by
  simp only [lunitInv_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, assocInv_eqToHom, eqToHom_trans]


/-- The W-side context of (ii_B) below `L_I`. -/
abbrev stbs_lowB_XW : unitObj B ⊗ unitObj B ⟶ (dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S)) ⊗ (dR.dual ⊗ R) :=
  (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫
    (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) ≫
    (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (R ⊗ dP.dual)) ≫ cyclicShift ((P ⊗ dS.dual) ⊗ S) dP.dual R dR.dual

/-- The A-side context of (ii_B) below `L_I`. -/
abbrev stbs_lowB_XA : unitObj B ⊗ unitObj B ⟶ (dP.dual ⊗ P) ⊗ (dR.dual ⊗ R) :=
  (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫
    (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ⊗ₘ 𝟙 (P ⊗ dP.dual)) ≫
    (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (P ⊗ dP.dual)) ≫ (𝟙 (((P ⊗ dS.dual) ⊗ S) ⊗ dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) ≫
    ((dS.blockClose P ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (R ⊗ dP.dual)) ≫ cyclicShift P dP.dual R dR.dual

/-- `ω^{bot}`'s `cS X dP' R dR'`-context closes to `cS P dP' R dR'` under the first-strand shift of `f'_S`. -/
theorem stbs_lowB_XWA :
    stbs_lowB_XW dR dS dP M N Q ≫ ((𝟙 dP.dual ⊗ₘ dS.blockClose P) ⊗ₘ 𝟙 (dR.dual ⊗ R)) = stbs_lowB_XA dR dS dP M N Q := by
  have hsf : ((dS.blockClose P ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (R ⊗ dP.dual)) ≫ cyclicShift P dP.dual R dR.dual =
      cyclicShift ((P ⊗ dS.dual) ⊗ S) dP.dual R dR.dual ≫ ((𝟙 dP.dual ⊗ₘ dS.blockClose P) ⊗ₘ 𝟙 (dR.dual ⊗ R)) :=
    (isCast_strandShiftFirst P dP.dual R dR.dual ((P ⊗ dS.dual) ⊗ S) (dS.blockClose P)).choose
  have hc : (𝟙 ((P ⊗ dS.dual) ⊗ (S ⊗ dR.dual)) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) ≫ (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (R ⊗ dP.dual)) =
      (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (P ⊗ dP.dual)) ≫ (𝟙 (((P ⊗ dS.dual) ⊗ S) ⊗ dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) :=
    (isCast_blockInterchange_assocInv_fst (P ⊗ dS.dual) S dR.dual (Q ⊗ₘ 𝟙 dP.dual)).choose
  simp only [stbs_lowB_XW, stbs_lowB_XA]
  generalize cyclicShift P dP.dual R dR.dual = PP at hsf ⊢
  generalize cyclicShift ((P ⊗ dS.dual) ⊗ S) dP.dual R dR.dual = PX at hsf ⊢
  simp only [Category.assoc, ← hsf, tensorHom_eq_comp ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (Q ⊗ₘ 𝟙 dP.dual),
    reassoc_of% hc]

/-- The A-side context with its E-level braid is the W-side context, its braid and the closing letter (QS.2). -/
theorem stbs_lowB_ctxA :
    stbs_lowB_XW dR dS dP M N Q ≫ braid (dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S)) (dR.dual ⊗ R) ≫
        (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ dS.blockClose P)) =
      stbs_lowB_XA dR dS dP M N Q ≫ braid (dP.dual ⊗ P) (dR.dual ⊗ R) := by
  rw [← BraidedMonoidalBicategoryHexStruct.braid_natural_id_snd (𝟙 dP.dual ⊗ₘ dS.blockClose P), ← Category.assoc, stbs_lowB_XWA]

/-- **The join (ii_B).** `ω^{top}`'s `tensorIdCompLeft` at `(E'_R, U ⊗ f'_S, E'_P)` followed by the pseudonaturality cell of the
braiding at the compound letter `(U ⊗ f'_S) ⊙ E'_P` and `E'_R` is the swap's (s4) at `(E'_P, E'_R)`, between casts: GM2 on
the right (`stbs_blockInterchange_comp_right_inv`) splits the compound cell, and the interchanger of `E'_R` with `U ⊗ f'_S`
cancels against `tensorIdCompLeft`'s. -/
theorem stbs_lowB_join :
    CastConj ((stbs_lowB_XW dR dS dP M N Q ≫ braid (dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S)) (dR.dual ⊗ R)) ◁
        ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ dS.blockClose P) dP.ev).hom ▷ lunit (unitObj B)) ≫
      eqToHom (by simp only [Category.assoc]) ≫
      stbs_lowB_XW dR dS dP M N Q ◁ ((braidNat ((𝟙 dP.dual ⊗ₘ dS.blockClose P) ≫ dP.ev) dR.ev).inv ▷ lunit (unitObj B)))
      (stbs_lowB_XA dR dS dP M N Q ◁ ((braidNat dP.ev dR.ev).inv ▷ lunit (unitObj B))) := by
  have hA := stbs_lowB_ctxA dR dS dP M N Q
  have hWA := stbs_lowB_XWA dR dS dP M N Q
  have htr : ((𝟙 dP.dual ⊗ₘ dS.blockClose P) ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫ (dP.ev ⊗ₘ dR.ev) =
      ((𝟙 dP.dual ⊗ₘ dS.blockClose P) ≫ dP.ev) ⊗ₘ dR.ev :=
    (isCast_tensorIdCompRight dR.ev (𝟙 dP.dual ⊗ₘ dS.blockClose P) dP.ev).choose
  rw [tensorIdCompLeft_hom_eq, stbs_braidNat_inv_eq, stbs_braidNat_inv_eq, stbs_blockInterchange_comp_right_inv]
  simp only [(isCast_tensorLeftComp _ _ _).eq_eqToHom, (isCast_tensorLeftComp _ _ _).inv.eq_eqToHom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, stbs_nest,
    whisker_assoc, stbs_wr_assoc, stbs_wl_ctx_assoc, ShadowSide.pair]
  simp only [stbs_cancel]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Category.assoc] at hA ⊢; rw [reassoc_of% hA]
  · rw [← htr]; simp only [Category.assoc] at hWA ⊢; rw [reassoc_of% hWA]
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    refine stbs_one _ ?_ rfl _ _ _ _
    simp only [Category.assoc] at hA ⊢; exact hA.symm

/-- The T-side context of (ii_B) below `L_I`. -/
abbrev stbs_lowB_XT : unitObj B ⊗ unitObj B ⟶ (dR.dual ⊗ R) ⊗ (dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S)) :=
  (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dS.coev ⊗ₘ (dR.coev ⊗ₘ dP.coev)) ≫
    (assocInv (S ⊗ dS.dual) (R ⊗ dR.dual) (P ⊗ dP.dual) ≫
      ((((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) ≫ braid ((P ⊗ dS.dual) ⊗ (S ⊗ dR.dual)) (R ⊗ dP.dual)) ≫
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ≫
    assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
    cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual

/-- The context of the intrinsic swap's E-level cell in (ii_B) below `L_I`. -/
abbrev stbs_lowB_X3 : unitObj B ⊗ unitObj B ⟶ (dP.dual ⊗ P) ⊗ ((dS.dual ⊗ S) ⊗ (dR.dual ⊗ R)) :=
  (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dS.coev ⊗ₘ (dR.coev ⊗ₘ dP.coev)) ≫
    ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual))) ≫ cyclicShiftThree P dP.dual S dS.dual R dR.dual

/-- The T-side context is the W-side context followed by the E-level braid (Θ at `((P ⊗ S') ⊗ S, P'; R, R')`, QS.2). -/
theorem stbs_lowB_ctx :
    stbs_lowB_XT dR dS dP M N Q = stbs_lowB_XW dR dS dP M N Q ≫ braid (dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S)) (dR.dual ⊗ R) := by
  have hΘ := (isCast_cyclicShiftBraid R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual).choose
  have hb := BraidedMonoidalBicategoryHexStruct.braid_natural_id_snd (Y := R ⊗ dP.dual) (assocInv (P ⊗ dS.dual) S dR.dual)
  have ht := tensorHom_assoc_comp_assocInv dS.coev dR.coev dP.coev
  have hu := stbs_lowB_hu (B := B)
  simp only [stbs_lowB_XT, stbs_lowB_XW]
  generalize cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual = PR at hΘ ⊢
  generalize cyclicShift ((P ⊗ dS.dual) ⊗ S) dP.dual R dR.dual = PX at hΘ ⊢
  simp only [Category.assoc, reassoc_of% (assocInv_comp_assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)), reassoc_of% ht,
    reassoc_of% hu, ← reassoc_of% hb, hΘ]

/-- The intrinsic swap's E-level context is the W-side context followed by `rebr ⊗ U` and `a` (the first-strand form of the
three-fold cyclic shift). -/
theorem stbs_lowB_X3' :
    stbs_lowB_X3 dR dS dP M N Q = stbs_lowB_XW dR dS dP M N Q ≫
      ((stbs_rebr dP dS ⊗ₘ 𝟙 (dR.dual ⊗ R)) ≫ assoc (dP.dual ⊗ P) (dS.dual ⊗ S) (dR.dual ⊗ R)) := by
  have hc := (stbs_isCast_cyclicShiftThreeFirstIso P dP.dual S dS.dual R dR.dual).choose
  simp only [cyclicShiftThreeFirst] at hc
  have hu := stbs_lowB_hu (B := B)
  simp only [stbs_lowB_X3, stbs_lowB_XW, stbs_rebr]
  rw [← hc]
  generalize cyclicShift ((P ⊗ dS.dual) ⊗ S) dP.dual R dR.dual = PX
  simp only [Category.assoc, reassoc_of% (tensorHom_assoc_comp_assocInv dS.coev dR.coev dP.coev),
    reassoc_of% (tensorHom_assoc_comp_assocInv (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual)), reassoc_of% hu]

/-- The upper junction of (B): unit casts. -/
theorem stbs_trB_hUp : (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
      (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual =
    (assocInv (unitObj B) (unitObj B) (unitObj B) ≫
        (braid (unitObj B ⊗ unitObj B) (unitObj B) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev))) ≫
          assocInv (ShadowSide.lower.pair P dP.dual) (ShadowSide.lower.pair S dS.dual) (ShadowSide.lower.pair R dR.dual)) ≫
      assoc (ShadowSide.lower.pair P dP.dual) (ShadowSide.lower.pair S dS.dual) (ShadowSide.lower.pair R dR.dual) ≫
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
          (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual := by
  generalize cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual = PR
  simp only [ShadowSide.pair, Category.assoc, reassoc_of% (assocInv_comp_assoc (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual)),
    assocInv_eqToHom (unitObj B) (unitObj B) (unitObj B), braid_tensorObj_unit_fst, braid_unit_unit, Category.id_comp,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl]

/-- `h'` of (B): the box letter under `a•`. -/
theorem stbs_trB_h' : (assocInv (unitObj B) (unitObj B) (unitObj B) ≫
        (((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫
            braid (ShadowSide.lower.pair S dS.dual ⊗ ShadowSide.lower.pair R dR.dual) (ShadowSide.lower.pair P dP.dual)) ≫
          assocInv (ShadowSide.lower.pair P dP.dual) (ShadowSide.lower.pair S dS.dual) (ShadowSide.lower.pair R dR.dual)) ≫
      assoc (ShadowSide.lower.pair P dP.dual) (ShadowSide.lower.pair S dS.dual) (ShadowSide.lower.pair R dR.dual) ≫
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) =
    (dS.coev ⊗ₘ (dR.coev ⊗ₘ dP.coev)) ≫
      (assocInv (S ⊗ dS.dual) (R ⊗ dR.dual) (P ⊗ dP.dual) ≫
          (braid ((S ⊗ dS.dual) ⊗ (R ⊗ dR.dual)) (P ⊗ dP.dual) ≫
              ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) ≫
            assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ≫
        assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) := by
  simp only [ShadowSide.pair, Category.assoc, reassoc_of% (assocInv_comp_assoc (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual)),
    assocInv_comp_assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual), Category.comp_id,
    ← reassoc_of% (tensorHom_assoc_comp_assocInv dS.coev dR.coev dP.coev)]

/-- The junction of (B): the T-side route closed by `U ⊗ f'_S` is the `ω^{bot}`-side route with its E-level braid. -/
theorem stbs_lowB_junction :
    lunitInv (unitObj B) ≫ stbs_lowB_XT dR dS dP M N Q ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ dS.blockClose P)) ≫
        (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
      lunitInv (unitObj B) ≫ stbs_lowB_XA dR dS dP M N Q ≫ braid (dP.dual ⊗ P) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dP.ev) ≫
        lunit (unitObj B) := by
  rw [stbs_lowB_ctx]
  simp only [Category.assoc, reassoc_of% (stbs_lowB_ctxA dR dS dP M N Q)]
end ShadowDatum

end Cattrace
