import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1SigmaDictMirror
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1LowerA
import Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary.ThreeBlock
import Cattrace.Paper.ThreeBlockCyclicShiftCompatMirrorCasts
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Tensorator
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

-- TRIAL-6 PATCH (maintainer, 2026-11-13): under the in-place generalization set (coord/changes/weak_generalization.md)
-- the cast-kit proofs of this family elaborate through the weak-class projections and exceed the default heartbeats
-- (whnf / tactic-execution timeouts at 200000 in G1Compose, G1ComposeMirror, G1TransportTopMirror, G1TransportBotMirror).
-- Proof budget only; declaration-level `set_option … in` lines keep their own values; no statement changes.
set_option maxHeartbeats 4000000

/-!
# The upper transport of `Σ°^{top}`, the lower identity (G1, lem_shadow_three_block_swaps_compose_upper)

The E-level half of `σ°^{top}_1 ; ω°^{bot}_3 = ω°^{top}_1 ; T°^{top}_1` (node steps S2°, S4°, S6°), the mirror of the lower
hand's `G1LowerA` (its identity (ii) for `σ^{bot}_1 ; ω^{top}_2 = ω^{bot}_1 ; T^{bot}_1`): under the quasistrict ruling the Σ's of
the mirrored openings sit where the lower side's other opening has them (`tensorIdCompRight`, `compTensorLeftId`,
`blockUnitMerge` are casts, `tensorIdCompLeft`, `compTensorRightId`, `unitBlockMerge` are Σ's, on both sides), so the
upper `Σ°^{top}` transport is sorted by the lower's (A) cores and its local identities mirror the lower's (A) identities.
Here: the swap's cell (s4°) at `(E'_R, E'_P)` followed by `ω°^{bot}_3`'s `tensorIdCompLeft` at `(E'_R, f° ⊗ U)` is the
pseudonaturality cell of the braiding at the compound letter `(f° ⊗ U_{P'}) ⊙ E'_P` (`stbsm_lowT_join`); the closing
`closeOpenMirror dP dS` crosses that cell by `braidNat_natural_inv`; the compound cell at its target
`a ⊙ (U ⊗ a) ⊙ a• ⊙ (E'_S ⊗ E'_P) ⊙ R_I` splits into the E-level cell of `T°^{top}_1` between casts (`stbsm_lowT_split`).
`stbsm_lowerT_core` is the lower's `stbs_lowerA_core` with the right side's prefix its own (the mirrored necklace is
left-nested where `ω°^{bot}`'s words are right-nested).
-/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic
variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- **The generic lower assembly, right side with its own prefix and an opaque E-level swap atom.** The lower hand's
`stbs_lowerA_core` with (i) the right side's chain under `p₁ ⊙ q₂ ⊙ q₃` instead of `p₁ ⊙ p₂ ⊙ p₃ ⊙ p₄` — the two prefixes
agree as 1-cells through the words `Y`, `cST'` (`hctx`, `hcST`) — and (ii) the intrinsic swap's E-level cell `B8 : S₈ ⟶ T₈`
an arbitrary 2-cell in its context (the upper side's is the wrapped `(a ◁ (b ▷ a)) ▷ a•`), so `hD` reads
`CastConj (ir ◁ (B8 ▷ il)) K'`. The proof is the lower's. -/
theorem stbsm_lowerT_core {a x₀₁ x₀₂ x₀₃ x₀ x₁ x₂ y y' j z v v' w₆ j₃ q₀₂ q₀₃ : C}
    {p₁ : a ⟶ x₀₁} {p₂ : x₀₁ ⟶ x₀₂} {p₃ : x₀₂ ⟶ x₀₃} {p₄ : x₀₃ ⟶ x₀}
    {ia : x₀ ⟶ x₁} {ifr : x₁ ⟶ x₂} {P' : x₂ ⟶ y} {b' : y ⟶ y'} {ERS : y' ⟶ j} {ESR : y ⟶ j} {bJ : j ⟶ j} {l : j ⟶ z}
    (A3 : b' ≫ ERS ⟶ ESR ≫ bJ)
    {Pr : x₁ ⟶ v} {vf : v ⟶ y} {eSv eSV : v ⟶ j} (A8 : vf ≫ ESR ⟶ eSv) (A9 : eSv ⟶ eSV)
    {b'' : v ⟶ v'} {vEs VEs : v' ⟶ j} (K : b'' ≫ vEs ⟶ eSv ≫ bJ) (K' : b'' ≫ VEs ⟶ eSV ≫ bJ) (B5 : vEs ⟶ VEs)
    {q₂ : x₀₁ ⟶ q₀₂} {q₃ : q₀₂ ⟶ q₀₃} {Y : q₀₃ ⟶ v'} {cST' : q₀₃ ⟶ w₆} {ir : v ⟶ w₆}
    {S₈ T₈ : w₆ ⟶ j₃} (B8 : S₈ ⟶ T₈) {il : j₃ ⟶ j}
    {c₁ : (ifr ≫ P') ≫ ((ESR ≫ bJ) ≫ l) = Pr ≫ ((vf ≫ ESR) ≫ l)}
    (hC : CastConj ((ifr ≫ P') ◁ (A3 ▷ l) ≫ eqToHom c₁ ≫ Pr ◁ (A8 ▷ l)) (Pr ◁ (K ▷ l)))
    (hN : b'' ◁ B5 ≫ K' = K ≫ A9 ▷ bJ)
    (hD : CastConj (ir ◁ (B8 ▷ il)) K')
    (hbl : bJ ≫ l = l) (hctx : q₂ ≫ (q₃ ≫ Y) = p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ (Pr ≫ b'')))))
    (hcST : q₂ ≫ (q₃ ≫ cST') = p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ (Pr ≫ ir)))))
    {Φ : a ⟶ z}
    {k₁ : (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ (ifr ≫ P')))))) ≫ ((ESR ≫ bJ) ≫ l) =
      (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ Pr))))) ≫ ((vf ≫ ESR) ≫ l)}
    {k₂ : (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ Pr))))) ≫ (eSV ≫ l) = Φ}
    {j' : (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ (ifr ≫ P')))))) ≫ ((b' ≫ ERS) ≫ l) = (p₁ ≫ (q₂ ≫ (q₃ ≫ Y))) ≫ (vEs ≫ l)}
    {k₃ : (p₁ ≫ (q₂ ≫ (q₃ ≫ Y))) ≫ (VEs ≫ l) = (p₁ ≫ (q₂ ≫ (q₃ ≫ cST'))) ≫ (S₈ ≫ (il ≫ l))}
    {k₄ : (p₁ ≫ (q₂ ≫ (q₃ ≫ cST'))) ≫ (T₈ ≫ (il ≫ l)) = Φ} :
    (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ (ifr ≫ P')))))) ◁ (A3 ▷ l) ≫ eqToHom k₁ ≫
        (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ Pr))))) ◁ (A8 ▷ l) ≫ (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ Pr))))) ◁ (A9 ▷ l) ≫
        eqToHom k₂ =
      eqToHom j' ≫ (p₁ ≫ (q₂ ≫ (q₃ ≫ Y))) ◁ (B5 ▷ l) ≫ eqToHom k₃ ≫
        (p₁ ≫ (q₂ ≫ (q₃ ≫ cST'))) ◁ (B8 ▷ (il ≫ l)) ≫ eqToHom k₄ := by
  have e₁ : p₁ ≫ (q₂ ≫ (q₃ ≫ Y)) = p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ (Pr ≫ b''))))) := by rw [hctx]
  have e₂ : p₁ ≫ (q₂ ≫ (q₃ ≫ cST')) = p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ (Pr ≫ ir))))) := by rw [hcST]
  rw [stbs_wl_congr e₁ (B5 ▷ l), stbs_wl_congr e₂ (B8 ▷ (il ≫ l))]
  obtain ⟨p, q, hD⟩ := hD
  obtain ⟨c₂, c₃, hC⟩ := hC
  have h₁ := congrArg (fun θ => p₁ ◁ (p₂ ◁ (p₃ ◁ (p₄ ◁ (ia ◁ θ))))) hC
  have h₂ := congrArg (fun θ => p₁ ◁ (p₂ ◁ (p₃ ◁ (p₄ ◁ (ia ◁ (Pr ◁ (θ ▷ l))))))) hN
  have h₃ := congrArg (fun θ => p₁ ◁ (p₂ ◁ (p₃ ◁ (p₄ ◁ (ia ◁ (Pr ◁ (θ ▷ l))))))) hD
  simp only [whiskerLeft_comp, whiskerLeft_eqToHom, comp_whiskerRight, eqToHom_whiskerRight, stbs_nest, whisker_assoc,
    stbs_wr_assoc, stbs_wr_congr A9 hbl, stbs_wr_ctx_assoc, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at h₁ h₂ h₃ ⊢
  -- orient the three facts as rewrite rules on the left side's atoms, without casts at their ends
  rw [eq_comm, eqToHom_comp_iff] at h₁
  simp only [← Category.assoc] at h₁
  rw [comp_eqToHom_iff] at h₁
  simp only [Category.assoc, eqToHom_trans] at h₁
  rw [eqToHom_comp_iff] at h₂
  simp only [eqToHom_trans_assoc] at h₂
  rw [eq_comm, eqToHom_comp_iff] at h₂
  simp only [← Category.assoc] at h₂
  rw [comp_eqToHom_iff] at h₂
  simp only [Category.assoc, eqToHom_trans] at h₂
  rw [eqToHom_comp_iff] at h₃
  simp only [← Category.assoc] at h₃
  rw [comp_eqToHom_iff] at h₃
  simp only [Category.assoc, eqToHom_trans] at h₃
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

end Generic

namespace ShadowDatum

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
open MonoidalBicategory BraidedMonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
variable {R S P : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)

/-- The rebracketing letter of `closeOpenMirror dP dS`: `a_{S,S'⊗P,P'} ⊙ (U_S ⊗ a_{S',P,P'}) ⊙ a•_{S,S',P⊗P'}`. Mirror of
`stbs_rebr`. -/
abbrev stbsm_rebr : (S ⊗ (dS.dual ⊗ P)) ⊗ dP.dual ⟶ (S ⊗ dS.dual) ⊗ (P ⊗ dP.dual) :=
  assoc S (dS.dual ⊗ P) dP.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫ assocInv S dS.dual (P ⊗ dP.dual)

/-- The unit braid absorbed by `R_I` (G2's `braidUnitRunitIso`; `b_{I,I} = U`). Mirror of `stbs_bl`. -/
theorem stbsm_br : braid (unitObj B) (unitObj B) ≫ runit (unitObj B) = runit (unitObj B) := by
  rw [braid_unit_unit, Bicategory.Strict.id_comp]

/-- `U_I ⊗ R_I = a•_{I,I,I} ⊙ (R_I ⊗ U_I)` (all casts). Mirror of `stbs_li`. -/
theorem stbsm_ri :
    𝟙 (unitObj B) ⊗ₘ runit (unitObj B) =
      assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) := by
  simp only [runit_eqToHom, assocInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, eqToHom_trans]


/-- Σ at the cast letter `U ⊗ a` (first slot) is a cast. -/
theorem stbsm_isCast_blockInterchange_idTensorAssoc_fst (W X Y Z : B) {U U' : B} (g : U ⟶ U') :
    IsCastIso (blockInterchange (𝟙 W ⊗ₘ assoc X Y Z) g) := by
  rw [id_tensorHom_assoc_eqToHom]; exact isCast_blockInterchange_eqToHom_fst _ g

/-- Σ with the cast letter `U ⊗ a` on the right is a cast. -/
theorem stbsm_isCast_blockInterchange_idTensorAssoc_snd {U U' : B} (f : U ⟶ U') (W X Y Z : B) :
    IsCastIso (blockInterchange f (𝟙 W ⊗ₘ assoc X Y Z)) := by
  rw [id_tensorHom_assoc_eqToHom]; exact isCast_blockInterchange_eqToHom_snd f _

/-- The cast between the swap's (s4°) and `ω°^{bot}_3`'s `tensorIdCompLeft` (the strand shift of `f°` and the unit braid).
Mirror of `stbs_lowA_k₁`. -/
theorem stbsm_lowT_k₁ :
    ((𝟙 (dP.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ≫ cyclicShiftMirror P dP.dual R dR.dual) ≫
        (((dR.ev ⊗ₘ dP.ev) ≫ braid (unitObj B) (unitObj B)) ≫ runit (unitObj B)) =
      cyclicShiftMirror (S ⊗ (dS.dual ⊗ P)) dP.dual R dR.dual ≫
        (((𝟙 (R ⊗ dR.dual) ⊗ₘ (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual)) ≫ (dR.ev ⊗ₘ dP.ev)) ≫ runit (unitObj B)) := by
  have hss := (isCast_strandShiftFirstMirror P dP.dual R dR.dual (S ⊗ (dS.dual ⊗ P)) (blockCloseMirror dS P)).choose
  rw [hss]
  generalize cyclicShiftMirror (S ⊗ (dS.dual ⊗ P)) dP.dual R dR.dual = Pr
  simp only [Category.assoc, stbsm_br]

/-- **The join (S2° for the swap's (s4°)).** The swap's cell at `(E'_R, E'_P)` followed by `ω°^{bot}`'s `tensorIdCompLeft` at
`(E'_R, f° ⊗ U_{P'})` (after the strand shift) is the pseudonaturality cell of the braiding at `E'_R` and the compound
letter `(f° ⊗ U_{P'}) ⊙ E'_P`, between casts: GM2 (`stbs_blockInterchange_comp_left_inv`) and the braid slide (F') of the
interchanger of `E'_R` with `f° ⊗ U`. Mirror of `stbs_lowA_join`. -/
theorem stbsm_lowT_join
    (k₁ : ((𝟙 (dP.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ≫ cyclicShiftMirror P dP.dual R dR.dual) ≫
        (((dR.ev ⊗ₘ dP.ev) ≫ braid (unitObj B) (unitObj B)) ≫ runit (unitObj B)) =
      cyclicShiftMirror (S ⊗ (dS.dual ⊗ P)) dP.dual R dR.dual ≫
        (((𝟙 (R ⊗ dR.dual) ⊗ₘ (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual)) ≫ (dR.ev ⊗ₘ dP.ev)) ≫ runit (unitObj B))) :
    CastConj
      (((𝟙 (dP.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ≫ cyclicShiftMirror P dP.dual R dR.dual) ◁
          ((braidNat dR.ev dP.ev).inv ▷ runit (unitObj B)) ≫ eqToHom k₁ ≫
        cyclicShiftMirror (S ⊗ (dS.dual ⊗ P)) dP.dual R dR.dual ◁
          ((tensorIdCompLeft dR.ev (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) dP.ev).hom ▷ runit (unitObj B)))
      (cyclicShiftMirror (S ⊗ (dS.dual ⊗ P)) dP.dual R dR.dual ◁
        ((braidNat dR.ev ((blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) ≫ dP.ev)).inv ▷ runit (unitObj B))) := by
  have hss := (isCast_strandShiftFirstMirror P dP.dual R dR.dual (S ⊗ (dS.dual ⊗ P)) (blockCloseMirror dS P)).choose
  have hbu := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := R ⊗ dR.dual)
    (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual)
  have hbe := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := unitObj B) dP.ev
  have hbl := (isCast_braidUnitRunitIso (B := B)).choose
  rw [stbs_braidNat_inv_eq, stbs_braidNat_inv_eq, tensorIdCompLeft_hom_eq, stbs_blockInterchange_comp_left_inv,
    blockInterchange_eq_interchanger_symm (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) dR.ev, Iso.symm_inv]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [stbs_braid_whiskerLeft_interchanger_whiskerRight]
  simp only [← blockInterchange_hom_eq_interchanger_inv, (isCast_tensorRightComp _ _ _).eq_eqToHom,
    (isCast_tensorRightComp _ _ _).inv.eq_eqToHom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, stbs_nest, whisker_assoc, stbs_wr_assoc, ShadowSide.pair]
  simp only [ShadowSide.pair] at hss hbu hbe
  have htr := (isCast_tensorIdCompRight dR.ev (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) dP.ev).choose
  refine ⟨?_, ?_, ?_⟩
  · simp only [Category.assoc, hss, reassoc_of% hbu, reassoc_of% htr]
  · simp only [Category.assoc, hbl]
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    exact stbs_two _ _ (by rw [hss]; simp only [Category.assoc, hbu]) rfl (by rw [← hbe]; simp only [Category.assoc, hbl]) _ _ _ _ _ _

/-- **The split (S6° for `T°^{top}_1`).** The pseudonaturality cell of the braiding at `E'_R` and the target of
`closeOpenMirror dP dS` is the cell at `(E'_R, E'_S ⊗ E'_P)` under `U ⊗ rebr°`, whiskered by `R_I ⊗ U`, between casts: GM2
four times, the interchangers at the cast letters `a`, `U ⊗ a`, `a•`, `R_I` are casts. Mirror of `stbs_lowA_split`. -/
theorem stbsm_lowT_split :
    CastConj ((𝟙 (R ⊗ dR.dual) ⊗ₘ stbsm_rebr dS dP) ◁
        ((braidNat dR.ev (dS.ev ⊗ₘ dP.ev)).inv ▷ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B))))
      (braidNat dR.ev (assoc S (dS.dual ⊗ P) dP.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫
        assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv := by
  have hr : stbsm_rebr dS dP = eqToHom (by simp only [tensorObj_assoc]) := by
    simp only [stbsm_rebr, assocInv_eqToHom, assoc_eqToHom, id_tensorHom_eqToHom, eqToHom_trans]
  have hbr := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := R ⊗ dR.dual) (stbsm_rebr dS dP)
  have hbr' : braid (R ⊗ dR.dual) ((S ⊗ (dS.dual ⊗ P)) ⊗ dP.dual) ≫
      ((assoc S (dS.dual ⊗ P) dP.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫
        (((𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫
          (assocInv S dS.dual (P ⊗ dP.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)))) =
      (𝟙 (R ⊗ dR.dual) ⊗ₘ stbsm_rebr dS dP) ≫ braid (R ⊗ dR.dual) ((S ⊗ dS.dual) ⊗ (P ⊗ dP.dual)) := by
    rw [hbr, stbsm_rebr, comp_tensorHom_id, comp_tensorHom_id]
  have hL := (isCast_blockInterchange_runit_fst (unitObj B) dR.ev).choose
  have hbL := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := unitObj B) (runit (unitObj B))
  rw [stbs_braidNat_inv_eq, stbs_braidNat_inv_eq, stbs_blockInterchange_comp_left_inv, stbs_blockInterchange_comp_left_inv,
    stbs_blockInterchange_comp_left_inv, stbs_blockInterchange_comp_left_inv]
  simp only [(Cattrace.isCast_blockInterchange_assoc_fst _ _ _ _).inv.eq_eqToHom,
    (stbsm_isCast_blockInterchange_idTensorAssoc_fst _ _ _ _ _).inv.eq_eqToHom,
    (Cattrace.isCast_blockInterchange_assocInv_fst _ _ _ _).inv.eq_eqToHom,
    (isCast_blockInterchange_runit_fst _ _).inv.eq_eqToHom,
    (isCast_tensorRightComp _ _ _).eq_eqToHom, (isCast_tensorRightComp _ _ _).inv.eq_eqToHom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, stbs_nest,
    whisker_assoc, ShadowSide.pair]
  refine ⟨?_, ?_, ?_⟩
  · rw [tensorHom_eq_comp (assoc S (dS.dual ⊗ P) dP.dual ≫ _) dR.ev, comp_tensorHom_id (assoc S (dS.dual ⊗ P) dP.dual),
      comp_tensorHom_id (𝟙 S ⊗ₘ assoc dS.dual P dP.dual), comp_tensorHom_id (assocInv S dS.dual (P ⊗ dP.dual)),
      comp_tensorHom_id (dS.ev ⊗ₘ dP.ev), tensorHom_eq_comp (dS.ev ⊗ₘ dP.ev) dR.ev]
    simp only [Category.assoc, reassoc_of% hbr', hL, ShadowSide.pair]
  · have e₁ := (Cattrace.isCast_blockInterchange_assoc_snd dR.ev S (dS.dual ⊗ P) dP.dual).choose
    have e₂ := (stbsm_isCast_blockInterchange_idTensorAssoc_snd dR.ev S dS.dual P dP.dual).choose
    have e₃ := (Cattrace.isCast_blockInterchange_assocInv_snd dR.ev S dS.dual (P ⊗ dP.dual)).choose
    rw [tensorHom_eq_comp dR.ev (assoc S (dS.dual ⊗ P) dP.dual ≫ _), tensorHom_eq_comp dR.ev (dS.ev ⊗ₘ dP.ev)]
    simp only [id_tensorHom_comp, stbsm_rebr, Category.assoc, hbL, reassoc_of% e₁, reassoc_of% e₂,
      reassoc_of% e₃, ShadowSide.pair]
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    exact stbs_one _ hbr' rfl _ _ _ _


/-- The split in the shape the core's `hD` takes: under the rebracketing letter `ir = (U ⊗ rebr°) ⊙ a•` and with the
E-level cell of `T°^{top}_1` in its erased wrapping `((a ◁ (b ▷ a)) ▷ a•) ▷ (R_I ⊗ U)` (`stbsm_tgtNat_inv_eq`). -/
theorem stbsm_lowT_hD :
    CastConj (((𝟙 (R ⊗ dR.dual) ⊗ₘ stbsm_rebr dS dP) ≫ assocInv (R ⊗ dR.dual) (S ⊗ dS.dual) (P ⊗ dP.dual)) ◁
        ((((assoc (R ⊗ dR.dual) (S ⊗ dS.dual) (P ⊗ dP.dual) ◁
              ((braidNat dR.ev (dS.ev ⊗ₘ dP.ev)).inv ▷ assoc (unitObj B) (unitObj B) (unitObj B))) ▷
            assocInv (unitObj B) (unitObj B) (unitObj B)) ▷ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)))))
      (braidNat dR.ev (assoc S (dS.dual ⊗ P) dP.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫
        assocInv S dS.dual (P ⊗ dP.dual) ≫ (dS.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))).inv := by
  have e₁ : ((𝟙 (R ⊗ dR.dual) ⊗ₘ stbsm_rebr dS dP) ≫ assocInv (R ⊗ dR.dual) (S ⊗ dS.dual) (P ⊗ dP.dual)) ≫
      assoc (R ⊗ dR.dual) (S ⊗ dS.dual) (P ⊗ dP.dual) = 𝟙 (R ⊗ dR.dual) ⊗ₘ stbsm_rebr dS dP := by
    rw [Category.assoc, assocInv_comp_assoc, Category.comp_id]
  have e₂ : (assoc (unitObj B) (unitObj B) (unitObj B) ≫ assocInv (unitObj B) (unitObj B) (unitObj B)) ≫
      (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) = runit (unitObj B) ⊗ₘ 𝟙 (unitObj B) := by
    rw [assoc_comp_assocInv, Category.id_comp]
  have hc := reassoc_of% (assocInv_comp_assoc (R ⊗ dR.dual) (S ⊗ dS.dual) (P ⊗ dP.dual))
  have hu := reassoc_of% (assoc_comp_assocInv (unitObj B) (unitObj B) (unitObj B))
  refine (stbsm_lowT_split dR dS dP).trans ⟨?p, ?q, ?e⟩
  case p => simp only [Category.assoc, hc, hu]
  case q => simp only [Category.assoc, hc, hu]
  case e =>
    simp only [whisker_assoc, stbs_wr_assoc, stbs_nest, whiskerLeft_comp, whiskerLeft_eqToHom, comp_whiskerRight,
      eqToHom_whiskerRight, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans]
    rw [stbs_wl_congr e₁, stbs_wr_congr _ e₂]
    simp only [whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]

private theorem stbsm_isCast_cyclicShiftThreeMirrorFirstIso (X X' Y Y' Z Z' : B) :
    IsCastIso (cyclicShiftThreeMirrorFirstIso X X' Y Y' Z Z') := by
  unfold cyclicShiftThreeMirrorFirstIso; kit_closure

/-- The two prefixes of the unit letters and the coevaluations agree (all casts and the naturality of the cast `a`). -/
theorem stbsm_lowT_pre :
    (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev) ≫
        assoc (dP.dual ⊗ P) (dR.dual ⊗ R) (dS.dual ⊗ S) =
      (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) := by
  rw [tensorHom_assoc_comp_assoc, ← Category.assoc]
  congr 1
  simp only [runitInv_eqToHom, assoc_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, eqToHom_trans]

variable (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- Θ^{mir} at the compound block: the braid-shift word of `ω°^{top}_1 ; T°^{top}_1` after the boxes (the three-block braid,
`a`, `a•`, the cast letter `E = a ⊗ U` and the shift at the opened strand) is `U ⊗ a` followed by `ω°^{bot}_3`'s shift
`P^{mir}` at the opened strand and the braid `b_{R⊗R', (S⊗(S'⊗P))⊗P'}`, with the prefixes of the two sides. Mirror of
`stbs_lowA_ctx`. -/
theorem stbsm_lowT_ctx :
    (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev) ≫
      (((assoc (dP.dual ⊗ P) (dR.dual ⊗ R) (dS.dual ⊗ S) ≫
            ((((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫
                braid (dP.dual ⊗ R) ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ P))) ≫
              assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R))) ≫
          assocInv (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ≫
        ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual))) =
    (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ ((dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) ≫
      (((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫
        ((𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫
          (cyclicShiftMirror (S ⊗ (dS.dual ⊗ P)) dP.dual R dR.dual ≫
            braid (R ⊗ dR.dual) ((S ⊗ (dS.dual ⊗ P)) ⊗ dP.dual))))) := by
  have hb := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := dP.dual ⊗ R) (assoc dR.dual S (dS.dual ⊗ P))
  have hΘ := (isCast_cyclicShiftMirrorBraid R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual).choose
  have hpre := stbsm_lowT_pre dR dS dP
  generalize cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual = Pb at hΘ ⊢
  generalize cyclicShiftMirror (S ⊗ (dS.dual ⊗ P)) dP.dual R dR.dual = Pr at hΘ ⊢
  simp only [Category.assoc, reassoc_of% (assoc_comp_assocInv (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R))] at hpre ⊢
  rw [← reassoc_of% hb, hΘ, reassoc_of% hpre]

/-- The right side's `[3]`-shift word is the left side's shift at the opened strand followed by the rebracketing letter
`ir = (U ⊗ rebr°) ⊙ a•` (the first-block form of the three-block shift, G2's `cyclicShiftThreeMirrorFirstIso`, a cast),
with the prefixes of the two sides. -/
theorem stbsm_lowT_cST :
    (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev) ≫
      ((((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫
        cyclicShiftThreeMirror P dP.dual S dS.dual R dR.dual)) =
    (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ ((dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) ≫
      (((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫
        ((𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫
          (cyclicShiftMirror (S ⊗ (dS.dual ⊗ P)) dP.dual R dR.dual ≫
            ((𝟙 (R ⊗ dR.dual) ⊗ₘ stbsm_rebr dS dP) ≫ assocInv (R ⊗ dR.dual) (S ⊗ dS.dual) (P ⊗ dP.dual)))))) := by
  have hF := (stbsm_isCast_cyclicShiftThreeMirrorFirstIso P dP.dual S dS.dual R dR.dual).choose
  have hpre := stbsm_lowT_pre dR dS dP
  have hbx := tensorHom_assoc_comp_assoc (𝟙 dP.dual ⊗ₘ Q) (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)
  rw [show cyclicShiftThreeMirror P dP.dual S dS.dual R dR.dual =
      assoc (dP.dual ⊗ R) (dR.dual ⊗ S) (dS.dual ⊗ P) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫
        cyclicShiftMirror (S ⊗ (dS.dual ⊗ P)) dP.dual R dR.dual ≫
        (𝟙 (R ⊗ dR.dual) ⊗ₘ (assoc S (dS.dual ⊗ P) dP.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫
          assocInv S dS.dual (P ⊗ dP.dual))) ≫ assocInv (R ⊗ dR.dual) (S ⊗ dS.dual) (P ⊗ dP.dual) from hF.symm]
  generalize cyclicShiftMirror (S ⊗ (dS.dual ⊗ P)) dP.dual R dR.dual = Pr
  simp only [stbsm_rebr, Category.assoc] at hpre ⊢
  rw [reassoc_of% hbx, reassoc_of% hpre]

end ShadowDatum

end Cattrace
