import Cattrace.Paper.ThreeBlockOpeningsS7M.Frames
import Cattrace.Paper.ThreeBlockOpeningsS7.Exchanges

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7M.MovesL`: the LEFT moves of the (O°) S7° sorting (G1 hand G)

PLAN_MIRROR.md §6.1 (composite route): the LEFT word after phase A is `L1 L2 L3 L4 L5 L6 L7` with `L1 = Σ_{𝟙R'⊗F, C'_P}.hom`, `L3 = Σ_{𝟙R'⊗F, C'_P}.inv`
(under `(C'_R ⊗ U_I) ◁`) and `L2 = f` between them. (1) `s7m_unshift_L3`: `L3`'s right frame unshifted (`s7m_core_shift`); (2) `s7m_exch_L2_L3`:
`f` passes `L3` whole (`CastWord₂.s7_exchange_under`; the common spelling is `L2`'s, by `s7m_frame_L2pre` and `s7m_frame_L3tail`); (3)
`s7m_cancel_L1_L3`: `L1 ≫ cast ≫ L3′ = cast` (`CastWord₂.isCast_of_inv` in the common frame `R•_I ⊙ (C'_R ⊗ U_I) ◁ (− ▷ h)`, by `s7m_frame_L1pre`,
`s7m_frame_L1tail`). The equations are in OQ6 form (PLAN.md §10) with a continuation `k` (`reassoc`), the inner cast a hypothesis and the outer casts the
`_src`/`_tgt` word equations (cast normal form), so that one `simp only` applies them in the assembly. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory
section Left
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `L3` (phase-A letter) with its right frame unshifted. -/
theorem s7m_unshift_L3 :
    CastWord₁
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ 𝟙 (unitObj B)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) dP.coev).inv ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ 𝟙 (unitObj B)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) dP.coev).inv ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))) :=
  ((CastWord₁.whiskerRight_congr _ (by rw [s7m_core_shift])).whiskerLeft _).whiskerLeft _

/-- **E (f, L3).** `L2 = f` then the unshifted `L3` is `L3′` (on `L2`'s source tail) then `L2′` (after `L3`'s target). -/
theorem s7m_exch_L2_L3 {W₀ W₁ : unitObj B ⟶ unitObj B} {ω : W₀ ⟶ W₁}
    (hw : CastWord₂ ω
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dP.coev) ◁ (((𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ 𝟙 (unitObj B)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) dP.coev).inv ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))) :
    CastWord₂ ω
      (runitInv (unitObj B) ◁ (((dR.coev ⊗ₘ 𝟙 (unitObj B)) ◁ (interchanger (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) dP.coev).inv) ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      (runitInv (unitObj B) ◁ (((dR.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (((𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev))) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))) := by
  refine CastWord₂.s7_exchange_under _ ((hw.congr_left ?_).congr_right ?_)
  · exact ((CastWord₁.comp_whiskerLeft' _ _ _).trans
      (CastWord₁.whiskerLeft_congr (s7m_frame_L2pre dR dS dP M N) _)).whiskerLeft _
  · exact ((CastWord₁.whiskerLeft_whiskerRight' _ _ _).trans
      (CastWord₁.whiskerRight_congr _ (by rw [s7m_frame_L3tail]; simp only [Category.assoc]))).whiskerLeft _

/-- The source words of **E (f, L3)**: `f` (in `L2`'s frame) and `L3′` start at the same 1-cell (`C'_R ⊗ C'_P` unmerged; cast normal form). -/
theorem s7m_exch_L2_L3_src :
    runitInv (unitObj B) ≫ ((dR.coev ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) =
      runitInv (unitObj B) ≫ (((dR.coev ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)))) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) := by
  rw [tensorHom_eq_comp dR.coev dP.coev]
  simp only [ShadowDatum.T, ShadowSide.triangleOneCell, MonoidalBicategory.triangleOneCellDual, ShadowSide.pair, 
    tensorHom_assoc, s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom, id_tensorHom_id, id_tensorHom_comp, comp_tensorHom_id,
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- The target words of **E (f, L3)**: `f` after `L3` and the unshifted `L3` end at the same 1-cell (cast normal form). -/
theorem s7m_exch_L2_L3_tgt :
    runitInv (unitObj B) ≫ (((dR.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (((𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev))) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ ((𝟙 (dR.dual ⊗ (P ⊗ dP.dual)) ⊗ₘ Q) ≫ ((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 R)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) =
      runitInv (unitObj B) ≫ ((dR.coev ⊗ₘ 𝟙 (unitObj B)) ≫ ((((𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)) ≫ ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))) := by
  simp only [ShadowDatum.T, ShadowSide.triangleOneCell, MonoidalBicategory.triangleOneCellDual, ShadowSide.pair, ShadowDatum.blockCloseMirror,
    tensorHom_assoc, s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom_comp, comp_tensorHom_id,
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **E (f, L3) as an equation** (OQ6, `reassoc` form for `simp only`): `h` the cast between `L2` and the unshifted `L3`; the outer casts are
`s7m_exch_L2_L3_src`/`_tgt`. -/
theorem s7m_exch_L2_L3_eq (h : _ = _) {Z : unitObj B ⟶ unitObj B} (k : _ ⟶ Z) :
    (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dP.coev) ◁ (((𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))))) ≫ eqToHom h ≫ (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ 𝟙 (unitObj B)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) dP.coev).inv ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))) ≫ k =
      eqToHom (s7m_exch_L2_L3_src dR dS dP M N Q) ≫ (runitInv (unitObj B) ◁ (((dR.coev ⊗ₘ 𝟙 (unitObj B)) ◁ (interchanger (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) dP.coev).inv) ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ≫ (runitInv (unitObj B) ◁ (((dR.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (((𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev))) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))) ≫ eqToHom (s7m_exch_L2_L3_tgt dR dS dP M N Q) ≫ k := by
  obtain ⟨p', q', r', e⟩ := s7m_exch_L2_L3 dR dS dP M N Q (CastWord₂.s7_of_cast _ _ h)
  have e' := congrArg (fun z => z ≫ k) e
  simp only [Category.assoc, eqToHom_refl, Category.id_comp] at e'
  exact e'

/-- The outer words of the **cancellation L1 · L3′**: `L1` starts where `L3′` ends (cast normal form). -/
theorem s7m_cancel_L1_L3_src :
    dR.coev ≫ ((𝟙 dR.dual ⊗ₘ runitInv R) ≫ (assocInv dR.dual R (unitObj B) ≫ ((((𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev)))) =
      runitInv (unitObj B) ≫ (((dR.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (((𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev))) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) := by
  simp only [ShadowDatum.T, ShadowSide.triangleOneCell, MonoidalBicategory.triangleOneCellDual, ShadowSide.pair, 
    tensorHom_assoc, s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom, id_tensorHom_comp, comp_tensorHom_id,
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **Cancellation L1 · L3′** (the mirror of PLAN.md §5.3), `reassoc` form: `L1 ≫ cast ≫ L3′ ≫ k = cast ≫ k`. -/
theorem s7m_cancel_L1_L3_eq (h : _ = _) {Z : unitObj B ⟶ unitObj B} (k : _ ⟶ Z) :
    (dR.coev ◁ ((𝟙 dR.dual ⊗ₘ runitInv R) ◁ (assocInv dR.dual R (unitObj B) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) dP.coev).hom ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))) ≫ eqToHom h ≫ (runitInv (unitObj B) ◁ (((dR.coev ⊗ₘ 𝟙 (unitObj B)) ◁ (interchanger (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) dP.coev).inv) ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ≫ k = eqToHom (s7m_cancel_L1_L3_src dR dS dP M N Q) ≫ k := by
  have hp : (dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R)) ≫ assocInv dR.dual R (unitObj B) = runitInv (unitObj B) ≫ (dR.coev ⊗ₘ 𝟙 (unitObj B)) := by
    rw [Category.assoc]; exact s7m_frame_L1pre dR
  have ht : assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev = assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) := by
    rw [s7m_frame_L1tail]; simp only [Category.assoc]
  have h1 : CastWord₁ (dR.coev ◁ ((𝟙 dR.dual ⊗ₘ runitInv R) ◁ (assocInv dR.dual R (unitObj B) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) dP.coev).hom ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))) ((runitInv (unitObj B) ≫ (dR.coev ⊗ₘ 𝟙 (unitObj B))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) dP.coev).hom ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) :=
    (((CastWord₁.comp_whiskerLeft' _ _ _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).trans
      (CastWord₁.whiskerLeft_congr hp _)).trans ((CastWord₁.whiskerRight_congr _ ht).whiskerLeft _)
  have h3 : CastWord₁ (runitInv (unitObj B) ◁ (((dR.coev ⊗ₘ 𝟙 (unitObj B)) ◁ (interchanger (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) dP.coev).inv) ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ((runitInv (unitObj B) ≫ (dR.coev ⊗ₘ 𝟙 (unitObj B))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) dP.coev).inv ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) :=
    ((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)
  have hc : IsCast ((dR.coev ◁ ((𝟙 dR.dual ⊗ₘ runitInv R) ◁ (assocInv dR.dual R (unitObj B) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) dP.coev).hom ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev))))) ≫ eqToHom h ≫ (runitInv (unitObj B) ◁ (((dR.coev ⊗ₘ 𝟙 (unitObj B)) ◁ (interchanger (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) dP.coev).inv) ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) :=
    CastWord₂.isCast_of_inv (e := whiskerLeftIso (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ 𝟙 (unitObj B))) (whiskerRightIso (interchanger (𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) dP.coev) (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      (by simpa only [whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv] using
        ((CastWord₂.s7_of_cast _ _ h).congr_left h1).congr_right h3)
  obtain ⟨p, e⟩ := hc
  have e' := congrArg (fun z => z ≫ k) e
  simp only [Category.assoc] at e'
  exact e'

end Left
end ShadowDatum
end Cattrace
