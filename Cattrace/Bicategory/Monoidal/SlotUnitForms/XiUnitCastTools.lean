import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3

/-! # `XiUnitCastTools`: G2's generic unit-cast tools over G1's quasistrict kit

G2 tool module (owner: the erasenat hand; no node of its own). Everything here is a finite computation from the quasistrict fields of
`coord/changes/quasistrict.md` through `Cattrace.Bicategory.Monoidal.Quasistrict` (`IsCast`, `IsCastIso`, its closure and per-field
corollaries). Imported by `UnitStrandEraseCast` (`lem_rebr_erase_nat`), by the unit leaves A.3/A.4/A.6/A.8 (`XiUnitLeafCasts`) and by the (F) leaf.

* **1-cell casts.** `IsCastHom f := ∃ h : X = Y, f = eqToHom h` with its closure: `id`, `eqToHom`, `comp`, `tensorHom`, `lunit`, `runit`,
  `lunitInv`, `runitInv`, `braid`/`braidInv` at the unit ([U]).
* **Tensorators and pastings.** `isCast_mapComp_cubical_fst_eqToHom`/`_snd_eqToHom` (the cubical fields after `subst` of a cast 1-cell);
  `isCast_compNat`; `isCast_whiskerNatLeft`/`isCast_whiskerNatRight` — the whiskered naturality squares are casts when the whiskering 1-cell
  is a cast (their last tensorator is the Gray interchanger, a cast only at a cast 1-cell); `isCast_braidNat_of_cast` (QS.2 after `subst`);
  
* **T24** (`CAST_TOOLS_PROPOSAL.md` §1; agreed with G1 2026-10-30, struck from G1's wave 2): `isCast_braidUnitUIso`, `isCast_braidUnitZetaIso`,
  `isCast_braidUnitInvU`, `isCast_braidUnitInvZeta`. `u_X = L_{I⊗X} \\ Ψ_X` and `ζ_X = R_{X⊗I} \\ Ψ'_X`: the left cancellations
  (`QuasistrictCastsG3.xqs_isCast_leftCancelIso`) of G3's casts `xqs_isCast_braidUnitUPsiIso`/`ZetaPsiIso` along the cast counits of the unit
  equivalences; the inverse-unitor forms `u•`, `ζ•` (NecklaceMoves) by the kit's `isCast_varTgtFirst`/`isCast_varSrcLast`. The pieces
  (`χ`, `Φ`, `Ψ`, `leftCancelIso`) are G3's (`Cattrace.Bicategory.Monoidal.QuasistrictCastsG3`, md5 aa60b617, lands before this module).
* **Tactic.** `cast_closure`: `repeat'` over the closure lemmas and the cheap cast leaves of the kit and of this module. Strictness is
  activated per module by `attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid`, never globally. -/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace

section OneCell
variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- A 1-cell is a *cast*: `eqToHom` of an equality of 0-cells (in a strict 2-category). -/
def IsCastHom {X Y : C} (f : X ⟶ Y) : Prop := ∃ h : X = Y, f = eqToHom h

theorem IsCastHom.id (X : C) : IsCastHom (𝟙 X) := ⟨rfl, rfl⟩
theorem IsCastHom.eqToHom {X Y : C} (p : X = Y) : IsCastHom (eqToHom p) := ⟨p, rfl⟩
theorem IsCastHom.comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsCastHom f) (hg : IsCastHom g) :
    IsCastHom (f ≫ g) := by
  obtain ⟨p, rfl⟩ := hf; obtain ⟨q, rfl⟩ := hg; exact ⟨p.trans q, eqToHom_trans p q⟩

end OneCell

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

theorem IsCastHom.tensorHom {X X' Y Y' : B} {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : IsCastHom f) (hg : IsCastHom g) :
    IsCastHom (f ⊗ₘ g) := by
  obtain ⟨p, rfl⟩ := hf; obtain ⟨q, rfl⟩ := hg; subst p; subst q
  exact ⟨rfl, id_tensorHom_id X Y⟩

theorem IsCastHom.lunit (X : B) : IsCastHom (lunit X) := ⟨_, lunit_eqToHom X⟩
theorem IsCastHom.runit (X : B) : IsCastHom (runit X) := ⟨_, runit_eqToHom X⟩
theorem IsCastHom.lunitInv (X : B) : IsCastHom (lunitInv X) := ⟨_, lunitInv_eqToHom X⟩
theorem IsCastHom.runitInv (X : B) : IsCastHom (runitInv X) := ⟨_, runitInv_eqToHom X⟩

/-- `compNat` of two casts is a cast. -/
theorem isCast_compNat {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} {n₁ : x ≫ s₁ ≅ t₁ ≫ y₁} {n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y} (h₁ : IsCastIso n₁) (h₂ : IsCastIso n₂) :
    IsCastIso (compNat n₁ n₂) :=
  (IsCastIso.associator _ _ _).symm.trans ((h₁.whiskerRightIso _).trans ((IsCastIso.associator _ _ _).trans
    ((h₂.whiskerLeftIso _).trans (IsCastIso.associator _ _ _).symm)))

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

theorem IsCastHom.braid_unit_fst (X : B) : IsCastHom (braid (unitObj B) X) :=
  ⟨_, BraidedMonoidalBicategoryHexStruct.braid_unit_fst X⟩
theorem IsCastHom.braid_unit_snd (X : B) : IsCastHom (braid X (unitObj B)) :=
  ⟨_, BraidedMonoidalBicategoryHexStruct.braid_unit_snd X⟩
theorem IsCastHom.braidInv_unit_fst (X : B) : IsCastHom (braidInv (unitObj B) X) :=
  ⟨_, BraidedMonoidalBicategoryHexStruct.braidInv_unit_fst X⟩
theorem IsCastHom.braidInv_unit_snd (X : B) : IsCastHom (braidInv X (unitObj B)) :=
  ⟨_, BraidedMonoidalBicategoryHexStruct.braidInv_unit_snd X⟩

/-- `braidNat` at two cast 1-cells is a cast (QS.2 after `subst`). -/
theorem isCast_braidNat_of_cast {X X' Y Y' : B} {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : IsCastHom f) (hg : IsCastHom g) :
    IsCastIso (braidNat f g) := by
  obtain ⟨p, rfl⟩ := hf; obtain ⟨q, rfl⟩ := hg; subst p; subst q
  exact isCast_braidNat_id_id X Y

/-- The tensorator at `(g, g'), (c, f')` is a cast when the later map's left component `c` is a cast 1-cell (cubical after `subst`). -/
theorem isCast_mapComp_cubical_fst_eqToHom {X X' X'' Y Y' Y'' : B} (g : X ⟶ X') (g' : Y ⟶ Y') (p : X' = X'')
    (f' : Y' ⟶ Y'') : IsCastIso ((tensorFun B).mapComp (g ×ₘ g') (eqToHom p ×ₘ f')) := by
  subst p; exact isCast_tensor_mapComp_cubical_fst g g' f'

/-- The tensorator at `(g, c), (f, f')` is a cast when the earlier map's right component `c` is a cast 1-cell. -/
theorem isCast_mapComp_cubical_snd_eqToHom {X X' X'' Y Y' Y'' : B} (g : X ⟶ X') (q : Y = Y') (f : X' ⟶ X'')
    (f' : Y' ⟶ Y'') : IsCastIso ((tensorFun B).mapComp (g ×ₘ eqToHom q) (f ×ₘ f')) := by
  subst q; exact isCast_tensor_mapComp_cubical_snd g f f'

/-- `whiskerNatLeft f n` is a cast when the 1-cell `f` and the square `n` are (its last tensorator is the interchanger at `f`). -/
theorem isCast_whiskerNatLeft {A A' : B} {f : A ⟶ A'} (hf : IsCastHom f) {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'}
    {s : X ⟶ Y} {y : Y ⟶ Y'} {n : x ≫ s' ≅ s ≫ y} (hn : IsCastIso n) : IsCastIso (whiskerNatLeft f n) := by
  obtain ⟨p, rfl⟩ := hf
  exact (isCast_tensor_mapComp_cubical_fst _ _ _).symm.trans
    ((IsCastIso.tensor_map₂_prod ((IsCastIso.rightUnitor _).trans (IsCastIso.leftUnitor _).symm) hn).trans
      (isCast_mapComp_cubical_fst_eqToHom _ _ _ _))

/-- `whiskerNatRight n k` is a cast when the square `n` and the 1-cell `k` are. -/
theorem isCast_whiskerNatRight {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'} {n : x ≫ s' ≅ s ≫ y}
    (hn : IsCastIso n) {D D' : B} {k : D ⟶ D'} (hk : IsCastHom k) : IsCastIso (whiskerNatRight n k) := by
  obtain ⟨p, rfl⟩ := hk
  exact (isCast_mapComp_cubical_snd_eqToHom _ _ _ _).symm.trans
    ((IsCastIso.tensor_map₂_prod hn ((IsCastIso.rightUnitor _).trans (IsCastIso.leftUnitor _).symm)).trans
      (isCast_tensor_mapComp_cubical_snd _ _ _))

/-! ### T24: the unit cells `u_X`, `ζ_X` and their inverse-unitor forms are casts (pieces: G3's `QuasistrictCastsG3`) -/

/-- **T24.** `u_X : b_{I,X} ⊙ R_X ≅ L_X` (`braidUnitUIso X`, BraidingUnit) is a cast: the left cancellation of the cast `Ψ_X` along the
cast counit of `L_{I⊗X}`. -/
theorem isCast_braidUnitUIso (X : B) : IsCastIso (braidUnitUIso X) := by
  unfold braidUnitUIso
  exact xqs_isCast_leftCancelIso (isCast_lunitEquiv_counit _) (xqs_isCast_braidUnitUPsiIso X)

/-- **T24.** `u•_W : L•_W ⊙ b_{I,W} ≅ R•_W` (`braidUnitInvU W`, NecklaceMoves), `u_W` solved along the unit equivalences, is a cast. -/
theorem isCast_braidUnitInvU (W : B) : IsCastIso (braidUnitInvU W) := by
  unfold braidUnitInvU
  exact isCast_varTgtFirst (isCast_lunitEquiv_counit W) (isCast_varSrcLast (isCast_runitEquiv_unit W) (isCast_braidUnitUIso W))

/-- **T24.** `ζ_X : b_{X,I} ⊙ L_X ≅ R_X` (`braidUnitZetaIso X`, BraidingLeftUnitor) is a cast. -/
theorem isCast_braidUnitZetaIso (X : B) : IsCastIso (braidUnitZetaIso X) := by
  unfold braidUnitZetaIso
  exact xqs_isCast_leftCancelIso (isCast_runitEquiv_counit _) (xqs_isCast_braidUnitZetaPsiIso X)

/-- **T24.** `ζ•_W : R•_W ⊙ b_{W,I} ≅ L•_W` (`braidUnitInvZeta W`, NecklaceMoves) is a cast. -/
theorem isCast_braidUnitInvZeta (W : B) : IsCastIso (braidUnitInvZeta W) := by
  unfold braidUnitInvZeta
  exact isCast_varTgtFirst (isCast_runitEquiv_counit W) (isCast_varSrcLast (isCast_lunitEquiv_unit W) (isCast_braidUnitZetaIso W))

/-- Closure of `IsCastIso` under `≪≫`, `.symm`, the whiskerings and `⊗` on 2-cells, with the cheap cast leaves of the kit and of this
module (`repeat'`; only field-level leaves, so that a failed `exact` never unfolds a big definition — `have` the heavy casts `u`, `ζ`,
`eraseTens*` before calling it; a `≪⊗≫` is decomposed by `IsCastIso.bicategoricalIsoComp` with G3's `xqs_coh` for its coherence iso). -/
macro "cast_closure" : tactic => `(tactic| repeat' first
  | assumption
  | exact IsCastIso.associator _ _ _ | exact IsCastIso.leftUnitor _ | exact IsCastIso.rightUnitor _ | exact IsCastIso.refl _
  | exact isCast_assocNat _ _ _ | exact isCast_assocInvNat _ _ _ | exact isCast_assocCounit _ _ _ | exact isCast_assocUnit _ _ _
  | exact isCast_lunitNat _ | exact isCast_runitNat _ | exact isCast_lunitEquiv_counit _ | exact isCast_runitEquiv_counit _
  | exact isCast_lunitEquiv_unit _ | exact isCast_runitEquiv_unit _
  | exact isCast_leftTwoUnitor _ _ | exact isCast_middleTwoUnitor _ _ | exact isCast_rightTwoUnitor _ _ | exact isCast_pentagonator _ _ _ _
  | exact isCast_mapId _ | exact isCast_tensorLeftComp _ _ _ | exact isCast_tensorRightComp _ _ _
  | exact isCast_tensor_mapComp_cubical_fst _ _ _ | exact isCast_tensor_mapComp_cubical_snd _ _ _
  | exact isCast_mapComp_cubical_fst_eqToHom _ _ _ _ | exact isCast_mapComp_cubical_snd_eqToHom _ _ _ _
  | exact isCast_hexR _ _ _ | exact isCast_hexS _ _ _
  | exact isCast_braidUnit_unit_fst _ | exact isCast_braidUnit_unit_snd _ | exact isCast_braidCounit_unit_fst _ | exact isCast_braidCounit_unit_snd _
  | exact isCast_braidNat_id_fst _ | exact isCast_braidNat_id_snd _
  | apply IsCastIso.symm | apply IsCastIso.whiskerLeftIso | apply IsCastIso.whiskerRightIso
  | apply IsCastIso.tensor_map₂_prod | apply isCast_whiskerLeftEquivUnit | apply isCast_whiskerRightEquivUnit
  | apply IsCastIso.trans)

end BraidedMonoidalBicategory

end Cattrace
