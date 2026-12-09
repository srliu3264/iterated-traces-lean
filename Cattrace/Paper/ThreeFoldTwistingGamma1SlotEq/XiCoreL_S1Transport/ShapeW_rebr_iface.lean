import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW4

/-! # `XiCoreL_S1Transport.ShapeW_rebr_iface`: the W shape, piece A — the brick's bookkeeping cells are `rebr`s (interface)

INTERFACE MODULE (G1 worker, 2026-10-27; three `sorry`s, for a second hand; prefix `xcLS1_tw_`). The bookkeeping cells of G4's brick
that piece A's assembly must fold into the statement's first `rebr` (`rebr (cross ⬝ AIn₁) (AIn₀ ⬝ tplσ)`), each shown equal to the
`rebr` of the two explicit words it connects, on the ten strands `Z₁ Z₂ y₁ y₂ W T` (all `Obj.atom`; `T` a single atom here, the
statement's `T : Obj B` is substituted by the assembly through `Obj.eval`):

* `xcLS1_tw_BK₄_rebr`: the bookkeeping block `xcLS1_tw_BK₄` (ShapeW4; `Word.transport (assocInv y₁ y₂ W)` of the block template, i.e.
  `compNat` of `assocInvNat (𝟙 Z₁) (𝟙 Z₂) (a• ⊗ U_T)`, `assocInvNat (𝟙 Z₁ ⊗ 𝟙 Z₂) a• U_T`, `whiskerNatRight (braidNat (𝟙 Z₁ ⊗ 𝟙 Z₂) a•) U_T`,
  `assocNat a• (𝟙 Z₁ ⊗ 𝟙 Z₂) U_T`, by `rfl`), followed on its far strand by the unit constraint `(U_{Z₁} ⊗ U_{Z₂}) ⊗ U_T ≅ U`
  (`xcLS1_tιTens`, as in the B7 interface's `ψ`), is the `rebr` of `Z₁ ◁ Z₂ ◁ (a• ▷ T) ⬝ m((y₁ y₂) W)` and `m(y₁ (y₂ W)) ⬝ a• ▷ ((Z₁ Z₂) T)`,
  `m(X)` the block letters `a•(Z₁,Z₂,X T) ⬝ a•((Z₁ Z₂),X,T) ⬝ b((Z₁ Z₂),X) ▷ T ⬝ a(X,(Z₁ Z₂),T)`. Route: `xcLS1_t_assocInvNatR_eq_rebr` (Tools;
  carries the unit `tensorIsoL (mapId (Z₁, Z₂))`), `xcLS1_t_assocInvNatM_eq_rebr`, a `braidNat (𝟙 s) v.eval` twin of
  `xcLS1_t_braidNatL_eq_rebr` and an `assocNat v.eval (𝟙 s) (𝟙 r)` twin of `assocNat_id_id_eq_rebr` (both via `rebr_eq_cell` with the
  corresponding `Cell`s, or from the L versions by `braid`/`assoc` symmetry), the unit cells at the three inner junctions cancel
  (`compNat_conj_middle`), `rebr_compL`/`rebr_compR`/`rebr_trans`.
* `xcLS1_tw_pent_rebr`: the pentagon square under the two strands, `whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (pentRev y₁ y₂ W T).symm)`,
  is the `rebr` of `Z₁ ◁ Z₂ ◁ a•(y₁,y₂,W T) ⬝ Z₁ ◁ Z₂ ◁ a•((y₁ y₂),W,T)` and `Z₁ ◁ Z₂ ◁ (y₁ ◁ a•(y₂,W,T)) ⬝ Z₁ ◁ Z₂ ◁ (a•(y₁,(y₂ W),T) ⬝ a•(y₁,y₂,W) ▷ T)`.
  Route: `pentRev_eq_rebr` (Hex25Unit), `rebr_symm`, `xcLS1_tw_tlIso₂_eq` (ShapeW2: `whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) h) =
  xcLS1_tw_tlc₂ ≪≫ tlIso Z₁ (tlIso Z₂ h) ≪≫ xcLS1_tw_tlc₂⁻¹`), `tensorLeftComp_eq_rebr` (Jump) for the two-strand tensorator, `rebr_whiskerL`.
* `xcLS1_tw_ψ_rebr`: the B7 interface's `xcLS1_tw_B7_ψ` is its first factor (the unit constraint of `(U_{Z₁} ⊗ U_{Z₂}) ⊗ U_T`) followed by
  the `rebr` of `a•(y₁,y₂,W) ▷ ((Z₁ Z₂) T) ⬝ (a((y₁ y₂),W,(Z₁ Z₂) T) ⬝ (y₁ y₂) ◁ W ◁ a(Z₁,Z₂,T))` and
  `(a(y₁,(y₂ W),(Z₁ Z₂) T) ⬝ y₁ ◁ (a(y₂,W,(Z₁ Z₂) T) ⬝ y₂ ◁ W ◁ a(Z₁,Z₂,T))) ⬝ a•(y₁,y₂,W (Z₁ (Z₂ T)))`. Route: `pentVar₁`
  (`pentagonator_eq_rebr`/`pentVar₁_eq_rebr` if present, else via `assocUnit_eq_rebr`), `slotKappaInv` (`assocInvNat_id_id` +
  `tensorIdLeft`: `xcLS1_t_assocInvNatR_eq_rebr`-type), `tensorLeftComp_eq_rebr`, `associator_eq_rebr`, `rebr_compL/compR/trans`.

The braid-equalities are `rfl` (no braid letter) or `simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, …]`
as in `Shapes_stmt`. Footprint of the proofs: standard axioms plus the bookkeeping node (`rebr`, `threeFoldBraid_quasistrictBookkeeping`). -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

section Rebr
variable (y₁ y₂ Z₁ Z₂ W T : B)

/-- The block letters `a•(Z₁,Z₂,X T) ⬝ a•((Z₁ Z₂),X,T) ⬝ b((Z₁ Z₂),X) ▷ T ⬝ a(X,(Z₁ Z₂),T)` as a word, for a stacking `X`. -/
abbrev xcLS1_tw_mWord (X : Obj B) :
    Word ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor (X.tensor (Obj.atom T))))
      (X.tensor (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))) :=
  Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (X.tensor (Obj.atom T)))
      (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) X (Obj.atom T)))
    (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) X) (Obj.atom T)))
    (Word.assoc X ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Obj.atom T))

/-- The pair-grouping associator as a word on the pair's two strands and `W`. -/
abbrev xcLS1_tw_a₂Word : Word ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) :=
  Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.atom W)

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xcLS1_tw_BK₄_br :
    (Word.comp (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (Obj.atom T))))
      (xcLS1_tw_mWord Z₁ Z₂ T (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)))).braids =
    (Word.comp (xcLS1_tw_mWord Z₁ Z₂ T ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))))
      (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T)))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- `⊗` on the identity product isomorphism is the identity isomorphism (`map₂_mkHom_id_id`). -/
theorem xcLS1_tw_rb_map₂Iso_refl_refl {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {X X' Y Y' : B}
    (f : X ⟶ X') (k : Y ⟶ Y') :
    (tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (Iso.prod (Iso.refl f) (Iso.refl k)) = Iso.refl (f ⊗ₘ k) :=
  Iso.ext (map₂_mkHom_id_id f k)

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- The inverse of a left-whiskered isomorphism is the left whiskering of the inverse. -/
theorem xcLS1_tw_rb_whiskerLeftIso_symm {C : Type u} [Bicategory.{w, v} C] {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (e : g ≅ h) :
    (whiskerLeftIso f e).symm = whiskerLeftIso f e.symm :=
  Iso.ext rfl

/-- **The bookkeeping block is a `rebr`** (with the unit constraint of its far strand). -/
theorem xcLS1_tw_BK₄_rebr :
    xcLS1_tw_BK₄ Z₁ Z₂ T W ≪≫
      whiskerLeftIso (xcLS1_tw_mL Z₁ Z₂ T (y₁ ⊗ (y₂ ⊗ W)))
        (xcLS1_tw_ins (assocInv y₁ y₂ W) (xcLS1_tιTens (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂))) (Iso.refl (𝟙 T)))) =
    rebr (Word.comp (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (Obj.atom T))))
        (xcLS1_tw_mWord Z₁ Z₂ T (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W))))
      (Word.comp (xcLS1_tw_mWord Z₁ Z₂ T ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))))
        (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))))
      (xcLS1_tw_BK₄_br y₁ y₂ Z₁ Z₂ W T) := by
  -- the bookkeeping block is the pasting of the four squares (by definition of `Word.transport`)
  show compNat (compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T)) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W) (𝟙 T))) (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W)) (𝟙 T))) (assocNat (assocInv y₁ y₂ W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T)) ≪≫ _ = _
  -- the three inner squares at `𝟙 (Z₁ ⊗ Z₂)`, conjugated by the unit constraint `φ = mapId (Z₁, Z₂)`
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝟙 Z₁ ⊗ₘ 𝟙 Z₂ ≅ 𝟙 (Z₁ ⊗ Z₂), φ = (tensorFun B).mapId (Z₁, Z₂) := ⟨_, rfl⟩
  have hB : assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W) (𝟙 T) = whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (assocInv y₁ y₂ W ⊗ₘ 𝟙 T)))) (assocInv (Z₁ ⊗ Z₂) ((y₁ ⊗ y₂) ⊗ W) T) ≪≫ assocInvNat (𝟙 (Z₁ ⊗ Z₂)) (assocInv y₁ y₂ W) (𝟙 T) ≪≫ (whiskerLeftIso (assocInv (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) T) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (assocInv y₁ y₂ W)))) (Iso.refl (𝟙 T))))).symm := by
    have h := assocInvNat_conj₁ φ (assocInv y₁ y₂ W) (𝟙 T)
    rw [← Iso.trans_assoc, h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  have hC : whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W)) (𝟙 T) = whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (assocInv y₁ y₂ W)))) (Iso.refl (𝟙 T)))) (braid (Z₁ ⊗ Z₂) ((y₁ ⊗ y₂) ⊗ W) ⊗ₘ 𝟙 T) ≪≫ whiskerNatRight (braidNat (𝟙 (Z₁ ⊗ Z₂)) (assocInv y₁ y₂ W)) (𝟙 T) ≪≫ (whiskerLeftIso (braid (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) ⊗ₘ 𝟙 T) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W)) φ)) (Iso.refl (𝟙 T))))).symm := by
    have h := congrArg (fun n => whiskerNatRight n (𝟙 T)) (braidNat_conj₁ φ (assocInv y₁ y₂ W))
    simp only [whiskerNatRight_whiskerRightIso', whiskerNatRight_whiskerLeftIso] at h
    rw [← Iso.trans_assoc, h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  have hD : assocNat (assocInv y₁ y₂ W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T) = whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W)) φ)) (Iso.refl (𝟙 T)))) (assoc ((y₁ ⊗ y₂) ⊗ W) (Z₁ ⊗ Z₂) T) ≪≫ assocNat (assocInv y₁ y₂ W) (𝟙 (Z₁ ⊗ Z₂)) (𝟙 T) ≪≫ (whiskerLeftIso (assoc (y₁ ⊗ (y₂ ⊗ W)) (Z₁ ⊗ Z₂) T) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W)) ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (𝟙 T))))))).symm := by
    have h := assocNat_conj₂ (assocInv y₁ y₂ W) φ (𝟙 T)
    rw [← Iso.trans_assoc, h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  -- the unit cells at the three inner junctions cancel
  have h₁ : compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T)) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W) (𝟙 T)) =
      compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T) ≪≫ whiskerLeftIso (assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T)) ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (assocInv y₁ y₂ W ⊗ₘ 𝟙 T))))) (assocInvNat (𝟙 (Z₁ ⊗ Z₂)) (assocInv y₁ y₂ W) (𝟙 T)) ≪≫ whiskerLeftIso (assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T) ≫ assocInv (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) T) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (assocInv y₁ y₂ W)))) (Iso.refl (𝟙 T)))).symm := by
    rw [hB, ← compNat_conj_middle, xcLS1_tw_rb_whiskerLeftIso_symm, compNat_conj_last]
  have h₂ : compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T)) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W) (𝟙 T))) (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W)) (𝟙 T)) =
      compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T) ≪≫ whiskerLeftIso (assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T)) ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (assocInv y₁ y₂ W ⊗ₘ 𝟙 T))))) (assocInvNat (𝟙 (Z₁ ⊗ Z₂)) (assocInv y₁ y₂ W) (𝟙 T))) (whiskerNatRight (braidNat (𝟙 (Z₁ ⊗ Z₂)) (assocInv y₁ y₂ W)) (𝟙 T)) ≪≫
        whiskerLeftIso ((assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T) ≫ assocInv (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) T) ≫ (braid (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) ⊗ₘ 𝟙 T)) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W)) φ)) (Iso.refl (𝟙 T)))).symm := by
    rw [h₁, hC, compNat_conj_middle, ← Iso.trans_assoc, ← whiskerRightIso_trans', Iso.symm_self_id, whiskerRightIso_refl',
      Iso.refl_trans, xcLS1_tw_rb_whiskerLeftIso_symm, compNat_conj_last]
  have h₃ : compNat (compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T)) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W) (𝟙 T))) (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W)) (𝟙 T))) (assocNat (assocInv y₁ y₂ W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T)) =
      compNat (compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T) ≪≫ whiskerLeftIso (assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T)) ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (assocInv y₁ y₂ W ⊗ₘ 𝟙 T))))) (assocInvNat (𝟙 (Z₁ ⊗ Z₂)) (assocInv y₁ y₂ W) (𝟙 T))) (whiskerNatRight (braidNat (𝟙 (Z₁ ⊗ Z₂)) (assocInv y₁ y₂ W)) (𝟙 T))) (assocNat (assocInv y₁ y₂ W) (𝟙 (Z₁ ⊗ Z₂)) (𝟙 T)) ≪≫
        whiskerLeftIso (((assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T) ≫ assocInv (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) T) ≫ (braid (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) ⊗ₘ 𝟙 T)) ≫ assoc (y₁ ⊗ (y₂ ⊗ W)) (Z₁ ⊗ Z₂) T) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W)) ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (𝟙 T)))))).symm := by
    rw [h₂, hD, compNat_conj_middle, ← Iso.trans_assoc, ← whiskerRightIso_trans', Iso.symm_self_id, whiskerRightIso_refl',
      Iso.refl_trans, xcLS1_tw_rb_whiskerLeftIso_symm, compNat_conj_last]
  subst hφ
  -- the far strand: the unit constraint of `(U_Z₁ ⊗ U_Z₂) ⊗ U_T` merges into the cell's `tensorIsoR`
  have hκ : ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W)) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (Z₁, Z₂)) (Iso.refl (𝟙 T)))))).symm ≪≫ xcLS1_tw_ins (assocInv y₁ y₂ W) (xcLS1_tιTens (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂))) (Iso.refl (𝟙 T))) =
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W)) ((tensorFun B).mapId (Z₁ ⊗ Z₂, T)))) := by
    unfold xcLS1_tw_ins xcLS1_tιTens
    rw [xcLS1_tw_rb_map₂Iso_refl_refl, Iso.refl_trans, map₂Iso_refl_prod_trans, ← Iso.trans_assoc, Iso.symm_self_id,
      Iso.refl_trans]
  rw [h₃, Iso.trans_assoc, ← whiskerLeftIso_trans', hκ, rebr_eq_cell (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (Obj.atom T)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) ((((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)).tensor (Obj.atom T))) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) (Obj.atom T))) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W))) (Obj.atom T))) (Word.assoc (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Obj.atom T))))
      (Cell.trans (Cell.compR (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (Obj.atom T)))) (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) ((((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)).tensor (Obj.atom T))) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) (Obj.atom T))) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W))) (Obj.atom T))))
      (Cell.trans (Cell.compR (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (Obj.atom T)))) (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) ((((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)).tensor (Obj.atom T))) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) (Obj.atom T))))
      (Cell.trans (Cell.compR (Cell.assocInvNatR (Obj.atom Z₁) (Obj.atom Z₂) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (Obj.atom T))) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) (Obj.atom T)))
      (Cell.trans (Cell.compAssoc (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor (Obj.atom T))) (Word.whiskerL ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (Obj.atom T))) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) (Obj.atom T)))
      (Cell.trans (Cell.compL (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor (Obj.atom T))) (Cell.assocInvNatM ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (xcLS1_tw_a₂Word y₁ y₂ W) (Obj.atom T))) (Cell.symm (Cell.compAssoc (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor (Obj.atom T))) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) (Obj.atom T)) (Word.whiskerR (Word.whiskerL ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (xcLS1_tw_a₂Word y₁ y₂ W)) (Obj.atom T)))))))) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W))) (Obj.atom T)))
      (Cell.trans (Cell.compAssoc (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor (Obj.atom T))) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) (Obj.atom T))) (Word.whiskerR (Word.whiskerL ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (xcLS1_tw_a₂Word y₁ y₂ W)) (Obj.atom T)) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W))) (Obj.atom T)))
      (Cell.trans (Cell.compL (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor (Obj.atom T))) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) (Obj.atom T))) (Cell.trans (Cell.whiskerRComp (Word.whiskerL ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (xcLS1_tw_a₂Word y₁ y₂ W)) (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W))) (Obj.atom T))
        (Cell.trans (Cell.whiskerR (Cell.braidNatR ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (xcLS1_tw_a₂Word y₁ y₂ W) rfl) (Obj.atom T))
        (Cell.symm (Cell.whiskerRComp (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W)))) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) ((Obj.atom Z₁).tensor (Obj.atom Z₂))) (Obj.atom T)))))) (Cell.symm (Cell.compAssoc (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor (Obj.atom T))) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) (Obj.atom T))) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W)))) (Obj.atom T)) (Word.whiskerR (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) ((Obj.atom Z₁).tensor (Obj.atom Z₂))) (Obj.atom T)))))))) (Word.assoc (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Obj.atom T)))
      (Cell.trans (Cell.compAssoc (Word.comp (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor (Obj.atom T))) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) (Obj.atom T))) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W)))) (Obj.atom T))) (Word.whiskerR (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) ((Obj.atom Z₁).tensor (Obj.atom Z₂))) (Obj.atom T)) (Word.assoc (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Obj.atom T)))
      (Cell.trans (Cell.compL (Word.comp (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor (Obj.atom T))) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) (Obj.atom T))) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W)))) (Obj.atom T))) (Cell.assocNatL (xcLS1_tw_a₂Word y₁ y₂ W) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Obj.atom T))) (Cell.symm (Cell.compAssoc (Word.comp (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor (Obj.atom T))) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) (Obj.atom T))) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W)))) (Obj.atom T))) (Word.assoc ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Obj.atom T)) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))))))))), ← compNat_conj_last]
  simp only [compNat, whiskerNatRight_id_eq', Cell.eval, Word.eval, Obj.eval, tensorIsoL, tensorIsoR, trIso, trWhisk]
  rfl

/-- **The pentagon square under the two strands is a `rebr`.** -/
theorem xcLS1_tw_pent_rebr :
    whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (pentRev y₁ y₂ W T).symm) =
    rebr (Word.comp (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂)
          (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor (Obj.atom T)))))
        (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂)
          (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) (Obj.atom T)))))
      (Word.comp (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂)
          (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) (Obj.atom T)))))
        (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂)
          (Word.comp (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (Obj.atom T))
            (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (Obj.atom T))))))
      rfl := by
  rw [whiskerNatLeft_id_eq, whiskerNatLeft_id_eq]
  unfold tlComp₂₂
  have hin : tensorLeftComp Z₂ (assocInv y₁ y₂ (W ⊗ T)) (assocInv (y₁ ⊗ y₂) W T) ≪≫
      tlWhisk Z₂ (pentRev y₁ y₂ W T).symm ≪≫
      (tensorLeftComp Z₂ (𝟙 y₁ ⊗ₘ assocInv y₂ W T) (assocInv y₁ (y₂ ⊗ W) T ≫ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T))).symm =
      rebr (Word.comp (Word.whiskerL (Obj.atom Z₂) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor (Obj.atom T)))) (Word.whiskerL (Obj.atom Z₂) (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) (Obj.atom T)))) (Word.comp (Word.whiskerL (Obj.atom Z₂) (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) (Obj.atom T)))) (Word.whiskerL (Obj.atom Z₂) (Word.comp (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (Obj.atom T)) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (Obj.atom T))))) rfl := by
    erw [pentRev_eq_rebr (Obj.atom y₁) (Obj.atom y₂) (Obj.atom W) (Obj.atom T), rebr_symm,
      tensorLeftComp_eq_rebr (Obj.atom Z₂) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor (Obj.atom T))) (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) (Obj.atom T)) rfl, tensorLeftComp_eq_rebr (Obj.atom Z₂) (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) (Obj.atom T))) (Word.comp (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (Obj.atom T)) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (Obj.atom T))) rfl, rebr_symm,
      ← tlIso_eq_tlWhisk, ← rebr_whiskerL (Obj.atom Z₂) (Word.comp (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor (Obj.atom T))) (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) (Obj.atom T))) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) (Obj.atom T))) (Word.comp (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (Obj.atom T)) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (Obj.atom T)))) rfl rfl, rebr_trans, rebr_trans]
  rw [hin]
  erw [tensorLeftComp_eq_rebr (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor (Obj.atom T)))) (Word.whiskerL (Obj.atom Z₂) (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) (Obj.atom T))) rfl, tensorLeftComp_eq_rebr (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) (Obj.atom T)))) (Word.whiskerL (Obj.atom Z₂) (Word.comp (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (Obj.atom T)) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (Obj.atom T)))) rfl,
    rebr_symm, ← tlIso_eq_tlWhisk, ← rebr_whiskerL (Obj.atom Z₁) (Word.comp (Word.whiskerL (Obj.atom Z₂) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor (Obj.atom T)))) (Word.whiskerL (Obj.atom Z₂) (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) (Obj.atom T)))) (Word.comp (Word.whiskerL (Obj.atom Z₂) (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) (Obj.atom T)))) (Word.whiskerL (Obj.atom Z₂) (Word.comp (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (Obj.atom T)) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (Obj.atom T))))) rfl rfl,
    rebr_trans, rebr_trans]

/-- **The B7 interface's `ψ` is its unit constraint followed by a `rebr`.** -/
theorem xcLS1_tw_ψ_rebr :
    xcLS1_tw_B7_ψ Z₁ Z₂ W T =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W))
          (xcLS1_tιTens (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂))) (Iso.refl (𝟙 T))))) _ ≪≫
        rebr (Word.comp (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T)))
            (Word.comp (Word.assoc ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T)))
              (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) (Obj.atom T))))))
          (Word.comp (Word.comp (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T)))
              (Word.whiskerL (Obj.atom y₁) (Word.comp (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T)))
                (Word.whiskerL (Obj.atom y₂) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) (Obj.atom T)))))))
            (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor (Obj.atom T))))))
          rfl := by
  rw [rebr_eq_cell (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))) (Word.assoc ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))) (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) (Obj.atom T))))))
      (Cell.trans (Cell.compR (pentVar₁Cell (Obj.atom y₁) (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))) (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) (Obj.atom T)))))
      (Cell.trans (Cell.compAssoc (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T)))) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))))) (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) (Obj.atom T)))))
      (Cell.trans (Cell.compL (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))) (Cell.compAssoc (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T)))) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T)))) (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) (Obj.atom T))))))
      (Cell.trans (Cell.symm (Cell.compAssoc (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T)))) (Word.comp (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T)))) (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) (Obj.atom T)))))))
      (Cell.trans (Cell.compL (Word.comp (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))))) (Cell.symm (Cell.assocInvNatR (Obj.atom y₁) (Obj.atom y₂) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) (Obj.atom T))))))
      (Cell.trans (Cell.symm (Cell.compAssoc (Word.comp (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))))) (Word.whiskerL (Obj.atom y₁) (Word.whiskerL (Obj.atom y₂) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) (Obj.atom T))))) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor (Obj.atom T)))))))
      (Cell.compR (Cell.trans (Cell.compAssoc (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T)))) (Word.whiskerL (Obj.atom y₁) (Word.whiskerL (Obj.atom y₂) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) (Obj.atom T))))))
        (Cell.compL (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))) (Cell.whiskerLComp (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor (Obj.atom T))) (Word.whiskerL (Obj.atom y₂) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) (Obj.atom T))))))) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor (Obj.atom T))))))))))))) rfl]
  unfold xcLS1_tw_B7_ψ slotKappaInv tensorIdLeft
  simp only [Cell.eval, pentVar₁Cell_eval, Word.eval, Obj.eval, tensorIsoL]
  rfl

end Rebr

end
end TwoDualizableData
end Cattrace
