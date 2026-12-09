import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast
import Cattrace.Bicategory.Monoidal.Gray.InterchangerComp
import Cattrace.Bicategory.Monoidal.Gray.InterchangerTensor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc

/-! # `ThreeFoldBraidCompat.TransportCast`: P5 of the `rebr` re-founding — the transport of a linear template is a cast

G2 worker (p45 hand), 2026-10-30. Against the FROZEN statements of `lean/.sandbox/G4/quasistrict/PLAN_BOOKKEEPING_LEAF.md` §2 (P5) and
G4's rulings (`RULING_layering_linearity.md`, revised: `rebr_transport` keeps its exact statement and is proved in general by a canonical
transport, a follow-up; this module is the WARM-UP COROLLARY `Word.transport_isCast (hs : s.holes ≤ 1)` with its helpers). Imports G4's
ported chain (`EvalIsCast`: Syntax → Canonical → Cells, hence `Obj.holes`, `Word.holes_eq`, `rebr_isCast`, G1's `Quasistrict` kit) and
the landed GM2/GM4 lemmas on the interchanger (`Gray/InterchangerComp`, `Gray/InterchangerTensor`).

Content. `Obj.hom_eq_eqToHom_of_holes_zero` (frozen helper `Obj.hom_eq_id_of_holeFree`: the 1-cell on the hole of a hole-free tensor word
is a cast); `isCast_interchanger_word_snd` / `_fst`: **the interchanger of any 1-cell with the 1-cell of a coherence word is a cast**
(induction on the word: identities and associators by GM3, braidings by QS.3 (`isCast_interchanger_braid_*`), composites by GM2
(`interchanger_comp_left/right`), whiskerings by GM4 (`interchanger_tensorHom_id_heq`, `id_tensorHom_interchanger_heq`,
`interchanger_tensorHom_id_id_tensorHom_heq`), the heterogeneous equalities transported by `IsCast.of_heq` of G3's `XiRebrConjCastIc`); `Word.transport_isCast`:
induction on the template (`id`: unitors; `assoc`/`assocInv`: `isCast_assocNat/InvNat`; `braid`: one bundle is hole-free, its `hom f` a
cast, QS.2; `comp`: closure with `Word.holes_eq`; `whiskerL`/`whiskerR`: the three factors — one cubical tensorator, the pair of two casts,
and the tensorator that is cubical when the whiskering object is hole-free and, when it holds the hole, the third factor of the
interchanger of `p.hom f` with the coherence 1-cell of the hole-free word, a cast by `isCast_interchanger_word_*`). -/

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.Quasistrict

namespace Cattrace

section CastTools

variable {B : Type u} [Bicategory.{w, v} B]

/-- If `e ≪≫ e'` and `e` are casts, so is `e'`. -/
theorem IsCastIso.of_trans_left {X Y : B} {f g k : X ⟶ Y} {e : f ≅ g} {e' : g ≅ k} (h : IsCastIso (e ≪≫ e'))
    (he : IsCastIso e) : IsCastIso e' := by
  have : e' = e.symm ≪≫ (e ≪≫ e') := by simp
  rw [this]; exact IsCastIso.trans he.symm h

end CastTools

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

omit [Bicategory B] [BraidedMonoidalBicategory B] in
/-- A hole-free tensor word fills the same whatever the 0-cell on the (absent) hole. -/
theorem Obj.fill_eq_of_holes_zero (X X' : B) : ∀ (s : Obj (Option B)), s.holes = 0 → s.fill X = s.fill X'
  | .atom none, h => absurd h (by simp [Obj.holes])
  | .atom (some _), _ => rfl
  | .tensor s t, h => by
      have hs : s.holes = 0 := Nat.eq_zero_of_add_eq_zero_right h
      have ht : t.holes = 0 := Nat.eq_zero_of_add_eq_zero_left h
      show Obj.tensor (s.fill X) (t.fill X) = Obj.tensor (s.fill X') (t.fill X')
      rw [Obj.fill_eq_of_holes_zero X X' s hs, Obj.fill_eq_of_holes_zero X X' t ht]

/-- The tensor of two casts of 1-cells is a cast (cubical strictness: `𝟙 ⊗ₘ 𝟙 = 𝟙`). -/
theorem eqToHom_tensorHom_eqToHom {X X' Y Y' : B} (p : X = X') (q : Y = Y') :
    eqToHom p ⊗ₘ eqToHom q = eqToHom (by rw [p, q]) := by
  subst p; subst q
  simp only [eqToHom_refl, id_tensorHom_id]

/-- **The 1-cell on the hole of a hole-free tensor word is a cast** (frozen helper P5, `Obj.hom_eq_id_of_holeFree`). -/
theorem Obj.hom_eq_eqToHom_of_holes_zero {X X' : B} (f : X ⟶ X') :
    ∀ (s : Obj (Option B)) (hs : s.holes = 0),
      s.hom f = eqToHom (congrArg Obj.eval (Obj.fill_eq_of_holes_zero X X' s hs))
  | .atom none, hs => absurd hs (by simp [Obj.holes])
  | .atom (some Y), _ => (eqToHom_refl Y _).symm
  | .tensor s t, hs => by
      have h₁ : s.holes = 0 := Nat.eq_zero_of_add_eq_zero_right hs
      have h₂ : t.holes = 0 := Nat.eq_zero_of_add_eq_zero_left hs
      show s.hom f ⊗ₘ t.hom f = _
      rw [Obj.hom_eq_eqToHom_of_holes_zero f s h₁, Obj.hom_eq_eqToHom_of_holes_zero f t h₂, eqToHom_tensorHom_eqToHom]
      rfl

/-- QS.2 at a 1-cell that is a cast, second slot. -/
theorem isCast_braidNat_of_eq_snd {X X' Y Y' : B} (f : X ⟶ X') {g : Y ⟶ Y'} (q : Y = Y') (hg : g = eqToHom q) :
    IsCastIso (braidNat f g) := by
  subst hg; subst q; exact isCast_braidNat_id_snd f

/-- QS.2 at a 1-cell that is a cast, first slot. -/
theorem isCast_braidNat_of_eq_fst {X X' Y Y' : B} {f : X ⟶ X'} (p : X = X') (hf : f = eqToHom p) (g : Y ⟶ Y') :
    IsCastIso (braidNat f g) := by
  subst hf; subst p; exact isCast_braidNat_id_fst g

/-- GM3 at a later map whose left component is a cast of 1-cells. -/
theorem isCast_mapComp_id_left_of_eq (Z : B) {Y Y' Y'' : B} (u : Y ⟶ Y') {Z' : B} {φ : Z ⟶ Z'} (p : Z = Z') (hφ : φ = eqToHom p)
    (v : Y' ⟶ Y'') : IsCastIso ((tensorFun B).mapComp (𝟙 Z ×ₘ u) (φ ×ₘ v)) := by
  subst hφ; subst p; exact isCast_mapComp_id_left Z u v

/-- GM3 at an earlier map whose right component is a cast of 1-cells. -/
theorem isCast_mapComp_id_right_of_eq {X X' X'' : B} (u : X ⟶ X') (v : X' ⟶ X'') {Z Z' : B} {φ : Z ⟶ Z'} (p : Z = Z')
    (hφ : φ = eqToHom p) : IsCastIso ((tensorFun B).mapComp (u ×ₘ φ) (v ×ₘ 𝟙 Z')) := by
  subst hφ; subst p; exact isCast_mapComp_id_right u v Z

/-- The interchanger at a cast 1-cell in the second slot (`of_eq` form of `isCast_interchanger_eqToHom_snd`). -/
theorem isCast_interchanger_of_eq_snd {Z Z' Y Y' : B} (φ : Z ⟶ Z') {g : Y ⟶ Y'} (q : Y = Y') (hg : g = eqToHom q) :
    IsCastIso (interchanger φ g) := by
  subst hg; exact isCast_interchanger_eqToHom_snd φ q

/-- The interchanger at a cast 1-cell in the first slot. -/
theorem isCast_interchanger_of_eq_fst {Z Z' Y Y' : B} {f : Z ⟶ Z'} (p : Z = Z') (hf : f = eqToHom p) (g : Y ⟶ Y') :
    IsCastIso (interchanger f g) := by
  subst hf; exact isCast_interchanger_eqToHom_fst p g

/-- The last tensorator of an interchanger that is a cast is a cast (its first factor is cubical, its middle factor a pair of unitors). -/
theorem isCast_mapComp_of_interchanger {Z Z' Y Y' : B} (φ : Z ⟶ Z') (v : Y ⟶ Y') (h : IsCastIso (interchanger φ v)) :
    IsCastIso ((tensorFun B).mapComp (𝟙 Z ×ₘ v) (φ ×ₘ 𝟙 Y')) := by
  unfold interchanger at h
  exact IsCastIso.of_trans_left (IsCastIso.of_trans_left h (isCast_tensor_mapComp_cubical_fst _ _ _).symm)
    (IsCastIso.tensor_map₂_prod (IsCastIso.trans (IsCastIso.rightUnitor _) (IsCastIso.leftUnitor _).symm)
      (IsCastIso.trans (IsCastIso.leftUnitor _) (IsCastIso.rightUnitor _).symm))

/-- `isCast_mapComp_of_interchanger` with the later right component a cast of 1-cells (the third tensorator of `Word.transport` on a
`whiskerL` whose hole is in the whiskering object). -/
theorem isCast_mapComp_of_interchanger_of_eq_snd {Z Z' Y Y' Y'' : B} (φ : Z ⟶ Z') (v : Y ⟶ Y') {ψ : Y' ⟶ Y''} (q : Y' = Y'')
    (hψ : ψ = eqToHom q) (h : IsCastIso (interchanger φ v)) : IsCastIso ((tensorFun B).mapComp (𝟙 Z ×ₘ v) (φ ×ₘ ψ)) := by
  subst hψ; subst q; exact isCast_mapComp_of_interchanger φ v h

/-- `isCast_mapComp_of_interchanger` with the earlier left component a cast of 1-cells (the first tensorator of `Word.transport` on a
`whiskerR` whose hole is in the whiskering object). -/
theorem isCast_mapComp_of_interchanger_of_eq_fst {Z Z' Z'' Y Y' : B} {ψ : Z ⟶ Z'} (p : Z = Z') (hψ : ψ = eqToHom p) (v : Y ⟶ Y')
    (φ : Z' ⟶ Z'') (h : IsCastIso (interchanger φ v)) : IsCastIso ((tensorFun B).mapComp (ψ ×ₘ v) (φ ×ₘ 𝟙 Y')) := by
  subst hψ; subst p; exact isCast_mapComp_of_interchanger φ v h

/-- Reassociation of a 1-cell against two identities (GM4 `heq_tensorHom_assoc` with `𝟙 ⊗ₘ 𝟙 = 𝟙`). -/
theorem heq_tensorHom_id_id {Z Z' : B} (φ : Z ⟶ Z') (P S : B) : HEq ((φ ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 S) (φ ⊗ₘ 𝟙 (P ⊗ S)) :=
  (heq_tensorHom_assoc φ (𝟙 P) (𝟙 S)).trans (by rw [id_tensorHom_id])

/-- Reassociation of two identities against a 1-cell. -/
theorem heq_id_id_tensorHom (P S : B) {Y Y' : B} (ψ : Y ⟶ Y') : HEq (𝟙 (P ⊗ S) ⊗ₘ ψ) (𝟙 P ⊗ₘ (𝟙 S ⊗ₘ ψ)) :=
  (heq_of_eq (by rw [id_tensorHom_id] : 𝟙 (P ⊗ S) ⊗ₘ ψ = (𝟙 P ⊗ₘ 𝟙 S) ⊗ₘ ψ)).trans (heq_tensorHom_assoc (𝟙 P) (𝟙 S) ψ)

/-- **The interchanger of a 1-cell with the 1-cell of a coherence word is a cast** (second slot): induction on the word; GM3 for
identities and associators, QS.3 for the braiding, GM2 for composites, GM4 for the whiskerings. -/
theorem isCast_interchanger_word_snd {s t : Obj B} (w : Word s t) :
    ∀ {Z Z' : B} (φ : Z ⟶ Z'), IsCastIso (interchanger φ w.eval) := by
  induction w with
  | id s => intro Z Z' φ; dsimp only [Word.eval]; exact isCast_interchanger_id_snd φ _
  | assoc s t r => intro Z Z' φ; dsimp only [Word.eval]; exact isCast_interchanger_of_eq_snd φ _ (assoc_eqToHom _ _ _)
  | assocInv s t r => intro Z Z' φ; dsimp only [Word.eval]; exact isCast_interchanger_of_eq_snd φ _ (assocInv_eqToHom _ _ _)
  | braid s t => intro Z Z' φ; dsimp only [Word.eval]; exact isCast_interchanger_braid_snd φ
  | @comp s t r g k ihg ihk =>
      intro Z Z' φ
      dsimp only [Word.eval]
      show IsCast (interchanger φ (g.eval ≫ k.eval)).hom
      rw [interchanger_comp_right]
      simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso,
        BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
        whiskerRightIso_hom, Category.assoc]
      repeat' first
        | apply IsCast.comp
        | apply IsCast.whiskerLeft
        | apply IsCast.whiskerRight
        | exact IsCast.eqToHom _
        | exact IsCast.id _
        | exact IsCastIso.associator _ _ _
        | exact (IsCastIso.associator _ _ _).symm
        | exact (isCast_tensor_mapComp_cubical_fst _ _ _).symm
        | exact IsCastIso.tensor_map₂_prod (IsCastIso.trans (IsCastIso.rightUnitor _) (IsCastIso.leftUnitor _).symm)
            (IsCastIso.trans (IsCastIso.leftUnitor _) (IsCastIso.rightUnitor _).symm)
        | exact isCast_mapComp_of_interchanger _ _ (ihg _)
        | exact isCast_mapComp_of_interchanger _ _ (ihk _)
  | @whiskerL p s t g ih =>
      intro Z Z' φ
      dsimp only [Word.eval]
      -- GM4: `Σ_{φ, 𝟙 P ⊗ v} ≍ Σ_{φ ⊗ 𝟙 P, v}` (`interchanger_tensorHom_id_id_tensorHom_heq`), the latter a cast by the IH at `φ ⊗ₘ 𝟙 P`
      have hX := tensorObj_assoc Z p.eval s.eval
      have hY := tensorObj_assoc Z' p.eval t.eval
      refine IsCast.of_heq hX hY ?_ ?_ (interchanger_tensorHom_id_id_tensorHom_heq φ p.eval g.eval) (ih (φ ⊗ₘ 𝟙 p.eval))
      · refine heq_comp' hX (tensorObj_assoc Z' p.eval s.eval) hY ?_ ?_
        · exact (heq_tensorHom_assoc φ (𝟙 p.eval) (𝟙 s.eval)).trans (by rw [id_tensorHom_id]; exact HEq.rfl)
        · have := heq_tensorHom_assoc (𝟙 Z') (𝟙 p.eval) g.eval
          rwa [id_tensorHom_id] at this
      · refine heq_comp' hX (tensorObj_assoc Z p.eval t.eval) hY ?_ ?_
        · have := heq_tensorHom_assoc (𝟙 Z) (𝟙 p.eval) g.eval
          rwa [id_tensorHom_id] at this
        · exact (heq_tensorHom_assoc φ (𝟙 p.eval) (𝟙 t.eval)).trans (by rw [id_tensorHom_id]; exact HEq.rfl)
  | @whiskerR s t g q ih =>
      intro Z Z' φ
      dsimp only [Word.eval]
      -- GM4: `Σ_{φ, v ⊗ 𝟙 Q} ≍ Σ_{φ,v} ⊗ 𝟙 Q` (`interchanger_tensorHom_id_heq`), the latter a cast (pair of casts under `⊗`)
      have hX := tensorObj_assoc Z s.eval q.eval
      have hY := tensorObj_assoc Z' t.eval q.eval
      refine IsCast.of_heq hX hY ?_ ?_ (interchanger_tensorHom_id_heq φ g.eval q.eval)
        (IsCastIso.tensor_map₂_prod (ih φ) (IsCastIso.refl (𝟙 q.eval)))
      · exact (heq_of_eq (comp_tensorHom_id (φ ⊗ₘ 𝟙 s.eval) (𝟙 Z' ⊗ₘ g.eval) q.eval)).trans
          (heq_comp' hX (tensorObj_assoc Z' s.eval q.eval) hY
            ((heq_tensorHom_assoc φ (𝟙 s.eval) (𝟙 q.eval)).trans (by rw [id_tensorHom_id]; exact HEq.rfl))
            (heq_tensorHom_assoc (𝟙 Z') g.eval (𝟙 q.eval)))
      · exact (heq_of_eq (comp_tensorHom_id (𝟙 Z ⊗ₘ g.eval) (φ ⊗ₘ 𝟙 t.eval) q.eval)).trans
          (heq_comp' hX (tensorObj_assoc Z t.eval q.eval) hY (heq_tensorHom_assoc (𝟙 Z) g.eval (𝟙 q.eval))
            ((heq_tensorHom_assoc φ (𝟙 t.eval) (𝟙 q.eval)).trans (by rw [id_tensorHom_id]; exact HEq.rfl)))

/-- **The interchanger of the 1-cell of a coherence word with a 1-cell is a cast** (first slot): the mirror of
`isCast_interchanger_word_snd`. -/
theorem isCast_interchanger_word_fst {s t : Obj B} (w : Word s t) :
    ∀ {Y Y' : B} (ψ : Y ⟶ Y'), IsCastIso (interchanger w.eval ψ) := by
  induction w with
  | id s => intro Y Y' ψ; dsimp only [Word.eval]; exact isCast_interchanger_id_fst _ ψ
  | assoc s t r => intro Y Y' ψ; dsimp only [Word.eval]; exact isCast_interchanger_of_eq_fst _ (assoc_eqToHom _ _ _) ψ
  | assocInv s t r => intro Y Y' ψ; dsimp only [Word.eval]; exact isCast_interchanger_of_eq_fst _ (assocInv_eqToHom _ _ _) ψ
  | braid s t => intro Y Y' ψ; dsimp only [Word.eval]; exact isCast_interchanger_braid_fst ψ
  | @comp s t r g k ihg ihk =>
      intro Y Y' ψ
      dsimp only [Word.eval]
      show IsCast (interchanger (g.eval ≫ k.eval) ψ).hom
      rw [interchanger_comp_left]
      simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso,
        BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
        Category.assoc]
      repeat' first
        | apply IsCast.comp
        | apply IsCast.whiskerLeft
        | apply IsCast.whiskerRight
        | exact IsCast.eqToHom _
        | exact IsCast.id _
        | exact IsCastIso.associator _ _ _
        | exact (IsCastIso.associator _ _ _).symm
        | exact (isCast_tensor_mapComp_cubical_fst _ _ _).symm
        | exact IsCastIso.tensor_map₂_prod (IsCastIso.trans (IsCastIso.rightUnitor _) (IsCastIso.leftUnitor _).symm)
            (IsCastIso.trans (IsCastIso.leftUnitor _) (IsCastIso.rightUnitor _).symm)
        | exact isCast_mapComp_of_interchanger _ _ (ihg _)
        | exact isCast_mapComp_of_interchanger _ _ (ihk _)
  | @whiskerL p s t g ih =>
      intro Y Y' ψ
      dsimp only [Word.eval]
      -- GM4: `𝟙 P ⊗ Σ_{v, ψ} ≍ Σ_{𝟙 P ⊗ v, ψ}` (`id_tensorHom_interchanger_heq`), the former a cast (pair of casts under `⊗`)
      have hX := (tensorObj_assoc p.eval s.eval Y).symm
      have hY := (tensorObj_assoc p.eval t.eval Y').symm
      refine IsCast.of_heq hX hY ?_ ?_ (id_tensorHom_interchanger_heq p.eval g.eval ψ)
        (IsCastIso.tensor_map₂_prod (IsCastIso.refl (𝟙 p.eval)) (ih ψ))
      · exact (heq_of_eq (id_tensorHom_comp p.eval (g.eval ⊗ₘ 𝟙 Y) (𝟙 t.eval ⊗ₘ ψ))).trans
          (heq_comp' hX (tensorObj_assoc p.eval t.eval Y).symm hY (heq_tensorHom_assoc (𝟙 p.eval) g.eval (𝟙 Y)).symm
            (heq_id_id_tensorHom p.eval t.eval ψ).symm)
      · exact (heq_of_eq (id_tensorHom_comp p.eval (𝟙 s.eval ⊗ₘ ψ) (g.eval ⊗ₘ 𝟙 Y'))).trans
          (heq_comp' hX (tensorObj_assoc p.eval s.eval Y').symm hY (heq_id_id_tensorHom p.eval s.eval ψ).symm
            (heq_tensorHom_assoc (𝟙 p.eval) g.eval (𝟙 Y')).symm)
  | @whiskerR s t g q ih =>
      intro Y Y' ψ
      dsimp only [Word.eval]
      -- GM4: `Σ_{v ⊗ 𝟙 Q, ψ} ≍ Σ_{v, 𝟙 Q ⊗ ψ}` (`interchanger_tensorHom_id_id_tensorHom_heq`), the latter a cast by the IH at `𝟙 Q ⊗ₘ ψ`
      have hX := (tensorObj_assoc s.eval q.eval Y).symm
      have hY := (tensorObj_assoc t.eval q.eval Y').symm
      refine IsCast.of_heq hX hY ?_ ?_ (interchanger_tensorHom_id_id_tensorHom_heq g.eval q.eval ψ).symm (ih (𝟙 q.eval ⊗ₘ ψ))
      · exact heq_comp' hX (tensorObj_assoc t.eval q.eval Y).symm hY (heq_tensorHom_id_id g.eval q.eval Y).symm
          (heq_id_id_tensorHom t.eval q.eval ψ).symm
      · exact heq_comp' hX (tensorObj_assoc s.eval q.eval Y').symm hY (heq_id_id_tensorHom s.eval q.eval ψ).symm
          (heq_tensorHom_id_id g.eval q.eval Y').symm

/-- **The transport of a linear template is a cast** (frozen statement P5, `Word.transport_isCast (hs)`; the warm-up corollary of the
general `rebr_transport`): induction on the word. `id`: unitors of `B` (GM1). `assoc`, `assocInv`: `assocNat`, `assocInvNat` at any
1-cells are casts (GM2). `braid`: one hole in `s ⊗ t`, so `s` or `t` is hole-free and its `hom f` is a cast
(`Obj.hom_eq_eqToHom_of_holes_zero`); QS.2 then makes `braidNat` a cast. `comp`: closure (the holes of the middle word by
`Word.holes_eq`). `whiskerL p g`: the first tensorator has identity later-left component (GM3), the middle `map₂Iso` is the pair of two
casts, and the last tensorator is cubical when `p` is hole-free (`p.hom f` a cast); when the hole is in `p`, `t` is hole-free and the
tensorator is the third factor of the interchanger of `p.hom f` with the coherence 1-cell `(g.fill X).eval`, a cast by
`isCast_interchanger_word_snd`. `whiskerR g q`: the mirror, with `isCast_interchanger_word_fst` at `(g.fill X').eval` and `q.hom f`. -/
theorem Word.transport_isCast {X X' : B} (f : X ⟶ X') {s t : Obj (Option B)} (w : Word s t) (hs : s.holes ≤ 1 := by simp [Obj.holes]) :
    IsCastIso (Word.transport f w) := by
  induction w with
  | id s =>
      dsimp only [Word.transport]
      exact (IsCastIso.rightUnitor _).trans (IsCastIso.leftUnitor _).symm
  | assoc s t r => dsimp only [Word.transport]; exact isCast_assocNat _ _ _
  | assocInv s t r => dsimp only [Word.transport]; exact isCast_assocInvNat _ _ _
  | braid s t =>
      dsimp only [Word.transport]
      simp only [Obj.holes] at hs
      rcases Nat.eq_zero_or_pos s.holes with h0 | hpos
      · exact isCast_braidNat_of_eq_fst _ (Obj.hom_eq_eqToHom_of_holes_zero f s h0) _
      · have ht : t.holes = 0 := by omega
        exact isCast_braidNat_of_eq_snd _ _ (Obj.hom_eq_eqToHom_of_holes_zero f t ht)
  | @comp s t r g k ihg ihk =>
      dsimp only [Word.transport]
      have hk : t.holes ≤ 1 := by rw [← Word.holes_eq g]; exact hs
      refine IsCastIso.trans (IsCastIso.associator _ _ _).symm ?_
      refine IsCastIso.trans (IsCastIso.whiskerRightIso (ihg hs) _) ?_
      refine IsCastIso.trans (IsCastIso.associator _ _ _) ?_
      exact IsCastIso.trans (IsCastIso.whiskerLeftIso _ (ihk hk)) (IsCastIso.associator _ _ _).symm
  | @whiskerL p s t g ih =>
      dsimp only [Word.transport]
      simp only [Obj.holes] at hs
      have hsg : s.holes ≤ 1 := by omega
      refine IsCastIso.trans (isCast_tensor_mapComp_cubical_fst _ _ _).symm ?_
      refine IsCastIso.trans
        (IsCastIso.tensor_map₂_prod ((IsCastIso.rightUnitor _).trans (IsCastIso.leftUnitor _).symm) (ih hsg)) ?_
      rcases Nat.eq_zero_or_pos p.holes with h0 | hpos
      · -- `p` hole-free: `p.hom f` is a cast, the tensorator is cubical (`isCast_mapComp_id_left`)
        exact isCast_mapComp_id_left_of_eq _ _ _ (Obj.hom_eq_eqToHom_of_holes_zero f p h0) _
      · -- the hole is in `p`: `t` is hole-free, and the tensorator is the third factor of `interchanger (p.hom f) (g.fill X).eval`
        have ht : t.holes = 0 := by rw [← Word.holes_eq g]; omega
        exact isCast_mapComp_of_interchanger_of_eq_snd _ _ _ (Obj.hom_eq_eqToHom_of_holes_zero f t ht)
          (isCast_interchanger_word_snd (g.fill X) (p.hom f))
  | @whiskerR s t g q ih =>
      dsimp only [Word.transport]
      simp only [Obj.holes] at hs
      have hsg : s.holes ≤ 1 := by omega
      refine IsCastIso.trans ?_ (IsCastIso.trans
        (IsCastIso.tensor_map₂_prod (ih hsg) ((IsCastIso.rightUnitor _).trans (IsCastIso.leftUnitor _).symm))
        (isCast_tensor_mapComp_cubical_snd _ _ _))
      rcases Nat.eq_zero_or_pos q.holes with h0 | hpos
      · -- `q` hole-free: `q.hom f` is a cast, the tensorator is cubical (`isCast_mapComp_id_right`)
        exact (isCast_mapComp_id_right_of_eq _ _ _ (Obj.hom_eq_eqToHom_of_holes_zero f q h0)).symm
      · -- the hole is in `q`: `s` is hole-free, and the tensorator is the third factor of `interchanger (g.fill X').eval (q.hom f)`
        have hs0 : s.holes = 0 := by omega
        exact (isCast_mapComp_of_interchanger_of_eq_fst _ (Obj.hom_eq_eqToHom_of_holes_zero f s hs0) _ _
          (isCast_interchanger_word_fst (g.fill X') (q.hom f))).symm

end BraidedMonoidalBicategory

end Cattrace
