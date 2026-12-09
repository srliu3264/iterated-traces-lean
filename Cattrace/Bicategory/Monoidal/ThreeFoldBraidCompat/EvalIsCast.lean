import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Cells

/-! # EvalIsCast — every formal bookkeeping cell evaluates to a cast; `Cell.eval_unique`, `rebr`'s laws (P6 of coord/changes/rebr_refounding.md)

Module `Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast` (RULING_layering_linearity.md (a)): imports `Cells` (hence `Canonical`,
`Syntax` and the tool module `Quasistrict`). Under the quasistrict model every generator of `Cell` is a cast — `eqToIso` of a strictness
equation (the unitors and associator of `B`: `Bicategory.Strict`; the unit constraint and tensorator of `⊗` at identities: `tensor_mapId_eqToIso`,
the cubical fields; the interchange of a block with a braiding-free block: GM3 and `Word.eval_isCast_of_braids_nil`; the unit/counit of `a ⊣ a•`,
the pentagonator and the pseudonaturality cells of `a`, `a•`: `assocEquiv_eq`, `pentagonator_exists_eqToIso`; `b` at braiding-free words:
QS.2 `braidNat_id_fst/snd`; `ofBraidsEq`: by definition) — so `Cell.eval c` is a cast for every formal cell `c` (`Cell.eval_isCast`), two cells
between the same words evaluate to the same 2-cell (`Cell.eval_unique`, proof irrelevance of casts), `rebr` is a cast (`rebr_isCast`,
`rebr_eq_cast`) and the eight derived laws of `rebr` follow as before. Design (BRIEF_P6.md §2): one helper lemma per generator constructor
with explicit arguments (`isCast_cellEval_<K>`, proved by `dsimp only [Cell.eval]`, the equation lemma, never definitional unfolding);
`Cell.eval_isCast` only dispatches. Written by the second G4 hand against the landed library with the `IsGrayMonoid` stand-in and
meanwhile hypotheses (p6/EvalIsCast.lean, md5 42ca5758); ported to G1's set by the quasistrict worker: the copied `IsCast` section and
the Gray-level corollaries are G1's (`Quasistrict.lean`, same names; `isCast_map₂Iso_prod` is G1's `IsCastIso.tensor_map₂_prod`; the GM3
interchanger casts are G1's `isCast_blockInterchange_eqToHom_fst/snd` of the 21:11Z follow-up), the hypotheses `HB4`/`HB4'` are the
fields `braidNat_id_snd/fst`. -/
universe w v u w₂ v₂ u₂
open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory Cattrace.Quasistrict

namespace Cattrace

/-! ## The few monoidal corollaries the tool module does not have -/
namespace MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]
/-- The tensorator at `(U_Z, g), (U_Z, g')` is a cast (cubical, left). -/
theorem isCast_mapComp_id_left (Z : B) {Y Y' Y'' : B} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    IsCastIso ((tensorFun B).mapComp (𝟙 Z ×ₘ g) (𝟙 Z ×ₘ g')) :=
  IsCastIso.ofEq _ (IsGrayMonoid.tensor_mapComp_id_left Z g g')
/-- The tensorator at `(f, U_Z), (f', U_Z)` is a cast (cubical, right). -/
theorem isCast_mapComp_id_right {X X' X'' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (Z : B) :
    IsCastIso ((tensorFun B).mapComp (f ×ₘ 𝟙 Z) (f' ×ₘ 𝟙 Z)) :=
  IsCastIso.ofEq _ (IsGrayMonoid.tensor_mapComp_id_right f f' Z)

end MonoidalBicategory

namespace BraidedMonoidalBicategory
open MonoidalBicategory

section Shapes
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStruct B]

/-- `⊗` on 2-cells with an identity on the left (`tensorIsoR`) preserves casts. -/
theorem isCast_tensorIsoR {X X' Y Y' : B} (a : X ⟶ X') {k k' : Y ⟶ Y'} {e : k ≅ k'} (h : IsCastIso e) :
    IsCastIso (tensorIsoR a e) := IsCastIso.tensor_map₂_prod (IsCastIso.refl a) h
/-- `⊗` on 2-cells with an identity on the right (`tensorIsoL`) preserves casts. -/
theorem isCast_tensorIsoL {X X' Y Y' : B} {a a' : X ⟶ X'} {e : a ≅ a'} (h : IsCastIso e) (k : Y ⟶ Y') :
    IsCastIso (tensorIsoL e k) := IsCastIso.tensor_map₂_prod h (IsCastIso.refl k)
theorem isCast_tlIso (W : B) {X Y : B} {f g : X ⟶ Y} {e : f ≅ g} (h : IsCastIso e) : IsCastIso (tlIso W e) :=
  IsCastIso.tensor_map₂_prod (IsCastIso.refl (𝟙 W)) h
theorem isCast_trIso {X Y : B} {f g : X ⟶ Y} {e : f ≅ g} (h : IsCastIso e) (W : B) : IsCastIso (trIso e W) :=
  IsCastIso.tensor_map₂_prod h (IsCastIso.refl (𝟙 W))


end Shapes

/-! ## One helper lemma per generator constructor (`dsimp only [Cell.eval]`: the equation lemma) -/
section Generators
-- `BraidedMonoidalBicategoryHexStruct` (not `Struct`) only because G1's GM3 interchanger casts
-- `isCast_blockInterchange_eqToHom_fst/snd` (Quasistrict.lean, Braided section) are stated under it; nothing here uses the hexagons.
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

theorem isCast_cellEval_idComp {s t : Obj B} (w : Word s t) : IsCastIso (Cell.eval (Cell.idComp w)) := by
  dsimp only [Cell.eval]; exact IsCastIso.leftUnitor w.eval
theorem isCast_cellEval_compId {s t : Obj B} (w : Word s t) : IsCastIso (Cell.eval (Cell.compId w)) := by
  dsimp only [Cell.eval]; exact IsCastIso.rightUnitor w.eval
theorem isCast_cellEval_compAssoc {s t r q : Obj B} (u : Word s t) (v : Word t r) (w : Word r q) :
    IsCastIso (Cell.eval (Cell.compAssoc u v w)) := by
  dsimp only [Cell.eval]; exact IsCastIso.associator u.eval v.eval w.eval
theorem isCast_cellEval_whiskerLId (p s : Obj B) : IsCastIso (Cell.eval (Cell.whiskerLId p s)) := by
  dsimp only [Cell.eval]; exact isCast_mapId (p.eval, s.eval)
theorem isCast_cellEval_whiskerRId (s q : Obj B) : IsCastIso (Cell.eval (Cell.whiskerRId s q)) := by
  dsimp only [Cell.eval]; exact isCast_mapId (s.eval, q.eval)
theorem isCast_cellEval_whiskerLComp (p : Obj B) {s t r : Obj B} (u : Word s t) (v : Word t r) :
    IsCastIso (Cell.eval (Cell.whiskerLComp p u v)) := by
  dsimp only [Cell.eval]; exact isCast_tensorLeftComp p.eval u.eval v.eval
theorem isCast_cellEval_whiskerRComp {s t r : Obj B} (u : Word s t) (v : Word t r) (q : Obj B) :
    IsCastIso (Cell.eval (Cell.whiskerRComp u v q)) := by
  dsimp only [Cell.eval]; exact isCast_tensorRightComp u.eval v.eval q.eval
/-- The interchange of a block with a cast 1-cell on the left factor is a cast (G1's `isCast_blockInterchange_eqToHom_fst` for a
1-cell given with its cast equation, the form `Word.eval_isCast_of_braids_nil` delivers). -/
theorem isCast_blockInterchange_fst_of_eq {X X' Y Y' : B} {f : X ⟶ X'} (p : X = X') (hf : f = eqToHom p) (g : Y ⟶ Y') :
    IsCastIso (blockInterchange f g) := by
  subst hf; exact isCast_blockInterchange_eqToHom_fst p g
/-- The interchange of a block with a cast 1-cell on the right factor is a cast. -/
theorem isCast_blockInterchange_snd_of_eq {X X' Y Y' : B} (f : X ⟶ X') {g : Y ⟶ Y'} (p : Y = Y') (hg : g = eqToHom p) :
    IsCastIso (blockInterchange f g) := by
  subst hg; exact isCast_blockInterchange_eqToHom_snd f p
theorem isCast_cellEval_interchange {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (h : u.braids = [] ∨ v.braids = []) :
    IsCastIso (Cell.eval (Cell.interchange u v h)) := by
  dsimp only [Cell.eval]
  rcases h with hu | hv
  · obtain ⟨p, hp⟩ := Word.eval_isCast_of_braids_nil u hu
    exact (isCast_blockInterchange_fst_of_eq p hp v.eval).symm
  · obtain ⟨p, hp⟩ := Word.eval_isCast_of_braids_nil v hv
    exact (isCast_blockInterchange_snd_of_eq u.eval p hp).symm
theorem isCast_cellEval_assocUnit (s t r : Obj B) : IsCastIso (Cell.eval (Cell.assocUnit s t r)) := by
  dsimp only [Cell.eval]; exact isCast_assocUnit s.eval t.eval r.eval
theorem isCast_cellEval_assocCounit (s t r : Obj B) : IsCastIso (Cell.eval (Cell.assocCounit s t r)) := by
  dsimp only [Cell.eval]; exact isCast_assocCounit s.eval t.eval r.eval
theorem isCast_cellEval_pentagon (s t r q : Obj B) : IsCastIso (Cell.eval (Cell.pentagon s t r q)) := by
  dsimp only [Cell.eval]; exact isCast_pentagonator s.eval t.eval r.eval q.eval
theorem isCast_cellEval_assocNatL {s s' : Obj B} (u : Word s s') (t r : Obj B) : IsCastIso (Cell.eval (Cell.assocNatL u t r)) := by
  dsimp only [Cell.eval]
  exact (isCast_assocNat u.eval (𝟙 t.eval) (𝟙 r.eval)).trans
    ((isCast_tensorIsoR u.eval (isCast_mapId (t.eval, r.eval))).whiskerLeftIso (assoc _ _ _))
theorem isCast_cellEval_assocNatM (s : Obj B) {t t' : Obj B} (v : Word t t') (r : Obj B) :
    IsCastIso (Cell.eval (Cell.assocNatM s v r)) := by
  dsimp only [Cell.eval]; exact isCast_assocNat (𝟙 s.eval) v.eval (𝟙 r.eval)
theorem isCast_cellEval_assocNatR (s t : Obj B) {r r' : Obj B} (w : Word r r') : IsCastIso (Cell.eval (Cell.assocNatR s t w)) := by
  dsimp only [Cell.eval]
  exact ((isCast_tensorIsoL (isCast_mapId (s.eval, t.eval)).symm w.eval).whiskerRightIso (assoc _ _ _)).trans
    (isCast_assocNat (𝟙 s.eval) (𝟙 t.eval) w.eval)
theorem isCast_cellEval_assocInvNatL {s s' : Obj B} (u : Word s s') (t r : Obj B) :
    IsCastIso (Cell.eval (Cell.assocInvNatL u t r)) := by
  dsimp only [Cell.eval]
  exact ((isCast_tensorIsoR u.eval (isCast_mapId (t.eval, r.eval)).symm).whiskerRightIso (assocInv _ _ _)).trans
    (isCast_assocInvNat u.eval (𝟙 t.eval) (𝟙 r.eval))
theorem isCast_cellEval_assocInvNatM (s : Obj B) {t t' : Obj B} (v : Word t t') (r : Obj B) :
    IsCastIso (Cell.eval (Cell.assocInvNatM s v r)) := by
  dsimp only [Cell.eval]; exact isCast_assocInvNat (𝟙 s.eval) v.eval (𝟙 r.eval)
theorem isCast_cellEval_assocInvNatR (s t : Obj B) {r r' : Obj B} (w : Word r r') :
    IsCastIso (Cell.eval (Cell.assocInvNatR s t w)) := by
  dsimp only [Cell.eval]
  exact (isCast_assocInvNat (𝟙 s.eval) (𝟙 t.eval) w.eval).trans
    ((isCast_tensorIsoL (isCast_mapId (s.eval, t.eval)) w.eval).whiskerLeftIso (assocInv _ _ _))

/-- The 29th generator is the cast by definition. -/
theorem isCast_cellEval_ofBraidsEq {s t : Obj B} {w₁ w₂ : Word s t} (h : w₁.braids = w₂.braids) :
    IsCastIso (Cell.eval (Cell.ofBraidsEq h)) := by
  dsimp only [Cell.eval]; exact IsCastIso.eqToIso _

end Generators

/-! ## The two generators at the braiding (QS.2: the fields `braidNat_id_snd`, `braidNat_id_fst` of `BraidedMonoidalBicategoryHexStruct`) -/
section GeneratorsBraid
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

theorem isCast_cellEval_braidNatL {s s' : Obj B} (u : Word s s') (hu : u.braids = []) (t : Obj B) :
    IsCastIso (Cell.eval (Cell.braidNatL u hu t)) := by
  dsimp only [Cell.eval]; exact isCast_braidNat_id_snd u.eval
theorem isCast_cellEval_braidNatR (s : Obj B) {t t' : Obj B} (v : Word t t') (hv : v.braids = []) :
    IsCastIso (Cell.eval (Cell.braidNatR s v hv)) := by
  dsimp only [Cell.eval]; exact isCast_braidNat_id_fst v.eval

end GeneratorsBraid

/-! ## The induction, `Cell.eval_unique`, `rebr`'s laws -/
section Coherence
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **Every formal bookkeeping cell is a cast** (DAG node `lem_3_fold_braid_compat_assoc_bookkeeping`, uniqueness half, under the
quasistrict model): by induction over `Cell`, the structural cases by the closure of casts, every generator by its helper lemma. -/
theorem Cell.eval_isCast {s t : Obj B} {w₁ w₂ : Word s t} (c : Cell w₁ w₂) : IsCastIso c.eval := by
  induction c with
  | refl w => dsimp only [Cell.eval]; exact IsCastIso.refl _
  | symm c ih => dsimp only [Cell.eval]; exact ih.symm
  | trans c c' ih ih' => dsimp only [Cell.eval]; exact ih.trans ih'
  | compL u c ih => dsimp only [Cell.eval]; exact ih.whiskerLeftIso _
  | compR c u ih => dsimp only [Cell.eval]; exact ih.whiskerRightIso _
  | whiskerL p c ih => dsimp only [Cell.eval]; exact isCast_tlIso _ ih
  | whiskerR c q ih => dsimp only [Cell.eval]; exact isCast_trIso ih _
  | idComp w => exact isCast_cellEval_idComp w
  | compId w => exact isCast_cellEval_compId w
  | compAssoc u v w => exact isCast_cellEval_compAssoc u v w
  | whiskerLId p s => exact isCast_cellEval_whiskerLId p s
  | whiskerRId s q => exact isCast_cellEval_whiskerRId s q
  | whiskerLComp p u v => exact isCast_cellEval_whiskerLComp p u v
  | whiskerRComp u v q => exact isCast_cellEval_whiskerRComp u v q
  | interchange u v h => exact isCast_cellEval_interchange u v h
  | assocUnit s t r => exact isCast_cellEval_assocUnit s t r
  | assocCounit s t r => exact isCast_cellEval_assocCounit s t r
  | pentagon s t r q => exact isCast_cellEval_pentagon s t r q
  | assocNatL u t r => exact isCast_cellEval_assocNatL u t r
  | assocNatM s v r => exact isCast_cellEval_assocNatM s v r
  | assocNatR s t w => exact isCast_cellEval_assocNatR s t w
  | assocInvNatL u t r => exact isCast_cellEval_assocInvNatL u t r
  | assocInvNatM s v r => exact isCast_cellEval_assocInvNatM s v r
  | assocInvNatR s t w => exact isCast_cellEval_assocInvNatR s t w
  | braidNatL u hu t => exact isCast_cellEval_braidNatL u hu t
  | braidNatR s v hv => exact isCast_cellEval_braidNatR s v hv
  | ofBraidsEq h => exact isCast_cellEval_ofBraidsEq h

/-- **The quasistrict bookkeeping, uniqueness** (DAG node `lem_3_fold_braid_compat_assoc_bookkeeping`, status blocked on
`coord/HUMAN.md` question 1): any two formal bookkeeping cells between the same two coherence words evaluate to the same
2-cell of `B`. This is the uniqueness half of Gurski's coherence theorem for braided monoidal bicategories (Theorem
cohbmb2, Corollary uniqueiso2 of `literature/gurski-loop-spaces-coherence/`): in the free braided monoidal bicategory on
the strands every diagram of constraint 2-cells between two coherence 1-cells with the same underlying braid commutes,
and both cells are the images of such diagrams under the strict braided functor to `B` sending each strand to its 0-cell.
In the quasistrict model (option (B)) it is the coherence of the unit constraint and the tensorator at identities
(`lem_tensorator_natural`, the pseudofunctor axioms of `⊗`). It is the statement the chains need from coherence: with it
`rebr w₁ w₂` equals every explicit (E3) composite between the two words (`rebr_eq_cell`), and the bookkeeping cells form a
groupoid compatible with whiskering (`rebr_refl`, `rebr_trans`, `rebr_symm`, `rebr_compL`, `rebr_compR`, `rebr_whiskerL`,
`rebr_whiskerR`). -/
theorem Cell.eval_unique {s t : Obj B} {w₁ w₂ : Word s t} (c c' : Cell w₁ w₂) : c.eval = c'.eval :=
  IsCastIso.ext (Cell.eval_isCast c) (Cell.eval_isCast c')

/-- `rebr w₁ w₂` is the 2-cell of every formal bookkeeping cell between `w₁` and `w₂` (`Cell.eval_unique`). -/
theorem rebr_eq_cell {s t : Obj B} {w₁ w₂ : Word s t} (c : Cell w₁ w₂) (h : w₁.braids = w₂.braids) :
    rebr w₁ w₂ h = c.eval :=
  Cell.eval_unique _ _

/-- `rebr w w` is the identity. -/
theorem rebr_refl {s t : Obj B} (w : Word s t) : rebr w w = Iso.refl _ :=
  rebr_eq_cell (Cell.refl w) rfl

/-- The bookkeeping cells compose: `rebr w₁ w₂ ≪≫ rebr w₂ w₃ = rebr w₁ w₃`. -/
theorem rebr_trans {s t : Obj B} (w₁ w₂ w₃ : Word s t) (h₁₂ : w₁.braids = w₂.braids) (h₂₃ : w₂.braids = w₃.braids) :
    rebr w₁ w₂ h₁₂ ≪≫ rebr w₂ w₃ h₂₃ = rebr w₁ w₃ (h₁₂.trans h₂₃) :=
  (rebr_eq_cell (Cell.trans (threeFoldBraid_quasistrictBookkeeping w₁ w₂ h₁₂).some
    (threeFoldBraid_quasistrictBookkeeping w₂ w₃ h₂₃).some) _).symm

/-- The inverse of a bookkeeping cell is the bookkeeping cell backwards. -/
theorem rebr_symm {s t : Obj B} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids) :
    (rebr w₁ w₂ h).symm = rebr w₂ w₁ h.symm :=
  (rebr_eq_cell (Cell.symm (threeFoldBraid_quasistrictBookkeeping w₁ w₂ h).some) _).symm

/-- The bookkeeping cell of `u ⊙ w₁`, `u ⊙ w₂` is that of `w₁`, `w₂` whiskered. -/
theorem rebr_compL {r s t : Obj B} (u : Word r s) (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids)
    (h' : (u.comp w₁).braids = (u.comp w₂).braids) :
    rebr (u.comp w₁) (u.comp w₂) h' = whiskerLeftIso u.eval (rebr w₁ w₂ h) :=
  rebr_eq_cell (Cell.compL u (threeFoldBraid_quasistrictBookkeeping w₁ w₂ h).some) h'

/-- The bookkeeping cell of `w₁ ⊙ u`, `w₂ ⊙ u` is that of `w₁`, `w₂` whiskered. -/
theorem rebr_compR {s t r : Obj B} (w₁ w₂ : Word s t) (u : Word t r) (h : w₁.braids = w₂.braids)
    (h' : (w₁.comp u).braids = (w₂.comp u).braids) :
    rebr (w₁.comp u) (w₂.comp u) h' = whiskerRightIso (rebr w₁ w₂ h) u.eval :=
  rebr_eq_cell (Cell.compR (threeFoldBraid_quasistrictBookkeeping w₁ w₂ h).some u) h'

/-- The bookkeeping cell of `U_p ⊗ w₁`, `U_p ⊗ w₂` is that of `w₁`, `w₂` tensored. -/
theorem rebr_whiskerL (p : Obj B) {s t : Obj B} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids)
    (h' : (Word.whiskerL p w₁).braids = (Word.whiskerL p w₂).braids) :
    rebr (Word.whiskerL p w₁) (Word.whiskerL p w₂) h' = tlIso p.eval (rebr w₁ w₂ h) :=
  rebr_eq_cell (Cell.whiskerL p (threeFoldBraid_quasistrictBookkeeping w₁ w₂ h).some) h'

/-- The bookkeeping cell of `w₁ ⊗ U_q`, `w₂ ⊗ U_q` is that of `w₁`, `w₂` tensored. -/
theorem rebr_whiskerR {s t : Obj B} (w₁ w₂ : Word s t) (q : Obj B) (h : w₁.braids = w₂.braids)
    (h' : (Word.whiskerR w₁ q).braids = (Word.whiskerR w₂ q).braids) :
    rebr (Word.whiskerR w₁ q) (Word.whiskerR w₂ q) h' = trIso (rebr w₁ w₂ h) q.eval :=
  rebr_eq_cell (Cell.whiskerR (threeFoldBraid_quasistrictBookkeeping w₁ w₂ h).some q) h'

/-- The bookkeeping cell `rebr w₁ w₂` is a cast. -/
theorem rebr_isCast {s t : Obj B} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids) : IsCastIso (rebr w₁ w₂ h) :=
  Cell.eval_isCast _

/-- `rebr w₁ w₂` is the canonical cast of `Word.eval_eq_of_braids_eq`. -/
theorem rebr_eq_cast {s t : Obj B} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids) :
    rebr w₁ w₂ h = eqToIso (Word.eval_eq_of_braids_eq w₁ w₂ h) := by
  rw [rebr_eq_cell (Cell.ofBraidsEq h) h]
  dsimp only [Cell.eval]

end Coherence
end BraidedMonoidalBicategory
end Cattrace
