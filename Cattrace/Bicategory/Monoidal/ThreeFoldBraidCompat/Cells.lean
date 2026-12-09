import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Canonical
import Cattrace.Bicategory.Monoidal.Quasistrict

/-!
# The formal bookkeeping cells `Cell`, their evaluation, the existence theorem and `rebr` (P2 of `coord/changes/rebr_refounding.md`)

Moved from `ThreeFoldBraidCompat.Words` (whose text this was, lines 166-276 of the landed module) with ONE change: `Cell` has the
29th generator `ofBraidsEq`, evaluating to the cast `eqToIso (Word.eval_eq_of_braids_eq _ _ h)` of `Canonical`, so that the
existence theorem `threeFoldBraid_quasistrictBookkeeping` is proved by `⟨Cell.ofBraidsEq h⟩` with its name and type unchanged;
`rebr` is unchanged in text. Every other declaration is byte-identical to the landed one. Users import `Words`, which imports
this module: no user changes.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod Cattrace.Quasistrict

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section Cells

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStruct B]

/-- **The formal bookkeeping 2-cells** between two coherence words: the (E3) cells of DAG node
`lem_3_fold_braid_compat_assoc_bookkeeping`, as syntax. A `Cell w₁ w₂` is a composite (`refl`, `symm`, `trans`), whiskered by
words (`compL`, `compR`) and by tensor words (`whiskerL`, `whiskerR`), of the generators: the unitors and associator of `B`
for `⊙` (`idComp`, `compId`, `compAssoc`); the unit constraint `ι` of `⊗` at identities (`whiskerLId`, `whiskerRId`), its
tensorator `χ` at pairs with an identity (`whiskerLComp`, `whiskerRComp`) and the interchanger of a block with a
braiding-free block (`interchange`); the unit and counit of the adjoint equivalence `a ⊣ a•` (`assocUnit`, `assocCounit`);
the pentagonator `π` (`pentagon`); the pseudonaturality 2-cells of `a` and `a•` in each argument (`assocNat*`,
`assocInvNat*`); and the pseudonaturality 2-cells of `b` at braiding-free words (`braidNat*`). Every generator relates two
words with the same positioned braidings (`Word.braids`); the hexagon modifications `R`, `S`, the syllepsis `ν`, the
pseudonaturality of `b` at braidings and the interchange of two braidings are not (E3) cells: they change the positioned
braidings and the chains use them explicitly. Under the quasistrict model (`coord/changes/quasistrict.md`,
`coord/changes/rebr_refounding.md`) there is one more generator, `ofBraidsEq`: the cast between two words with the same
positioned braidings, the strict form of an (E3) rebracketing (in a quasistrict `B` the two words are one 1-cell,
`Word.eval_eq_of_braids_eq`). -/
inductive Cell : ∀ {s t : Obj B}, Word s t → Word s t → Type u
  | refl {s t : Obj B} (w : Word s t) : Cell w w
  | symm {s t : Obj B} {w₁ w₂ : Word s t} : Cell w₁ w₂ → Cell w₂ w₁
  | trans {s t : Obj B} {w₁ w₂ w₃ : Word s t} : Cell w₁ w₂ → Cell w₂ w₃ → Cell w₁ w₃
  | compL {r s t : Obj B} (u : Word r s) {w₁ w₂ : Word s t} : Cell w₁ w₂ → Cell (u.comp w₁) (u.comp w₂)
  | compR {s t r : Obj B} {w₁ w₂ : Word s t} : Cell w₁ w₂ → (u : Word t r) → Cell (w₁.comp u) (w₂.comp u)
  | whiskerL (p : Obj B) {s t : Obj B} {w₁ w₂ : Word s t} : Cell w₁ w₂ → Cell (Word.whiskerL p w₁) (Word.whiskerL p w₂)
  | whiskerR {s t : Obj B} {w₁ w₂ : Word s t} : Cell w₁ w₂ → (q : Obj B) → Cell (Word.whiskerR w₁ q) (Word.whiskerR w₂ q)
  | idComp {s t : Obj B} (w : Word s t) : Cell ((Word.id s).comp w) w
  | compId {s t : Obj B} (w : Word s t) : Cell (w.comp (Word.id t)) w
  | compAssoc {s t r q : Obj B} (u : Word s t) (v : Word t r) (w : Word r q) : Cell ((u.comp v).comp w) (u.comp (v.comp w))
  | whiskerLId (p s : Obj B) : Cell (Word.whiskerL p (Word.id s)) (Word.id (p.tensor s))
  | whiskerRId (s q : Obj B) : Cell (Word.whiskerR (Word.id s) q) (Word.id (s.tensor q))
  | whiskerLComp (p : Obj B) {s t r : Obj B} (u : Word s t) (v : Word t r) :
      Cell ((Word.whiskerL p u).comp (Word.whiskerL p v)) (Word.whiskerL p (u.comp v))
  | whiskerRComp {s t r : Obj B} (u : Word s t) (v : Word t r) (q : Obj B) :
      Cell ((Word.whiskerR u q).comp (Word.whiskerR v q)) (Word.whiskerR (u.comp v) q)
  | interchange {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (h : u.braids = [] ∨ v.braids = []) :
      Cell ((Word.whiskerR u t).comp (Word.whiskerL s' v)) ((Word.whiskerL s v).comp (Word.whiskerR u t'))
  | assocUnit (s t r : Obj B) : Cell (Word.id ((s.tensor t).tensor r)) ((Word.assoc s t r).comp (Word.assocInv s t r))
  | assocCounit (s t r : Obj B) : Cell ((Word.assocInv s t r).comp (Word.assoc s t r)) (Word.id (s.tensor (t.tensor r)))
  | pentagon (s t r q : Obj B) :
      Cell ((Word.whiskerR (Word.assoc s t r) q).comp ((Word.assoc s (t.tensor r) q).comp (Word.whiskerL s (Word.assoc t r q))))
        ((Word.assoc (s.tensor t) r q).comp (Word.assoc s t (r.tensor q)))
  | assocNatL {s s' : Obj B} (u : Word s s') (t r : Obj B) :
      Cell ((Word.whiskerR (Word.whiskerR u t) r).comp (Word.assoc s' t r)) ((Word.assoc s t r).comp (Word.whiskerR u (t.tensor r)))
  | assocNatM (s : Obj B) {t t' : Obj B} (v : Word t t') (r : Obj B) :
      Cell ((Word.whiskerR (Word.whiskerL s v) r).comp (Word.assoc s t' r)) ((Word.assoc s t r).comp (Word.whiskerL s (Word.whiskerR v r)))
  | assocNatR (s t : Obj B) {r r' : Obj B} (w : Word r r') :
      Cell ((Word.whiskerL (s.tensor t) w).comp (Word.assoc s t r')) ((Word.assoc s t r).comp (Word.whiskerL s (Word.whiskerL t w)))
  | assocInvNatL {s s' : Obj B} (u : Word s s') (t r : Obj B) :
      Cell ((Word.whiskerR u (t.tensor r)).comp (Word.assocInv s' t r)) ((Word.assocInv s t r).comp (Word.whiskerR (Word.whiskerR u t) r))
  | assocInvNatM (s : Obj B) {t t' : Obj B} (v : Word t t') (r : Obj B) :
      Cell ((Word.whiskerL s (Word.whiskerR v r)).comp (Word.assocInv s t' r)) ((Word.assocInv s t r).comp (Word.whiskerR (Word.whiskerL s v) r))
  | assocInvNatR (s t : Obj B) {r r' : Obj B} (w : Word r r') :
      Cell ((Word.whiskerL s (Word.whiskerL t w)).comp (Word.assocInv s t r')) ((Word.assocInv s t r).comp (Word.whiskerL (s.tensor t) w))
  | braidNatL {s s' : Obj B} (u : Word s s') (hu : u.braids = []) (t : Obj B) :
      Cell ((Word.whiskerR u t).comp (Word.braid s' t)) ((Word.braid s t).comp (Word.whiskerL t u))
  | braidNatR (s : Obj B) {t t' : Obj B} (v : Word t t') (hv : v.braids = []) :
      Cell ((Word.whiskerL s v).comp (Word.braid s t')) ((Word.braid s t).comp (Word.whiskerR v s))
  | ofBraidsEq {s t : Obj B} {w₁ w₂ : Word s t} (h : w₁.braids = w₂.braids) : Cell w₁ w₂

/-- The 2-cell of `B` of a formal bookkeeping cell: each generator is the structure cell it names (`assocUnit`,
`assocCounit`, `pentagonator`, `assocNat`, `assocInvNat`, `braidNat`, `(tensorFun B).mapId`, `tensorLeftComp`,
`tensorRightComp`, `blockInterchange`, the unitors and associator of `B`), with the unit constraint `ι` where a word
writes `U_{t ⊗ r}` for `U_t ⊗ U_r`. -/
noncomputable def Cell.eval : ∀ {s t : Obj B} {w₁ w₂ : Word s t}, Cell w₁ w₂ → (w₁.eval ≅ w₂.eval)
  | _, _, _, _, .refl _ => Iso.refl _
  | _, _, _, _, .symm c => c.eval.symm
  | _, _, _, _, .trans c c' => c.eval ≪≫ c'.eval
  | _, _, _, _, .compL u c => whiskerLeftIso u.eval c.eval
  | _, _, _, _, .compR c u => whiskerRightIso c.eval u.eval
  | _, _, _, _, .whiskerL p c => tlIso p.eval c.eval
  | _, _, _, _, .whiskerR c q => trIso c.eval q.eval
  | _, _, _, _, .idComp w => λ_ w.eval
  | _, _, _, _, .compId w => ρ_ w.eval
  | _, _, _, _, .compAssoc u v w => α_ u.eval v.eval w.eval
  | _, _, _, _, .whiskerLId p s => (tensorFun B).mapId (p.eval, s.eval)
  | _, _, _, _, .whiskerRId s q => (tensorFun B).mapId (s.eval, q.eval)
  | _, _, _, _, .whiskerLComp p u v => tensorLeftComp p.eval u.eval v.eval
  | _, _, _, _, .whiskerRComp u v q => tensorRightComp u.eval v.eval q.eval
  | _, _, _, _, .interchange u v _ => (blockInterchange u.eval v.eval).symm
  | _, _, _, _, .assocUnit s t r => MonoidalBicategory.assocUnit s.eval t.eval r.eval
  | _, _, _, _, .assocCounit s t r => MonoidalBicategory.assocCounit s.eval t.eval r.eval
  | _, _, _, _, .pentagon s t r q => MonoidalBicategory.pentagonator s.eval t.eval r.eval q.eval
  | _, _, _, _, .assocNatL u t r =>
      assocNat u.eval (𝟙 t.eval) (𝟙 r.eval) ≪≫
        whiskerLeftIso (assoc _ _ _) (tensorIsoR u.eval ((tensorFun B).mapId (t.eval, r.eval)))
  | _, _, _, _, .assocNatM s v r => assocNat (𝟙 s.eval) v.eval (𝟙 r.eval)
  | _, _, _, _, .assocNatR s t w =>
      whiskerRightIso (tensorIsoL ((tensorFun B).mapId (s.eval, t.eval)).symm w.eval) (assoc _ _ _) ≪≫
        assocNat (𝟙 s.eval) (𝟙 t.eval) w.eval
  | _, _, _, _, .assocInvNatL u t r =>
      whiskerRightIso (tensorIsoR u.eval ((tensorFun B).mapId (t.eval, r.eval)).symm) (assocInv _ _ _) ≪≫
        assocInvNat u.eval (𝟙 t.eval) (𝟙 r.eval)
  | _, _, _, _, .assocInvNatM s v r => assocInvNat (𝟙 s.eval) v.eval (𝟙 r.eval)
  | _, _, _, _, .assocInvNatR s t w =>
      assocInvNat (𝟙 s.eval) (𝟙 t.eval) w.eval ≪≫
        whiskerLeftIso (assocInv _ _ _) (tensorIsoL ((tensorFun B).mapId (s.eval, t.eval)) w.eval)
  | _, _, _, _, .braidNatL u _ t => braidNat u.eval (𝟙 t.eval)
  | _, _, _, _, .braidNatR s v _ => braidNat (𝟙 s.eval) v.eval
  | _, _, _, _, .ofBraidsEq h => eqToIso (Word.eval_eq_of_braids_eq _ _ h)

/-- **The quasistrict bookkeeping, existence** (DAG node `lem_3_fold_braid_compat_assoc_bookkeeping`): two coherence words
with the same source, target and positioned braidings are related by a formal bookkeeping cell. In the quasistrict model the
two words are one 1-cell (`Word.eval_eq_of_braids_eq`, `Canonical`), and the generator `Cell.ofBraidsEq` is that cast; so the
cell exists by construction (the (E3)-syntactic existence, the existence half of Gurski's braided coherence, is not needed and
not claimed). Only its data are used (`rebr`), through `Classical.choice`; what pins the choice down is `Cell.eval_unique`
(`EvalIsCast`), by which every formal cell is the same cast. -/
theorem threeFoldBraid_quasistrictBookkeeping {s t : Obj B} (w₁ w₂ : Word s t)
    (h : w₁.braids = w₂.braids) : Nonempty (Cell w₁ w₂) :=
  ⟨Cell.ofBraidsEq h⟩

/-- The bookkeeping cell between two coherence words with the same positioned braidings: the 2-cell of the formal cell
that `threeFoldBraid_quasistrictBookkeeping` provides. By `Cell.eval_unique` it is the 2-cell of every formal cell between
the two words. -/
noncomputable def rebr {s t : Obj B} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids := by rfl) :
    w₁.eval ≅ w₂.eval :=
  (threeFoldBraid_quasistrictBookkeeping w₁ w₂ h).some.eval

end Cells

end Cattrace.BraidedMonoidalBicategory
