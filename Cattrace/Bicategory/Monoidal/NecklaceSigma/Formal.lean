import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidWords
import Cattrace.Bicategory.Monoidal.NecklaceSigma.LetterRelations

/-!
# The formal carrier of the Σ-gallery coherence theorem (`lem_necklace_sigma_coherence`): events, strand poset, linear
extensions, galleries; interpretations, spellings, `eval`, the swap cell

Skeleton (G2 worker s2core, 2026-11-12; repaired 2026-11-17 — braid cells are formal words of adjacent letters on the arrangements,
stackings are nodup, a chain ends with its final braid word, windows are spelled layouts (ruling of 2026-11-17 on et's, cb's and G4 F2's findings; proofs-only re-land with the texts of G1 CR, G4 F1/F2, G2 et; split 2026-11-17: the braid words are `NecklaceSigma/BraidWords.lean` (imported here), their relations and D6 `NecklaceSigma/LetterRelations.lean`, texts verbatim); names fixed in lean/.sandbox/G2/truthcheck/s2_core/formal/NAMES.md and relayed to G1 (the
Matsumoto node `lem_matsumoto_adjacent_transpositions`, over `List (Pos n)` / `Equiv.Perm (Ev n)`) and G3 (the layout node
`lem_sigma_swap_layout_independence`, over `Spelling`)). Definitions only; every fact a definition needs is a named theorem with its
docstring (proofs follow with the nodes). Convention: `n` adjacent positions, `n + 1` events (`Fin.castSucc`/`Fin.succ` form).

## Layers
* `Cattrace.Combinatorics` (G1's module `MatsumotoFin`, imported, nothing of it restated): events `Ev n = Fin (n+1)`, positions `Pos n = Fin n`, the
  generators `adjSwap`, words and their product `wordProd : List (Pos n) → Equiv.Perm (Ev n)`, `inversions` (POSITION pairs), `invLength`,
  `IsReducedWord`, `sortPair`, `exchangedFrom` (the pairs of events a word exchanges), the moves `BraidStep`/`MatsumotoStep`.
* `Cattrace.NecklaceSigma` (module `Cattrace.Combinatorics.NecklaceGallery`, imported) — combinatorial: the strand `Routing`, the strand poset `Prec` (transitive closure, decidable through `reach`), `Order n = Equiv.Perm (Ev n)`
  (position ↦ event), `IsLinearExtension`, `Admissible`, `swapPos`, galleries `List (Pos n)` with `applyGallery`, `IsGallery`, `swappedPairs`.
* `Cattrace.MonoidalBicategory.NecklaceSigma` — semantic, over `[SymmetricMonoidalBicategory B]`: `tensorStrands`, `Interp` (events as
  1-cells, no adjunction data), `Chain`/`Spelling` (the layout AS DATA: stackings and braid cells per event), `Spelling.eval`,
  `standardWindow`, `swapCellSp`, `evalGallery`.
-/

universe w v u

/-! ## 4. The semantic layer: interpretations, spellings (the layout as data), `eval`, the swap cell -/

namespace Cattrace.MonoidalBicategory.NecklaceSigma

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
  Cattrace.BraidedMonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- An interpretation of a routing: the strands' 0-cells and each event as a 1-cell from the tensor of its input strands to the tensor
of its output strands (sources, sinks, boxes, bundled events — any 1-cell; NO adjunction data). -/
structure Interp (r : Routing n m) (B : Type u) [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] where
  obj : Strand m → B
  cell : ∀ e : Ev n, tensorStrands obj (r.inputs e) ⟶ tensorStrands obj (r.outputs e)

variable {r : Routing n m}

/-! ### Chains: the layout as data -/

/-- An event placed on a stacking: the other strands `rest` at that moment, a 1-cell `pre` bringing the event's inputs to the bottom of
the stacking, and a 1-cell `post` placing its outputs (the insertion height, the engine's `pos`/`src_above`) — the LAYOUT as data. The
empty chain is a final re-layout `β` (the word's output arrangement). -/
inductive Chain (I : Interp r B) : List (Ev n) → List (Strand m) → List (Strand m) → Type (max u v)
  | nil {σ τ : List (Strand m)} (β : tensorStrands I.obj σ ⟶ tensorStrands I.obj τ) : Chain I [] σ τ
  | cons {es : List (Ev n)} {σ σ' τ : List (Strand m)} (e : Ev n) (rest : List (Strand m))
      (pre : tensorStrands I.obj σ ⟶ tensorStrands I.obj (r.inputs e ++ rest))
      (post : tensorStrands I.obj (r.outputs e ++ rest) ⟶ tensorStrands I.obj σ')
      (c : Chain I es σ' τ) : Chain I (e :: es) σ τ

/-- The event's 1-cell on the arrangement `inputs ++ rest`, through the `tensorStrands_append` casts. -/
def placed (I : Interp r B) (e : Ev n) (rest : List (Strand m)) :
    tensorStrands I.obj (r.inputs e ++ rest) ⟶ tensorStrands I.obj (r.outputs e ++ rest) :=
  eqToHom (tensorStrands_append I.obj _ _) ≫ (I.cell e ⊗ₘ 𝟙 (tensorStrands I.obj rest)) ≫
    eqToHom (tensorStrands_append I.obj _ _).symm

/-- A braid word on the rest, whiskered under a block of strands, between the `tensorStrands_append` casts. -/
def whiskerRest (obj : Strand m → B) (ins : List (Strand m)) {ρ ρ' : List (Strand m)}
    (γ : tensorStrands obj ρ ⟶ tensorStrands obj ρ') : tensorStrands obj (ins ++ ρ) ⟶ tensorStrands obj (ins ++ ρ') :=
  eqToHom (tensorStrands_append obj ins ρ) ≫ (𝟙 (tensorStrands obj ins) ⊗ₘ γ) ≫ eqToHom (tensorStrands_append obj ins ρ').symm

/-- **The event slides past a braid word of the other strands** (R0 for `placed`). -/
theorem placed_slide (I : Interp r B) (e : Ev n) {ρ ρ' : List (Strand m)} {γ : tensorStrands I.obj ρ ⟶ tensorStrands I.obj ρ'}
    (hγ : IsBraidWord I.obj γ) :
    placed I e ρ ≫ whiskerRest I.obj (r.outputs e) γ = whiskerRest I.obj (r.inputs e) γ ≫ placed I e ρ' := by
  unfold placed whiskerRest
  have h := slide_of_isBraidWord hγ (I.cell e)
  simp only [Bicategory.Strict.assoc, eqToHom_trans_assoc, eqToHom_refl, Bicategory.Strict.id_comp]
  rw [← Bicategory.Strict.assoc (I.cell e ⊗ₘ 𝟙 _), h, Bicategory.Strict.assoc]

/-- The 1-cell of a spelled chain: `pre ≫ placed event ≫ post`, event by event, then the final re-layout. -/
def Chain.eval {I : Interp r B} : ∀ {es : List (Ev n)} {σ τ : List (Strand m)}, Chain I es σ τ →
    (tensorStrands I.obj σ ⟶ tensorStrands I.obj τ)
  | _, _, _, .nil β => β
  | _, _, _, .cons e rest pre post c => pre ≫ placed I e rest ≫ post ≫ c.eval

/-- A well-formed chain: every `pre`/`post` cell and the final cell are braid words on their arrangements. -/
inductive Chain.WF {I : Interp r B} : ∀ {es : List (Ev n)} {σ τ : List (Strand m)}, Chain I es σ τ → Prop
  | nil {σ τ : List (Strand m)} (β : tensorStrands I.obj σ ⟶ tensorStrands I.obj τ) (hβ : IsBraidWord I.obj β) : Chain.WF (.nil β)
  | cons {es : List (Ev n)} {σ σ' τ : List (Strand m)} (e : Ev n) (rest : List (Strand m))
      (pre : tensorStrands I.obj σ ⟶ tensorStrands I.obj (r.inputs e ++ rest))
      (post : tensorStrands I.obj (r.outputs e ++ rest) ⟶ tensorStrands I.obj σ')
      (c : Chain I es σ' τ) (hpre : IsBraidWord I.obj pre) (hpost : IsBraidWord I.obj post) (hc : Chain.WF c) :
      Chain.WF (.cons e rest pre post c)

/-- A chain with nodup stackings: no strand twice in any stacking (with `WF`, every arrangement is then nodup too). -/
inductive Chain.Nodup {I : Interp r B} : ∀ {es : List (Ev n)} {σ τ : List (Strand m)}, Chain I es σ τ → Prop
  | nil {σ τ : List (Strand m)} (β : tensorStrands I.obj σ ⟶ tensorStrands I.obj τ) (hσ : σ.Nodup) (hτ : τ.Nodup) : Chain.Nodup (.nil β)
  | cons {es : List (Ev n)} {σ σ' τ : List (Strand m)} (e : Ev n) (rest : List (Strand m))
      (pre : tensorStrands I.obj σ ⟶ tensorStrands I.obj (r.inputs e ++ rest))
      (post : tensorStrands I.obj (r.outputs e ++ rest) ⟶ tensorStrands I.obj σ')
      (c : Chain I es σ' τ) (hσ : σ.Nodup) (hc : Chain.Nodup c) : Chain.Nodup (.cons e rest pre post c)

/-- The first stacking of a nodup chain is nodup. -/
theorem Chain.Nodup.src_nodup {I : Interp r B} : ∀ {es : List (Ev n)} {σ τ : List (Strand m)} {c : Chain I es σ τ}, c.Nodup → σ.Nodup
  | _, _, _, _, .nil _ hσ _ => hσ
  | _, _, _, _, .cons _ _ _ _ _ hσ _ => hσ

/-- The last stacking of a nodup chain is nodup. -/
theorem Chain.Nodup.tgt_nodup {I : Interp r B} : ∀ {es : List (Ev n)} {σ τ : List (Strand m)} {c : Chain I es σ τ}, c.Nodup → τ.Nodup
  | _, _, _, _, .nil _ _ hτ => hτ
  | _, _, _, _, .cons _ _ _ _ _ _ hc => hc.tgt_nodup

/-- The chain with a further cell `γ` composed into its final re-layout. -/
def Chain.withEnd {I : Interp r B} : ∀ {es : List (Ev n)} {σ τ τ' : List (Strand m)}, Chain I es σ τ →
    (tensorStrands I.obj τ ⟶ tensorStrands I.obj τ') → Chain I es σ τ'
  | _, _, _, _, .nil β, γ => .nil (β ≫ γ)
  | _, _, _, _, .cons e rest pre post c, γ => .cons e rest pre post (c.withEnd γ)

theorem Chain.withEnd_eval {I : Interp r B} : ∀ {es : List (Ev n)} {σ τ τ' : List (Strand m)} (c : Chain I es σ τ)
    (γ : tensorStrands I.obj τ ⟶ tensorStrands I.obj τ'), (c.withEnd γ).eval = c.eval ≫ γ
  | _, _, _, _, .nil β, γ => rfl
  | _, _, _, _, .cons e rest pre post c, γ => by
    simp only [Chain.withEnd, Chain.eval, Chain.withEnd_eval c γ, Bicategory.Strict.assoc]

theorem Chain.WF.withEnd {I : Interp r B} : ∀ {es : List (Ev n)} {σ τ τ' : List (Strand m)} {c : Chain I es σ τ}
    (_hc : c.WF) {γ : tensorStrands I.obj τ ⟶ tensorStrands I.obj τ'} (_hγ : IsBraidWord I.obj γ), (c.withEnd γ).WF
  | _, _, _, _, _, .nil β hβ, _, hγ => Chain.WF.nil _ (hβ.comp hγ)
  | _, _, _, _, _, .cons e rest pre post c hpre hpost hc, _, hγ => Chain.WF.cons e rest pre post _ hpre hpost (hc.withEnd hγ)

theorem Chain.Nodup.withEnd {I : Interp r B} : ∀ {es : List (Ev n)} {σ τ τ' : List (Strand m)} {c : Chain I es σ τ}
    (_hc : c.Nodup) (_γ : tensorStrands I.obj τ ⟶ tensorStrands I.obj τ') (_hτ' : τ'.Nodup), (c.withEnd _γ).Nodup
  | _, _, _, _, _, .nil β hσ _, _, hτ' => Chain.Nodup.nil _ hσ hτ'
  | _, _, _, _, _, .cons e rest pre post c hσ hc, γ, hτ' => Chain.Nodup.cons e rest pre post _ hσ (hc.withEnd γ hτ')

/-- The induction behind `Chain.eval_eq_braid` (equation-compiler form): induction on the events; at each event the two `rest`s differ by a braid word
`γ` (`permCell`), `β ≫ pre'` and `pre ≫ (γ under the inputs)` agree by D6, the event slides past `γ` (`placed_slide`), `post ≫ β₁` and
`(γ under the outputs) ≫ post'` agree by D6, and the tails by the induction hypothesis. -/
private theorem Chain.eval_eq_braid_aux_s2 {I : Interp r B} :
    ∀ {es : List (Ev n)} {σ σ' τ : List (Strand m)} (c : Chain I es σ τ) (c' : Chain I es σ' τ), c.WF → c'.WF → c.Nodup → c'.Nodup →
      ∀ (β : tensorStrands I.obj σ ⟶ tensorStrands I.obj σ'), IsBraidWord I.obj β → c.eval = β ≫ c'.eval
  | _, _, _, _, .nil γ, .nil γ', .nil _ hγ, .nil _ hγ', .nil _ hσ _, _, β, hβ => IsBraidWord.eq_of_nodup hσ hγ (hβ.comp hγ')
  | _, _, _, _, .cons e rest pre post c₁, .cons _ rest' pre' post' c₁', .cons _ _ _ _ _ hpre hpost hc₁,
      .cons _ _ _ _ _ hpre' hpost' hc₁', .cons _ _ _ _ _ hσ hn₁, .cons _ _ _ _ _ hσ' hn₁', β, hβ => by
    have p1 : (r.inputs e ++ rest).Perm _ := hpre.perm
    have p1' : (r.inputs e ++ rest').Perm _ := hpre'.perm
    have pβ := hβ.perm
    have prest : rest.Perm rest' := (List.perm_append_left_iff _).mp (p1.trans (pβ.symm.trans p1'.symm))
    have hrest' : rest'.Nodup := (List.nodup_append.mp (p1'.nodup_iff.mpr hσ')).2.1
    obtain ⟨wγ, hwγ⟩ := exists_word_of_perm prest hrest'
    have hγ : IsBraidWord I.obj (arrWordCell I.obj rest wγ ≫ eqToHom (congrArg (tensorStrands I.obj) hwγ)) := ⟨wγ, hwγ, rfl⟩
    have hWin := IsBraidWord.whiskerLeft_append I.obj (r.inputs e) hγ
    have hWout := IsBraidWord.whiskerLeft_append I.obj (r.outputs e) hγ
    have e4 : β ≫ pre' = pre ≫ whiskerRest I.obj (r.inputs e) (arrWordCell I.obj rest wγ ≫ eqToHom (congrArg (tensorStrands I.obj) hwγ)) :=
      IsBraidWord.eq_of_nodup hσ (hβ.comp hpre') (hpre.comp hWin)
    have pσ₁ := hpost.perm
    have pσ₁' := hpost'.perm
    have hσ₁' := hn₁'.src_nodup
    have pq := pσ₁.trans ((prest.append_left (r.outputs e)).trans pσ₁'.symm)
    obtain ⟨wβ, hwβ⟩ := exists_word_of_perm pq hσ₁'
    have hβ₁ : IsBraidWord I.obj (arrWordCell I.obj _ wβ ≫ eqToHom (congrArg (tensorStrands I.obj) hwβ)) := ⟨wβ, hwβ, rfl⟩
    have hnod_out : (r.outputs e ++ rest).Nodup := pσ₁.nodup_iff.mp hn₁.src_nodup
    have e6 : post ≫ (arrWordCell I.obj _ wβ ≫ eqToHom (congrArg (tensorStrands I.obj) hwβ)) =
        whiskerRest I.obj (r.outputs e) (arrWordCell I.obj rest wγ ≫ eqToHom (congrArg (tensorStrands I.obj) hwγ)) ≫ post' :=
      IsBraidWord.eq_of_nodup hnod_out (hpost.comp hβ₁) (hWout.comp hpost')
    have ih' := Chain.eval_eq_braid_aux_s2 c₁ c₁' hc₁ hc₁' hn₁ hn₁' _ hβ₁
    show pre ≫ placed I e rest ≫ post ≫ c₁.eval = β ≫ pre' ≫ placed I e rest' ≫ post' ≫ c₁'.eval
    rw [ih', ← Bicategory.Strict.assoc post, e6, ← Bicategory.Strict.assoc β, e4, Bicategory.Strict.assoc,
      Bicategory.Strict.assoc, ← Bicategory.Strict.assoc (placed I e rest), placed_slide I e hγ, Bicategory.Strict.assoc]

/-- **S0, chain form** (PROVED 2026-11-17, s2core; `Chain.eval_eq_braid_aux_s2`): two well-formed nodup chains of one event list from permuted starts to one end differ by the braid word of
their starts: `c.eval = β ≫ c'.eval` for every braid word `β` between the starts. PROOF: induction on the events. At an event `e`, the
two `pre` cells end on `inputs ++ rest`, `inputs ++ rest'`; `β ≫ pre'` and `pre ≫ (𝟙 ⊗ γ)`, `γ` a braid word `rest → rest'`, are braid
words with one permutation on a nodup arrangement, hence equal (`IsBraidWord.eq_of_nodup`); the event passes the braid word `γ` of
the OTHER strands strictly (`placed e rest ≫ (𝟙 ⊗ γ) = (𝟙 ⊗ γ) ≫ placed e rest'`, by induction on `γ`'s letters from the tensorator at a
braid, QS.3 `tensorHom_braid_snd`, and the Gray tensor of 1-cells); then `(𝟙 ⊗ γ) ≫ post'` and `post ≫ β₁` are again braid words with one
permutation, with `β₁` the braid word between the next stackings, and the induction hypothesis applies to the tails. The final cells
are braid words between the same arrangements (`IsBraidWord.eq_of_nodup`). -/
theorem Chain.eval_eq_braid {I : Interp r B} {es : List (Ev n)} {σ σ' τ : List (Strand m)} (c : Chain I es σ τ) (c' : Chain I es σ' τ)
    (hc : c.WF) (hc' : c'.WF) (hn : c.Nodup) (hn' : c'.Nodup) (β : tensorStrands I.obj σ ⟶ tensorStrands I.obj σ')
    (hβ : IsBraidWord I.obj β) : c.eval = β ≫ c'.eval := by
  exact Chain.eval_eq_braid_aux_s2 c c' hc hc' hn hn' β hβ

/-- **S0, chain form, same start** ( `Chain.eval_eq_braid` with `β = 𝟙`): two well-formed nodup chains of one event list between
the same stackings are the same 1-cell. -/
theorem Chain.eval_eq {I : Interp r B} {es : List (Ev n)} {σ τ : List (Strand m)} (c c' : Chain I es σ τ)
    (hc : c.WF) (hc' : c'.WF) (hn : c.Nodup) (hn' : c'.Nodup) : c.eval = c'.eval := by
  rw [Chain.eval_eq_braid c c' hc hc' hn hn' (𝟙 _) (IsBraidWord.id _ _), Bicategory.Strict.id_comp]

/-- The events of an order, as a list, first to last. -/
def orderList (ℓ : Order n) : List (Ev n) := (List.finRange (n + 1)).map ℓ

/-- A spelling of the necklace word `ℓ`: a well-formed chain of its events, with nodup stackings, from the word's inputs to its outputs. -/
structure Spelling (I : Interp r B) (ℓ : Order n) where
  chain : Chain I (orderList ℓ) r.wordIn r.wordOut
  wf : chain.WF
  nodup : chain.Nodup

/-- The 1-cell of a spelling. -/
def Spelling.eval {I : Interp r B} {ℓ : Order n} (sp : Spelling I ℓ) :
    tensorStrands I.obj r.wordIn ⟶ tensorStrands I.obj r.wordOut := sp.chain.eval

/-- **S0 / B0 (PROVED 2026-11-17; node `lem_sigma_swap_layout_independence`)**: two spellings of one word are the same 1-cell — `Chain.eval_eq` for
the two chains (braid words with one permutation on nodup arrangements are equal, an event passes the braid words of other strands
strictly, a pair inserted at another height differs by a braid letter pushed to the consuming event and absorbed there —
`src_height_independent`, the B0 `src_above` check of 2026-11-17). -/
theorem Spelling.eval_eq {I : Interp r B} {ℓ : Order n} (sp sp' : Spelling I ℓ) : sp.eval = sp'.eval := by
  exact Chain.eval_eq sp.chain sp'.chain sp.wf sp'.wf sp.nodup sp'.nodup

/-- **S0 across propositionally equal orders**: two spellings whose words are equal as orders have the same 1-cell (the final re-spelling
of a `GalleryEval` between galleries of distinct words rests on it). -/
theorem Spelling.eval_eq_of_order_eq {I : Interp r B} {ℓ ℓ' : Order n} (h : ℓ = ℓ') (sp : Spelling I ℓ) (sp' : Spelling I ℓ') :
    sp.eval = sp'.eval := by
  subst h
  exact Spelling.eval_eq sp sp'

/-- **A 1-cell spelled by the events `es`**: the 1-cell of a well-formed nodup chain of them (its final cell the braid word onto the
target arrangement). The prefixes and suffixes of swap windows are of this kind. -/
def IsSpelledBy (I : Interp r B) (es : List (Ev n)) {σ τ : List (Strand m)} (f : tensorStrands I.obj σ ⟶ tensorStrands I.obj τ) : Prop :=
  ∃ c : Chain I es σ τ, c.WF ∧ c.Nodup ∧ f = c.eval

/-- A spelling's 1-cell is spelled by its order. -/
theorem Spelling.isSpelledBy {I : Interp r B} {ℓ : Order n} (sp : Spelling I ℓ) : IsSpelledBy I (orderList ℓ) sp.eval :=
  ⟨sp.chain, sp.wf, sp.nodup, rfl⟩

/-- **Spelled 1-cells of one event list between the same arrangements are equal** (`Chain.eval_eq`). -/
theorem IsSpelledBy.eq {I : Interp r B} {es : List (Ev n)} {σ τ : List (Strand m)} {f g : tensorStrands I.obj σ ⟶ tensorStrands I.obj τ}
    (hf : IsSpelledBy I es f) (hg : IsSpelledBy I es g) : f = g := by
  obtain ⟨c, hc, hn, rfl⟩ := hf
  obtain ⟨c', hc', hn', rfl⟩ := hg
  exact Chain.eval_eq c c' hc hc' hn hn'

/-- The source arrangement of a spelled 1-cell is nodup. -/
theorem IsSpelledBy.src_nodup {I : Interp r B} {es : List (Ev n)} {σ τ : List (Strand m)} {f : tensorStrands I.obj σ ⟶ tensorStrands I.obj τ}
    (hf : IsSpelledBy I es f) : σ.Nodup := by
  obtain ⟨c, -, hn, -⟩ := hf; exact hn.src_nodup

/-- The identity 1-cell on a nodup arrangement is spelled by no event. -/
theorem IsSpelledBy.id {I : Interp r B} {σ : List (Strand m)} (hσ : σ.Nodup) : IsSpelledBy I [] (𝟙 (tensorStrands I.obj σ)) :=
  ⟨.nil (𝟙 _), .nil _ (IsBraidWord.id _ _), .nil _ hσ hσ, rfl⟩

/-- A spelled 1-cell followed by a braid word onto a nodup arrangement is spelled (`Chain.withEnd`). -/
theorem IsSpelledBy.comp_word {I : Interp r B} {es : List (Ev n)} {σ τ τ' : List (Strand m)}
    {f : tensorStrands I.obj σ ⟶ tensorStrands I.obj τ} (hf : IsSpelledBy I es f) {γ : tensorStrands I.obj τ ⟶ tensorStrands I.obj τ'}
    (hγ : IsBraidWord I.obj γ) (hτ' : τ'.Nodup) : IsSpelledBy I es (f ≫ γ) := by
  obtain ⟨c, hc, hn, rfl⟩ := hf
  exact ⟨c.withEnd γ, hc.withEnd hγ, hn.withEnd γ hτ', (c.withEnd_eval γ).symm⟩

/-- the chain with a further cell `β` composed into its first `pre` (or into the final cell of the empty chain); the
twin of `Chain.withEnd` (text by G1 hand LA, 2026-11-17). -/
def Chain.withStart {I : Interp r B} : ∀ {es : List (Ev n)} {σ' σ τ : List (Strand m)},
    (tensorStrands I.obj σ' ⟶ tensorStrands I.obj σ) → Chain I es σ τ → Chain I es σ' τ
  | _, _, _, _, β, .nil γ => .nil (β ≫ γ)
  | _, _, _, _, β, .cons e rest pre post c => .cons e rest (β ≫ pre) post c

/-- `withStart` composes before the chain's 1-cell. -/
theorem Chain.withStart_eval {I : Interp r B} : ∀ {es : List (Ev n)} {σ' σ τ : List (Strand m)}
    (β : tensorStrands I.obj σ' ⟶ tensorStrands I.obj σ) (c : Chain I es σ τ), (Chain.withStart β c).eval = β ≫ c.eval
  | _, _, _, _, _, .nil _ => rfl
  | _, _, _, _, β, .cons e rest pre post c => by
    simp only [Chain.withStart, Chain.eval, Bicategory.Strict.assoc]

/-- `withStart` by a braid word keeps a chain well formed (`IsBraidWord.comp` into the first `pre` or the final cell). -/
theorem Chain.WF.withStart {I : Interp r B} : ∀ {es : List (Ev n)} {σ' σ τ : List (Strand m)}
    {β : tensorStrands I.obj σ' ⟶ tensorStrands I.obj σ} (_hβ : IsBraidWord I.obj β) {c : Chain I es σ τ} (_hc : c.WF),
    (Chain.withStart β c).WF
  | _, _, _, _, _, hβ, _, .nil γ hγ => Chain.WF.nil (_ ≫ γ) (hβ.comp hγ)
  | _, _, _, _, β, hβ, _, .cons e rest pre post c hpre hpost hc => Chain.WF.cons e rest (β ≫ pre) post c (hβ.comp hpre) hpost hc

/-- `withStart` from a nodup arrangement keeps the stackings nodup. -/
theorem Chain.Nodup.withStart {I : Interp r B} : ∀ {es : List (Ev n)} {σ' σ τ : List (Strand m)}
    (β : tensorStrands I.obj σ' ⟶ tensorStrands I.obj σ) (_hσ' : σ'.Nodup) {c : Chain I es σ τ} (_hc : c.Nodup),
    (Chain.withStart β c).Nodup
  | _, _, _, _, β, hσ', _, .nil γ _ hτ => Chain.Nodup.nil (β ≫ γ) hσ' hτ
  | _, _, _, _, β, hσ', _, .cons e rest pre post c _ hc => Chain.Nodup.cons e rest (β ≫ pre) post c hσ' hc

/-- **A braid word from a nodup arrangement before a spelled 1-cell is spelled** (`Chain.withStart`). -/
theorem IsSpelledBy.word_comp {I : Interp r B} {es : List (Ev n)} {σ' σ τ : List (Strand m)}
    {β : tensorStrands I.obj σ' ⟶ tensorStrands I.obj σ} (hβ : IsBraidWord I.obj β) (hσ' : σ'.Nodup)
    {f : tensorStrands I.obj σ ⟶ tensorStrands I.obj τ} (hf : IsSpelledBy I es f) : IsSpelledBy I es (β ≫ f) := by
  obtain ⟨c, hc, hn, rfl⟩ := hf
  exact ⟨Chain.withStart β c, Chain.WF.withStart hβ hc, Chain.Nodup.withStart β hσ' hn, (Chain.withStart_eval β c).symm⟩


/-- two chains concatenated, the first chain's final cell composed into the second's first `pre` or final cell
(text by G1 hand LA, 2026-11-17). -/
def Chain.append {I : Interp r B} : ∀ {es es' : List (Ev n)} {σ τ υ : List (Strand m)},
    Chain I es σ τ → Chain I es' τ υ → Chain I (es ++ es') σ υ
  | _, _, _, _, _, .nil γ, c' => Chain.withStart γ c'
  | _, _, _, _, _, .cons e rest pre post c, c' => .cons e rest pre post (Chain.append c c')

/-- the 1-cell of a concatenation is the composite. -/
theorem Chain.append_eval {I : Interp r B} : ∀ {es es' : List (Ev n)} {σ τ υ : List (Strand m)}
    (c : Chain I es σ τ) (c' : Chain I es' τ υ), (Chain.append c c').eval = c.eval ≫ c'.eval
  | _, _, _, _, _, .nil γ, c' => Chain.withStart_eval γ c'
  | _, _, _, _, _, .cons e rest pre post c, c' => by
    simp only [Chain.append, Chain.eval, Chain.append_eval c c', Bicategory.Strict.assoc]

/-- a concatenation of well-formed chains is well formed. -/
theorem Chain.WF.append {I : Interp r B} : ∀ {es es' : List (Ev n)} {σ τ υ : List (Strand m)}
    {c : Chain I es σ τ} (_hc : c.WF) {c' : Chain I es' τ υ} (_hc' : c'.WF), (Chain.append c c').WF
  | _, _, _, _, _, _, .nil _ hγ, _, hc' => Chain.WF.withStart hγ hc'
  | _, _, _, _, _, _, .cons e rest pre post c hpre hpost hc, _, hc' =>
    Chain.WF.cons e rest pre post _ hpre hpost (Chain.WF.append hc hc')

/-- a concatenation of nodup chains is nodup. -/
theorem Chain.Nodup.append {I : Interp r B} : ∀ {es es' : List (Ev n)} {σ τ υ : List (Strand m)}
    {c : Chain I es σ τ} (_hc : c.Nodup) {c' : Chain I es' τ υ} (_hc' : c'.Nodup), (Chain.append c c').Nodup
  | _, _, _, _, _, _, .nil γ hσ _, _, hc' => Chain.Nodup.withStart γ hσ hc'
  | _, _, _, _, _, _, .cons e rest pre post c hσ hc, _, hc' => Chain.Nodup.cons e rest pre post _ hσ (Chain.Nodup.append hc hc')

/-- **Spelled 1-cells concatenate** (`Chain.append`). -/
theorem IsSpelledBy.comp {I : Interp r B} {es es' : List (Ev n)} {σ τ υ : List (Strand m)}
    {f : tensorStrands I.obj σ ⟶ tensorStrands I.obj τ} {g : tensorStrands I.obj τ ⟶ tensorStrands I.obj υ}
    (hf : IsSpelledBy I es f) (hg : IsSpelledBy I es' g) : IsSpelledBy I (es ++ es') (f ≫ g) := by
  obtain ⟨c, hc, hn, rfl⟩ := hf
  obtain ⟨c', hc', hn', rfl⟩ := hg
  exact ⟨Chain.append c c', Chain.WF.append hc hc', Chain.Nodup.append hn hn', (Chain.append_eval c c').symm⟩


/-- **A spelling of `es ++ es'` splits** at the chain's own stacking after `es`: `f = g ≫ h` with `g` spelled by `es` and `h` by `es'`. -/
theorem IsSpelledBy.split {I : Interp r B} : ∀ (es : List (Ev n)) {es' : List (Ev n)} {σ υ : List (Strand m)}
    {f : tensorStrands I.obj σ ⟶ tensorStrands I.obj υ}, IsSpelledBy I (es ++ es') f →
    ∃ (τ : List (Strand m)) (g : tensorStrands I.obj σ ⟶ tensorStrands I.obj τ) (h : tensorStrands I.obj τ ⟶ tensorStrands I.obj υ),
      IsSpelledBy I es g ∧ IsSpelledBy I es' h ∧ f = g ≫ h
  | [], es', σ, υ, f, hf => ⟨σ, 𝟙 _, f, IsSpelledBy.id hf.src_nodup, hf, (Category.id_comp f).symm⟩
  | e :: es, es', σ, υ, f, ⟨.cons _ rest pre post c, .cons _ _ _ _ _ hpre hpost hc, .cons _ _ _ _ _ hσ hn, hf⟩ => by
    obtain ⟨τ, g, h, ⟨cg, hcg, hng, rfl⟩, hh, hc_eval⟩ := IsSpelledBy.split es ⟨c, hc, hn, rfl⟩
    refine ⟨τ, pre ≫ placed I e rest ≫ post ≫ cg.eval, h, ⟨.cons e rest pre post cg, .cons _ _ _ _ _ hpre hpost hcg, .cons _ _ _ _ _ hσ hng, rfl⟩, hh, ?_⟩
    rw [hf]; show pre ≫ placed I e rest ≫ post ≫ c.eval = _
    rw [hc_eval]; simp only [Category.assoc]

/-- **A spelling splits at any position** (fact; for S2/S3's joint layouts): the events before `k`, the block of `b` events from `k`, and
the events after, each spelled, through the chain's own stackings `α`, `ω` (the chain cut at its `k`-th and `(k+b)`-th stacking, the
cuts' final cells identities). -/
theorem Spelling.exists_split {I : Interp r B} {ℓ : Order n} (sp : Spelling I ℓ) (k b : ℕ) :
    ∃ (α ω : List (Strand m)) (P : tensorStrands I.obj r.wordIn ⟶ tensorStrands I.obj α) (C : tensorStrands I.obj α ⟶ tensorStrands I.obj ω)
      (S : tensorStrands I.obj ω ⟶ tensorStrands I.obj r.wordOut),
      IsSpelledBy I ((orderList ℓ).take k) P ∧ IsSpelledBy I (((orderList ℓ).drop k).take b) C ∧
        IsSpelledBy I ((orderList ℓ).drop (k + b)) S ∧ sp.eval = P ≫ C ≫ S := by
  have h : IsSpelledBy I ((orderList ℓ).take k ++ (((orderList ℓ).drop k).take b ++ (orderList ℓ).drop (k + b))) sp.eval := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]; exact sp.isSpelledBy
  obtain ⟨α, P, CS, hP, hCS, h₁⟩ := IsSpelledBy.split _ h
  obtain ⟨ω, C, S, hC, hS, rfl⟩ := IsSpelledBy.split _ hCS
  exact ⟨α, ω, P, C, S, hP, hC, hS, h₁⟩


/-! ### The canonical spelling (the engine's placement rules): inputs brought to the bottom by adjacent crossings, outputs placed at
the bottom (`post = 𝟙`), the final braid word onto the word's outputs -/

/-- `swapTopList a τ`: the list `a :: τ` with `a` moved below the first element of `τ` (`[a]` if `τ` is empty). -/
def swapTopList {α : Type} (a : α) : List α → List α
  | [] => [a]
  | b :: τ => b :: a :: τ

/-- `moveToFront σ k`: the element at index `k` moved to the front of `σ`, the others in their order (for `k` out of range the last
element is moved — G1 hand CR's remark, 2026-11-17; `[]` for `[]`). -/
def moveToFront {α : Type} : List α → ℕ → List α
  | [], _ => []
  | a :: rest, 0 => a :: rest
  | a :: rest, k + 1 => swapTopList a (moveToFront rest k)

/-- The word bubbling the strand at index `k` to the bottom: the letters `k-1, k-2, …, 0`. -/
def moveToFrontWord (k : ℕ) : List ℕ := (List.range k).reverse

/-- CR helper: the letter at `k` followed by the bubbling from `k` is the bubbling from `k + 1`. -/
private theorem moveToFront_swapAdj_CR {α : Type} : ∀ (σ : List α) (k : ℕ), moveToFront (swapAdj k σ) k = moveToFront σ (k + 1)
  | [], 0 => rfl
  | [_], 0 => rfl
  | _ :: _ :: _, 0 => rfl
  | [], _ + 1 => rfl
  | a :: τ, k + 1 => by
    show swapTopList a (moveToFront (swapAdj k τ) k) = swapTopList a (moveToFront τ (k + 1))
    rw [moveToFront_swapAdj_CR τ k]

/-- **`moveToFrontWord` realises `moveToFront`** (fact; induction on `k` and the list). -/
theorem applyWord_moveToFrontWord {α : Type} (σ : List α) (k : ℕ) : applyWord σ (moveToFrontWord k) = moveToFront σ k := by
  induction k generalizing σ with
  | zero => cases σ <;> rfl
  | succ k ih =>
    rw [moveToFrontWord, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact (ih (swapAdj k σ)).trans (moveToFront_swapAdj_CR σ k)

/-- The arrangement reached by bringing the strands `ins` to the bottom, last first (so that `ins` ends in order at the bottom). -/
def canonicalArr (σ : List (Strand m)) : List (Strand m) → List (Strand m)
  | [] => σ
  | s :: ins => let τ := canonicalArr σ ins; moveToFront τ (τ.idxOf s)

/-- The word of `canonicalArr`: the bubbling words of `ins`, last first. -/
def canonicalArrWord (σ : List (Strand m)) : List (Strand m) → List ℕ
  | [] => []
  | s :: ins => canonicalArrWord σ ins ++ moveToFrontWord ((canonicalArr σ ins).idxOf s)

/-- **`canonicalArrWord` realises `canonicalArr`** (fact; `applyWord_append`, `applyWord_moveToFrontWord`). -/
theorem applyWord_canonicalArrWord (σ ins : List (Strand m)) : applyWord σ (canonicalArrWord σ ins) = canonicalArr σ ins := by
  induction ins with
  | nil => rfl
  | cons s ins ih => simp only [canonicalArrWord, canonicalArr, applyWord_append, ih, applyWord_moveToFrontWord]

/-- CR helper: `moveToFront` at an index in range puts that element first and keeps the others in their order. -/
private theorem moveToFront_eq_cons_eraseIdx_CR {α : Type} :
    ∀ (l : List α) (k : ℕ) (hk : k < l.length), moveToFront l k = l[k] :: l.eraseIdx k
  | _ :: _, 0, _ => rfl
  | a :: rest, k + 1, hk => by
    have hk' : k < rest.length := by simpa using hk
    rw [moveToFront, moveToFront_eq_cons_eraseIdx_CR rest k hk']
    rfl

/-- **The canonical arrangement is `ins ++ σ.diff ins`** when the strands `ins` are present in `σ` and distinct (moving a strand to the
front keeps the others' order, so the last-first bubbling leaves `ins` in order at the bottom and the rest in `σ`'s order; proof by
G1 hand CR, 2026-11-17). -/
theorem canonicalArr_eq_append (σ ins : List (Strand m)) (hsub : ∀ s ∈ ins, s ∈ σ) (hnd : ins.Nodup) :
    canonicalArr σ ins = ins ++ σ.diff ins := by
  induction ins with
  | nil => rfl
  | cons s ins ih =>
    rw [List.nodup_cons] at hnd
    have hτ : canonicalArr σ ins = ins ++ σ.diff ins :=
      ih (fun t ht => hsub t (List.mem_cons_of_mem s ht)) hnd.2
    have hs : s ∈ ins ++ σ.diff ins :=
      List.mem_append_right _ (List.mem_diff_of_mem (hsub s List.mem_cons_self) hnd.1)
    simp only [canonicalArr]
    rw [hτ, moveToFront_eq_cons_eraseIdx_CR _ _ (List.idxOf_lt_length_iff.mpr hs),
      List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hs), ← List.erase_eq_eraseIdx_of_idxOf rfl,
      List.erase_append_right _ hnd.1, List.diff_erase, List.cons_append, List.diff_cons]

/-- The word sorting a nodup arrangement into a permutation of it (`canonicalArrWord` with the whole target as `ins`). -/
def permWord (σ τ : List (Strand m)) : List ℕ := canonicalArrWord σ τ

/-- **`permWord` reaches its target** (fact; `applyWord_canonicalArrWord`, `canonicalArr_eq_append`, and `σ.diff τ = []` for a permutation). -/
theorem applyWord_permWord {σ τ : List (Strand m)} (h : σ.Perm τ) (hτ : τ.Nodup) : applyWord σ (permWord σ τ) = τ := by
  have hcan : applyWord σ (permWord σ τ) = τ ++ σ.diff τ := by
    rw [permWord, applyWord_canonicalArrWord]
    exact canonicalArr_eq_append σ τ (fun s hs => h.symm.subset hs) hτ
  have hlen := ((applyWord_perm σ (permWord σ τ)).trans h).length_eq
  rw [hcan, List.length_append] at hlen
  have hnil : σ.diff τ = [] := List.length_eq_zero_iff.mp (by omega)
  rw [hcan, hnil, List.append_nil]

/-- The braid word of a permutation of nodup arrangements. -/
def permCell (obj : Strand m → B) {σ τ : List (Strand m)} (h : σ.Perm τ) (hτ : τ.Nodup) : tensorStrands obj σ ⟶ tensorStrands obj τ :=
  arrWordCell obj σ (permWord σ τ) ≫ eqToHom (congrArg (tensorStrands obj) (applyWord_permWord h hτ))

theorem permCell_isBraidWord (obj : Strand m → B) {σ τ : List (Strand m)} (h : σ.Perm τ) (hτ : τ.Nodup) :
    IsBraidWord obj (permCell obj h hτ) := ⟨permWord σ τ, applyWord_permWord h hτ, rfl⟩

/-- The inputs of each event are present (and distinct) in the stacking the canonical placement reaches before it. -/
def InputsPresent (r : Routing n m) : List (Ev n) → List (Strand m) → Prop
  | [], _ => True
  | e :: es, σ => (∀ s ∈ r.inputs e, s ∈ σ) ∧ (r.inputs e).Nodup ∧ InputsPresent r es (r.outputs e ++ σ.diff (r.inputs e))

/-- The stacking after the canonical placement of the events `es` on `σ`. -/
def canonicalEnd (r : Routing n m) : List (Ev n) → List (Strand m) → List (Strand m)
  | [], σ => σ
  | e :: es, σ => canonicalEnd r es (r.outputs e ++ σ.diff (r.inputs e))

/-- The canonical `pre` cell of an event: the word bringing its inputs to the bottom, then the cast onto `inputs ++ rest`. -/
def canonicalPre (I : Interp r B) (e : Ev n) (σ : List (Strand m)) (hsub : ∀ s ∈ r.inputs e, s ∈ σ) (hnd : (r.inputs e).Nodup) :
    tensorStrands I.obj σ ⟶ tensorStrands I.obj (r.inputs e ++ σ.diff (r.inputs e)) :=
  arrWordCell I.obj σ (canonicalArrWord σ (r.inputs e)) ≫
    eqToHom (congrArg (tensorStrands I.obj) ((applyWord_canonicalArrWord σ _).trans (canonicalArr_eq_append σ (r.inputs e) hsub hnd)))

theorem canonicalPre_isBraidWord (I : Interp r B) (e : Ev n) (σ : List (Strand m)) (hsub : ∀ s ∈ r.inputs e, s ∈ σ)
    (hnd : (r.inputs e).Nodup) : IsBraidWord I.obj (canonicalPre I e σ hsub hnd) :=
  ⟨canonicalArrWord σ (r.inputs e), (applyWord_canonicalArrWord σ _).trans (canonicalArr_eq_append σ (r.inputs e) hsub hnd), rfl⟩

/-- **The canonical chain**: the engine's placement rules — inputs brought to the bottom by adjacent crossings, outputs placed at the
bottom (`post = 𝟙`), the rest in order, the final cell the identity. -/
def canonicalChain (I : Interp r B) : (es : List (Ev n)) → (σ : List (Strand m)) → InputsPresent r es σ →
    Chain I es σ (canonicalEnd r es σ)
  | [], _, _ => .nil (𝟙 _)
  | e :: es, σ, h => .cons e (σ.diff (r.inputs e)) (canonicalPre I e σ h.1 h.2.1) (𝟙 _) (canonicalChain I es _ h.2.2)

/-- **The canonical chain is well formed**: its cells are braid words by construction (`canonicalPre_isBraidWord`, `IsBraidWord.id`). -/
theorem canonicalChain_wf (I : Interp r B) (es : List (Ev n)) (σ : List (Strand m)) (h : InputsPresent r es σ) :
    (canonicalChain I es σ h).WF := by
  induction es generalizing σ with
  | nil => exact Chain.WF.nil _ (IsBraidWord.id _ _)
  | cons e es ih => exact Chain.WF.cons _ _ _ _ _ (canonicalPre_isBraidWord I e σ h.1 h.2.1) (IsBraidWord.id _ _) (ih _ h.2.2)

/-! ### Helpers of `inputsPresent_orderList` (G4 hand F2, text protocol for G2; private, names end in `_g4`) -/

/-- (F2) `f a ≤ Σ (l.map f)` when `a ∈ l` (lists of naturals). -/
private theorem le_sum_map_of_mem_g4 {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) {a : α}, a ∈ l → f a ≤ (l.map f).sum
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · have := le_sum_map_of_mem_g4 f xs h
      omega

/-- (F2) `f a + f b ≤ Σ (l.map f)` when `a ≠ b` are both in `l` (lists of naturals). -/
private theorem add_le_sum_map_of_mem_g4 {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) {a b : α}, a ∈ l → b ∈ l → a ≠ b → f a + f b ≤ (l.map f).sum
  | [], _, _, ha, _, _ => by simp at ha
  | x :: xs, a, b, ha, hb, hab => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha1
    · have := le_sum_map_of_mem_g4 f xs ((List.mem_cons.mp hb).resolve_left (Ne.symm hab))
      omega
    · rcases List.mem_cons.mp hb with rfl | hb1
      · have := le_sum_map_of_mem_g4 f xs ha1
        omega
      · have := add_le_sum_map_of_mem_g4 f xs ha1 hb1 hab
        omega

/-- (F2) A sum of zeros is zero (lists of naturals). -/
private theorem sum_map_eq_zero_g4 {α : Type*} (f : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, f a = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, List.sum_cons, h x List.mem_cons_self,
      sum_map_eq_zero_g4 f xs (fun a ha => h a (List.mem_cons_of_mem x ha))]

/-- (F2) In a consistent routing a strand is consumed by at most one event (`Consistent`, second clause). -/
private theorem consumer_unique_g4 (r : Routing n m) (hr : r.Consistent) {s : Strand m} {e e' : Ev n}
    (he : s ∈ r.inputs e) (he' : s ∈ r.inputs e') : e = e' := by
  by_contra hne
  have h := hr.2 s
  have h2 := add_le_sum_map_of_mem_g4 (fun e => (r.inputs e).count s) (List.finRange (n + 1))
    (List.mem_finRange e) (List.mem_finRange e') hne
  have hc := List.count_pos_iff.mpr he
  have hc' := List.count_pos_iff.mpr he'
  omega

/-- (F2) In a consistent routing the inputs of an event are distinct (`Consistent`, second clause). -/
private theorem inputs_nodup_g4 (r : Routing n m) (hr : r.Consistent) (e : Ev n) : (r.inputs e).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro s
  have h := hr.2 s
  have h1 := le_sum_map_of_mem_g4 (fun e => (r.inputs e).count s) (List.finRange (n + 1)) (List.mem_finRange e)
  omega

/-- (F2) In a consistent routing every strand is a word input or an output of some event (`Consistent`, first clause). -/
private theorem mem_wordIn_or_exists_mem_outputs_g4 (r : Routing n m) (hr : r.Consistent) (s : Strand m) :
    s ∈ r.wordIn ∨ ∃ e, s ∈ r.outputs e := by
  have h := hr.1 s
  by_cases hin : s ∈ r.wordIn
  · exact Or.inl hin
  · right
    by_contra hcon
    rw [List.count_eq_zero.mpr hin, sum_map_eq_zero_g4 _ _ (fun e _ => List.count_eq_zero.mpr (fun hm => hcon ⟨e, hm⟩))] at h
    exact absurd h (by decide)

/-- (F2) The event consuming a strand is its `tgtOf` (unique by `consumer_unique_g4`). -/
private theorem tgtOf_eq_some_g4 (r : Routing n m) (hr : r.Consistent) {s : Strand m} {e : Ev n} (he : s ∈ r.inputs e) :
    r.tgtOf s = some e := by
  unfold Routing.tgtOf
  rcases hf : (List.finRange (n + 1)).find? (fun e => decide (s ∈ r.inputs e)) with _ | a
  · exact absurd (by simpa using he) (List.find?_eq_none.mp hf e (List.mem_finRange e))
  · have ha : s ∈ r.inputs a := by simpa using List.find?_some hf
    rw [consumer_unique_g4 r hr he ha]

/-- (F2) The producer of a strand precedes its consumer in the strand poset (`directlyBefore`, one step of `Prec`). -/
private theorem prec_of_mem_outputs_g4 (r : Routing n m) (hr : r.Consistent) {s : Strand m} {e e' : Ev n}
    (hout : s ∈ r.outputs e') (hin : s ∈ r.inputs e) : r.Prec e' e := by
  apply Relation.TransGen.single
  unfold Routing.directlyBefore
  rw [List.any_eq_true]
  exact ⟨s, hout, beq_iff_eq.mpr (tgtOf_eq_some_g4 r hr hin)⟩

/-- (F2) **The inputs are present along an `ℓ`-sorted list of events** when every input strand of an event of the list is in the
starting stacking or an output of an earlier event of the list: by induction on the list, a strand of the stacking is removed only by its
consumer (`consumer_unique_g4`, `List.mem_diff_of_mem`), and the outputs of the processed event enter the stacking. -/
private theorem inputsPresent_of_sorted_g4 (r : Routing n m) (hr : r.Consistent) (ℓ : Order n) :
    ∀ (es : List (Ev n)) (σ : List (Strand m)), es.Pairwise (fun a b => ℓ.symm a < ℓ.symm b) →
      (∀ e ∈ es, ∀ s ∈ r.inputs e, s ∈ σ ∨ ∃ e' ∈ es, s ∈ r.outputs e' ∧ ℓ.symm e' < ℓ.symm e) →
      InputsPresent r es σ
  | [], _, _, _ => trivial
  | e :: es, σ, hp, h => by
    rw [List.pairwise_cons] at hp
    show (∀ s ∈ r.inputs e, s ∈ σ) ∧ (r.inputs e).Nodup ∧ InputsPresent r es (r.outputs e ++ σ.diff (r.inputs e))
    refine ⟨?_, inputs_nodup_g4 r hr e, ?_⟩
    · intro s hs
      rcases h e List.mem_cons_self s hs with h' | ⟨e', he', _, hlt⟩
      · exact h'
      · exfalso
        rcases List.mem_cons.mp he' with rfl | he'
        · exact lt_irrefl _ hlt
        · exact lt_asymm (hp.1 e' he') hlt
    · refine inputsPresent_of_sorted_g4 r hr ℓ es _ hp.2 ?_
      intro e₁ he₁ s hs
      have hne : e₁ ≠ e := fun heq => lt_irrefl _ (heq ▸ hp.1 e₁ he₁)
      have hnot : s ∉ r.inputs e := fun hs' => hne (consumer_unique_g4 r hr hs hs')
      rcases h e₁ (List.mem_cons_of_mem e he₁) s hs with h' | ⟨e', he', hs', hlt⟩
      · exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_diff_of_mem h' hnot)))
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact Or.inl (List.mem_append.mpr (Or.inl hs'))
        · exact Or.inr ⟨e', he', hs', hlt⟩

/-- **The inputs are present along a linear extension**: every strand is a word input or the output of an earlier event (`Consistent`
and `IsLinearExtension`; proof by G4 hand F2, 2026-11-17). -/
theorem inputsPresent_orderList (r : Routing n m) {ℓ : Order n} (hr : r.Consistent) (hℓ : IsLinearExtension r ℓ) :
    InputsPresent r (orderList ℓ) r.wordIn := by
  refine inputsPresent_of_sorted_g4 r hr ℓ (orderList ℓ) r.wordIn ?_ ?_
  · exact (List.pairwise_lt_finRange (n + 1)).map ℓ (fun a b h => by simpa using h)
  · intro e _ s hs
    rcases mem_wordIn_or_exists_mem_outputs_g4 r hr s with h | ⟨e', he'⟩
    · exact Or.inl h
    · exact Or.inr ⟨e', List.mem_map.mpr ⟨ℓ.symm e', List.mem_finRange _, ℓ.apply_symm_apply e'⟩, he',
        hℓ e' e (prec_of_mem_outputs_g4 r hr he' hs)⟩

/-- (F2) The count identity of the canonical placement: along events whose inputs are present, every strand is counted in the end
stacking plus the inputs exactly as in the start stacking plus the outputs (no truncation, since a consumed strand is present). -/
private theorem count_canonicalEnd_g4 (r : Routing n m) (s : Strand m) :
    ∀ (es : List (Ev n)) (σ : List (Strand m)), InputsPresent r es σ →
      (canonicalEnd r es σ).count s + (es.map fun e => (r.inputs e).count s).sum =
        σ.count s + (es.map fun e => (r.outputs e).count s).sum
  | [], σ, _ => by simp only [canonicalEnd, List.map_nil, List.sum_nil]
  | e :: es, σ, h => by
    have h' : (∀ s ∈ r.inputs e, s ∈ σ) ∧ (r.inputs e).Nodup ∧ InputsPresent r es (r.outputs e ++ σ.diff (r.inputs e)) := h
    obtain ⟨hsub, hnd, hrest⟩ := h'
    have ih := count_canonicalEnd_g4 r s es _ hrest
    rw [List.count_append, List.count_diff] at ih
    show (canonicalEnd r es (r.outputs e ++ σ.diff (r.inputs e))).count s + ((e :: es).map fun e => (r.inputs e).count s).sum = _
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have hle : (r.inputs e).count s ≤ σ.count s := by
      by_cases hs : s ∈ r.inputs e
      · have h1 := List.nodup_iff_count_le_one.mp hnd s
        have h2 := List.count_pos_iff.mpr (hsub s hs)
        omega
      · rw [List.count_eq_zero.mpr hs]; exact Nat.zero_le _
    omega

/-- (F2) A sum over the events in the order `ℓ` is the sum over all events. -/
private theorem sum_map_orderList_g4 (ℓ : Order n) (f : Ev n → ℕ) :
    ((orderList ℓ).map f).sum = ((List.finRange (n + 1)).map f).sum := by
  apply List.Perm.sum_eq
  apply List.Perm.map
  have h1 : (orderList ℓ).Nodup := (List.nodup_finRange _).map ℓ.injective
  rw [List.perm_ext_iff_of_nodup h1 (List.nodup_finRange _)]
  intro a
  exact ⟨fun _ => List.mem_finRange a, fun _ => List.mem_map.mpr ⟨ℓ.symm a, List.mem_finRange _, ℓ.apply_symm_apply a⟩⟩

/-- **The canonical placement of a necklace word ends on a permutation of the word's outputs** (the routing is consistent and `ℓ`
is a linear extension, so every strand is created before it is consumed and what is left at the end is `r.wordOut`, in the canonical
order — which depends on `ℓ`, so only the permutation is fixed: G4 hand F2's counterexample to equality and proof, 2026-11-17). -/
theorem canonicalEnd_perm_wordOut (r : Routing n m) {ℓ : Order n} (hr : r.Consistent) (hℓ : IsLinearExtension r ℓ) :
    (canonicalEnd r (orderList ℓ) r.wordIn).Perm r.wordOut := by
  rw [List.perm_iff_count]
  intro s
  have key := count_canonicalEnd_g4 r s (orderList ℓ) r.wordIn (inputsPresent_orderList r hr hℓ)
  rw [sum_map_orderList_g4 ℓ, sum_map_orderList_g4 ℓ] at key
  have h1 := hr.1 s
  have h2 := hr.2 s
  omega

/-- **A consistent routing's output word has no strand twice** (fact; `Consistent.2`: each strand's count in `wordOut` is at most one). -/
theorem wordOut_nodup_of_consistent (hr : r.Consistent) : r.wordOut.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro s
  have h := hr.2 s
  omega

/-- (F1) The canonical chain has nodup stackings when every strand is counted at most once in the start stacking together with the
outputs of the events still to come: the bound is kept by `outputs ++ σ.diff inputs` (`σ.diff _ <+ σ`) and bounds each stacking's counts by one. -/
private theorem canonicalChain_nodup_of_count_g4 (I : Interp r B) :
    ∀ (es : List (Ev n)) (σ : List (Strand m)) (h : InputsPresent r es σ),
      (∀ s, σ.count s + (es.map fun e => (r.outputs e).count s).sum ≤ 1) → (canonicalChain I es σ h).Nodup
  | [], σ, _, hc => by
    have hσ : σ.Nodup := List.nodup_iff_count_le_one.mpr fun s => by
      have h1 := hc s
      rw [List.map_nil, List.sum_nil] at h1
      omega
    exact Chain.Nodup.nil _ hσ hσ
  | e :: es, σ, h, hc => by
    have hσ : σ.Nodup := List.nodup_iff_count_le_one.mpr fun s => by
      have h1 := hc s
      omega
    refine Chain.Nodup.cons e _ _ _ _ hσ (canonicalChain_nodup_of_count_g4 I es _ h.2.2 fun s => ?_)
    have h1 := hc s
    simp only [List.map_cons, List.sum_cons] at h1
    have h2 : (σ.diff (r.inputs e)).count s ≤ σ.count s := (List.diff_sublist σ _).count_le s
    rw [List.count_append]
    omega

/-- **The canonical chain of a consistent routing along a linear extension has nodup stackings**: `wordIn` is nodup
(`Consistent.1`) and every event's outputs are new strands, so `outputs ++ σ.diff inputs` stays nodup (proof by G4 hand F1, 2026-11-17). -/
theorem canonicalChain_nodup (I : Interp r B) {ℓ : Order n} (hr : r.Consistent) (hℓ : IsLinearExtension r ℓ) :
    (canonicalChain I (orderList ℓ) r.wordIn (inputsPresent_orderList r hr hℓ)).Nodup := by
  refine canonicalChain_nodup_of_count_g4 I (orderList ℓ) r.wordIn _ fun s => ?_
  rw [sum_map_orderList_g4 ℓ]
  exact (hr.1 s).le

/-- The chain of the canonical spelling: the canonical chain, then the braid word onto `r.wordOut`. -/
def canonicalSpellingChain (I : Interp r B) {ℓ : Order n} (hr : r.Consistent) (hℓ : IsLinearExtension r ℓ) :
    Chain I (orderList ℓ) r.wordIn r.wordOut :=
  (canonicalChain I (orderList ℓ) r.wordIn (inputsPresent_orderList r hr hℓ)).withEnd
    (permCell I.obj (canonicalEnd_perm_wordOut r hr hℓ) (wordOut_nodup_of_consistent hr))

theorem canonicalSpellingChain_wf (I : Interp r B) {ℓ : Order n} (hr : r.Consistent) (hℓ : IsLinearExtension r ℓ) :
    (canonicalSpellingChain I hr hℓ).WF :=
  (canonicalChain_wf I _ _ _).withEnd (permCell_isBraidWord I.obj _ _)

theorem canonicalSpellingChain_nodup (I : Interp r B) {ℓ : Order n} (hr : r.Consistent) (hℓ : IsLinearExtension r ℓ) :
    (canonicalSpellingChain I hr hℓ).Nodup :=
  (canonicalChain_nodup I hr hℓ).withEnd _ (wordOut_nodup_of_consistent hr)

/-- **The canonical spelling** of a necklace word (the ONE spelling `evalCanonical` uses). -/
def Spelling.canonical (I : Interp r B) {ℓ : Order n} (hr : r.Consistent) (hℓ : IsLinearExtension r ℓ) : Spelling I ℓ where
  chain := canonicalSpellingChain I hr hℓ
  wf := canonicalSpellingChain_wf I hr hℓ
  nodup := canonicalSpellingChain_nodup I hr hℓ

/-- `evalCanonical ℓ`: the 1-cell of the canonical spelling (node A's `eval(ℓ)`; the bare name `eval` is taken by a landed module). -/
def evalCanonical (I : Interp r B) {ℓ : Order n} (hr : r.Consistent) (hℓ : IsLinearExtension r ℓ) :
    tensorStrands I.obj r.wordIn ⟶ tensorStrands I.obj r.wordOut := (Spelling.canonical I hr hℓ).eval

/-! ### The standard window of two adjacent events and the swap cell -/

/-- The standard arrangement of a window: the inputs of `e₁`, then of `e₂`, then the rest `ρ`. -/
abbrev windowIn (e₁ e₂ : Ev n) (ρ : List (Strand m)) : List (Strand m) := r.inputs e₁ ++ (r.inputs e₂ ++ ρ)

/-- The standard arrangement after both events. -/
abbrev windowOut (e₁ e₂ : Ev n) (ρ : List (Strand m)) : List (Strand m) := r.outputs e₁ ++ (r.outputs e₂ ++ ρ)

/-- The standard window with `e₁` acting first: `(f ⊗ 𝟙) ≫ (𝟙 ⊗ ĝ)` with `f = cell e₁`, `ĝ = placed e₂ ρ`. -/
def windowFirst (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    tensorStrands I.obj (windowIn (r := r) e₁ e₂ ρ) ⟶ tensorStrands I.obj (windowOut (r := r) e₁ e₂ ρ) :=
  eqToHom (tensorStrands_append I.obj _ _) ≫ (I.cell e₁ ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ placed I e₂ ρ) ≫
    eqToHom (tensorStrands_append I.obj _ _).symm

/-- The standard window with `e₂` acting first: `(𝟙 ⊗ ĝ) ≫ (f ⊗ 𝟙)`, the same source and target. -/
def windowSecond (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    tensorStrands I.obj (windowIn (r := r) e₁ e₂ ρ) ⟶ tensorStrands I.obj (windowOut (r := r) e₁ e₂ ρ) :=
  eqToHom (tensorStrands_append I.obj _ _) ≫ (𝟙 _ ⊗ₘ placed I e₂ ρ) ≫ (I.cell e₁ ⊗ₘ 𝟙 _) ≫
    eqToHom (tensorStrands_append I.obj _ _).symm

/-! #### Private helpers of `windowFirst_isSpelledBy` / `windowSecond_isSpelledBy` (G1 hand BB, 2026-11-17): the event brought to the
bottom by the block braid `b_{σ₁, in}` and its outputs sent back by `b_{out, σ₁}` is the event placed under `σ₁` — QS.2
(`braid_natural_id_snd`) pushes the braid through the event and `braid_braid_eq_id` cancels it, all under `⊗ₘ 𝟙 (T ρ)`; the
re-bracketings and casts as `HEq`s (the toolkit of `ThreeFoldBraidCompat.Canonical`). -/

/-- The window's three blocks as one tensor: the cast of a bottom block braid (`IsBraidWord.blockBraid` at `ρ₀ = []`); G1 hand BB's helper
of the window proofs, public since the eval_eq re-land (cb's StepsD7b cites this from its next re-land). -/
theorem tensorStrands_block (obj : Strand m → B) (σ₁ σ₂ ρ : List (Strand m)) :
    tensorStrands obj (σ₁ ++ (σ₂ ++ ρ)) = tensorStrands obj [] ⊗ ((tensorStrands obj σ₁ ⊗ tensorStrands obj σ₂) ⊗ tensorStrands obj ρ) := by
  show _ = unitObj B ⊗ _
  rw [tensorStrands_append, tensorStrands_append, unit_tensorObj, tensorObj_assoc]

/-- The middle stacking of the window chain is nodup: `c` (nodup, disjoint from `d` by `h₁`) over `b ++ d` (nodup), `c` and `b` disjoint. -/
private theorem nodup_swapMid_BB5 {α : Type} {b c d x : List α} (h₁ : (c ++ (x ++ d)).Nodup) (h₂ : (b ++ d).Nodup)
    (hdisj : ∀ s ∈ c, s ∉ b) : (c ++ (b ++ d)).Nodup := by
  rw [List.nodup_append] at h₁ ⊢
  obtain ⟨hc, -, hcd⟩ := h₁
  refine ⟨hc, h₂, fun s hs t ht => ?_⟩
  rcases List.mem_append.1 ht with hb | hd
  · rintro rfl
    exact hdisj s hs hb
  · exact hcd s hs t (List.mem_append_right x hd)

/-- QS.2 under `⊗ₘ 𝟙 R`: the braid past `g`'s source, then `g`, then the braid back is `g` under `X`
(`braid_natural_id_snd`, `braid_braid_eq_id`). -/
private theorem braid_pass_BB5 {X P Q R : B} (g : P ⟶ Q) :
    (braid X P ⊗ₘ 𝟙 R) ≫ ((g ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 R) ≫ (braid Q X ⊗ₘ 𝟙 R) = (𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 R := by
  rw [← comp_tensorHom_id, ← comp_tensorHom_id, braid_natural_id_snd, ← Category.assoc,
    SyllepticMonoidalBicategoryStruct.braid_braid_eq_id, Category.id_comp]

/-- **The event brought to the bottom and back is the event placed under `σ₁`**: the bottom block braid `b_{σ₁, in e}`, `e` placed on
`σ₁ ++ ρ`, the bottom block braid `b_{out e, σ₁}` (the three cells of the window chain) equal `𝟙 (T σ₁) ⊗ₘ placed I e ρ` through the
`tensorStrands_append` casts. -/
private theorem bottomBlock_eq_BB5 (I : Interp r B) (e : Ev n) (σ₁ ρ : List (Strand m)) :
    (eqToHom (tensorStrands_block I.obj σ₁ (r.inputs e) ρ) ≫
        (𝟙 (tensorStrands I.obj []) ⊗ₘ
          (braid (tensorStrands I.obj σ₁) (tensorStrands I.obj (r.inputs e)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) ≫
        eqToHom (tensorStrands_block I.obj (r.inputs e) σ₁ ρ).symm) ≫
      placed I e (σ₁ ++ ρ) ≫
      (eqToHom (tensorStrands_block I.obj (r.outputs e) σ₁ ρ) ≫
        (𝟙 (tensorStrands I.obj []) ⊗ₘ
          (braid (tensorStrands I.obj (r.outputs e)) (tensorStrands I.obj σ₁) ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) ≫
        eqToHom (tensorStrands_block I.obj σ₁ (r.outputs e) ρ).symm) =
    eqToHom (tensorStrands_append I.obj σ₁ (r.inputs e ++ ρ)) ≫ (𝟙 (tensorStrands I.obj σ₁) ⊗ₘ placed I e ρ) ≫
      eqToHom (tensorStrands_append I.obj σ₁ (r.outputs e ++ ρ)).symm := by
  refine (conj_eqToHom_iff_heq _ _ (tensorStrands_append I.obj σ₁ (r.inputs e ++ ρ))
    (tensorStrands_append I.obj σ₁ (r.outputs e ++ ρ))).2 ?_
  -- the placed event, cast-free and re-bracketed under `⊗ₘ 𝟙 (T ρ)`
  have h₂ : HEq (placed I e (σ₁ ++ ρ))
      ((I.cell e ⊗ₘ 𝟙 (tensorStrands I.obj σ₁)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ)) := by
    show HEq (eqToHom _ ≫ (I.cell e ⊗ₘ 𝟙 (tensorStrands I.obj (σ₁ ++ ρ))) ≫ eqToHom _) _
    refine (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 ?_)
    refine (heq_tensorHom' rfl rfl (tensorStrands_append I.obj σ₁ ρ) (tensorStrands_append I.obj σ₁ ρ) HEq.rfl
      (heq_id' (tensorStrands_append I.obj σ₁ ρ))).trans ?_
    rw [← id_tensorHom_id (tensorStrands I.obj σ₁) (tensorStrands I.obj ρ)]
    exact (heq_tensorHom_assoc _ _ _).symm
  refine HEq.trans (b := (braid (tensorStrands I.obj σ₁) (tensorStrands I.obj (r.inputs e)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ)) ≫
      ((I.cell e ⊗ₘ 𝟙 (tensorStrands I.obj σ₁)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ)) ≫
      (braid (tensorStrands I.obj (r.outputs e)) (tensorStrands I.obj σ₁) ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) ?_ ?_
  · refine heq_comp' ?_ ?_ ?_ ?_ (heq_comp' ?_ ?_ ?_ h₂ ?_)
    · simp only [tensorStrands_append, tensorObj_assoc]
    · simp only [tensorStrands_append, tensorObj_assoc]
    · simp only [tensorStrands_append, tensorObj_assoc]
    · exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 (heq_id_unit_tensorHom _))
    · simp only [tensorStrands_append, tensorObj_assoc]
    · simp only [tensorStrands_append, tensorObj_assoc]
    · simp only [tensorStrands_append, tensorObj_assoc]
    · exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 (heq_id_unit_tensorHom _))
  · rw [braid_pass_BB5]
    refine (heq_tensorHom_assoc _ _ _).trans ?_
    refine heq_tensorHom' rfl rfl (tensorStrands_append I.obj _ ρ).symm (tensorStrands_append I.obj _ ρ).symm HEq.rfl ?_
    show HEq _ (eqToHom _ ≫ (I.cell e ⊗ₘ 𝟙 (tensorStrands I.obj ρ)) ≫ eqToHom _)
    exact ((eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)).symm

/-- **The standard window is spelled by `[e₁, e₂]`**, when its arrangements are nodup and `e₁` feeds no strand to `e₂`: the chain
`e₁` at the bottom (`pre` a cast), then `e₂` brought below `e₁`'s outputs by the braid word `b_{out₁, in₂}` and its outputs sent back above
by `b_{out₂, out₁}`; its 1-cell is the window by QS.2 (`braid_natural_id_fst/snd`, the letters pushed through `e₂` and cancelled by
`braid_braid_eq_id`, as in `src_height_independent`; proof by G1 hand BB, 2026-11-17). -/
theorem windowFirst_isSpelledBy (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) (hin : (windowIn (r := r) e₁ e₂ ρ).Nodup)
    (hout : (windowOut (r := r) e₁ e₂ ρ).Nodup) (hdisj : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂) :
    IsSpelledBy I [e₁, e₂] (windowFirst I e₁ e₂ ρ) := by
  refine ⟨Chain.cons e₁ (r.inputs e₂ ++ ρ) (𝟙 _) (𝟙 _) (Chain.cons e₂ (r.outputs e₁ ++ ρ)
    (eqToHom (tensorStrands_block I.obj (r.outputs e₁) (r.inputs e₂) ρ) ≫
      (𝟙 (tensorStrands I.obj []) ⊗ₘ
        (braid (tensorStrands I.obj (r.outputs e₁)) (tensorStrands I.obj (r.inputs e₂)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) ≫
      eqToHom (tensorStrands_block I.obj (r.inputs e₂) (r.outputs e₁) ρ).symm)
    (eqToHom (tensorStrands_block I.obj (r.outputs e₂) (r.outputs e₁) ρ) ≫
      (𝟙 (tensorStrands I.obj []) ⊗ₘ
        (braid (tensorStrands I.obj (r.outputs e₂)) (tensorStrands I.obj (r.outputs e₁)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) ≫
      eqToHom (tensorStrands_block I.obj (r.outputs e₁) (r.outputs e₂) ρ).symm)
    (Chain.nil (𝟙 _))), ?_, ?_, ?_⟩
  · exact Chain.WF.cons _ _ _ _ _ (IsBraidWord.id _ _) (IsBraidWord.id _ _) (Chain.WF.cons _ _ _ _ _
      (IsBraidWord.blockBraid I.obj [] (r.outputs e₁) (r.inputs e₂) ρ _ _)
      (IsBraidWord.blockBraid I.obj [] (r.outputs e₂) (r.outputs e₁) ρ _ _) (Chain.WF.nil _ (IsBraidWord.id _ _)))
  · exact Chain.Nodup.cons _ _ _ _ _ hin (Chain.Nodup.cons _ _ _ _ _
      (nodup_swapMid_BB5 hout (List.nodup_append.1 hin).2.1 hdisj) (Chain.Nodup.nil _ hout hout))
  · simp only [Chain.eval, Category.assoc]
    rw [reassoc_of% (bottomBlock_eq_BB5 I e₂ (r.outputs e₁) ρ)]
    simp only [windowFirst, placed, Category.assoc, Category.id_comp, Category.comp_id, eqToHom_trans_assoc, eqToHom_refl]


/-- **The standard window with `e₂` first is spelled by `[e₂, e₁]`** (mirror of `windowFirst_isSpelledBy`; proof by G1 hand BB). -/
theorem windowSecond_isSpelledBy (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) (hin : (windowIn (r := r) e₁ e₂ ρ).Nodup)
    (hout : (windowOut (r := r) e₁ e₂ ρ).Nodup) (hdisj : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁) :
    IsSpelledBy I [e₂, e₁] (windowSecond I e₁ e₂ ρ) := by
  refine ⟨Chain.cons e₂ (r.inputs e₁ ++ ρ)
    (eqToHom (tensorStrands_block I.obj (r.inputs e₁) (r.inputs e₂) ρ) ≫
      (𝟙 (tensorStrands I.obj []) ⊗ₘ
        (braid (tensorStrands I.obj (r.inputs e₁)) (tensorStrands I.obj (r.inputs e₂)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) ≫
      eqToHom (tensorStrands_block I.obj (r.inputs e₂) (r.inputs e₁) ρ).symm)
    (eqToHom (tensorStrands_block I.obj (r.outputs e₂) (r.inputs e₁) ρ) ≫
      (𝟙 (tensorStrands I.obj []) ⊗ₘ
        (braid (tensorStrands I.obj (r.outputs e₂)) (tensorStrands I.obj (r.inputs e₁)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) ≫
      eqToHom (tensorStrands_block I.obj (r.inputs e₁) (r.outputs e₂) ρ).symm)
    (Chain.cons e₁ (r.outputs e₂ ++ ρ) (𝟙 _) (𝟙 _) (Chain.nil (𝟙 _))), ?_, ?_, ?_⟩
  · exact Chain.WF.cons _ _ _ _ _ (IsBraidWord.blockBraid I.obj [] (r.inputs e₁) (r.inputs e₂) ρ _ _)
      (IsBraidWord.blockBraid I.obj [] (r.outputs e₂) (r.inputs e₁) ρ _ _)
      (Chain.WF.cons _ _ _ _ _ (IsBraidWord.id _ _) (IsBraidWord.id _ _) (Chain.WF.nil _ (IsBraidWord.id _ _)))
  · exact Chain.Nodup.cons _ _ _ _ _ hin (Chain.Nodup.cons _ _ _ _ _
      (nodup_swapMid_BB5 hin (List.nodup_append.1 hout).2.1 fun s hs ht => hdisj s ht hs) (Chain.Nodup.nil _ hout hout))
  · simp only [Chain.eval, Category.assoc]
    rw [reassoc_of% (bottomBlock_eq_BB5 I e₂ (r.inputs e₁) ρ)]
    simp only [windowSecond, placed, Category.id_comp, Category.comp_id, eqToHom_trans_assoc, eqToHom_refl]


/-- **The standard swap cell**: `e₁` first → `e₂` first is the Gray interchanger `(blockInterchange f ĝ).inv` between the casts
(`blockInterchange f g : (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y') ≅ (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g)`). -/
def standardSwap (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    windowFirst I e₁ e₂ ρ ⟶ windowSecond I e₁ e₂ ρ :=
  eqToHom (by simp only [windowFirst, Bicategory.Strict.assoc]) ≫
    (eqToHom (tensorStrands_append I.obj _ _) ◁ ((blockInterchange (I.cell e₁) (placed I e₂ ρ)).inv ▷
      eqToHom (tensorStrands_append I.obj _ _).symm)) ≫
    eqToHom (by simp only [windowSecond, Bicategory.Strict.assoc])

/-- The data that locates a Σ-move at position `i` in two spellings — a LAYOUT: the rest `ρ`, a prefix 1-cell spelled by the events
before the pair and a suffix 1-cell spelled by the events after it (well-formed nodup chains, braid words at their ends), the two events
on disjoint strands (`disj₁`, `disj₂`: neither feeds the other — what `windowFirst/Second_isSpelledBy` need), with the two spellings'
1-cells equal to prefix ≫ standard window ≫ suffix. -/
structure SwapWindow {I : Interp r B} {ℓ : Order n} (sp : Spelling I ℓ) (i : Pos n) (sp' : Spelling I (swapPos ℓ i)) where
  ρ : List (Strand m)
  prefix_ : tensorStrands I.obj r.wordIn ⟶ tensorStrands I.obj (windowIn (r := r) (ℓ i.castSucc) (ℓ i.succ) ρ)
  suffix_ : tensorStrands I.obj (windowOut (r := r) (ℓ i.castSucc) (ℓ i.succ) ρ) ⟶ tensorStrands I.obj r.wordOut
  prefix_spelled : IsSpelledBy I ((orderList ℓ).take i.val) prefix_
  suffix_spelled : IsSpelledBy I ((orderList ℓ).drop (i.val + 2)) suffix_
  disj₁ : ∀ s ∈ r.outputs (ℓ i.castSucc), s ∉ r.inputs (ℓ i.succ)
  disj₂ : ∀ s ∈ r.outputs (ℓ i.succ), s ∉ r.inputs (ℓ i.castSucc)
  eval_first : sp.eval = prefix_ ≫ windowFirst I (ℓ i.castSucc) (ℓ i.succ) ρ ≫ suffix_
  eval_second : sp'.eval = prefix_ ≫ windowSecond I (ℓ i.castSucc) (ℓ i.succ) ρ ≫ suffix_

/-- **The swap cell** of a Σ-move located by a `SwapWindow`: the standard swap whiskered by the prefix and suffix, between the casts. -/
def swapCellSp {I : Interp r B} {ℓ : Order n} {sp : Spelling I ℓ} {i : Pos n} {sp' : Spelling I (swapPos ℓ i)}
    (W : SwapWindow sp i sp') : sp.eval ⟶ sp'.eval :=
  eqToHom W.eval_first ≫ (W.prefix_ ◁ (standardSwap I (ℓ i.castSucc) (ℓ i.succ) W.ρ ▷ W.suffix_)) ≫ eqToHom W.eval_second.symm

/-- A gallery with its spellings and swap windows: the 2-cell data of a path in the complex. The empty gallery is a RE-SPELLING: it ends at
any spelling of the SAME order, the orders equal propositionally (`h : ℓ = ℓ'`), with the S0 cast `Spelling.eval_eq_of_order_eq` as its
2-cell (an eval-equality in place of `h` would lose `applyGallery ℓ g = ℓ'`, which A2's Tits/Matsumoto argument needs). So two galleries along different words, whose end orders agree only
propositionally (`swapPos` chains of distinct words are never definitionally equal), can end at ONE spelling; with `nil sp : GalleryEval sp [] sp`
alone (the carrier until 2026-11-17 21:2xZ) the end order was definitionally the word's syntactic `swapPos` chain and A1/A2 could never be
instantiated by two different routes (s2core's finding; the §4 check of node A's statements re-opened by the lead). -/
inductive GalleryEval {I : Interp r B} : ∀ {ℓ ℓ' : Order n}, Spelling I ℓ → Gallery n → Spelling I ℓ' → Type (max u v)
  | nil {ℓ ℓ' : Order n} (sp : Spelling I ℓ) (sp' : Spelling I ℓ') (h : ℓ = ℓ') : GalleryEval sp [] sp'
  | cons {ℓ ℓ' : Order n} {sp : Spelling I ℓ} (i : Pos n) (hi : Admissible r ℓ i) {sp₁ : Spelling I (swapPos ℓ i)}
      (W : SwapWindow sp i sp₁) {g : Gallery n} {sp' : Spelling I ℓ'} (G : GalleryEval sp₁ g sp') : GalleryEval sp (i :: g) sp'

/-- The 2-cell of a gallery: the composite of its swap cells, the final re-spelling as its cast. -/
def GalleryEval.eval {I : Interp r B} : ∀ {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {g : Gallery n} {sp' : Spelling I ℓ'},
    GalleryEval sp g sp' → (sp.eval ⟶ sp'.eval)
  | _, _, _, _, _, .nil sp sp' h => eqToHom (Spelling.eval_eq_of_order_eq h sp sp')
  | _, _, _, _, _, .cons _ _ W G => swapCellSp W ≫ G.eval

/-- The gallery of a `GalleryEval` is a gallery in the combinatorial sense. -/
theorem GalleryEval.isGallery {I : Interp r B} : ∀ {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {g : Gallery n} {sp' : Spelling I ℓ'},
    GalleryEval sp g sp' → IsGallery r ℓ g
  | _, _, _, _, _, .nil _ _ _ => IsGallery.nil _
  | _, _, _, _, _, .cons i hi _ G => IsGallery.cons i hi G.isGallery

end Cattrace.MonoidalBicategory.NecklaceSigma
