import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.RebrSubst
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif

/-! # Transport along a coherence word is natural through a braided formal cell

A *braided formal cell* `HCell w₁ w₂` between two coherence words with a hole (`Obj (Option B)`, the hole
`Obj.atom none` the strand bundle a mover acts on) is built from the bookkeeping cells (`bk`, evaluated by `rebr`), the
hexagon `S₁` (`hexS₁`, evaluated by `hexSVar₁`) and the syllepsis (`syll`, evaluated by `syllepsis`), closed under
inverses, vertical composition, horizontal composition with words and whiskering by objects. `HCell.evalAt X` fills the
hole with `X` and evaluates. The braid comparisons of the (MN⁺) necklace bricks (G4's `beta[…]` chains: `rebr`s,
`hexSVar₁`, `syllepsis`, `braidNat`s and transports of a braid letter — the last two bookkeeping as well) are such cells.

**Main theorem** `HCell.transport_natural`: the pseudonaturality 2-cell `Word.transport f w` of a word in a 1-cell `f`
on the hole is natural through every braided formal cell: `IsModif (Word.transport f w₁) (Word.transport f w₂)
(c.evalAt X').hom (c.evalAt X).hom`. By induction on the cell: `rebr_transport` at the bookkeeping cells, the
modification axioms `hexSVar₁_isModif` and `syllepsis_isModif` at the generators (the transports of their words are
their pasted pseudonaturality squares, definitionally), `IsModif.comp/symm/whiskerLeft/whiskerRight` and
`IsModif.prod`/`IsModif.map₂` of `⊗` at the structural cells.

`HCell.subst σ` refines the hole into a bundle `σ`; `HCell.evalAt_subst` says the evaluation of the refined cell at `X` is
the evaluation of the cell with the hole filled by the bundle's 0-cell (the `rebr_subst` bridge, for the carried copies of
the bricks, whose words write the bundle as strands).The bookkeeping lemmas `Word.braids_fill_eq`, `Word.braids_subst_eq`, `HCell.evalAt_subst` and the `tbc_` helpers
were proved by G1's zam worker on the frozen statements (delivery `TransportBraidCell_part_G1.lean`, md5 `1ec26978…`,
2026-10-26); the statement of the module is a0426's (G3). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section TbcLists

variable {B : Type u}

/-- Filling the hole maps the strands: the hole `none` becomes `X`, the other strands stay. -/
theorem tbc_strands_fill (X : B) : ∀ s : Obj (Option B), (s.fill X).strands = s.strands.map (fun o => o.getD X)
  | .atom none => rfl
  | .atom (some _) => rfl
  | .tensor s t => by
      simp only [Obj.fill, Obj.strands, List.map_append, tbc_strands_fill X s, tbc_strands_fill X t]

/-- Filling the hole maps the positioned braidings, prefix included (the prefix generalised for the induction). -/
theorem tbc_braidsAux_fill (X : B) : ∀ {s t : Obj (Option B)} (w : Word s t) (pre : List (Option B)),
    (w.fill X).braidsAux (pre.map (fun o => o.getD X)) =
      (w.braidsAux pre).map (fun b =>
        (b.1.map (fun o => o.getD X), b.2.1.map (fun o => o.getD X), b.2.2.map (fun o => o.getD X)))
  | _, _, .id _, _ => rfl
  | _, _, .assoc _ _ _, _ => rfl
  | _, _, .assocInv _ _ _, _ => rfl
  | _, _, .braid s t, pre => by
      simp only [Word.fill, Word.braidsAux, List.map_cons, List.map_nil, tbc_strands_fill]
  | _, _, .comp f g, pre => by
      simp only [Word.fill, Word.braidsAux, List.map_append, tbc_braidsAux_fill X f pre, tbc_braidsAux_fill X g pre]
  | _, _, .whiskerL p f, pre => by
      simp only [Word.fill, Word.braidsAux]
      rw [tbc_strands_fill X p, ← List.map_append, tbc_braidsAux_fill X f (pre ++ p.strands)]
  | _, _, .whiskerR f _, pre => by
      simp only [Word.fill, Word.braidsAux]
      exact tbc_braidsAux_fill X f pre

/-- Refining the hole into the bundle `σ` replaces it in the strands by `σ`'s strands. -/
theorem tbc_strands_subst (σ : Obj (Option B)) :
    ∀ s : Obj (Option B), (s.subst σ).strands = s.strands.flatMap (fun o => o.elim σ.strands (fun y => [some y]))
  | .atom none => by
      simp only [Obj.subst, Obj.strands, List.flatMap_cons, List.flatMap_nil, Option.elim_none, List.append_nil]
  | .atom (some _) => by
      simp only [Obj.subst, Obj.strands, List.flatMap_cons, List.flatMap_nil, Option.elim_some, List.append_nil]
  | .tensor s t => by
      simp only [Obj.subst, Obj.strands, List.flatMap_append, tbc_strands_subst σ s, tbc_strands_subst σ t]

/-- Refining the hole maps the positioned braidings, prefix included (the prefix generalised for the induction). -/
theorem tbc_braidsAux_subst (σ : Obj (Option B)) : ∀ {s t : Obj (Option B)} (w : Word s t) (pre : List (Option B)),
    (w.subst σ).braidsAux (pre.flatMap (fun o => o.elim σ.strands (fun y => [some y]))) =
      (w.braidsAux pre).map (fun b =>
        (b.1.flatMap (fun o => o.elim σ.strands (fun y => [some y])),
          b.2.1.flatMap (fun o => o.elim σ.strands (fun y => [some y])),
          b.2.2.flatMap (fun o => o.elim σ.strands (fun y => [some y]))))
  | _, _, .id _, _ => rfl
  | _, _, .assoc _ _ _, _ => rfl
  | _, _, .assocInv _ _ _, _ => rfl
  | _, _, .braid s t, pre => by
      simp only [Word.subst, Word.braidsAux, List.map_cons, List.map_nil, tbc_strands_subst]
  | _, _, .comp f g, pre => by
      simp only [Word.subst, Word.braidsAux, List.map_append, tbc_braidsAux_subst σ f pre, tbc_braidsAux_subst σ g pre]
  | _, _, .whiskerL p f, pre => by
      simp only [Word.subst, Word.braidsAux]
      rw [tbc_strands_subst σ p, ← List.flatMap_append, tbc_braidsAux_subst σ f (pre ++ p.strands)]
  | _, _, .whiskerR f _, pre => by
      simp only [Word.subst, Word.braidsAux]
      exact tbc_braidsAux_subst σ f pre

end TbcLists

section Syntax

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStruct B]

/-- A braided formal cell between two coherence words with a hole: bookkeeping (`bk`, two words with the same positioned
braidings), the hexagon `S₁` (`hexS₁`: `b_{s⊗t,r}` against `a ⊙ (s ⊗ b_{t,r}) ⊙ a• ⊙ (b_{s,r} ⊗ t) ⊙ a`), the syllepsis
(`syll`: `b_{s,t} ⊙ b_{t,s}` against the identity), the associator and unitors of composition (`compAssoc`, `idComp`,
`compId`), the naturality of the braiding at a braid letter in either argument (`braidNatL`: `b_{(b_{a,b}, U_c)}`;
`braidNatR`: `b_{(U_c, b_{a,b})}`, the Yang–Baxter-type cells of the braid comparisons), an atom `atomNat w₁ w₂ θ` (any family of 2-cells between the fillings of two words, whose naturality under the
transport is a separate obligation, `HCell.Natural`), and the closure under inverses, vertical composition, horizontal composition with a word and whiskering by an
object. -/
inductive HCell : ∀ {s t : Obj (Option B)}, Word s t → Word s t → Type (max u v w)
  | bk {s t : Obj (Option B)} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids) : HCell w₁ w₂
  | hexS₁ (s t r : Obj (Option B)) :
      HCell (Word.braid (s.tensor t) r)
        (Word.comp (Word.assoc s t r) (Word.comp (Word.whiskerL s (Word.braid t r))
          (Word.comp (Word.assocInv s r t) (Word.comp (Word.whiskerR (Word.braid s r) t) (Word.assoc r s t)))))
  | syll (s t : Obj (Option B)) : HCell (Word.comp (Word.braid s t) (Word.braid t s)) (Word.id (s.tensor t))
  | compAssoc {s t r q : Obj (Option B)} (u : Word s t) (v : Word t r) (w : Word r q) :
      HCell ((u.comp v).comp w) (u.comp (v.comp w))
  | idComp {s t : Obj (Option B)} (w : Word s t) : HCell ((Word.id s).comp w) w
  | compId {s t : Obj (Option B)} (w : Word s t) : HCell (w.comp (Word.id t)) w
  | braidNatL (a b c : Obj (Option B)) :
      HCell (Word.comp (Word.whiskerR (Word.braid a b) c) (Word.braid (b.tensor a) c))
        (Word.comp (Word.braid (a.tensor b) c) (Word.whiskerL c (Word.braid a b)))
  | braidNatR (c a b : Obj (Option B)) :
      HCell (Word.comp (Word.whiskerL c (Word.braid a b)) (Word.braid c (b.tensor a)))
        (Word.comp (Word.braid c (a.tensor b)) (Word.whiskerR (Word.braid a b) c))
  | atomNat {s t : Obj (Option B)} (w₁ w₂ : Word s t) (θ : ∀ X : B, (w₁.fill X).eval ≅ (w₂.fill X).eval) : HCell w₁ w₂
  | refl {s t : Obj (Option B)} (w : Word s t) : HCell w w
  | symm {s t : Obj (Option B)} {w₁ w₂ : Word s t} (c : HCell w₁ w₂) : HCell w₂ w₁
  | trans {s t : Obj (Option B)} {w₁ w₂ w₃ : Word s t} (c : HCell w₁ w₂) (c' : HCell w₂ w₃) : HCell w₁ w₃
  | compL {r s t : Obj (Option B)} (u : Word r s) {w₁ w₂ : Word s t} (c : HCell w₁ w₂) :
      HCell (u.comp w₁) (u.comp w₂)
  | compR {s t r : Obj (Option B)} {w₁ w₂ : Word s t} (c : HCell w₁ w₂) (u : Word t r) :
      HCell (w₁.comp u) (w₂.comp u)
  | whiskerL (p : Obj (Option B)) {s t : Obj (Option B)} {w₁ w₂ : Word s t} (c : HCell w₁ w₂) :
      HCell (Word.whiskerL p w₁) (Word.whiskerL p w₂)
  | whiskerR {s t : Obj (Option B)} {w₁ w₂ : Word s t} (c : HCell w₁ w₂) (q : Obj (Option B)) :
      HCell (Word.whiskerR w₁ q) (Word.whiskerR w₂ q)

omit [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStruct B] in
/-- **Positioned braidings and filling.** Two hole-words with the same positioned braidings keep them when the hole is
filled: `Word.braidsAux` lists, for each braid letter, the strands before it and the strands of its two blocks; filling
replaces the hole `none` by `X` in every strand list (`Obj.strands (s.fill X) = s.strands.map (Option.getD · X)`), so
`(w.fill X).braids = w.braids.map (…)` by induction on `w` with the prefix generalised, and equal lists stay equal. -/
theorem Word.braids_fill_eq {s t : Obj (Option B)} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids) (X : B) :
    (w₁.fill X).braids = (w₂.fill X).braids := by
  have h₁ := tbc_braidsAux_fill X w₁ []
  have h₂ := tbc_braidsAux_fill X w₂ []
  simp only [List.map_nil] at h₁ h₂
  show (w₁.fill X).braidsAux [] = (w₂.fill X).braidsAux []
  rw [h₁, h₂]
  exact congrArg _ h

omit [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStruct B] in
/-- **Positioned braidings and refinement.** Two hole-words with the same positioned braidings keep them when the hole is
refined into the bundle `σ`: substitution replaces the hole in every strand list by `σ.strands`
(`Obj.strands (s.subst σ) = s.strands.flatMap (fun o => o.elim σ.strands [some ·])`), so
`(w.subst σ).braids = w.braids.map (…)` by induction on `w` with the prefix generalised, and equal lists stay equal. -/
theorem Word.braids_subst_eq {s t : Obj (Option B)} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids)
    (σ : Obj (Option B)) : (w₁.subst σ).braids = (w₂.subst σ).braids := by
  have h₁ := tbc_braidsAux_subst σ w₁ []
  have h₂ := tbc_braidsAux_subst σ w₂ []
  simp only [List.flatMap_nil] at h₁ h₂
  show (w₁.subst σ).braidsAux [] = (w₂.subst σ).braidsAux []
  rw [h₁, h₂]
  exact congrArg _ h

end Syntax

section TbcHEq

/-! Heterogeneous congruences for the 1-cells and 2-cells of filled words whose 0-cell endpoints are equal only
propositionally (`Obj.eval_fill_subst`): each takes the 0-cell equalities as hypotheses, so that `subst` turns the
heterogeneous equalities into equalities. First those of a bare bicategory. -/

variable {B : Type u} [Bicategory.{w, v} B]

theorem tbc_heq_id {a a' : B} (ha : a = a') : HEq (𝟙 a) (𝟙 a') := by
  subst ha; rfl

theorem tbc_heq_comp {a a' b b' c c' : B} (ha : a = a') (hb : b = b') (hc : c = c') {f : a ⟶ b} {f' : a' ⟶ b'}
    {g : b ⟶ c} {g' : b' ⟶ c'} (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst ha hb hc
  cases eq_of_heq hf; cases eq_of_heq hg
  rfl

theorem tbc_heq_isoRefl {a a' b b' : B} (ha : a = a') (hb : b = b') {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq f f') :
    HEq (Iso.refl f) (Iso.refl f') := by
  subst ha hb
  cases eq_of_heq hf
  rfl

theorem tbc_heq_isoSymm {a a' b b' : B} (ha : a = a') (hb : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (hf : HEq f f') (hg : HEq g g') {A : f ≅ g} {A' : f' ≅ g'} (hA : HEq A A') : HEq A.symm A'.symm := by
  subst ha hb
  cases eq_of_heq hf; cases eq_of_heq hg
  cases eq_of_heq hA
  rfl

theorem tbc_heq_isoTrans {a a' b b' : B} (ha : a = a') (hb : b = b') {f g k : a ⟶ b} {f' g' k' : a' ⟶ b'}
    (hf : HEq f f') (hg : HEq g g') (hk : HEq k k') {A : f ≅ g} {A' : f' ≅ g'} {C : g ≅ k} {C' : g' ≅ k'}
    (hA : HEq A A') (hC : HEq C C') : HEq (A ≪≫ C) (A' ≪≫ C') := by
  subst ha hb
  cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq hk
  cases eq_of_heq hA; cases eq_of_heq hC
  rfl

theorem tbc_heq_whiskerLeftIso {a a' b b' c c' : B} (ha : a = a') (hb : b = b') (hc : c = c')
    {u : a ⟶ b} {u' : a' ⟶ b'} (hu : HEq u u') {f g : b ⟶ c} {f' g' : b' ⟶ c'} (hf : HEq f f') (hg : HEq g g')
    {A : f ≅ g} {A' : f' ≅ g'} (hA : HEq A A') : HEq (whiskerLeftIso u A) (whiskerLeftIso u' A') := by
  subst ha hb hc
  cases eq_of_heq hu; cases eq_of_heq hf; cases eq_of_heq hg
  cases eq_of_heq hA
  rfl

theorem tbc_heq_associator {a a' b b' c c' d d' : B} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {f : a ⟶ b} {f' : a' ⟶ b'} {g : b ⟶ c} {g' : b' ⟶ c'} {k : c ⟶ d} {k' : c' ⟶ d'}
    (hf : HEq f f') (hg : HEq g g') (hk : HEq k k') : HEq (α_ f g k) (α_ f' g' k') := by
  subst ha hb hc hd
  cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq hk
  rfl

theorem tbc_heq_leftUnitor {a a' b b' : B} (ha : a = a') (hb : b = b') {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq f f') :
    HEq (λ_ f) (λ_ f') := by
  subst ha hb
  cases eq_of_heq hf
  rfl

theorem tbc_heq_rightUnitor {a a' b b' : B} (ha : a = a') (hb : b = b') {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq f f') :
    HEq (ρ_ f) (ρ_ f') := by
  subst ha hb
  cases eq_of_heq hf
  rfl

theorem tbc_heq_whiskerRightIso {a a' b b' c c' : B} (ha : a = a') (hb : b = b') (hc : c = c')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g') {u : b ⟶ c} {u' : b' ⟶ c'} (hu : HEq u u')
    {A : f ≅ g} {A' : f' ≅ g'} (hA : HEq A A') : HEq (whiskerRightIso A u) (whiskerRightIso A' u') := by
  subst ha hb hc
  cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq hu
  cases eq_of_heq hA
  rfl

/-! Then those of the monoidal, braided and sylleptic structure. -/

variable [SymmetricMonoidalBicategory B]

theorem tbc_heq_tensorHom {a a' b b' c c' d d' : B} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {f : a ⟶ b} {f' : a' ⟶ b'} {g : c ⟶ d} {g' : c' ⟶ d'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
  subst ha hb hc hd
  cases eq_of_heq hf; cases eq_of_heq hg
  rfl

theorem tbc_heq_assoc {a a' b b' c c' : B} (ha : a = a') (hb : b = b') (hc : c = c') :
    HEq (assoc a b c) (assoc a' b' c') := by
  subst ha hb hc; rfl

theorem tbc_heq_assocInv {a a' b b' c c' : B} (ha : a = a') (hb : b = b') (hc : c = c') :
    HEq (assocInv a b c) (assocInv a' b' c') := by
  subst ha hb hc; rfl

theorem tbc_heq_braid {a a' b b' : B} (ha : a = a') (hb : b = b') : HEq (braid a b) (braid a' b') := by
  subst ha hb; rfl

/-- **The 1-cell of a word with the hole refined is the 1-cell with the hole filled by the bundle's 0-cell**, up to the
equality of endpoints `Obj.eval_fill_subst`: induction on the word, letter by letter. -/
theorem tbc_eval_fill_subst (σ : Obj (Option B)) (X : B) :
    ∀ {s t : Obj (Option B)} (w : Word s t), HEq ((w.subst σ).fill X).eval (w.fill (σ.fill X).eval).eval :=
  fun w => Word.eval_subst_fill_heq σ X w

theorem tbc_heq_tlIso {p p' a a' b b' : B} (hp : p = p') (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g') {A : f ≅ g} {A' : f' ≅ g'} (hA : HEq A A') :
    HEq (tlIso p A) (tlIso p' A') := by
  subst hp ha hb
  cases eq_of_heq hf; cases eq_of_heq hg
  cases eq_of_heq hA
  rfl

theorem tbc_heq_trIso {q q' a a' b b' : B} (hq : q = q') (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g') {A : f ≅ g} {A' : f' ≅ g'} (hA : HEq A A') :
    HEq (trIso A q) (trIso A' q') := by
  subst hq ha hb
  cases eq_of_heq hf; cases eq_of_heq hg
  cases eq_of_heq hA
  rfl

theorem tbc_heq_hexSVar₁ {a a' b b' c c' : B} (ha : a = a') (hb : b = b') (hc : c = c') :
    HEq (hexSVar₁ a b c) (hexSVar₁ a' b' c') := by
  subst ha hb hc; rfl

theorem tbc_heq_syllepsis {a a' b b' : B} (ha : a = a') (hb : b = b') :
    HEq (syllepsis a b) (syllepsis a' b') := by
  subst ha hb; rfl

end TbcHEq

section Subst

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

omit [SymmetricMonoidalBicategory B] in
/-- An isomorphism of 1-cells cast along equalities of its 0-cells and heterogeneous equalities of its 1-cells (the
cast reduces away when the equalities are reflexivities, as they are on concrete words). -/
def castIso {a a' b b' : B} (ha : a = a') (hb : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g')
    (α : f ≅ g) : f' ≅ g' := by
  subst ha; subst hb; cases hf; cases hg; exact α

omit [SymmetricMonoidalBicategory B] in
/-- The cast is heterogeneously equal to the isomorphism. -/
theorem heq_castIso {a a' b b' : B} (ha : a = a') (hb : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f')
    (hg : HEq g g') (α : f ≅ g) : HEq (castIso ha hb hf hg α) α := by
  subst ha; subst hb; cases hf; cases hg; rfl

/-- The hole of a braided formal cell refined into the bundle `σ` (the strand of the hole read as a tensor word). -/
def HCell.subst (σ : Obj (Option B)) :
    ∀ {s t : Obj (Option B)} {w₁ w₂ : Word s t}, HCell w₁ w₂ → HCell (w₁.subst σ) (w₂.subst σ)
  | _, _, _, _, .bk w₁ w₂ h => .bk (w₁.subst σ) (w₂.subst σ) (Word.braids_subst_eq w₁ w₂ h σ)
  | _, _, _, _, .hexS₁ s t r => .hexS₁ (s.subst σ) (t.subst σ) (r.subst σ)
  | _, _, _, _, .syll s t => .syll (s.subst σ) (t.subst σ)
  | _, _, _, _, .compAssoc u v w => .compAssoc (u.subst σ) (v.subst σ) (w.subst σ)
  | _, _, _, _, .idComp w => .idComp (w.subst σ)
  | _, _, _, _, .compId w => .compId (w.subst σ)
  | _, _, _, _, .braidNatL a b c => .braidNatL (a.subst σ) (b.subst σ) (c.subst σ)
  | _, _, _, _, .braidNatR c a b => .braidNatR (c.subst σ) (a.subst σ) (b.subst σ)
  | _, _, _, _, .atomNat w₁ w₂ θ =>
      .atomNat (w₁.subst σ) (w₂.subst σ) fun X =>
        castIso (Obj.eval_fill_subst σ X _).symm (Obj.eval_fill_subst σ X _).symm (tbc_eval_fill_subst σ X w₁).symm
          (tbc_eval_fill_subst σ X w₂).symm (θ (σ.fill X).eval)
  | _, _, _, _, .refl w => .refl (w.subst σ)
  | _, _, _, _, .symm c => .symm (c.subst σ)
  | _, _, _, _, .trans c c' => .trans (c.subst σ) (c'.subst σ)
  | _, _, _, _, .compL u c => .compL (u.subst σ) (c.subst σ)
  | _, _, _, _, .compR c u => .compR (c.subst σ) (u.subst σ)
  | _, _, _, _, .whiskerL p c => .whiskerL (p.subst σ) (c.subst σ)
  | _, _, _, _, .whiskerR c q => .whiskerR (c.subst σ) (q.subst σ)

end Subst

section Semantics

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The 2-cell of a braided formal cell with the hole filled by `X`: `rebr` at the bookkeeping cells, `hexSVar₁` and
`syllepsis` at the generators, the associator and unitors of `B` at `compAssoc`/`idComp`/`compId`, and the structure of `B` at the
structural cells (`tlIso`/`trIso` for the whiskerings, as `Cell.eval`). -/
noncomputable def HCell.evalAt (X : B) :
    ∀ {s t : Obj (Option B)} {w₁ w₂ : Word s t}, HCell w₁ w₂ → ((w₁.fill X).eval ≅ (w₂.fill X).eval)
  | _, _, _, _, .bk w₁ w₂ h => rebr (w₁.fill X) (w₂.fill X) (Word.braids_fill_eq w₁ w₂ h X)
  | _, _, _, _, .hexS₁ s t r => hexSVar₁ (s.fill X).eval (t.fill X).eval (r.fill X).eval
  | _, _, _, _, .syll s t => syllepsis (s.fill X).eval (t.fill X).eval
  | _, _, _, _, .compAssoc u v w => α_ (u.fill X).eval (v.fill X).eval (w.fill X).eval
  | _, _, _, _, .idComp w => λ_ (w.fill X).eval
  | _, _, _, _, .compId w => ρ_ (w.fill X).eval
  | _, _, _, _, .braidNatL a b c => braidNat (braid (a.fill X).eval (b.fill X).eval) (𝟙 (c.fill X).eval)
  | _, _, _, _, .braidNatR c a b => braidNat (𝟙 (c.fill X).eval) (braid (a.fill X).eval (b.fill X).eval)
  | _, _, _, _, .atomNat _ _ θ => θ X
  | _, _, _, _, .refl _ => Iso.refl _
  | _, _, _, _, .symm c => (c.evalAt X).symm
  | _, _, _, _, .trans c c' => c.evalAt X ≪≫ c'.evalAt X
  | _, _, _, _, .compL u c => whiskerLeftIso (u.fill X).eval (c.evalAt X)
  | _, _, _, _, .compR c u => whiskerRightIso (c.evalAt X) (u.fill X).eval
  | _, _, _, _, .whiskerL p c => tlIso (p.fill X).eval (c.evalAt X)
  | _, _, _, _, .whiskerR c q => trIso (c.evalAt X) (q.fill X).eval

omit [SymmetricMonoidalBicategory B] in
/-- The naturality cell of the braiding at a braid letter and an identity, under equalities of its 0-cells. -/
theorem heq_braidNatL [BraidedMonoidalBicategory B] {a a' b b' c c' : B} (ha : a = a') (hb : b = b') (hc : c = c') :
    HEq (braidNat (braid a b) (𝟙 c)) (braidNat (braid a' b') (𝟙 c')) := by
  subst ha; subst hb; subst hc; rfl

omit [SymmetricMonoidalBicategory B] in
/-- The naturality cell of the braiding at an identity and a braid letter, under equalities of its 0-cells. -/
theorem heq_braidNatR [BraidedMonoidalBicategory B] {a a' b b' c c' : B} (ha : a = a') (hb : b = b') (hc : c = c') :
    HEq (braidNat (𝟙 c) (braid a b)) (braidNat (𝟙 c') (braid a' b')) := by
  subst ha; subst hb; subst hc; rfl

/-- **Refining the hole commutes with evaluation** (the `rebr_subst` bridge for braided formal cells): the refined cell
evaluated at `X` is the cell evaluated with the hole filled by the 0-cell `(σ.fill X).eval` of the bundle. Stated as a
heterogeneous equality (the two hom-categories have endpoints equal by `Obj.eval_fill_subst`; for concrete words the
types are definitionally equal and `eq_of_heq` gives the equation). Proof: induction on the cell; `rebr_subst` at `bk`;
at `hexS₁` and `syll` the arguments agree by `Obj.eval_fill_subst`; the structural cases are congruences
(`Word.eval`/`Word.fill`/`Word.subst` commute with `comp`, `whiskerL`, `whiskerR`, and `Obj.eval_fill_subst` again). -/
theorem HCell.evalAt_subst (σ : Obj (Option B)) (X : B) {s t : Obj (Option B)} {w₁ w₂ : Word s t}
    (c : HCell w₁ w₂) : HEq ((c.subst σ).evalAt X) (c.evalAt (σ.fill X).eval) := by
  induction c with
  | bk w₁ w₂ h => exact rebr_subst σ X w₁ w₂ _ _
  | hexS₁ s t r =>
    exact tbc_heq_hexSVar₁ (Obj.eval_fill_subst σ X s) (Obj.eval_fill_subst σ X t) (Obj.eval_fill_subst σ X r)
  | syll s t => exact tbc_heq_syllepsis (Obj.eval_fill_subst σ X s) (Obj.eval_fill_subst σ X t)
  | compAssoc u v w =>
    exact tbc_heq_associator (Obj.eval_fill_subst σ X _) (Obj.eval_fill_subst σ X _) (Obj.eval_fill_subst σ X _)
      (Obj.eval_fill_subst σ X _) (tbc_eval_fill_subst σ X u) (tbc_eval_fill_subst σ X v) (tbc_eval_fill_subst σ X w)
  | idComp w =>
    exact tbc_heq_leftUnitor (Obj.eval_fill_subst σ X _) (Obj.eval_fill_subst σ X _) (tbc_eval_fill_subst σ X w)
  | compId w =>
    exact tbc_heq_rightUnitor (Obj.eval_fill_subst σ X _) (Obj.eval_fill_subst σ X _) (tbc_eval_fill_subst σ X w)
  | braidNatL a b c =>
    exact heq_braidNatL (Obj.eval_fill_subst σ X a) (Obj.eval_fill_subst σ X b) (Obj.eval_fill_subst σ X c)
  | braidNatR c a b =>
    exact heq_braidNatR (Obj.eval_fill_subst σ X a) (Obj.eval_fill_subst σ X b) (Obj.eval_fill_subst σ X c)
  | atomNat w₁ w₂ θ => exact heq_castIso _ _ _ _ _
  | refl w =>
    exact tbc_heq_isoRefl (Obj.eval_fill_subst σ X _) (Obj.eval_fill_subst σ X _) (tbc_eval_fill_subst σ X w)
  | symm c ih =>
    exact tbc_heq_isoSymm (Obj.eval_fill_subst σ X _) (Obj.eval_fill_subst σ X _) (tbc_eval_fill_subst σ X _)
      (tbc_eval_fill_subst σ X _) ih
  | trans c c' ih ih' =>
    exact tbc_heq_isoTrans (Obj.eval_fill_subst σ X _) (Obj.eval_fill_subst σ X _) (tbc_eval_fill_subst σ X _)
      (tbc_eval_fill_subst σ X _) (tbc_eval_fill_subst σ X _) ih ih'
  | compL u c ih =>
    exact tbc_heq_whiskerLeftIso (Obj.eval_fill_subst σ X _) (Obj.eval_fill_subst σ X _) (Obj.eval_fill_subst σ X _)
      (tbc_eval_fill_subst σ X u) (tbc_eval_fill_subst σ X _) (tbc_eval_fill_subst σ X _) ih
  | compR c u ih =>
    exact tbc_heq_whiskerRightIso (Obj.eval_fill_subst σ X _) (Obj.eval_fill_subst σ X _) (Obj.eval_fill_subst σ X _)
      (tbc_eval_fill_subst σ X _) (tbc_eval_fill_subst σ X _) (tbc_eval_fill_subst σ X u) ih
  | whiskerL p c ih =>
    exact tbc_heq_tlIso (Obj.eval_fill_subst σ X p) (Obj.eval_fill_subst σ X _) (Obj.eval_fill_subst σ X _)
      (tbc_eval_fill_subst σ X _) (tbc_eval_fill_subst σ X _) ih
  | whiskerR c q ih =>
    exact tbc_heq_trIso (Obj.eval_fill_subst σ X q) (Obj.eval_fill_subst σ X _) (Obj.eval_fill_subst σ X _)
      (tbc_eval_fill_subst σ X _) (tbc_eval_fill_subst σ X _) ih

/-- The naturality obligations of a braided formal cell: every atom `atomNat w₁ w₂ θ` in it is natural under the transport
in a 1-cell `f` on the hole (`IsModif (Word.transport f w₁) (Word.transport f w₂) (θ X').hom (θ X).hom`); the generators
and the structural cells carry no obligation. -/
def HCell.Natural : ∀ {s t : Obj (Option B)} {w₁ w₂ : Word s t}, HCell w₁ w₂ → Prop
  | _, _, _, _, .atomNat w₁ w₂ θ =>
      ∀ {X X' : B} (f : X ⟶ X'), IsModif (Word.transport f w₁) (Word.transport f w₂) (θ X').hom (θ X).hom
  | _, _, _, _, .symm c => c.Natural
  | _, _, _, _, .trans c c' => c.Natural ∧ c'.Natural
  | _, _, _, _, .compL _ c => c.Natural
  | _, _, _, _, .compR c _ => c.Natural
  | _, _, _, _, .whiskerL _ c => c.Natural
  | _, _, _, _, .whiskerR c _ => c.Natural
  | _, _, _, _, _ => True

set_option maxHeartbeats 400000 in
/-- **Transport is natural through a braided formal cell**: for a 1-cell `f : X ⟶ X'` on the hole, the pseudonaturality
2-cells `Word.transport f w₁`, `Word.transport f w₂` of the two words and the cell evaluated at `X'` and at `X` form a
modification, given the naturality `hc` of its atoms. Induction on the cell: `rebr_transport` at the bookkeeping cells; the
obligation `hc` at an atom; `braidNat_interchange` at `braidNatL`/`braidNatR`; `hexSVar₁_isModif` and `syllepsis_isModif`
at the generators (the transport of a composite/whiskered word is the pasting `compNat`/`whiskerNatLeft`/`whiskerNatRight`
of the transports of its letters, by definition); `IsModif.associator/leftUnitor/rightUnitor` at the associator and unitors;
`IsModif.id/comp/symm/whiskerLeft/whiskerRight` and `IsModif.prod`/`IsModif.map₂` of `⊗` at the structural cells. -/
theorem HCell.transport_natural {X X' : B} (f : X ⟶ X') :
    ∀ {s t : Obj (Option B)} {w₁ w₂ : Word s t} (c : HCell w₁ w₂), c.Natural →
      IsModif (Word.transport f w₁) (Word.transport f w₂) (c.evalAt X').hom (c.evalAt X).hom
  | _, _, _, _, .bk w₁ w₂ h, _ =>
      rebr_transport f w₁ w₂ (Word.braids_fill_eq w₁ w₂ h X) (Word.braids_fill_eq w₁ w₂ h X')
  | _, _, _, _, .hexS₁ s t r, _ => hexSVar₁_isModif (s.hom f) (t.hom f) (r.hom f)
  | _, _, _, _, .syll s t, _ => syllepsis_isModif (s.hom f) (t.hom f)
  | _, _, _, _, .compAssoc u v w, _ =>
      IsModif.associator (Word.transport f u) (Word.transport f v) (Word.transport f w)
  | _, _, _, _, .idComp w, _ => IsModif.leftUnitor (Word.transport f w)
  | _, _, _, _, .compId w, _ => IsModif.rightUnitor (Word.transport f w)
  | _, _, _, _, .braidNatL a b c, _ => braidNat_interchange (braidNat (a.hom f) (b.hom f)) (idNat (c.hom f))
  | _, _, _, _, .braidNatR c a b, _ => braidNat_interchange (idNat (c.hom f)) (braidNat (a.hom f) (b.hom f))
  | _, _, _, _, .atomNat _ _ _, hc => hc f
  | _, _, _, _, .refl w, _ => IsModif.id (Word.transport f w)
  | _, _, _, _, .symm c, hc => IsModif.symm (θ := c.evalAt X') (θ' := c.evalAt X) (c.transport_natural f hc)
  | _, _, _, _, .trans c c', hc =>
      IsModif.comp (c.transport_natural f (show c.Natural ∧ c'.Natural from hc).1)
        (c'.transport_natural f (show c.Natural ∧ c'.Natural from hc).2)
  | _, _, _, _, .compL u c, hc => IsModif.whiskerLeft (Word.transport f u) (c.transport_natural f hc)
  | _, _, _, _, .compR c u, hc => IsModif.whiskerRight (c.transport_natural f hc) (Word.transport f u)
  | _, _, _, _, .whiskerL p c, hc =>
      IsModif.map₂ (tensorFun B) (IsModif.prod (IsModif.id (idNat (p.hom f))) (c.transport_natural f hc))
  | _, _, _, _, .whiskerR c q, hc =>
      IsModif.map₂ (tensorFun B) (IsModif.prod (c.transport_natural f hc) (IsModif.id (idNat (q.hom f))))

end Semantics

end Cattrace.BraidedMonoidalBicategory
