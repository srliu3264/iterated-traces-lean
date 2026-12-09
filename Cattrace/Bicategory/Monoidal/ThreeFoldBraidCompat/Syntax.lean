import Cattrace.Bicategory.Monoidal.Symmetric
import Cattrace.Bicategory.Monoidal.ShadowRearrangement

/-!
# The braid-coherence cells of the 3-fold twisting map: the syntactic layer

The upstream module of `Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words` (coord/changes/rebr_refounding.md, part S; the
layering ruling (a) of `lean/.sandbox/G4/quasistrict/RULING_layering_linearity.md`): tensor words `Obj` in the strand 0-cells with
`Obj.eval`, `Obj.strands`; coherence words `Word` in `a`, `a•`, `b`, whiskering and composition, with `Word.eval` their 1-cells and
`Word.braidsAux`/`Word.braids` their positioned braidings; `⊗` on 2-cells (`tlIso`, `trIso`, `tensorIsoR`, `tensorIsoL`); words with a
hole (`Obj.fill`, `Word.fill`, `Obj.holes`, `Obj.hom`, `Word.transport`) and the refinement of a strand into a bundle (`Obj.subst`,
`Word.subst`, `Obj.eval_fill_subst`). Every declaration is Words.lean's (lines 96-354 of the version landed 2026-10-25), text
unchanged, under the same names and namespace, so that the 252 modules importing `Words` see them through its import closure;
`Obj.holes` is the definition of `SlotUnitForms/UnitStrandErase.lean` (text identical; that copy is deleted by the set, amendment 4
of the record). The formal bookkeeping cells `Cell`, `Cell.eval`, the existence theorem `threeFoldBraid_quasistrictBookkeeping`,
`rebr` and its laws stay downstream (`Words`, then `Cells`/`EvalIsCast` of the record), the canonical form `Canonical` imports this
module. Everything is stated under `BraidedMonoidalBicategoryStruct`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

/-! ### Tensor words and coherence words -/

section Words

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- Tensor words in the strand 0-cells: a strand, or the tensor of two words. -/
inductive Obj (B : Type u) : Type u
  | atom : B → Obj B
  | tensor : Obj B → Obj B → Obj B

/-- The 0-cell of a tensor word. -/
def Obj.eval : Obj B → B
  | .atom X => X
  | .tensor s t => s.eval ⊗ t.eval

/-- The strands of a tensor word, bottom to top. -/
def Obj.strands : Obj B → List B
  | .atom X => [X]
  | .tensor s t => s.strands ++ t.strands

/-- Coherence words: composites of the associator `a`, its adjoint inverse `a•`, the braiding `b` of two
tensor words, identities, whiskered on either side by identity 1-cells of tensor words. -/
inductive Word : Obj B → Obj B → Type u
  | id (s : Obj B) : Word s s
  | assoc (s t r : Obj B) : Word ((s.tensor t).tensor r) (s.tensor (t.tensor r))
  | assocInv (s t r : Obj B) : Word (s.tensor (t.tensor r)) ((s.tensor t).tensor r)
  | braid (s t : Obj B) : Word (s.tensor t) (t.tensor s)
  | comp {s t r : Obj B} : Word s t → Word t r → Word s r
  | whiskerL (p : Obj B) {s t : Obj B} : Word s t → Word (p.tensor s) (p.tensor t)
  | whiskerR {s t : Obj B} : Word s t → (q : Obj B) → Word (s.tensor q) (t.tensor q)

/-- The 1-cell of a coherence word. -/
def Word.eval : ∀ {s t : Obj B}, Word s t → (s.eval ⟶ t.eval)
  | _, _, .id s => 𝟙 s.eval
  | _, _, .assoc s t r => MonoidalBicategory.assoc s.eval t.eval r.eval
  | _, _, .assocInv s t r => MonoidalBicategory.assocInv s.eval t.eval r.eval
  | _, _, .braid s t => BraidedMonoidalBicategory.braid s.eval t.eval
  | _, _, .comp f g => f.eval ≫ g.eval
  | _, _, .whiskerL p f => 𝟙 p.eval ⊗ₘ f.eval
  | _, _, .whiskerR f q => f.eval ⊗ₘ 𝟙 q.eval

/-- The braidings of a coherence word, in order, each with the strands below it (`pre`) and the strands of
its two bundles. -/
def Word.braidsAux : ∀ {s t : Obj B}, List B → Word s t → List (List B × List B × List B)
  | _, _, _, .id _ => []
  | _, _, _, .assoc _ _ _ => []
  | _, _, _, .assocInv _ _ _ => []
  | _, _, pre, .braid s t => [(pre, s.strands, t.strands)]
  | _, _, pre, .comp f g => f.braidsAux pre ++ g.braidsAux pre
  | _, _, pre, .whiskerL p f => f.braidsAux (pre ++ p.strands)
  | _, _, pre, .whiskerR f _ => f.braidsAux pre

/-- The positioned braidings of a coherence word. -/
abbrev Word.braids {s t : Obj B} (w : Word s t) : List (List B × List B × List B) := w.braidsAux []

/-- `⊗` on 2-cells, identity on the left: `𝟙 W ⊗ h`. -/
abbrev tlIso (W : B) {X Y : B} {f g : X ⟶ Y} (h : f ≅ g) : 𝟙 W ⊗ₘ f ≅ 𝟙 W ⊗ₘ g :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) h)

/-- `⊗` on 2-cells, identity on the right: `h ⊗ 𝟙 W`. -/
abbrev trIso {X Y : B} {f g : X ⟶ Y} (h : f ≅ g) (W : B) : f ⊗ₘ 𝟙 W ≅ g ⊗ₘ 𝟙 W :=
  (tensorFun B).map₂Iso (Iso.prod h (Iso.refl (𝟙 W)))

/-- `⊗` on 2-cells, a 1-cell on the left: `f ⊗ h`. -/
abbrev tensorIsoR {X X' Y Y' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (h : g ≅ g') : f ⊗ₘ g ≅ f ⊗ₘ g' :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) h)

/-- `⊗` on 2-cells, a 1-cell on the right: `h ⊗ g`. -/
abbrev tensorIsoL {X X' Y Y' : B} {f f' : X ⟶ X'} (h : f ≅ f') (g : Y ⟶ Y') : f ⊗ₘ g ≅ f' ⊗ₘ g :=
  (tensorFun B).map₂Iso (Iso.prod h (Iso.refl g))

/-! #### Words with a hole, and their pseudonaturality in the 1-cell on the hole (the node's step 9) -/

/-- Fill the hole `none` of a tensor word over `Option B` with the 0-cell `X`. -/
def Obj.fill (X : B) : Obj (Option B) → Obj B
  | .atom none => .atom X
  | .atom (some Y) => .atom Y
  | .tensor s t => .tensor (s.fill X) (t.fill X)

/-- The number of holes of a tensor word with holes. -/
def Obj.holes : Obj (Option B) → ℕ
  | .atom none => 1
  | .atom (some _) => 0
  | .tensor s t => s.holes + t.holes

/-- A coherence word preserves the number of holes (moved from `SlotUnitForms/UnitStrandErase`, text unchanged). -/
theorem Word.holes_eq : ∀ {s t : Obj (Option B)}, Word s t → s.holes = t.holes
  | _, _, .id _ => rfl
  | _, _, .assoc s t r => by simp only [Obj.holes]; omega
  | _, _, .assocInv s t r => by simp only [Obj.holes]; omega
  | _, _, .braid s t => by simp only [Obj.holes]; omega
  | _, _, .comp g k => (Word.holes_eq g).trans (Word.holes_eq k)
  | _, _, .whiskerL p g => by simp only [Obj.holes, Word.holes_eq g]
  | _, _, .whiskerR g q => by simp only [Obj.holes, Word.holes_eq g]

/-- Fill the hole of a coherence word (a template of a word, generic in one strand). -/
def Word.fill (X : B) : ∀ {s t : Obj (Option B)}, Word s t → Word (s.fill X) (t.fill X)
  | _, _, .id s => .id (s.fill X)
  | _, _, .assoc s t r => .assoc (s.fill X) (t.fill X) (r.fill X)
  | _, _, .assocInv s t r => .assocInv (s.fill X) (t.fill X) (r.fill X)
  | _, _, .braid s t => .braid (s.fill X) (t.fill X)
  | _, _, .comp f g => .comp (f.fill X) (g.fill X)
  | _, _, .whiskerL p f => .whiskerL (p.fill X) (f.fill X)
  | _, _, .whiskerR f q => .whiskerR (f.fill X) (q.fill X)

/-- The 1-cell `f : X ⟶ X'` placed on the hole of a tensor word, identities on the other strands. -/
def Obj.hom {X X' : B} (f : X ⟶ X') : ∀ s : Obj (Option B), (s.fill X).eval ⟶ (s.fill X').eval
  | .atom none => f
  | .atom (some Y) => 𝟙 Y
  | .tensor s t => s.hom f ⊗ₘ t.hom f

/-- The pseudonaturality of a coherence word in the 1-cell `f` on its hole, `(f on the hole) ⊙ w(X') ≅ w(X) ⊙ (f on the
hole)`: the pseudonaturality 2-cells of `a`, `a•`, `b` (`assocNat`, `assocInvNat`, `braidNat`) at the cells of the word,
the tensorator of `⊗` for the whiskerings, the unitors and associators of `B` (the node's step 9: every cell of a word
is natural in the 1-cells carried by the strands). -/
def Word.transport {X X' : B} (f : X ⟶ X') :
    ∀ {s t : Obj (Option B)} (w : Word s t), s.hom f ≫ (w.fill X').eval ≅ (w.fill X).eval ≫ t.hom f
  | _, _, .id s => ρ_ (s.hom f) ≪≫ (λ_ (s.hom f)).symm
  | _, _, .assoc s t r => assocNat (s.hom f) (t.hom f) (r.hom f)
  | _, _, .assocInv s t r => assocInvNat (s.hom f) (t.hom f) (r.hom f)
  | _, _, .braid s t => braidNat (s.hom f) (t.hom f)
  | _, _, .comp g h =>
      (α_ _ _ _).symm ≪≫ whiskerRightIso (Word.transport f g) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (Word.transport f h) ≪≫ (α_ _ _ _).symm
  | _, _, .whiskerL p g =>
      ((tensorFun B).mapComp (p.hom f ×ₘ _) (𝟙 _ ×ₘ _)).symm ≪≫
        (tensorFun B).map₂Iso (Iso.prod (ρ_ (p.hom f) ≪≫ (λ_ (p.hom f)).symm) (Word.transport f g)) ≪≫
        (tensorFun B).mapComp (𝟙 _ ×ₘ _) (p.hom f ×ₘ _)
  | _, _, .whiskerR g q =>
      ((tensorFun B).mapComp (_ ×ₘ q.hom f) (_ ×ₘ 𝟙 _)).symm ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Word.transport f g) (ρ_ (q.hom f) ≪≫ (λ_ (q.hom f)).symm)) ≪≫
        (tensorFun B).mapComp (_ ×ₘ 𝟙 _) (_ ×ₘ q.hom f)

/-! #### Refining a strand into a bundle -/

/-- Substitute the tensor word `σ` for the hole of a tensor word: the strand of the hole read as a bundle (a word on the
eight strands with the pair `(ccA, c1A*)` as one strand, refined to a word on the ten strands). -/
def Obj.subst : Obj (Option B) → Obj (Option B) → Obj (Option B)
  | .atom none, σ => σ
  | .atom (some Y), _ => .atom (some Y)
  | .tensor s t, σ => .tensor (s.subst σ) (t.subst σ)

/-- Substitute the tensor word `σ` for the hole of a coherence word. -/
def Word.subst : ∀ {s t : Obj (Option B)}, Word s t → (σ : Obj (Option B)) → Word (s.subst σ) (t.subst σ)
  | _, _, .id s, σ => .id (s.subst σ)
  | _, _, .assoc s t r, σ => .assoc (s.subst σ) (t.subst σ) (r.subst σ)
  | _, _, .assocInv s t r, σ => .assocInv (s.subst σ) (t.subst σ) (r.subst σ)
  | _, _, .braid s t, σ => .braid (s.subst σ) (t.subst σ)
  | _, _, .comp f g, σ => .comp (f.subst σ) (g.subst σ)
  | _, _, .whiskerL p f, σ => .whiskerL (p.subst σ) (f.subst σ)
  | _, _, .whiskerR f q, σ => .whiskerR (f.subst σ) (q.subst σ)

/-- Filling after substituting is filling with the 0-cell of the substituted word (on 0-cells). -/
theorem Obj.eval_fill_subst (σ : Obj (Option B)) (X : B) :
    ∀ s : Obj (Option B), ((s.subst σ).fill X).eval = (s.fill (σ.fill X).eval).eval
  | .atom none => rfl
  | .atom (some _) => rfl
  | .tensor s t => by
      show ((s.subst σ).fill X).eval ⊗ ((t.subst σ).fill X).eval = (s.fill _).eval ⊗ (t.fill _).eval
      rw [Obj.eval_fill_subst σ X s, Obj.eval_fill_subst σ X t]


end Words

end BraidedMonoidalBicategory

end Cattrace
