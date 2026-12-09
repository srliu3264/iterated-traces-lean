import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Syntax

/-! # `ThreeFoldBraidCompat.BraidsShape`: the positioned braidings of a word are determined by its source strands and their lengths

G2 (p45 hand), 2026-10-30; a module of its own upstream of `ThreeFoldBraidCompat.TransportCast` (G4's agreement, lead G2). Pure syntax,
generic in the label type: nothing here needs a bicategory, so everything applies to words over `Option B` (templates with holes), which
is what `rebr_transport` needs — its hypotheses compare the braids of the FILLED words `w.fill X`, and the proof needs the braids of the
templates themselves to agree.

The argument. An entry `(pre, Z, W)` of `w.braids` is the strands below the braiding and the strands of its two bundles, so the entry is
determined by the strand list at that point and the three lengths; the strand list after the braiding is `pre ++ W ++ Z ++ rest`. Hence
the whole list is rebuilt from the source strands and the entry lengths (`reconstruct`, `Word.braidsAux_eq_reconstruct`), and `fill`
preserves lengths (`Word.braids_fill`): two templates with the same source and the same filled braids have the same braids
(`Word.braids_eq_of_fill_braids_eq`). -/

universe u

namespace Cattrace.BraidedMonoidalBicategory

/-! ### Filling the hole maps the strands and the braids entrywise -/

/-- A function applied to the three strand lists of a positioned braiding. -/
def mapEntry {L L' : Type*} (g : L → L') : List L × List L × List L → List L' × List L' × List L'
  | (p, Z, W) => (p.map g, Z.map g, W.map g)

section Fill

variable {B : Type u}

/-- The strands of a filled tensor word: the hole becomes `X`, the other strands stay. -/
theorem Obj.strands_fill (X : B) : ∀ (s : Obj (Option B)), (s.fill X).strands = s.strands.map (·.getD X)
  | .atom none => rfl
  | .atom (some _) => rfl
  | .tensor s t => by
      simp only [Obj.fill, Obj.strands, List.map_append, Obj.strands_fill X s, Obj.strands_fill X t]

/-- The positioned braidings of a filled word, below filled strands: the braidings of the template, filled entrywise. -/
theorem Word.braidsAux_fill (X : B) : ∀ {s t : Obj (Option B)} (w : Word s t) (pre : List (Option B)),
    (w.fill X).braidsAux (pre.map (·.getD X)) = (w.braidsAux pre).map (mapEntry (·.getD X))
  | _, _, .id _, _ => rfl
  | _, _, .assoc _ _ _, _ => rfl
  | _, _, .assocInv _ _ _, _ => rfl
  | _, _, .braid s t, pre => by
      simp only [Word.fill, Word.braidsAux, List.map_cons, List.map_nil, mapEntry, Obj.strands_fill]
  | _, _, .comp f g, pre => by
      simp only [Word.fill, Word.braidsAux, List.map_append, Word.braidsAux_fill X f pre, Word.braidsAux_fill X g pre]
  | _, _, .whiskerL p f, pre => by
      simp only [Word.fill, Word.braidsAux]
      rw [← Word.braidsAux_fill X f (pre ++ p.strands), List.map_append, Obj.strands_fill]
  | _, _, .whiskerR f _, pre => by
      simp only [Word.fill, Word.braidsAux]
      exact Word.braidsAux_fill X f pre

/-- The positioned braidings of a filled word are those of the template, filled entrywise. -/
theorem Word.braids_fill (X : B) {s t : Obj (Option B)} (w : Word s t) :
    (w.fill X).braids = w.braids.map (mapEntry (·.getD X)) :=
  Word.braidsAux_fill X w []

end Fill

/-! ### The shape of a braiding list, and the strands and entries it determines -/

section Shape

variable {L : Type*}

/-- The lengths of the three strand lists of a positioned braiding. -/
def entryShape : List L × List L × List L → ℕ × ℕ × ℕ
  | (p, Z, W) => (p.length, Z.length, W.length)

/-- The shape of a positioned-braiding list: the lengths of its entries. -/
def shape (l : List (List L × List L × List L)) : List (ℕ × ℕ × ℕ) := l.map entryShape

/-- One positioned swap of two blocks, given by lengths, on a strand list: `pre ++ Z ++ W ++ rest ↦ pre ++ W ++ Z ++ rest`. -/
def swapAt (src : List L) (a b c : ℕ) : List L :=
  src.take a ++ (((src.drop a).drop b).take c ++ ((src.drop a).take b ++ ((src.drop a).drop b).drop c))

/-- The strands after a list of positioned swaps. -/
def run : List L → List (ℕ × ℕ × ℕ) → List L
  | src, [] => src
  | src, (a, b, c) :: sh => run (swapAt src a b c) sh

/-- The positioned braidings rebuilt from the running strands and the shape. -/
def reconstruct : List L → List (ℕ × ℕ × ℕ) → List (List L × List L × List L)
  | _, [] => []
  | src, (a, b, c) :: sh =>
      (src.take a, (src.drop a).take b, ((src.drop a).drop b).take c) :: reconstruct (swapAt src a b c) sh

theorem entryShape_mapEntry {L' : Type*} (g : L → L') (x : List L × List L × List L) :
    entryShape (mapEntry g x) = entryShape x := by
  obtain ⟨p, Z, W⟩ := x
  simp only [mapEntry, entryShape, List.length_map]

theorem shape_map {L' : Type*} (g : L → L') (l : List (List L × List L × List L)) :
    shape (l.map (mapEntry g)) = shape l := by
  simp only [shape, List.map_map]
  exact List.map_congr_left fun x _ => entryShape_mapEntry g x

theorem shape_append (l₁ l₂ : List (List L × List L × List L)) : shape (l₁ ++ l₂) = shape l₁ ++ shape l₂ :=
  List.map_append ..

theorem run_append (src : List L) (sh₁ sh₂ : List (ℕ × ℕ × ℕ)) : run src (sh₁ ++ sh₂) = run (run src sh₁) sh₂ := by
  induction sh₁ generalizing src with
  | nil => rfl
  | cons x sh ih => obtain ⟨a, b, c⟩ := x; simp only [List.cons_append, run]; exact ih _

theorem reconstruct_append (src : List L) (sh₁ sh₂ : List (ℕ × ℕ × ℕ)) :
    reconstruct src (sh₁ ++ sh₂) = reconstruct src sh₁ ++ reconstruct (run src sh₁) sh₂ := by
  induction sh₁ generalizing src with
  | nil => rfl
  | cons x sh ih => obtain ⟨a, b, c⟩ := x; simp only [List.cons_append, reconstruct, run]; rw [ih]

/-- The swap by the lengths of `pre`, `Z`, `W` on `pre ++ Z ++ W ++ rest` exchanges the two blocks. -/
theorem swapAt_append (pre Z W rest : List L) :
    swapAt (pre ++ (Z ++ (W ++ rest))) pre.length Z.length W.length = pre ++ (W ++ (Z ++ rest)) := by
  simp only [swapAt, List.take_left, List.drop_left]

/-- The entry rebuilt by the lengths of `pre`, `Z`, `W` on `pre ++ Z ++ W ++ rest` is `(pre, Z, W)`. -/
theorem reconstruct_single (pre Z W rest : List L) :
    reconstruct (pre ++ (Z ++ (W ++ rest))) [(pre.length, Z.length, W.length)] = [(pre, Z, W)] := by
  simp only [reconstruct, List.take_left, List.drop_left]

end Shape

/-! ### The braids of a word are rebuilt from its source strands and their shape -/

section Words

variable {B : Type u}

/-- Running the shape of `w.braidsAux pre` on `pre ++ s.strands ++ rest` ends at `pre ++ t.strands ++ rest`. -/
theorem Word.run_braidsAux : ∀ {s t : Obj B} (w : Word s t) (pre rest : List B),
    run (pre ++ (s.strands ++ rest)) (shape (w.braidsAux pre)) = pre ++ (t.strands ++ rest)
  | _, _, .id _, _, _ => rfl
  | _, _, .assoc _ _ _, pre, rest => by
      simp only [Obj.strands, Word.braidsAux, shape, List.map_nil, run, List.append_assoc]
  | _, _, .assocInv _ _ _, pre, rest => by
      simp only [Obj.strands, Word.braidsAux, shape, List.map_nil, run, List.append_assoc]
  | _, _, .braid s t, pre, rest => by
      simp only [Obj.strands, Word.braidsAux, shape, List.map_cons, List.map_nil, entryShape, run, List.append_assoc]
      exact swapAt_append pre s.strands t.strands rest
  | _, _, .comp f g, pre, rest => by
      simp only [Word.braidsAux, shape_append, run_append, Word.run_braidsAux f pre rest, Word.run_braidsAux g pre rest]
  | _, _, .whiskerL p f, pre, rest => by
      simp only [Obj.strands, Word.braidsAux]
      have := Word.run_braidsAux f (pre ++ p.strands) rest
      simpa only [List.append_assoc] using this
  | _, _, .whiskerR f q, pre, rest => by
      simp only [Obj.strands, Word.braidsAux]
      have := Word.run_braidsAux f pre (q.strands ++ rest)
      simpa only [List.append_assoc] using this

/-- The positioned braidings of a word below `pre`, rebuilt from the strands `pre ++ s.strands ++ rest` and their shape. -/
theorem Word.braidsAux_eq_reconstruct : ∀ {s t : Obj B} (w : Word s t) (pre rest : List B),
    w.braidsAux pre = reconstruct (pre ++ (s.strands ++ rest)) (shape (w.braidsAux pre))
  | _, _, .id _, _, _ => rfl
  | _, _, .assoc _ _ _, _, _ => rfl
  | _, _, .assocInv _ _ _, _, _ => rfl
  | _, _, .braid s t, pre, rest => by
      simp only [Obj.strands, Word.braidsAux, shape, List.map_cons, List.map_nil, entryShape, List.append_assoc]
      exact (reconstruct_single pre s.strands t.strands rest).symm
  | _, _, .comp f g, pre, rest => by
      simp only [Word.braidsAux, shape_append, reconstruct_append, Word.run_braidsAux f pre rest]
      rw [← Word.braidsAux_eq_reconstruct f pre rest, ← Word.braidsAux_eq_reconstruct g pre rest]
  | _, _, .whiskerL p f, pre, rest => by
      simp only [Obj.strands, Word.braidsAux]
      have := Word.braidsAux_eq_reconstruct f (pre ++ p.strands) rest
      simpa only [List.append_assoc] using this
  | _, _, .whiskerR f q, pre, rest => by
      simp only [Obj.strands, Word.braidsAux]
      have := Word.braidsAux_eq_reconstruct f pre (q.strands ++ rest)
      simpa only [List.append_assoc] using this

/-- The positioned braidings of a word are rebuilt from its source strands and their shape. -/
theorem Word.braids_eq_reconstruct {s t : Obj B} (w : Word s t) : w.braids = reconstruct s.strands (shape w.braids) := by
  have := Word.braidsAux_eq_reconstruct w [] []
  simpa only [List.nil_append, List.append_nil] using this

/-- **Two templates with the same filled braids have the same braids**: the braids of a word are determined by its source strands and the
lengths of the entries, and filling the hole preserves the lengths. -/
theorem Word.braids_eq_of_fill_braids_eq (X : B) {s t : Obj (Option B)} (w₁ w₂ : Word s t)
    (h : (w₁.fill X).braids = (w₂.fill X).braids) : w₁.braids = w₂.braids := by
  have hs : shape w₁.braids = shape w₂.braids := by
    have h' := congrArg shape h
    rwa [Word.braids_fill, Word.braids_fill, shape_map, shape_map] at h'
  rw [Word.braids_eq_reconstruct w₁, Word.braids_eq_reconstruct w₂, hs]

end Words

end Cattrace.BraidedMonoidalBicategory
