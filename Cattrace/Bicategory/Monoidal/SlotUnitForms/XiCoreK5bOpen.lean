import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK4bOpen
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm

/-!
# XiCoreK5bOpen: the opening/B link of the union segment K5b∪K4' (frozen statements + rfl readings, G3 a0426; a7c52 writes the core)

The union segment (a3502's cut, 03:06Z): START = K3b's end with K4's START letters as context; END = after Step43 with s2, s4, s6 whole.
Route B (slot/opening + the Stage-4 tail) = [Ca-halves⁻¹ at 4 ; ν_{4,3} (the slot's c1 ⊙ c2 dying in `conjSlotOpen`)] ; Step27 ; the EV moves 28–35 ;
Step36 whole ; the EV moves 37, 38, 42 ; Step43 — with Steps 39–41 (K2's brick: Ed under 4 creating s5, and s5's passes) exchanged out of the window
(their supports `4 | 8 10` are disjoint from Steps 42–43's `(1 9) 7`). Route A (γ₁) = K4's Route A ; C4's `ν⁻¹_{7,9}` with its merges ; the `HS⁻¹`
merges of `⟦2▷9⟧ ⟦3▷9⟧ ⟦4▷9⟧ ⟦7▷9⟧` into s4 and of `⟦1▷7⟧ ⟦9▷7⟧` into s6 ; E6's `(2 3)`-over-9 slide as the (a)-layer carry. This module gives the B side's
bricks and the two merge stations; Steps 27, 30, 31 are read in `XiCoreK4bOpen` (`xcK4b_S27_eq`, `xcK4b_S30_eq`, `xcK4b_S31_eq`).

**Readings (all `rfl`)**: `xcK5bO_S28_eq … xcK5bO_S43_eq` (Steps 28, 29, 32–38, 40–43), each the brick under its `whiskerLeftIso` head and the
`(α_).symm ≪≫ whiskerRightIso · _ ≪≫ α_` wrapper. Kinds: 28, 32 are step-(1) carries (`Word.transport` of Ed's firing along a created letter:
`gamma1S4Aux6/7`); 29, 33, 37, 41 are `sinkBottomPast d.coevDual` of C7 (bottom pair `5 6`) at a created letter, backwards (the letter passes the
firing); 34, 35, 40 are `sinkBottomPast` of E6 / C2 / E6 at another event; 38, 42 are `sinkTopEmptyPast` (two sinks on the top pairs); 36 and 43 are
the two slides whose letters the segment keeps (s4, s6). In the assembly each EV move is a 1-cell swap already in `sinkBottomPast`/`Word.transport`
form; the sinks' firings pass the fragment's 2-cells by `xcK2b_fireExchange` (split cells), `xcK4b_fireExchangeIso` (isos), `xcK4b_rightPass` (a right
block), and two 2-cells on disjoint blocks commute by `xcK5bO_blockComm` below.

**Stations** (bottom-up stackings; C7 `(5 6)` fired at every step here, Ed `(8 10)` fired from Step35 on, E6 `(2 3)` and C2 `(7 4)` fired inside the fragment):
word 26 `[1 2 | 7 4 | 3 | 9 | 8 10]` → 27 (s2) → … → 30 `[1 | 2 3 | 7 | 4 9]` → 31 (s3) → … → 35 `[1 | 7 2 3 4 | 9 | 8 10]` → 36 (s4 = `⟦(7 (2 3) 4) ▷ 9⟧`, rest `8 10`)
→ 37, 38 → 39–41 (s5: exchanged out) → 42 `[1 9 | 7 | 4]` (Ca at the bottom after Ed fired) → 43 (s6 = `⟦(1 9) ▷ 7⟧`, rest `4`).

**The two merge stations** (Route A's `HS⁻¹` merges, as `rebrConj` identities on the brick words): `xcK5bO_mergeS6W` — `⟦y₁▷Z⟧ ⊙ ⟦y₂▷Z⟧`? no: s6's split
`hexSVar₁W y₁ y₂ Z` reads `⟦(y₁ y₂) ▷ Z⟧ = a ⊙ (y₁ ◁ ⟦y₂▷Z⟧) ⊙ a• ⊙ (⟦y₁▷Z⟧ ▷ y₂) ⊙ a` (first `9` over `7`, then `1` over `7`) — the merge is its `.symm`
in `slideOverT`'s nesting (`xcK5bO_s6W`), one `ctxIso` factor with two `rebr`s; `xcK5bO_mergeS4W` — three `hexSVar₁W` factors (`x ∣ (y₁ y₂ w)`, `y₁ ∣ (y₂ w)`,
`y₂ ∣ w`) from the four singles `⟦w▷Z⟧ ⊙ ⟦y₂▷Z⟧ ⊙ ⟦y₁▷Z⟧ ⊙ ⟦x▷Z⟧` (read left to right) to s4 in `enclosedSlideOverT`'s nesting (`xcK5bO_s4W`). Both are
definitions (bookkeeping around the hexagon atoms); the core (a7c52) composes them with C4's `ν⁻¹_{7,9}` and K4's Route A.

`xcK5bO_blockComm` (proved in place, `whisker_exchange`): two isos on the two tensor factors commute — the EV fact for Steps 39–41 past 42–43 and for
the sinks' swaps against the fragment's cells on disjoint strands. The module has no `sorry`: a statement/bookkeeping module for the core's taker. Axioms: standard.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

/-- **Two isos on the two tensor factors commute** (`whisker_exchange`): `η ⊗ U` then `U ⊗ θ` equals `U ⊗ θ` then `η ⊗ U`. -/
theorem xcK5bO_blockComm {X X' Y Y' : B} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (η : f ≅ f') (θ : g ≅ g') :
    whiskerRightIso (trWhisk η Y) (𝟙 X' ⊗ₘ g) ≪≫ whiskerLeftIso (f' ⊗ₘ 𝟙 Y) (tlWhisk X' θ) =
      whiskerLeftIso (f ⊗ₘ 𝟙 Y) (tlWhisk X' θ) ≪≫ whiskerRightIso (trWhisk η Y) (𝟙 X' ⊗ₘ g') := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact (whisker_exchange (trWhisk η Y).hom (tlWhisk X' θ).hom).symm

/-- s4 `⟦(x (y₁ y₂) w) ▷ Z⟧_T` in `enclosedSlideOverT`'s nesting: the block `x ⊗ (y₁ ⊗ (y₂ ⊗ w))` (C2's pair enclosing E6's) crosses `Z`, rest `T`. -/
abbrev xcK5bO_s4W (x y₁ y₂ w Z T : Obj B) :
    Word (x.tensor (y₁.tensor (y₂.tensor (w.tensor (Z.tensor T))))) (Z.tensor (x.tensor (y₁.tensor (y₂.tensor (w.tensor T))))) :=
  ((((Word.whiskerL x ((Word.whiskerL y₁ (Word.assocInv y₂ w (Z.tensor T))).comp (Word.assocInv y₁ (y₂.tensor w) (Z.tensor T)))).comp
        (Word.assocInv x (y₁.tensor (y₂.tensor w)) (Z.tensor T))).comp
      (Word.assocInv (x.tensor (y₁.tensor (y₂.tensor w))) Z T)).comp
    (Word.whiskerR (Word.braid (x.tensor (y₁.tensor (y₂.tensor w))) Z) T)).comp
  ((Word.assoc Z (x.tensor (y₁.tensor (y₂.tensor w))) T).comp
    (Word.whiskerL Z ((Word.assoc x (y₁.tensor (y₂.tensor w)) T).comp
      (Word.whiskerL x ((Word.assoc y₁ (y₂.tensor w) T).comp (Word.whiskerL y₁ (Word.assoc y₂ w T)))))))

/-- The `eval` of `xcK5bO_s4W` is the crossing part of `enclosedSlideOverT`'s target (`rfl`). -/
theorem xcK5bO_s4W_eval (x y₁ y₂ w Z T : Obj B) :
    (xcK5bO_s4W x y₁ y₂ w Z T).eval =
      (((((𝟙 x.eval ⊗ₘ ((𝟙 y₁.eval ⊗ₘ (assocInv y₂.eval w.eval (Z.eval ⊗ T.eval))) ≫ (assocInv y₁.eval (y₂.eval ⊗ w.eval) (Z.eval ⊗ T.eval)))) ≫
            (assocInv x.eval (y₁.eval ⊗ (y₂.eval ⊗ w.eval)) (Z.eval ⊗ T.eval))) ≫
          (assocInv (x.eval ⊗ (y₁.eval ⊗ (y₂.eval ⊗ w.eval))) Z.eval T.eval)) ≫
        ((braid (x.eval ⊗ (y₁.eval ⊗ (y₂.eval ⊗ w.eval))) Z.eval) ⊗ₘ 𝟙 T.eval)) ≫
      ((assoc Z.eval (x.eval ⊗ (y₁.eval ⊗ (y₂.eval ⊗ w.eval))) T.eval) ≫
        (𝟙 Z.eval ⊗ₘ ((assoc x.eval (y₁.eval ⊗ (y₂.eval ⊗ w.eval)) T.eval) ≫
          (𝟙 x.eval ⊗ₘ ((assoc y₁.eval (y₂.eval ⊗ w.eval) T.eval) ≫ (𝟙 y₁.eval ⊗ₘ (assoc y₂.eval w.eval T.eval)))))))) := rfl

/-- s6 `⟦(y₁ y₂) ▷ Z⟧_T` in `slideOverT`'s nesting (Ca's pair `(1 9)` over `7`, rest `4`; no left context). -/
abbrev xcK5bO_s6W (y₁ y₂ Z T : Obj B) :
    Word (y₁.tensor (y₂.tensor (Z.tensor T))) (Z.tensor (y₁.tensor (y₂.tensor T))) :=
  (((Word.assocInv y₁ y₂ (Z.tensor T)).comp (Word.assocInv (y₁.tensor y₂) Z T)).comp (Word.whiskerR (Word.braid (y₁.tensor y₂) Z) T)).comp
    ((Word.assoc Z (y₁.tensor y₂) T).comp (Word.whiskerL Z (Word.assoc y₁ y₂ T)))

/-- The `eval` of `xcK5bO_s6W` is the crossing part of `slideOverT`'s target (`rfl`). -/
theorem xcK5bO_s6W_eval (y₁ y₂ Z T : Obj B) :
    (xcK5bO_s6W y₁ y₂ Z T).eval =
      ((((assocInv y₁.eval y₂.eval (Z.eval ⊗ T.eval)) ≫ (assocInv (y₁.eval ⊗ y₂.eval) Z.eval T.eval)) ≫
        ((braid (y₁.eval ⊗ y₂.eval) Z.eval) ⊗ₘ 𝟙 T.eval)) ≫ ((assoc Z.eval (y₁.eval ⊗ y₂.eval) T.eval) ≫ (𝟙 Z.eval ⊗ₘ (assoc y₁.eval y₂.eval T.eval)))) := rfl

/-- The two singles of s6, `⟦y₂ ▷ Z⟧ ⊙ ⟦y₁ ▷ Z⟧` (first `9` over `7` under `1`, then `1` over `7`), in the nesting `wS₁Tgt`'s context gives
them: `a ⊙ (y₁ ◁ (b_{y₂,Z} ▷ T)-form) ⊙ a• ⊙ (b_{y₁,Z} ▷ (y₂ T)) ⊙ a`, read on the words. -/
abbrev xcK5bO_s6SinglesW (y₁ y₂ Z T : Obj B) :
    Word (y₁.tensor (y₂.tensor (Z.tensor T))) (Z.tensor (y₁.tensor (y₂.tensor T))) :=
  (Word.whiskerL y₁ ((Word.assocInv y₂ Z T).comp ((Word.whiskerR (Word.braid y₂ Z) T).comp (Word.assoc Z y₂ T)))).comp
    ((Word.assocInv y₁ Z (y₂.tensor T)).comp ((Word.whiskerR (Word.braid y₁ Z) (y₂.tensor T)).comp (Word.assoc Z y₁ (y₂.tensor T))))

set_option linter.unusedSimpArgs false in
/-- **The merge into s6** (Route A's `HS⁻¹` of `⟦1▷7⟧ ⟦9▷7⟧`): `rebr` to `wS₁Tgt`'s context, `(hexSVar₁W y₁ y₂ Z).symm` whiskered by `T` in its
`a• ⊙ a•`/`a ⊙ (Z ◁ a)` context, `rebr` to `slideOverT`'s nesting. -/
def xcK5bO_mergeS6W (y₁ y₂ Z T : Obj B) : (xcK5bO_s6SinglesW y₁ y₂ Z T).eval ≅ (xcK5bO_s6W y₁ y₂ Z T).eval :=
  rebr (xcK5bO_s6SinglesW y₁ y₂ Z T)
      (((Word.assocInv y₁ y₂ (Z.tensor T)).comp (Word.assocInv (y₁.tensor y₂) Z T)).comp
        ((Word.whiskerR (wS₁Tgt y₁ y₂ Z) T).comp ((Word.assoc Z (y₁.tensor y₂) T).comp (Word.whiskerL Z (Word.assoc y₁ y₂ T)))))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
    ctxIso ((Word.assocInv y₁ y₂ (Z.tensor T)).comp (Word.assocInv (y₁.tensor y₂) Z T)) (trW (hexSVar₁W y₁ y₂ Z).symm T)
      ((Word.assoc Z (y₁.tensor y₂) T).comp (Word.whiskerL Z (Word.assoc y₁ y₂ T))) ≪≫
    rebr (((Word.assocInv y₁ y₂ (Z.tensor T)).comp (Word.assocInv (y₁.tensor y₂) Z T)).comp
        ((Word.whiskerR (Word.braid (y₁.tensor y₂) Z) T).comp ((Word.assoc Z (y₁.tensor y₂) T).comp (Word.whiskerL Z (Word.assoc y₁ y₂ T)))))
      (xcK5bO_s6W y₁ y₂ Z T)
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])


/-- The four singles of s4, `⟦w▷Z⟧ ⊙ ⟦y₂▷Z⟧ ⊙ ⟦y₁▷Z⟧ ⊙ ⟦x▷Z⟧` (each in the single-strand nesting `a• ⊙ (b ▷ rest) ⊙ a`, under the strands above it). -/
abbrev xcK5bO_s4SinglesW (x y₁ y₂ w Z T : Obj B) :
    Word (x.tensor (y₁.tensor (y₂.tensor (w.tensor (Z.tensor T))))) (Z.tensor (x.tensor (y₁.tensor (y₂.tensor (w.tensor T))))) :=
  ((Word.whiskerL x (Word.whiskerL y₁ (Word.whiskerL y₂ ((Word.assocInv w Z T).comp ((Word.whiskerR (Word.braid w Z) T).comp (Word.assoc Z w T)))))).comp ((Word.whiskerL x (Word.whiskerL y₁ ((Word.assocInv y₂ Z (w.tensor T)).comp ((Word.whiskerR (Word.braid y₂ Z) (w.tensor T)).comp (Word.assoc Z y₂ (w.tensor T)))))).comp ((Word.whiskerL x ((Word.assocInv y₁ Z (y₂.tensor (w.tensor T))).comp ((Word.whiskerR (Word.braid y₁ Z) (y₂.tensor (w.tensor T))).comp (Word.assoc Z y₁ (y₂.tensor (w.tensor T)))))).comp ((Word.assocInv x Z (y₁.tensor (y₂.tensor (w.tensor T)))).comp ((Word.whiskerR (Word.braid x Z) (y₁.tensor (y₂.tensor (w.tensor T)))).comp (Word.assoc Z x (y₁.tensor (y₂.tensor (w.tensor T)))))))))

set_option linter.unusedSimpArgs false in
/-- **The merge into s4** (Route A's three `HS⁻¹` merges of `⟦w▷Z⟧ ⟦y₂▷Z⟧ ⟦y₁▷Z⟧ ⟦x▷Z⟧`, innermost first): `xcK5bO_mergeS6W` at `(y₂, w)` under
`x y₁`, at `(y₁, y₂ ⊗ w)` under `x` with the nesting letters `a•_{y₂,w,ZT}`/`a_{y₂,w,T}`, at `(x, y₁ ⊗ (y₂ ⊗ w))` with `a•_{y₁,y₂w,ZT}`/`a_{y₁,y₂w,T}`,
and the `rebr`s between the nestings, ending in `enclosedSlideOverT`'s nesting `xcK5bO_s4W`. -/
def xcK5bO_mergeS4W (x y₁ y₂ w Z T : Obj B) : (xcK5bO_s4SinglesW x y₁ y₂ w Z T).eval ≅ (xcK5bO_s4W x y₁ y₂ w Z T).eval :=
  rebr (xcK5bO_s4SinglesW x y₁ y₂ w Z T) ((Word.whiskerL x (Word.whiskerL y₁ (xcK5bO_s6SinglesW y₂ w Z T))).comp ((Word.whiskerL x ((Word.assocInv y₁ Z (y₂.tensor (w.tensor T))).comp ((Word.whiskerR (Word.braid y₁ Z) (y₂.tensor (w.tensor T))).comp (Word.assoc Z y₁ (y₂.tensor (w.tensor T)))))).comp ((Word.assocInv x Z (y₁.tensor (y₂.tensor (w.tensor T)))).comp ((Word.whiskerR (Word.braid x Z) (y₁.tensor (y₂.tensor (w.tensor T)))).comp (Word.assoc Z x (y₁.tensor (y₂.tensor (w.tensor T)))))))) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
  wrIso (tlW x (tlW y₁ (xcK5bO_mergeS6W y₂ w Z T))) ((Word.whiskerL x ((Word.assocInv y₁ Z (y₂.tensor (w.tensor T))).comp ((Word.whiskerR (Word.braid y₁ Z) (y₂.tensor (w.tensor T))).comp (Word.assoc Z y₁ (y₂.tensor (w.tensor T)))))).comp ((Word.assocInv x Z (y₁.tensor (y₂.tensor (w.tensor T)))).comp ((Word.whiskerR (Word.braid x Z) (y₁.tensor (y₂.tensor (w.tensor T)))).comp (Word.assoc Z x (y₁.tensor (y₂.tensor (w.tensor T))))))) ≪≫
  rebr ((Word.whiskerL x (Word.whiskerL y₁ (xcK5bO_s6W y₂ w Z T))).comp ((Word.whiskerL x ((Word.assocInv y₁ Z (y₂.tensor (w.tensor T))).comp ((Word.whiskerR (Word.braid y₁ Z) (y₂.tensor (w.tensor T))).comp (Word.assoc Z y₁ (y₂.tensor (w.tensor T)))))).comp ((Word.assocInv x Z (y₁.tensor (y₂.tensor (w.tensor T)))).comp ((Word.whiskerR (Word.braid x Z) (y₁.tensor (y₂.tensor (w.tensor T)))).comp (Word.assoc Z x (y₁.tensor (y₂.tensor (w.tensor T)))))))) ((Word.whiskerL x (Word.whiskerL y₁ (Word.assocInv y₂ w (Z.tensor T)))).comp ((Word.whiskerL x (xcK5bO_s6SinglesW y₁ (y₂.tensor w) Z T)).comp ((Word.whiskerL x (Word.whiskerL Z (Word.whiskerL y₁ (Word.assoc y₂ w T)))).comp ((Word.assocInv x Z (y₁.tensor (y₂.tensor (w.tensor T)))).comp ((Word.whiskerR (Word.braid x Z) (y₁.tensor (y₂.tensor (w.tensor T)))).comp (Word.assoc Z x (y₁.tensor (y₂.tensor (w.tensor T))))))))) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
  wlIso (Word.whiskerL x (Word.whiskerL y₁ (Word.assocInv y₂ w (Z.tensor T)))) (wrIso (tlW x (xcK5bO_mergeS6W y₁ (y₂.tensor w) Z T)) ((Word.whiskerL x (Word.whiskerL Z (Word.whiskerL y₁ (Word.assoc y₂ w T)))).comp ((Word.assocInv x Z (y₁.tensor (y₂.tensor (w.tensor T)))).comp ((Word.whiskerR (Word.braid x Z) (y₁.tensor (y₂.tensor (w.tensor T)))).comp (Word.assoc Z x (y₁.tensor (y₂.tensor (w.tensor T)))))))) ≪≫
  rebr ((Word.whiskerL x (Word.whiskerL y₁ (Word.assocInv y₂ w (Z.tensor T)))).comp ((Word.whiskerL x (xcK5bO_s6W y₁ (y₂.tensor w) Z T)).comp ((Word.whiskerL x (Word.whiskerL Z (Word.whiskerL y₁ (Word.assoc y₂ w T)))).comp ((Word.assocInv x Z (y₁.tensor (y₂.tensor (w.tensor T)))).comp ((Word.whiskerR (Word.braid x Z) (y₁.tensor (y₂.tensor (w.tensor T)))).comp (Word.assoc Z x (y₁.tensor (y₂.tensor (w.tensor T))))))))) ((Word.whiskerL x (Word.whiskerL y₁ (Word.assocInv y₂ w (Z.tensor T)))).comp ((Word.whiskerL x (Word.assocInv y₁ (y₂.tensor w) (Z.tensor T))).comp ((xcK5bO_s6SinglesW x (y₁.tensor (y₂.tensor w)) Z T).comp ((Word.whiskerL Z (Word.whiskerL x (Word.assoc y₁ (y₂.tensor w) T))).comp (Word.whiskerL Z (Word.whiskerL x (Word.whiskerL y₁ (Word.assoc y₂ w T)))))))) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ≪≫
  wlIso (Word.whiskerL x (Word.whiskerL y₁ (Word.assocInv y₂ w (Z.tensor T)))) (wlIso (Word.whiskerL x (Word.assocInv y₁ (y₂.tensor w) (Z.tensor T))) (wrIso (xcK5bO_mergeS6W x (y₁.tensor (y₂.tensor w)) Z T) ((Word.whiskerL Z (Word.whiskerL x (Word.assoc y₁ (y₂.tensor w) T))).comp (Word.whiskerL Z (Word.whiskerL x (Word.whiskerL y₁ (Word.assoc y₂ w T))))))) ≪≫
  rebr ((Word.whiskerL x (Word.whiskerL y₁ (Word.assocInv y₂ w (Z.tensor T)))).comp ((Word.whiskerL x (Word.assocInv y₁ (y₂.tensor w) (Z.tensor T))).comp ((xcK5bO_s6W x (y₁.tensor (y₂.tensor w)) Z T).comp ((Word.whiskerL Z (Word.whiskerL x (Word.assoc y₁ (y₂.tensor w) T))).comp (Word.whiskerL Z (Word.whiskerL x (Word.whiskerL y₁ (Word.assoc y₂ w T)))))))) (xcK5bO_s4W x y₁ y₂ w Z T) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

end

end BraidedMonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- Step28 read (s2 past Ed: the transport `gamma1S4Aux6` of Ed's firing along s2's letter under `tlComp₂₂ A (tlComp₂₂ d.dual ·)` (a step-(1) carry); `rfl`). -/
theorem xcK5bO_S28_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Step28 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (gamma1S4Aux6 d))) _ ≪≫ α_ _ _ _))))))))))))) := rfl

/-- Step29 read (s2 past C7: `sinkBottomPast d.coevDual` at s2's letter under `𝟙 1 ⊗ 𝟙 2 ⊗ −`, backwards; `rfl`). -/
theorem xcK5bO_S29_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Step29 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((assocInv A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (d.dual ⊗ A))))))))).symm) _ ≪≫ α_ _ _ _)))))))))))) := rfl

/-- Step32 read (s3 past Ed: the transport `gamma1S4Aux7` of Ed's firing along s3's letter under `tlComp₂₂ A` (a step-(1) carry); `rfl`). -/
theorem xcK5bO_S32_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Step32 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (gamma1S4Aux7 d)) _ ≪≫ α_ _ _ _)))))))))))))) := rfl

/-- Step33 read (s3 past C7: `sinkBottomPast d.coevDual` at s3's letter under `𝟙 1 ⊗ −`, backwards; `rfl`). -/
theorem xcK5bO_S33_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Step33 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))).symm) _ ≪≫ α_ _ _ _))))))))))))) := rfl

/-- Step34 read (E6 past Ed: `sinkBottomPast d.ev` at Ed's firing `(𝟙 9 ⊗ ev) ≫ runit 9` under `tlComp₂₂ A (tlComp₂₂ A ·)`; `rfl`). -/
theorem xcK5bO_S34_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Step34 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ A (sinkBottomPast d.ev (𝟙 d.dual ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) _ ≪≫ α_ _ _ _))))))))))))))) := rfl

/-- Step35 read (C2 past Ed: `sinkBottomPast d.coevDual` at Ed's firing under `tlComp₂₂ A`; `rfl`). -/
theorem xcK5bO_S35_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Step35 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.coevDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) _ ≪≫ α_ _ _ _)))))))))))))))) := rfl

/-- Step36 read (the block of C2 with its enclosed E6 over `ebA*`: `enclosedSlideOverT d.ev d.coevDual d.dual (d.dual ⊗ A)` under `tlComp₂₃ A` (`(x, y₁, y₂, w, Z, T) = (7, 2, 3, 4, 9, 8 ⊗ 10)`, strand 1 below); creates s4 = `xcK5bO_s4W`; `rfl`). -/
theorem xcK5bO_S36_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Step36 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₃ A (enclosedSlideOverT d.ev d.coevDual d.dual (d.dual ⊗ A))) _ ≪≫ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm))))))))))))))) := rfl

/-- Step37 read (s4 past C7: `sinkBottomPast d.coevDual` at s4's letter under `𝟙 1 ⊗ −`, backwards; `rfl`). -/
theorem xcK5bO_S37_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Step37 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))).symm) _ ≪≫ α_ _ _ _)))))))))))))) := rfl

/-- Step38 read (Ed past C2: `(sinkTopEmptyPast d.coevDual d.ev).symm` under `tlComp₂₂ A (tlComp₂₂Top d.dual ·)` (two sinks on the top pairs); `rfl`). -/
theorem xcK5bO_S38_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Step38 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂Top d.dual ((sinkTopEmptyPast d.coevDual d.ev).symm))) _ ≪≫ α_ _ _ _))))))))))))))))) := rfl

/-- Step40 read (s5 past E6: `(sinkBottomPast d.ev (s5's letter `braid 4 (8 10) ≫ assoc`)).symm` under `tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A ·))` (K2's letter; exchanged out of this segment with Step39); `rfl`). -/
theorem xcK5bO_S40_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Step40 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A ((sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))).symm)))) _ ≪≫ α_ _ _ _)))))))))))))))) := rfl

/-- Step41 read (s5 past C7: `(sinkBottomPast d.coevDual (𝟙 1 ⊗ 𝟙 9 ⊗ 𝟙 7 ⊗ 𝟙 2 ⊗ 𝟙 3 ⊗ s5's letter)).symm` (exchanged out with Step39); `rfl`). -/
theorem xcK5bO_S41_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Step41 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))))).symm) _ ≪≫ α_ _ _ _))))))))))))))) := rfl

/-- Step42 read (Ca past C2: `sinkTopEmptyPast d.coevDual d.coevDual` (two sinks on the top pairs, no wrappers); `rfl`). -/
theorem xcK5bO_S42_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Step42 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (sinkTopEmptyPast d.coevDual d.coevDual))))))))))))))))))) := rfl

/-- Step43 read (Ca over `pA`: `slideOverT d.coevDual A d.dual` (Ca = `(1 9)` at the bottom, `Z = 7`, rest `T = 4`), creating s6 = `xcK5bO_s6W`; the END of the segment; `rfl`). -/
theorem xcK5bO_S43_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Step43 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slideOverT d.coevDual A d.dual) _ ≪≫ α_ _ _ _))))))))))))))))))) := rfl

end TwoDualizableData
end Cattrace
