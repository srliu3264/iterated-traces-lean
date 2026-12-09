import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningBridge.BridgeOfCore

/-!
# `lem_right_composite_opening_bridge`

The opening bridge of the right straightening bridge (the region (F11') of the mirror figure with the identification of `pre⁰'` and
`pre'`): `(Q₊ ◁ S-open⁻¹) ; (ι'⁻¹ ▷ ⟨M⟩) ; pre⁰' ; (conn' ▷ rest) ; frame-open⁻¹ = pre'` as 2-cells `A4' ⟶ 𝔚'_A(C*_7 ⊙ C_1)`. Stated,
with the node's proof in the docstring; its cells are in `OpeningCells`. The mirror of G1's `leftComposite_opening_bridge`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **`lem_right_composite_opening_bridge`** (the region (F11') with the identification of `pre⁰'` and `pre'`): `(Q₊ ◁ S-open⁻¹) ;
(ι'⁻¹ ▷ ⟨M⟩) ; pre⁰' ; (conn' ▷ rest) ; frame-open⁻¹ = pre'` as 2-cells `A4' ⟶ 𝔚'_A(C*_7 ⊙ C_1)`. Proof. Both sides open `A4' = Q₊ ⊙ ⟨M⟩`
into the same canonical events and assemble the pair `C*_7 ⊙ C_1` under `C*_2`. The left side: `ι'⁻¹` removes the inserted `T*_A`
before `N` and `D = T ⊙ T*` after `N`; `κ'(N, T' ⊙ P)` (the twenty cells of `kappaMirror` after the transport `β⁻¹`) splits
`U_{A*} ⊗ (N ⊙ T' ⊙ P)`, opens `T'` into `E*_8`, `C*_7`, brings `E*_8` to the front merged with `E*_y` (k2°-k7°: the naturality of `R•`,
the interchange of the blocks `N` and `E*_8`, Stay's `ρ`, the tensorator), carries `C*_7` past `P` to the end stacked with `C*_2`
(k8°-k13°, k14°-k20°: the interchange of `C*_7` and `P`, the pseudonaturality of `b` carrying `b'` into the cyclic shift `P^{mir}`, the
pentagonator, Stay's `λ`, the naturality of `L`, the tensorator, `υ_I`); `u'` (`slotAssemblyR`: the tensorator `unitBlockMerge` and the
naturality of `R` at `C*_7`) assembles `(C*_7 ⊗ C*_2) ⊙ R_I ⊙ C_1` into `(1 ⊗ C*_2) ⊙ R_R ⊙ (C*_7 ⊙ C_1)`; `conn'` re-inserts `T*_A`, `T_A`
as the events `(E*_b, C*_a)`, `(C_c, E_d)` and reconciles `W⁰'` with the generator's `W'_+` (the hexagon `R_{A*,A,A*⊗A}` splitting
`P^{mir}`, the naturality of `b` at `N`, at `E*_8` and at `P`, `b_{A*,I} = R•_{A*} ; L•_{A*}`, the naturality of `a` and `R•`, the tensorators).
The right side: `pre'` opens `Q₊` (`pentRQplusOpen`: `upperTriangleOpen`, `tensorRightComp`, `lowerTriangleOpen`), carries `P` past `C*_7`
(`sinkBottomPast`) and `C*_2` past `C*_7` (`sinkTopEmptyPast`), and un-nests `C*_2`'s pair onto `R` (`topSinkUnnest`). Both composites are
built from the constraint cells of `⊗` (tensorator, unit constraints), the pseudonaturality cells of `a`, `L`, `R`, `b` and the
interchange law, between the same words with the same atoms in the same order; they agree by the coherence of the structural cells
(`bicategory`) once the naturality squares are matched: the hand-built interchanges k3°, k10° against the generator's two sink slides,
the braid cells k14°, `conn'` against `W'_+`'s single crossing `b'` (the naturality of `b` at the source `E*_8` and the block `P`, which
the generator never braids past), and the tensorator cells of `u'` against `topSinkUnnest`. In Lean: both sides to one `⊗≫` normal form
in parts, as `rightComposite_opening` (the twenty cells of `kappaMirror` unfolded, the cores being the naturality squares named above). -/
theorem rightComposite_opening_bridge :
    (pentRQplus d M N P ◁ (pentRSOpen d M N P).inv) ≫ ((pentRIota d M N P).inv ▷ d.sh.obj M) ≫ pre0R d M N P ≫
        ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev) ≫ (M ⊗ₘ 𝟙 d.dual) ≫
          (braid A d.dual ≫ d.ev))) ≫ (frameAOpenR d M N P).inv =
      pentRPre d M N P :=
  rightComposite_opening_bridge_of_core d M N P (openingCoreR_eq d N P)

end TwoDualizableData

end Cattrace
