import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# The fully weak symmetric monoidal bicategory (Stay)

`Cattrace.SymmetricMonoidalBicategoryWeak`: a fully weak sylleptic monoidal bicategory with Stay's symmetry axiom (`ccb.tex` lines
2088-2126; the paper's Definition 6.10, last item, `iterated_traces.tex` line 1078), and nothing else. DAG node
`def_symmetric_monoidal_bicategory_weak`: the sense of "symmetric monoidal bicategory" of the two targets of 2026-11-11 (`GOAL.md`, last two
rows; `thm_morita_symmetric_monoidal`, `thm_main_bzn_weak`). The field is the landed text of `Cattrace.SymmetricMonoidalBicategory`
(`Symmetric.lean` l. 94-105 of commit `cf5502b6`) moved here verbatim on 2026-11-12 under `coord/changes/weak_classes.md` (option (P));
the quasistrict `Cattrace.SymmetricMonoidalBicategory` of `Cattrace.Bicategory.Monoidal.Symmetric` extends this class. Every quasistrict
symmetric monoidal bicategory is one in this sense by instance inheritance; the converse fails (`Morita k`).
-/

universe w v u
open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory in
/-- A symmetric monoidal bicategory in the fully weak sense (Campbell–Ponto, Definition 6.10, `iterated_traces.tex` lines 1052-1083, the
last item, line 1078: "an equation relating ν applied to A ⊗ B and B ⊗ A"; Stay, `ccb.tex` lines 2088-2126; DAG node
`def_symmetric_monoidal_bicategory_weak`): a fully weak sylleptic monoidal bicategory (`Cattrace.SyllepticMonoidalBicategoryWeak`)
satisfying Stay's symmetry axiom `syllepsis_symmetry`: the two pastings of the square of braidings `X ⊗ Y → Y ⊗ X → X ⊗ Y → Y ⊗ X` with
the syllepsis in either triangle agree. Nothing is strict; the quasistrict `Cattrace.SymmetricMonoidalBicategory` extends this class. -/
class SymmetricMonoidalBicategoryWeak (B : Type u) [Bicategory.{w, v} B] extends
    SyllepticMonoidalBicategoryWeak B where
  /-- Stay's symmetry axiom (lines 2088-2126; the paper's "equation relating ν applied to A ⊗ B and
  B ⊗ A", line 1078): for all `X, Y`,
  `(ν_{X,Y} ⊙ b_{X,Y}) · λ°_{b_{X,Y}} = α_{b_{X,Y}, b_{Y,X}, b_{X,Y}} · (b_{X,Y} ⊙ ν_{Y,X}) · ρ°_{b_{X,Y}}`
  as 2-cells `(b_{X,Y} ⊙ b_{Y,X}) ⊙ b_{X,Y} ⇒ b_{X,Y}`: the syllepsis `ν_{X,Y}` whiskered on the right by
  `b_{X,Y}` then the left unitor (Stay's left pasting, diagonal `1_{AB}`) equals, after the associator,
  `ν_{Y,X}` whiskered on the left by `b_{X,Y}` then the right unitor (Stay's right pasting, diagonal
  `1_{BA}`). -/
  syllepsis_symmetry (X Y : B) :
    (syllepsis X Y).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom =
      (α_ (braid X Y) (braid Y X) (braid X Y)).hom ≫ braid X Y ◁ (syllepsis Y X).hom ≫
        (ρ_ (braid X Y)).hom

end Cattrace
