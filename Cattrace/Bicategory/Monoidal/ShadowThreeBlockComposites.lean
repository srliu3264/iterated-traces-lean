import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening

/-!
# The full openings `κ3` of the three-block necklace (lower side)

DAG node `def_shadow_three_block_necklace_lower`, paragraph FULL OPENINGS, for `j = 1`
(`(A₁, A₂, A₃) = (R, S, P)`, `(f₁, f₂, f₃) = (M, N, Q)`; the other `j` by permuting the arguments as in
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace`):

* `kappa3Top = κ3^{(a)}_1 := κ^{(a)}_1 ; ω^{top}_1 : Cl_1 ⇒ Φ_3^{[1]}` (open the pair `P`, then `S`);
* `kappa3Bot = κ3^{(b)}_1 := Sh_R(a°_1) ; κ^{(b)}_1 ; ω^{bot}_1 : Cl_1 ⇒ Φ_3^{[1]}` (open the pair `S`, then `P`);
  that they agree is `lem_shadow_three_block_openings_agree_lower`;
* the transported swaps `Σ^{top}_1`, `Σ^{bot}_1` are `sigmaThreeTop`, `sigmaThreeBot` of
  `Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose` (G3), not repeated here.

Both are composites of the landed cells (`kappaTop`, `kappaBot`, `closedAssoc` of `ShadowThreeBlockNecklace`;
`omegaTop`, `omegaBot` of `ShadowThreeBlockOpening`); nothing is chosen here.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The full opening `κ3^{(a)}_1 := κ^{(a)}_1 ; ω^{top}_1 : Cl_1 ≅ Φ_3^{[1]}`: open the pair `P`, then the pair `S`.
`κ3^{(a)}_2 = kappa3Top dS dP dR N Q M`, `κ3^{(a)}_3 = kappa3Top dP dR dS Q M N`. -/
def kappa3Top : closedForm dR dS dP M N Q ≅ necklaceThree dR dS dP M N Q :=
  kappaTop dR dS dP M N Q ≪≫ omegaTop dR dS dP M N Q

/-- The full opening `κ3^{(b)}_1 := Sh_R(a°_1) ; κ^{(b)}_1 ; ω^{bot}_1 : Cl_1 ≅ Φ_3^{[1]}`: rebracket, open the pair `S`,
then the pair `P`. That `kappa3Top = kappa3Bot` is `lem_shadow_three_block_openings_agree_lower`. -/
def kappa3Bot : closedForm dR dS dP M N Q ≅ necklaceThree dR dS dP M N Q :=
  closedAssoc dR dS dP M N Q ≪≫ kappaBot dR dS dP M N Q ≪≫ omegaBot dR dS dP M N Q

end ShadowDatum

end Cattrace
