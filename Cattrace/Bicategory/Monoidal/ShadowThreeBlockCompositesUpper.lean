import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper

/-!
# The full openings `κ3°` of the three-block necklace (upper side, on the mirror functor)

DAG node `def_shadow_three_block_necklace_upper`, paragraph FULL OPENINGS, for `j = 1` (`(A₁, A₂, A₃) = (R, S, P)`,
`(f₁, f₂, f₃) = (M, N, Q)`; the other `j` by permuting the arguments as in
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper`); the lower module
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockComposites` on the mirror functor `Sh°`:

* `kappa3TopMirror = κ3°^{(a)}_1 := κ°^{(a)}_1 ; ω°^{top}_1 : Cl°_1 ⇒ Φ°_3^{[1]}` (open the pair `P`, then `S`);
* `kappa3BotMirror = κ3°^{(b)}_1 := Sh°_R(a°_1) ; κ°^{(b)}_1 ; ω°^{bot}_1 : Cl°_1 ⇒ Φ°_3^{[1]}` (open the pair `S`,
  then `P`); that they agree is `lem_shadow_three_block_openings_agree_upper` (claim (O°), in this Sh°-form);
* `kappa3TopUpper`, `kappa3BotUpper`: their β-conjugates `κ3^{up(a)}_1 := β_{W_1}⁻¹ ; κ3°^{(a)}_1`,
  `κ3^{up(b)}_1 := β_{W_1}⁻¹ ; κ3°^{(b)}_1` out of the closed form `Cl_1 = Sh_R(W_1)` of the upper functor itself
  (`closedTransport = β_{W_1} : Cl°_1 ≅ Cl_1`), the Sh-form of the node's (O°);
* the transported swaps `Σ°^{top}_1`, `Σ°^{bot}_1` are stated with `lem_shadow_three_block_swaps_compose_upper`,
  not repeated here.

All are composites of the landed cells (`kappaTopMirror`, `kappaBotMirror`, `closedAssocMirror`, `closedTransport`
of `ShadowThreeBlockNecklaceUpper`; `omegaTopMirror`, `omegaBotMirror` of `ShadowThreeBlockOpeningUpper`); nothing
is chosen here.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The full opening `κ3°^{(a)}_1 := κ°^{(a)}_1 ; ω°^{top}_1 : Cl°_1 ≅ Φ°_3^{[1]}`: open the pair `P`, then the pair `S`.
`κ3°^{(a)}_2 = kappa3TopMirror dS dP dR N Q M`, `κ3°^{(a)}_3 = kappa3TopMirror dP dR dS Q M N`. Mirror of `kappa3Top`. -/
def kappa3TopMirror : closedFormMirror dR dS dP M N Q ≅ necklaceThreeMirror dR dS dP M N Q :=
  kappaTopMirror dR dS dP M N Q ≪≫ omegaTopMirror dR dS dP M N Q

/-- The full opening `κ3°^{(b)}_1 := Sh°_R(a°_1) ; κ°^{(b)}_1 ; ω°^{bot}_1 : Cl°_1 ≅ Φ°_3^{[1]}`: rebracket, open the pair
`S`, then the pair `P`. That `kappa3TopMirror = kappa3BotMirror` is `lem_shadow_three_block_openings_agree_upper`.
Mirror of `kappa3Bot`. -/
def kappa3BotMirror : closedFormMirror dR dS dP M N Q ≅ necklaceThreeMirror dR dS dP M N Q :=
  closedAssocMirror dR dS dP M N Q ≪≫ kappaBotMirror dR dS dP M N Q ≪≫ omegaBotMirror dR dS dP M N Q

/-- `κ3^{up(a)}_1 := β_{W_1}⁻¹ ; κ3°^{(a)}_1 : Cl_1 ≅ Φ°_3^{[1]}`, the full opening of the closed form of the upper functor
`Sh_R` itself, through the transport `β` (`closedTransport`). -/
def kappa3TopUpper : closedFormUpper dR dS dP M N Q ≅ necklaceThreeMirror dR dS dP M N Q :=
  (closedTransport dR dS dP M N Q).symm ≪≫ kappa3TopMirror dR dS dP M N Q

/-- `κ3^{up(b)}_1 := β_{W_1}⁻¹ ; κ3°^{(b)}_1 : Cl_1 ≅ Φ°_3^{[1]}`; `kappa3TopUpper = kappa3BotUpper` is the Sh-form of
`lem_shadow_three_block_openings_agree_upper`, equivalent to the Sh°-form by the invertible `β_{W_1}⁻¹` on the left. -/
def kappa3BotUpper : closedFormUpper dR dS dP M N Q ≅ necklaceThreeMirror dR dS dP M N Q :=
  (closedTransport dR dS dP M N Q).symm ≪≫ kappa3BotMirror dR dS dP M N Q

end ShadowDatum

end Cattrace
