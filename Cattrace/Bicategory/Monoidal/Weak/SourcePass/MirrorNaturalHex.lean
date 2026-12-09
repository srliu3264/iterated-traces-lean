import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The hexagon cells of the source pass form a modification in their three 0-cells

One theorem, proved, no `sorry` (proved by SHEAF G2 hand fc for G4, 2026-12-02):

`sourcePassHex_isModif (f : R' ⟶ R'₁) (g : A ⟶ A₁) (h : Z ⟶ Z₁) :
  IsModif (compNat (assocNat f g h) (compNat (braidNat f (g ⊗ₘ h)) (whiskerNatRight (braidNat g h) f)))
    (compNat (braidNat (f ⊗ₘ g) h) (compNat (whiskerNatLeft h (braidNat f g)) (assocInvNat h g f)))
    (sourcePassHex R'₁ A₁ Z₁).hom (sourcePassHex R' A Z).hom`.

In words: `sourcePassHex R' A Z` (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells`) is the isomorphism from
`a_{R',A,Z} ⊙ b_{R',A⊗Z} ⊙ (b_{A,Z} ⊗ U_{R'})` to `b_{R'⊗A,Z} ⊙ (U_Z ⊗ b_{R',A}) ⊙ a•_{Z,A,R'}` made of three cells — the pseudonaturality
cell of the braiding at `(U_{R'}, b_{A,Z})` inverted, the hexagon variant `hexRVar₁ R' Z A`, the hexagon variant `hexSVar₁ R' A Z`
inverted. For 1-cells `f`, `g`, `h`, the cell at `(R'₁, A₁, Z₁)` whiskered by `(f ⊗ g) ⊗ h` and followed by the pseudonaturality cell
of the target word equals the pseudonaturality cell of the source word followed by the cell at `(R', A, Z)` whiskered by
`(h ⊗ g) ⊗ f` — the modification axiom, in the form `IsModif` of `Cattrace.Bicategory.ComponentModification`. No source, no event, no
unit and no syllepsis occur.

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`, the class over which `sourcePassHex` is typed; the landed facts
used are stated over `BraidedMonoidalBicategoryStructWeak` (`braidNat_interchange`) and `BraidedMonoidalBicategoryHexStructWeak` (the
two hexagon variants).

**Proof.** Each of the three cells satisfies the axiom between the matching pasted squares: the first by `braidNat_interchange`
(`Cattrace.Bicategory.Monoidal.ModificationAxioms`) at the unitor square of `f` and the square `braidNat g h`, read through
`whiskerNatLeft_eq_postNat`, `whiskerNatRight_eq_postNat` of the same module; the second by `hexRVar₁_isModif f h g`, the third by
`hexSVar₁_isModif f g h` (`Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor`). They are whiskered and glued by the calculus
of `Cattrace.Bicategory.ComponentModification` (`IsModif.whiskerLeft`, `IsModif.whiskerRight`, `IsModif.symm`,
`IsModif.bicategoricalIsoComp`); the joints are re-bracketings of pasted squares, proved by the tactic `bicategory`. Nothing new is
proved about any cell.

**Use.** `sourcePassMirrorNatural_of_blocks` (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalAssembly`)
uses it at `(f, g, h) = (𝟙 R', 𝟙 A, c')`, where the right vertical `(c' ⊗ U_A) ⊗ U_{R'}` is the box of the reduction of the source pass.

**Source.** No document states it; the hexagon cells are components of modifications by the landed facts named above.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
variable {R' R'₁ A A₁ Z Z₁ : B} (f : R' ⟶ R'₁) (g : A ⟶ A₁) (h : Z ⟶ Z₁)

/-- `sourcePassHex` is a modification: its modification axiom at the 1-cell `(f, g, h)`. -/
theorem sourcePassHex_isModif :
    IsModif (compNat (assocNat f g h) (compNat (braidNat f (g ⊗ₘ h)) (whiskerNatRight (braidNat g h) f)))
      (compNat (braidNat (f ⊗ₘ g) h) (compNat (whiskerNatLeft h (braidNat f g)) (assocInvNat h g f)))
      (sourcePassHex R'₁ A₁ Z₁).hom (sourcePassHex R' A Z).hom := by
  have h6 := braidNat_interchange (ρ_ f ≪≫ (λ_ f).symm) (braidNat g h)
  rw [← whiskerNatLeft_eq_postNat, ← whiskerNatRight_eq_postNat] at h6
  unfold sourcePassHex
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
    -- the pseudonaturality cell of the braiding at `(𝟙 R', b_{A,Z})`, inverted
    (h6.symm.whiskerLeft (assocNat f g h)) ?_
    (IsModif.bicategoricalIsoComp
    -- the hexagon variant `hexRVar₁ R' Z A`
    ((hexRVar₁_isModif f h g).whiskerLeft (compNat (assocNat f g h) (whiskerNatLeft f (braidNat g h)))) ?_
    (IsModif.bicategoricalIsoComp
    -- the hexagon variant `hexSVar₁ R' A Z`, inverted
    ((hexSVar₁_isModif f g h).symm.whiskerRight (compNat (whiskerNatLeft h (braidNat f g)) (assocInvNat h g f))) ?_
    (IsModif.id _))))
  all_goals
    unfold IsModif
    simp only [compNat_hom]
    bicategory

end BraidedMonoidalBicategory

end Cattrace
