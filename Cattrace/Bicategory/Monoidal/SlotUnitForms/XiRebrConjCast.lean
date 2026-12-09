import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm

/-! # `XiRebrConjCast`: the bookkeeping-conjugated cells of the Ξ chains are casts

G2 (quasistrict desk), 2026-10-30; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCast` (a G2 tool module, sorry-free).
Under the quasistrict fields (`coord/changes/quasistrict.md`) and G4's re-founding of `rebr` (`coord/changes/rebr_refounding.md`), the
pieces the left-Ξ chains are built from are casts (`IsCastIso`, `Cattrace.Bicategory.Monoidal.Quasistrict`): `rebr` (`rebr_isCast`,
`ThreeFoldBraidCompat.EvalIsCast`), the hexagon variants `hexSVar₁`/`hexRVar₁` (`XiUnitLeafCasts`), and this module closes the
word-level wrappers of `MergeAssoc`/`XiNormalForm` under them: `tlW`, `trW` (the `⊗`-whiskers), `wlIso`, `wrIso` (the `⊙`-whiskers),
`ctxIso` (the context `pre ⊙ _ ⊙ post`), `rebrConj` (a cell transported between its words by two `rebr`s), `hexSVar₁W`, `hexRVar₁W`, `nuW`
(the syllepsis, a cast by the σ block). A chain equation whose
atoms are hexagon cells under whisker towers is then `IsCastIso.ext` of two cast composites: the parked SqA leaf `xL_tenZ_A_phexs3`
(`XiCoreL_TenZ_SqA_XPhexS3`) and the parked K5b leaf `xcK5b_t35h_W2` (`XiCoreK5bT35Hd`) are the first uses. Nothing here is an instance or a simp lemma. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Generic
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- `tlW P η` (`U_P ⊗ η`, typed on words) is a cast when `η` is. -/
theorem isCast_tlW (P : Obj B) {s t : Obj B} {w₁ w₂ : Word s t} {η : w₁.eval ≅ w₂.eval} (h : IsCastIso η) :
    IsCastIso (tlW P η) :=
  isCast_tlIso P.eval h

/-- `trW η Q` (`η ⊗ U_Q`, typed on words) is a cast when `η` is. -/
theorem isCast_trW {s t : Obj B} {w₁ w₂ : Word s t} {η : w₁.eval ≅ w₂.eval} (h : IsCastIso η) (Q : Obj B) :
    IsCastIso (trW η Q) :=
  isCast_trIso h Q.eval

/-- `wlIso u η` (`u.eval ◁ᵢ η`, typed on words) is a cast when `η` is. -/
theorem isCast_wlIso {r s t : Obj B} (u : Word r s) {w₁ w₂ : Word s t} {η : w₁.eval ≅ w₂.eval} (h : IsCastIso η) :
    IsCastIso (wlIso u η) :=
  IsCastIso.whiskerLeftIso _ h

/-- `wrIso η u` (`η ▷ᵢ u.eval`, typed on words) is a cast when `η` is. -/
theorem isCast_wrIso {s t r : Obj B} {w₁ w₂ : Word s t} {η : w₁.eval ≅ w₂.eval} (h : IsCastIso η) (u : Word t r) :
    IsCastIso (wrIso η u) :=
  IsCastIso.whiskerRightIso h _

/-- An atom in a context, `ctxIso pre η post = pre.eval ◁ᵢ (η ▷ᵢ post.eval)`, is a cast when the atom is. -/
theorem isCast_ctxIso {a' m n b' : Obj B} (pre : Word a' m) {ws wt : Word m n} {η : ws.eval ≅ wt.eval} (h : IsCastIso η)
    (post : Word n b') : IsCastIso (ctxIso pre η post) :=
  IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso h _)

/-- A cell transported between its words by two bookkeeping cells, `rebrConj a b η h₁ h₂ = rebr a w₁ ≪≫ η ≪≫ rebr w₂ b`, is a cast
when the cell is (`rebr_isCast` for the two `rebr`s). -/
theorem isCast_rebrConj {s t : Obj B} {a b : Word s t} {w₁ w₂ : Word s t} {η : w₁.eval ≅ w₂.eval} (h : IsCastIso η)
    (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids) : IsCastIso (rebrConj a b η h₁ h₂) := by
  unfold rebrConj
  exact (rebr_isCast _ _ _).trans (h.trans (rebr_isCast _ _ _))

end Generic

section Hex
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The word-level `S₁` hexagon variant is a cast (`isCast_hexSVar₁`, `XiUnitLeafCasts`). -/
theorem isCast_hexSVar₁W (X Y Z : Obj B) : IsCastIso (hexSVar₁W X Y Z) :=
  isCast_hexSVar₁ X.eval Y.eval Z.eval

/-- The word-level `R₁` hexagon variant is a cast (`isCast_hexRVar₁`, `XiUnitLeafCasts`). -/
theorem isCast_hexRVar₁W (X Y Z : Obj B) : IsCastIso (hexRVar₁W X Y Z) :=
  isCast_hexRVar₁ X.eval Y.eval Z.eval

/-- The word-level syllepsis `nuW X Y = syllepsis X.eval Y.eval` is a cast (the σ block: `isCast_syllepsis`). -/
theorem isCast_nuW (X Y : Obj B) : IsCastIso (nuW X Y) :=
  SyllepticMonoidalBicategory.isCast_syllepsis X.eval Y.eval

end Hex

end BraidedMonoidalBicategory

end Cattrace
