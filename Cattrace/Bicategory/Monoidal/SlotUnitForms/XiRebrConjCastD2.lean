import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCast

/-! # `XiRebrConjCastD2`: the Yang–Baxter atoms and the braid-free interchanges of the Ξ chains are casts

G2 (D2 core hand), 2026-10-30; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastD2` (a G2 tool module, sorry-free), the
companion of the desk's `XiRebrConjCast` for the atom kinds of the left part-D2 chains (`XiCoreL_D2`). Under the quasistrict fields
(`coord/changes/quasistrict.md`): the Yang–Baxter atoms `ybW X Y Z = braidNat (𝟙 X) (braid Y Z)` and `ybW' X Y Z = braidNat (braid X Y) (𝟙 Z)`
(`XiNormalForm`) are the pseudonaturality of `b` at a pair with an identity, casts by QS.2 (`isCast_braidNat_id_fst`, `isCast_braidNat_id_snd`);
the interchange atoms `icW u v`, `icW' u v` (`blockInterchange u.eval v.eval`) are casts when one block is braiding-free (G4's
`isCast_cellEval_interchange`), and NOT otherwise: the interchanger of two braidings is one of the two non-identity structure 2-cells of the
quasistrict model, and stays a letter of the residue. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section YB
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The Yang–Baxter atom `ybW X Y Z = b_{(U_X, b_{Y,Z})}` is a cast (QS.2 at an identity first argument). -/
theorem isCast_ybW (X Y Z : Obj B) : IsCastIso (ybW X Y Z) :=
  isCast_braidNat_id_fst _

/-- The Yang–Baxter atom `ybW' X Y Z = b_{(b_{X,Y}, U_Z)}` is a cast (QS.2 at an identity second argument). -/
theorem isCast_ybW' (X Y Z : Obj B) : IsCastIso (ybW' X Y Z) :=
  isCast_braidNat_id_snd _

end YB

section IC
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The interchange atom `icW u v = (blockInterchange u.eval v.eval).symm` is a cast when one block is braiding-free (the interchanger at a
cast 1-cell; G4's `isCast_cellEval_interchange`). -/
theorem isCast_icW_of {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (h : u.braids = [] ∨ v.braids = []) :
    IsCastIso (icW u v) :=
  isCast_cellEval_interchange u v h

/-- The interchange atom `icW' u v = blockInterchange u.eval v.eval` is a cast when one block is braiding-free. -/
theorem isCast_icW'_of {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (h : u.braids = [] ∨ v.braids = []) :
    IsCastIso (icW' u v) :=
  (isCast_cellEval_interchange u v h).symm

end IC

end BraidedMonoidalBicategory

end Cattrace
