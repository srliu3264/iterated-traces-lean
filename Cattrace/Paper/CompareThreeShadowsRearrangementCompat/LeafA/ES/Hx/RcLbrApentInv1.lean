import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.K.P267

/-!
# rcL_sideA_leaf: the Hx bridge of the Σ-step `rcLbrApentInv1` ([SIGMA, side L]; G3's UGROUP4 for G4; BRIDGE_SPECS_rcL_sideA_leaf.md f4c741d1,
G3_rcL_sideA_hex_bridges.md 317a8b7e l. 28; LEAF_BRIDGE_RULES v2.2; engine-run spec `s_rcla_u/runspecs/rcLbrApentInv1.py`)

The step is the pent-A stage's step 1 read backwards, `(rcLbrApentStep1 d M N P).symm : rcLbrApentWord1 ≅ rcLbrApentWord0` (the Σ-swap `C5` past `C2`
undone: `… Ex Ed C5 C2 E6 Ca` → `… Ex Ed C2 C5 E6 Ca`). κ(w) = `kL125` (17 steps) carries `C5` to the front, past `Ed`, `Ex`, the twelve crossings
`x3 … jE8` and the boxes `P`, `N`, `M`; κ(w′) = `kL126` (8 steps) first puts `C5` back before `C2` (`kL126Step1`, with the source above the pair of `C2`),
then carries it past `Ed`, `Ex` and the five crossings `x3 … bbab` only — so the κ-ends hold `C5` at different positions (castEnd FALSE; difference
ACROSS). The two runs share no prefix (κ(w) begins with Σ(Ed,C5), κ(w′) with Σ(C2,C5)) and their words agree only at the runs' words 0, which
are the landed words text for text: `kL125Word0 ≡ rcLbrApentWord1`, `kL126Word0 ≡ rcLWApentText ≡ rcLbrApentWord0`.

**The Bridge is the connecting run of kit cells BY NAME**: κ(w) read backwards (`kL125Step17⁻¹ … kL125Step1⁻¹`, 17 cells: Σ(M,C5)⁻¹, Σ(N,C5)⁻¹,
Σ(P,C5)⁻¹, the twelve across-cross casts backwards, Σ(Ex,C5)⁻¹, Σ(Ed,C5)⁻¹), then the step's own Σ cell `(rcLbrApentStep1 d M N P).symm`, then κ(w′)
forwards (`kL126Step1 … kL126Step8`: Σ(C2,C5), Σ(Ed,C5), Σ(Ex,C5), five across-cross casts). No 1-cell equation, no aux. In short
`Bridge = (kL125C).symm ≪≫ (rcLbrApentStep1).symm ≪≫ kL126C`.

HEX — in this module (G4 accepted the hand hex for this degenerate bridge, 15:5xZ): the brief's statement verbatim, `theorem hex_rcLbrApentInv1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLbrApentStep1 d M N P).inv ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL126C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL125C d M N P).hom ≫ (Bridge_rcLbrApentInv1 d M N P).hom`
proved by the cancellation `kL125C ≫ kL125C⁻¹` (`Iso.hom_inv_id_assoc`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- **Bridge of `rcLbrApentInv1`** (`kL125Word17 ≅ kL126Word8`): κ(w) = `kL125` read backwards (17 cells), the step's own Σ cell
`(rcLbrApentStep1 d M N P).symm` at the runs' words 0 (`kL125Word0 ≡ rcLbrApentWord1`, `rcLbrApentWord0 ≡ rcLWApentText ≡ kL126Word0`, text for
text), then κ(w′) = `kL126` forwards (8 cells). Every cell is a kit cell by name; no `eqToIso`. The hex square `hex_rcLbrApentInv1` is the generator's. -/
noncomputable def Bridge_rcLbrApentInv1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    Cattrace.TwoDualizableData.RcLSideALeaf.kL125Word17 d M N P ≅ Cattrace.TwoDualizableData.RcLSideALeaf.kL126Word8 d M N P :=
  (RcLSideALeaf.kL125Step17 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step16 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step15 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step14 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step13 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step12 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step11 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step10 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step9 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step8 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step7 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step6 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step5 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step4 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step3 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step2 d M N P).symm ≪≫
    (RcLSideALeaf.kL125Step1 d M N P).symm ≪≫
    (rcLbrApentStep1 d M N P).symm ≪≫
    RcLSideALeaf.kL126Step1 d M N P ≪≫
    RcLSideALeaf.kL126Step2 d M N P ≪≫
    RcLSideALeaf.kL126Step3 d M N P ≪≫
    RcLSideALeaf.kL126Step4 d M N P ≪≫
    RcLSideALeaf.kL126Step5 d M N P ≪≫
    RcLSideALeaf.kL126Step6 d M N P ≪≫
    RcLSideALeaf.kL126Step7 d M N P ≪≫
    RcLSideALeaf.kL126Step8 d M N P

/-- **The bridged κ-square of `rcLbrApentInv1`**: the step followed by κ(w′) is κ(w) followed by the bridge. With the bridge κ(w)'s run read
backwards, κ(w) cancels against it cell by cell (`Iso.hom_inv_id_assoc`), leaving the step's own cell followed by κ(w′) on both sides (G4's hand-hex
rule for degenerate bridges, 2026-10-31 15:5xZ). -/
@[reassoc]
theorem hex_rcLbrApentInv1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcLbrApentStep1 d M N P).inv ≫ (Cattrace.TwoDualizableData.RcLSideALeaf.kL126C d M N P).hom = (Cattrace.TwoDualizableData.RcLSideALeaf.kL125C d M N P).hom ≫ (Bridge_rcLbrApentInv1 d M N P).hom := by
  simp only [kL125C, kL126C, Bridge_rcLbrApentInv1, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
