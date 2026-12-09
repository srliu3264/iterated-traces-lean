import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part65
import Cattrace.Bicategory.HeadAction
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.EngSrcFramea
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.EngTgtFramea
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part01
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part36
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part37
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part38
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part39
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part40
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part41
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part42
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part43
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part44
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part45
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part46
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part47
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part49
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part50
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part51
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part52
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part53
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part54
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part55
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part56
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part57
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part58
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part59
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part60
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part61
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part62
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part63
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part64
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain.Part06
import Cattrace.Bicategory.Monoidal.SlotUnitForms

/-!
# The frame equation of the bottom frame square of the junction's head core, on flat chains — part `bn` of the engine set: the reduction of the left side against the inverted right side (31)

Part module of the proof of `jHeadBottomFrame_chain_eq`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain`): for four 0-cells `R R' S S'`, the composite of the
nine flat chains `jHeadBottomFrameL1 … jHeadBottomFrameL9` is the composite of the four flat chains
`jHeadBottomFrameR1 … jHeadBottomFrameR4` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Cells` — two
2-isomorphisms between the same two 1-cells `(R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S')`, the two sides of the bottom frame square of the
junction's head core written cell by cell (proved by SHEAF G2 hand FR for G4, 2026-12-02, with the chain engine; the chains and the
reduction at the level of diagrams are SHEAF G4 hand UK's). No `sorry`.

**Method.** Every chain is written in Cayley normal form over `Cattrace.Bicategory.HeadAction`: a STEP is one cell acting on the head
of a right-nested word of 1-cells under left whiskerings by single letters. The named cells of the chains are opened down to
primitive cells (units and counits of the associator, pentagonators, hexagon cells, squares of the braiding and of the associator,
tensorators, block interchanges, counits of the syllepsis) by head-form lemmas — cited from the library where one stands, stated in
the parts `a` to `e` otherwise — and `left ≪≫ right⁻¹` is reduced to the identity by 1107 moves: 978 exchanges of steps on disjoint
letters, 92 inverse pairs, 25 zigzags of the adjoint equivalence `a ⊣ a•`, 5 triangle swaps, 5 pairs of an `assocNat` and an
`assocInvNat` square at one letter, and 2 un-kills of a syllepsis that pass a letter by two block interchanges. The parts import
neither the head nor the module of the chains: the bridges are about TAIL definitions `jHeadBottomFramePath…T…`,
`jHeadBottomFrameRoute…T…` that repeat the parts of the thirteen chains literally, and the head identifies them with the chains by
unfolding. The landed statements the set rests on are named with their modules in the head module. Generated by the chain engine
`lean/.sandbox/G2/frame_FR/eng/fr_full.py` (with `fr_cut.py`): do not edit, change the generator.

**The class.** The declarations are typed over and bind `SymmetricMonoidalBicategoryWeak`, the class of the chain definitions (the
head shapes of part `a` are generic over a bicategory).

**This part.** Steps (`jHeadBottomFrameFS…`), pair theorems (`jHeadBottomFrameFM…`), chains (`jHeadBottomFrameFC…`) and events
(`jHeadBottomFrameFE…`) of the reduction of `left ≪≫ right⁻¹` to the identity.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem jHeadBottomFrameFM1188 (R R' S S' : B) : jHeadBottomFrameFS1979 R R' S S' ≪≫ jHeadBottomFrameFS1998 R R' S S' = jHeadBottomFrameFS2000 R R' S S' ≪≫ jHeadBottomFrameFS2001 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ ((headAct20_nat _ _).symm))

def jHeadBottomFrameFS2002 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (headAct20 ((assocUnit S (S' ⊗ R) R').symm : assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≅ 𝟙 ((S ⊗ (S' ⊗ R)) ⊗ R')) ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))))

def jHeadBottomFrameFS2003 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerLeftIso ((𝟙 R ⊗ₘ braid (S' ⊗ S) R')) (whiskerLeftIso (assocInv R R' (S' ⊗ S)) (whiskerLeftIso ((braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) (headAct22 ((blockInterchange (braid R' R) (braid S' S)).symm : (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≅ (𝟙 (R' ⊗ R) ⊗ₘ braid S' S) ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))))))))

theorem jHeadBottomFrameFM1189 (R R' S S' : B) : jHeadBottomFrameFS1981 R R' S S' ≪≫ jHeadBottomFrameFS2000 R R' S S' = jHeadBottomFrameFS2002 R R' S S' ≪≫ jHeadBottomFrameFS2003 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ ((headAct20_nat _ _).symm))

def jHeadBottomFrameFS2004 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (headAct20 ((assocUnit S (S' ⊗ R) R').symm : assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≅ 𝟙 ((S ⊗ (S' ⊗ R)) ⊗ R')) ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))))

def jHeadBottomFrameFS2005 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerLeftIso ((𝟙 R ⊗ₘ braid (S' ⊗ S) R')) (whiskerLeftIso (assocInv R R' (S' ⊗ S)) (headAct02 ((whiskerRightEquivCounit (syllepsis R R') (S' ⊗ S)).symm : 𝟙 ((R ⊗ R') ⊗ (S' ⊗ S)) ≅ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))))))))))

theorem jHeadBottomFrameFM1190 (R R' S S' : B) : jHeadBottomFrameFS1983 R R' S S' ≪≫ jHeadBottomFrameFS2002 R R' S S' = jHeadBottomFrameFS2004 R R' S S' ≪≫ jHeadBottomFrameFS2005 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ ((headAct20_nat _ _).symm))

theorem jHeadBottomFrameFM1191 (R R' S S' : B) : jHeadBottomFrameFS1929 R R' S S' ≪≫ jHeadBottomFrameFS2004 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct02_cancel _ _))

def jHeadBottomFrameFC112 (R R' S S' : B) :=
  jHeadBottomFrameFS75 R R' S S' ≪≫ jHeadBottomFrameFS73 R R' S S' ≪≫ jHeadBottomFrameLS3 R R' S S' ≪≫ jHeadBottomFrameFS681 R R' S S' ≪≫ jHeadBottomFrameFS679 R R' S S' ≪≫ jHeadBottomFrameFS677 R R' S S' ≪≫ jHeadBottomFrameFS1939 R R' S S' ≪≫ jHeadBottomFrameFS1937 R R' S S' ≪≫ jHeadBottomFrameFS1935 R R' S S' ≪≫ jHeadBottomFrameFS1933 R R' S S' ≪≫ jHeadBottomFrameFS1931 R R' S S' ≪≫ jHeadBottomFrameFS2005 R R' S S' ≪≫ jHeadBottomFrameFS2003 R R' S S' ≪≫ jHeadBottomFrameFS2001 R R' S S' ≪≫ jHeadBottomFrameFS1999 R R' S S' ≪≫ jHeadBottomFrameFS1997 R R' S S' ≪≫ jHeadBottomFrameFS1995 R R' S S' ≪≫ jHeadBottomFrameFS1993 R R' S S' ≪≫ jHeadBottomFrameFS1991 R R' S S' ≪≫ jHeadBottomFrameFS1989 R R' S S' ≪≫ jHeadBottomFrameFS1987 R R' S S' ≪≫ jHeadBottomFrameFS1985 R R' S S' ≪≫ jHeadBottomFrameFS70 R R' S S' ≪≫ jHeadBottomFrameFS55 R R' S S' ≪≫ Iso.refl _

theorem jHeadBottomFrameFE1192 (R R' S S' : B) : jHeadBottomFrameFC111 R R' S S' = jHeadBottomFrameFC112 R R' S S' := by
  unfold jHeadBottomFrameFC111
  rw [headAct_trans_pair (jHeadBottomFrameFM1180 R R' S S')]
  rw [headAct_trans_pair (jHeadBottomFrameFM1181 R R' S S')]
  rw [headAct_trans_pair (jHeadBottomFrameFM1182 R R' S S')]
  rw [headAct_trans_pair (jHeadBottomFrameFM1183 R R' S S')]
  rw [headAct_trans_pair (jHeadBottomFrameFM1184 R R' S S')]
  rw [headAct_trans_pair (jHeadBottomFrameFM1185 R R' S S')]
  rw [headAct_trans_pair (jHeadBottomFrameFM1186 R R' S S')]
  rw [headAct_trans_pair (jHeadBottomFrameFM1187 R R' S S')]
  rw [headAct_trans_pair (jHeadBottomFrameFM1188 R R' S S')]
  rw [headAct_trans_pair (jHeadBottomFrameFM1189 R R' S S')]
  rw [headAct_trans_pair (jHeadBottomFrameFM1190 R R' S S')]
  rw [headAct_trans_pair_refl (jHeadBottomFrameFM1191 R R' S S')]
  rfl

def jHeadBottomFrameFS2006 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerLeftIso ((𝟙 R ⊗ₘ braid (S' ⊗ S) R')) (whiskerLeftIso (assocInv R R' (S' ⊗ S)) (whiskerLeftIso ((𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (headAct02 ((whiskerRightEquivCounit (syllepsis R R') (S ⊗ S')).symm : 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≅ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))))))))

def jHeadBottomFrameFS2007 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerLeftIso ((𝟙 R ⊗ₘ braid (S' ⊗ S) R')) (whiskerLeftIso (assocInv R R' (S' ⊗ S)) (headAct22 (blockInterchange (braid R R') (braid S' S) : (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≅ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S' S)) ((braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))))))))))

def jHeadBottomFrameFS2008 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerLeftIso ((𝟙 R ⊗ₘ braid (S' ⊗ S) R')) (whiskerLeftIso (assocInv R R' (S' ⊗ S)) (whiskerLeftIso ((braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) (headAct22 (blockInterchange (braid R' R) (braid S' S) : (𝟙 (R' ⊗ R) ⊗ₘ braid S' S) ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))))))))

theorem jHeadBottomFrameFM1193 (R R' S S' : B) : jHeadBottomFrameFS2005 R R' S S' = jHeadBottomFrameFS2006 R R' S S' ≪≫ jHeadBottomFrameFS2007 R R' S S' ≪≫ jHeadBottomFrameFS2008 R R' S S' := by
  unfold jHeadBottomFrameFS2005 jHeadBottomFrameFS2006 jHeadBottomFrameFS2007 jHeadBottomFrameFS2008
  rw [jHeadBottomFrameHd_unkillInterchangeLeft R R' S' S _]
  simp only [whiskerLeftIso_trans']

def jHeadBottomFrameFC113 (R R' S S' : B) :=
  jHeadBottomFrameFS75 R R' S S' ≪≫ jHeadBottomFrameFS73 R R' S S' ≪≫ jHeadBottomFrameLS3 R R' S S' ≪≫ jHeadBottomFrameFS681 R R' S S' ≪≫ jHeadBottomFrameFS679 R R' S S' ≪≫ jHeadBottomFrameFS677 R R' S S' ≪≫ jHeadBottomFrameFS1939 R R' S S' ≪≫ jHeadBottomFrameFS1937 R R' S S' ≪≫ jHeadBottomFrameFS1935 R R' S S' ≪≫ jHeadBottomFrameFS1933 R R' S S' ≪≫ jHeadBottomFrameFS1931 R R' S S' ≪≫ jHeadBottomFrameFS2006 R R' S S' ≪≫ jHeadBottomFrameFS2007 R R' S S' ≪≫ jHeadBottomFrameFS2008 R R' S S' ≪≫ jHeadBottomFrameFS2003 R R' S S' ≪≫ jHeadBottomFrameFS2001 R R' S S' ≪≫ jHeadBottomFrameFS1999 R R' S S' ≪≫ jHeadBottomFrameFS1997 R R' S S' ≪≫ jHeadBottomFrameFS1995 R R' S S' ≪≫ jHeadBottomFrameFS1993 R R' S S' ≪≫ jHeadBottomFrameFS1991 R R' S S' ≪≫ jHeadBottomFrameFS1989 R R' S S' ≪≫ jHeadBottomFrameFS1987 R R' S S' ≪≫ jHeadBottomFrameFS1985 R R' S S' ≪≫ jHeadBottomFrameFS70 R R' S S' ≪≫ jHeadBottomFrameFS55 R R' S S' ≪≫ Iso.refl _

theorem jHeadBottomFrameFE1194 (R R' S S' : B) : jHeadBottomFrameFC112 R R' S S' = jHeadBottomFrameFC113 R R' S S' := by
  unfold jHeadBottomFrameFC112
  rw [jHeadBottomFrameFM1193 R R' S S']
  simp only [Iso.trans_assoc]
  rfl

theorem jHeadBottomFrameFM1195 (R R' S S' : B) : jHeadBottomFrameFS2008 R R' S S' ≪≫ jHeadBottomFrameFS2003 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct22_cancel _ _)))))))))

def jHeadBottomFrameFC114 (R R' S S' : B) :=
  jHeadBottomFrameFS75 R R' S S' ≪≫ jHeadBottomFrameFS73 R R' S S' ≪≫ jHeadBottomFrameLS3 R R' S S' ≪≫ jHeadBottomFrameFS681 R R' S S' ≪≫ jHeadBottomFrameFS679 R R' S S' ≪≫ jHeadBottomFrameFS677 R R' S S' ≪≫ jHeadBottomFrameFS1939 R R' S S' ≪≫ jHeadBottomFrameFS1937 R R' S S' ≪≫ jHeadBottomFrameFS1935 R R' S S' ≪≫ jHeadBottomFrameFS1933 R R' S S' ≪≫ jHeadBottomFrameFS1931 R R' S S' ≪≫ jHeadBottomFrameFS2006 R R' S S' ≪≫ jHeadBottomFrameFS2007 R R' S S' ≪≫ jHeadBottomFrameFS2001 R R' S S' ≪≫ jHeadBottomFrameFS1999 R R' S S' ≪≫ jHeadBottomFrameFS1997 R R' S S' ≪≫ jHeadBottomFrameFS1995 R R' S S' ≪≫ jHeadBottomFrameFS1993 R R' S S' ≪≫ jHeadBottomFrameFS1991 R R' S S' ≪≫ jHeadBottomFrameFS1989 R R' S S' ≪≫ jHeadBottomFrameFS1987 R R' S S' ≪≫ jHeadBottomFrameFS1985 R R' S S' ≪≫ jHeadBottomFrameFS70 R R' S S' ≪≫ jHeadBottomFrameFS55 R R' S S' ≪≫ Iso.refl _

theorem jHeadBottomFrameFE1196 (R R' S S' : B) : jHeadBottomFrameFC113 R R' S S' = jHeadBottomFrameFC114 R R' S S' := by
  unfold jHeadBottomFrameFC113
  rw [headAct_trans_pair_refl (jHeadBottomFrameFM1195 R R' S S')]
  rfl

theorem jHeadBottomFrameFM1197 (R R' S S' : B) : jHeadBottomFrameFS2007 R R' S S' ≪≫ jHeadBottomFrameFS2001 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct22_cancel _ _))))))))

def jHeadBottomFrameFC115 (R R' S S' : B) :=
  jHeadBottomFrameFS75 R R' S S' ≪≫ jHeadBottomFrameFS73 R R' S S' ≪≫ jHeadBottomFrameLS3 R R' S S' ≪≫ jHeadBottomFrameFS681 R R' S S' ≪≫ jHeadBottomFrameFS679 R R' S S' ≪≫ jHeadBottomFrameFS677 R R' S S' ≪≫ jHeadBottomFrameFS1939 R R' S S' ≪≫ jHeadBottomFrameFS1937 R R' S S' ≪≫ jHeadBottomFrameFS1935 R R' S S' ≪≫ jHeadBottomFrameFS1933 R R' S S' ≪≫ jHeadBottomFrameFS1931 R R' S S' ≪≫ jHeadBottomFrameFS2006 R R' S S' ≪≫ jHeadBottomFrameFS1999 R R' S S' ≪≫ jHeadBottomFrameFS1997 R R' S S' ≪≫ jHeadBottomFrameFS1995 R R' S S' ≪≫ jHeadBottomFrameFS1993 R R' S S' ≪≫ jHeadBottomFrameFS1991 R R' S S' ≪≫ jHeadBottomFrameFS1989 R R' S S' ≪≫ jHeadBottomFrameFS1987 R R' S S' ≪≫ jHeadBottomFrameFS1985 R R' S S' ≪≫ jHeadBottomFrameFS70 R R' S S' ≪≫ jHeadBottomFrameFS55 R R' S S' ≪≫ Iso.refl _

theorem jHeadBottomFrameFE1198 (R R' S S' : B) : jHeadBottomFrameFC114 R R' S S' = jHeadBottomFrameFC115 R R' S S' := by
  unfold jHeadBottomFrameFC114
  rw [headAct_trans_pair_refl (jHeadBottomFrameFM1197 R R' S S')]
  rfl

def jHeadBottomFrameFS2009 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerLeftIso ((𝟙 R ⊗ₘ braid (S' ⊗ S) R')) (whiskerLeftIso (assocInv R R' (S' ⊗ S)) (headAct11 ((tensorIdLeft R R' (braid S' S)).symm : (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≅ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) (𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))))))))))

def jHeadBottomFrameFS2010 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerLeftIso ((𝟙 R ⊗ₘ braid (S' ⊗ S) R')) (whiskerLeftIso (assocInv R R' (S' ⊗ S)) (whiskerLeftIso (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) (headAct02 ((whiskerRightEquivCounit (syllepsis R R') (S ⊗ S')).symm : 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≅ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))))))))

theorem jHeadBottomFrameFM1199 (R R' S S' : B) : jHeadBottomFrameFS2006 R R' S S' ≪≫ jHeadBottomFrameFS1999 R R' S S' = jHeadBottomFrameFS2009 R R' S S' ≪≫ jHeadBottomFrameFS2010 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ ((headAct11_nat _ _).symm))))))))

theorem jHeadBottomFrameFM1200 (R R' S S' : B) : jHeadBottomFrameFS1931 R R' S S' ≪≫ jHeadBottomFrameFS2009 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct11_cancel _ _))))))))

def jHeadBottomFrameFC116 (R R' S S' : B) :=
  jHeadBottomFrameFS75 R R' S S' ≪≫ jHeadBottomFrameFS73 R R' S S' ≪≫ jHeadBottomFrameLS3 R R' S S' ≪≫ jHeadBottomFrameFS681 R R' S S' ≪≫ jHeadBottomFrameFS679 R R' S S' ≪≫ jHeadBottomFrameFS677 R R' S S' ≪≫ jHeadBottomFrameFS1939 R R' S S' ≪≫ jHeadBottomFrameFS1937 R R' S S' ≪≫ jHeadBottomFrameFS1935 R R' S S' ≪≫ jHeadBottomFrameFS1933 R R' S S' ≪≫ jHeadBottomFrameFS2010 R R' S S' ≪≫ jHeadBottomFrameFS1997 R R' S S' ≪≫ jHeadBottomFrameFS1995 R R' S S' ≪≫ jHeadBottomFrameFS1993 R R' S S' ≪≫ jHeadBottomFrameFS1991 R R' S S' ≪≫ jHeadBottomFrameFS1989 R R' S S' ≪≫ jHeadBottomFrameFS1987 R R' S S' ≪≫ jHeadBottomFrameFS1985 R R' S S' ≪≫ jHeadBottomFrameFS70 R R' S S' ≪≫ jHeadBottomFrameFS55 R R' S S' ≪≫ Iso.refl _

theorem jHeadBottomFrameFE1201 (R R' S S' : B) : jHeadBottomFrameFC115 R R' S S' = jHeadBottomFrameFC116 R R' S S' := by
  unfold jHeadBottomFrameFC115
  rw [headAct_trans_pair (jHeadBottomFrameFM1199 R R' S S')]
  rw [headAct_trans_pair_refl (jHeadBottomFrameFM1200 R R' S S')]
  rfl

def jHeadBottomFrameFS2011 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerLeftIso ((𝟙 R ⊗ₘ braid (S' ⊗ S) R')) (headAct22 ((assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).symm : assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≅ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) (𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))))))

def jHeadBottomFrameFS2012 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerLeftIso ((𝟙 R ⊗ₘ braid (S' ⊗ S) R')) (whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerLeftIso (assocInv R R' (S ⊗ S')) (headAct02 ((whiskerRightEquivCounit (syllepsis R R') (S ⊗ S')).symm : 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≅ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))))))))

theorem jHeadBottomFrameFM1202 (R R' S S' : B) : jHeadBottomFrameFS2010 R R' S S' ≪≫ jHeadBottomFrameFS1997 R R' S S' = jHeadBottomFrameFS2011 R R' S S' ≪≫ jHeadBottomFrameFS2012 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ ((headAct22_nat _ _).symm)))))))

theorem jHeadBottomFrameFM1203 (R R' S S' : B) : jHeadBottomFrameFS1933 R R' S S' ≪≫ jHeadBottomFrameFS2011 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct22_cancel _ _)))))))

def jHeadBottomFrameFC117 (R R' S S' : B) :=
  jHeadBottomFrameFS75 R R' S S' ≪≫ jHeadBottomFrameFS73 R R' S S' ≪≫ jHeadBottomFrameLS3 R R' S S' ≪≫ jHeadBottomFrameFS681 R R' S S' ≪≫ jHeadBottomFrameFS679 R R' S S' ≪≫ jHeadBottomFrameFS677 R R' S S' ≪≫ jHeadBottomFrameFS1939 R R' S S' ≪≫ jHeadBottomFrameFS1937 R R' S S' ≪≫ jHeadBottomFrameFS1935 R R' S S' ≪≫ jHeadBottomFrameFS2012 R R' S S' ≪≫ jHeadBottomFrameFS1995 R R' S S' ≪≫ jHeadBottomFrameFS1993 R R' S S' ≪≫ jHeadBottomFrameFS1991 R R' S S' ≪≫ jHeadBottomFrameFS1989 R R' S S' ≪≫ jHeadBottomFrameFS1987 R R' S S' ≪≫ jHeadBottomFrameFS1985 R R' S S' ≪≫ jHeadBottomFrameFS70 R R' S S' ≪≫ jHeadBottomFrameFS55 R R' S S' ≪≫ Iso.refl _

theorem jHeadBottomFrameFE1204 (R R' S S' : B) : jHeadBottomFrameFC116 R R' S S' = jHeadBottomFrameFC117 R R' S S' := by
  unfold jHeadBottomFrameFC116
  rw [headAct_trans_pair (jHeadBottomFrameFM1202 R R' S S')]
  rw [headAct_trans_pair_refl (jHeadBottomFrameFM1203 R R' S S')]
  rfl

def jHeadBottomFrameFS2013 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S' ⊗ S) R') (headAct21 (tensorLeftComp R (braid (S' ⊗ S) R') (𝟙 R' ⊗ₘ braid S' S) : (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅ (𝟙 R ⊗ₘ (braid (S' ⊗ S) R' ≫ (𝟙 R' ⊗ₘ braid S' S)))) (assocInv R R' (S ⊗ S') ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))))))))

def jHeadBottomFrameFS2014 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerLeftIso ((𝟙 R ⊗ₘ (braid (S' ⊗ S) R' ≫ (𝟙 R' ⊗ₘ braid S' S)))) (whiskerLeftIso (assocInv R R' (S ⊗ S')) (headAct02 ((whiskerRightEquivCounit (syllepsis R R') (S ⊗ S')).symm : 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≅ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))))))))))

theorem jHeadBottomFrameFM1205 (R R' S S' : B) : jHeadBottomFrameFS2012 R R' S S' ≪≫ jHeadBottomFrameFS1995 R R' S S' = jHeadBottomFrameFS2013 R R' S S' ≪≫ jHeadBottomFrameFS2014 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ ((headAct21_nat _ _).symm))))))

theorem jHeadBottomFrameFM1206 (R R' S S' : B) : jHeadBottomFrameFS1935 R R' S S' ≪≫ jHeadBottomFrameFS2013 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct21_cancel' _ _))))))

def jHeadBottomFrameFC118 (R R' S S' : B) :=
  jHeadBottomFrameFS75 R R' S S' ≪≫ jHeadBottomFrameFS73 R R' S S' ≪≫ jHeadBottomFrameLS3 R R' S S' ≪≫ jHeadBottomFrameFS681 R R' S S' ≪≫ jHeadBottomFrameFS679 R R' S S' ≪≫ jHeadBottomFrameFS677 R R' S S' ≪≫ jHeadBottomFrameFS1939 R R' S S' ≪≫ jHeadBottomFrameFS1937 R R' S S' ≪≫ jHeadBottomFrameFS2014 R R' S S' ≪≫ jHeadBottomFrameFS1993 R R' S S' ≪≫ jHeadBottomFrameFS1991 R R' S S' ≪≫ jHeadBottomFrameFS1989 R R' S S' ≪≫ jHeadBottomFrameFS1987 R R' S S' ≪≫ jHeadBottomFrameFS1985 R R' S S' ≪≫ jHeadBottomFrameFS70 R R' S S' ≪≫ jHeadBottomFrameFS55 R R' S S' ≪≫ Iso.refl _

theorem jHeadBottomFrameFE1207 (R R' S S' : B) : jHeadBottomFrameFC117 R R' S S' = jHeadBottomFrameFC118 R R' S S' := by
  unfold jHeadBottomFrameFC117
  rw [headAct_trans_pair (jHeadBottomFrameFM1205 R R' S S')]
  rw [headAct_trans_pair_refl (jHeadBottomFrameFM1206 R R' S S')]
  rfl

def jHeadBottomFrameFS2015 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S' ⊗ S) R') (headAct11 ((tensorLeftIso₁₁ R (braidNat (braid S' S) (𝟙 R'))).symm : (𝟙 R ⊗ₘ (braid (S' ⊗ S) R' ≫ (𝟙 R' ⊗ₘ braid S' S))) ≅ (𝟙 R ⊗ₘ ((braid S' S ⊗ₘ 𝟙 R') ≫ braid (S ⊗ S') R'))) (assocInv R R' (S ⊗ S') ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))))))))

def jHeadBottomFrameFS2016 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerLeftIso ((𝟙 R ⊗ₘ ((braid S' S ⊗ₘ 𝟙 R') ≫ braid (S ⊗ S') R'))) (whiskerLeftIso (assocInv R R' (S ⊗ S')) (headAct02 ((whiskerRightEquivCounit (syllepsis R R') (S ⊗ S')).symm : 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≅ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))))))))))

theorem jHeadBottomFrameFM1208 (R R' S S' : B) : jHeadBottomFrameFS2014 R R' S S' ≪≫ jHeadBottomFrameFS1993 R R' S S' = jHeadBottomFrameFS2015 R R' S S' ≪≫ jHeadBottomFrameFS2016 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ ((headAct11_nat _ _).symm))))))

theorem jHeadBottomFrameFM1209 (R R' S S' : B) : jHeadBottomFrameFS1937 R R' S S' ≪≫ jHeadBottomFrameFS2015 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct11_cancel _ _))))))

def jHeadBottomFrameFC119 (R R' S S' : B) :=
  jHeadBottomFrameFS75 R R' S S' ≪≫ jHeadBottomFrameFS73 R R' S S' ≪≫ jHeadBottomFrameLS3 R R' S S' ≪≫ jHeadBottomFrameFS681 R R' S S' ≪≫ jHeadBottomFrameFS679 R R' S S' ≪≫ jHeadBottomFrameFS677 R R' S S' ≪≫ jHeadBottomFrameFS1939 R R' S S' ≪≫ jHeadBottomFrameFS2016 R R' S S' ≪≫ jHeadBottomFrameFS1991 R R' S S' ≪≫ jHeadBottomFrameFS1989 R R' S S' ≪≫ jHeadBottomFrameFS1987 R R' S S' ≪≫ jHeadBottomFrameFS1985 R R' S S' ≪≫ jHeadBottomFrameFS70 R R' S S' ≪≫ jHeadBottomFrameFS55 R R' S S' ≪≫ Iso.refl _

theorem jHeadBottomFrameFE1210 (R R' S S' : B) : jHeadBottomFrameFC118 R R' S S' = jHeadBottomFrameFC119 R R' S S' := by
  unfold jHeadBottomFrameFC118
  rw [headAct_trans_pair (jHeadBottomFrameFM1208 R R' S S')]
  rw [headAct_trans_pair_refl (jHeadBottomFrameFM1209 R R' S S')]
  rfl

def jHeadBottomFrameFS2017 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S' ⊗ S) R') (headAct12 ((tensorLeftComp R (braid S' S ⊗ₘ 𝟙 R') (braid (S ⊗ S') R')).symm : (𝟙 R ⊗ₘ ((braid S' S ⊗ₘ 𝟙 R') ≫ braid (S ⊗ S') R')) ≅ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R')) (assocInv R R' (S ⊗ S') ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))))))))

def jHeadBottomFrameFS2018 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerLeftIso ((𝟙 R ⊗ₘ braid (S ⊗ S') R')) (whiskerLeftIso (assocInv R R' (S ⊗ S')) (headAct02 ((whiskerRightEquivCounit (syllepsis R R') (S ⊗ S')).symm : 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≅ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))))))))

theorem jHeadBottomFrameFM1211 (R R' S S' : B) : jHeadBottomFrameFS2016 R R' S S' ≪≫ jHeadBottomFrameFS1991 R R' S S' = jHeadBottomFrameFS2017 R R' S S' ≪≫ jHeadBottomFrameFS2018 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ ((headAct12_nat _ _).symm))))))

theorem jHeadBottomFrameFM1212 (R R' S S' : B) : jHeadBottomFrameFS1939 R R' S S' ≪≫ jHeadBottomFrameFS2017 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct21_cancel _ _))))))

def jHeadBottomFrameFC120 (R R' S S' : B) :=
  jHeadBottomFrameFS75 R R' S S' ≪≫ jHeadBottomFrameFS73 R R' S S' ≪≫ jHeadBottomFrameLS3 R R' S S' ≪≫ jHeadBottomFrameFS681 R R' S S' ≪≫ jHeadBottomFrameFS679 R R' S S' ≪≫ jHeadBottomFrameFS677 R R' S S' ≪≫ jHeadBottomFrameFS2018 R R' S S' ≪≫ jHeadBottomFrameFS1989 R R' S S' ≪≫ jHeadBottomFrameFS1987 R R' S S' ≪≫ jHeadBottomFrameFS1985 R R' S S' ≪≫ jHeadBottomFrameFS70 R R' S S' ≪≫ jHeadBottomFrameFS55 R R' S S' ≪≫ Iso.refl _

theorem jHeadBottomFrameFE1213 (R R' S S' : B) : jHeadBottomFrameFC119 R R' S S' = jHeadBottomFrameFC120 R R' S S' := by
  unfold jHeadBottomFrameFC119
  rw [headAct_trans_pair (jHeadBottomFrameFM1211 R R' S S')]
  rw [headAct_trans_pair_refl (jHeadBottomFrameFM1212 R R' S S')]
  rfl

def jHeadBottomFrameFS2019 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (headAct22 ((assocNat (𝟙 R) (braid S' S) (𝟙 R')).symm : assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≅ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R') ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))))

def jHeadBottomFrameFS2020 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R')) (whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S ⊗ S') R') (whiskerLeftIso ((𝟙 R ⊗ₘ braid (S ⊗ S') R')) (whiskerLeftIso (assocInv R R' (S ⊗ S')) (headAct02 ((whiskerRightEquivCounit (syllepsis R R') (S ⊗ S')).symm : 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≅ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))))))))

theorem jHeadBottomFrameFM1214 (R R' S S' : B) : jHeadBottomFrameFS2018 R R' S S' ≪≫ jHeadBottomFrameFS1989 R R' S S' = jHeadBottomFrameFS2019 R R' S S' ≪≫ jHeadBottomFrameFS2020 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ ((headAct22_nat _ _).symm)))))

theorem jHeadBottomFrameFM1215 (R R' S S' : B) : jHeadBottomFrameFS677 R R' S S' ≪≫ jHeadBottomFrameFS2019 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct22_cancel _ _)))))

def jHeadBottomFrameFC121 (R R' S S' : B) :=
  jHeadBottomFrameFS75 R R' S S' ≪≫ jHeadBottomFrameFS73 R R' S S' ≪≫ jHeadBottomFrameLS3 R R' S S' ≪≫ jHeadBottomFrameFS681 R R' S S' ≪≫ jHeadBottomFrameFS679 R R' S S' ≪≫ jHeadBottomFrameFS2020 R R' S S' ≪≫ jHeadBottomFrameFS1987 R R' S S' ≪≫ jHeadBottomFrameFS1985 R R' S S' ≪≫ jHeadBottomFrameFS70 R R' S S' ≪≫ jHeadBottomFrameFS55 R R' S S' ≪≫ Iso.refl _

theorem jHeadBottomFrameFE1216 (R R' S S' : B) : jHeadBottomFrameFC120 R R' S S' = jHeadBottomFrameFC121 R R' S S' := by
  unfold jHeadBottomFrameFC120
  rw [headAct_trans_pair (jHeadBottomFrameFM1214 R R' S S')]
  rw [headAct_trans_pair_refl (jHeadBottomFrameFM1215 R R' S S')]
  rfl

def jHeadBottomFrameFS2021 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc S' R S ⊗ₘ 𝟙 R')) (whiskerLeftIso ((braid S' (R ⊗ S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S ⊗ S') R') (whiskerLeftIso ((𝟙 R ⊗ₘ braid (S ⊗ S') R')) (whiskerLeftIso (assocInv R R' (S ⊗ S')) (headAct02 ((whiskerRightEquivCounit (syllepsis R R') (S ⊗ S')).symm : 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≅ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))))))))

def jHeadBottomFrameFS2022 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (headAct33 (tensorRightIso₃₃ (hexR S' R S) R' : (assoc S' R S ⊗ₘ 𝟙 R') ≫ (braid S' (R ⊗ S) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≅ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))

theorem jHeadBottomFrameFM1217 (R R' S S' : B) : jHeadBottomFrameFS679 R R' S S' ≪≫ jHeadBottomFrameFS2020 R R' S S' = jHeadBottomFrameFS2021 R R' S S' ≪≫ jHeadBottomFrameFS2022 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct33_nat _ _)))

def jHeadBottomFrameFS2023 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso (((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S ⊗ S') R') (whiskerLeftIso ((𝟙 R ⊗ₘ braid (S ⊗ S') R')) (whiskerLeftIso (assocInv R R' (S ⊗ S')) (headAct02 ((whiskerRightEquivCounit (syllepsis R R') (S ⊗ S')).symm : 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≅ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))))))

def jHeadBottomFrameFS2024 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (headAct13 ((tensorRightComp₃ (braid S (S' ⊗ R)) (assoc S' R S) (braid S' (R ⊗ S)) R').symm : ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≅ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ (braid S' (R ⊗ S) ⊗ₘ 𝟙 R')) ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))))

theorem jHeadBottomFrameFM1218 (R R' S S' : B) : jHeadBottomFrameFS681 R R' S S' ≪≫ jHeadBottomFrameFS2021 R R' S S' = jHeadBottomFrameFS2023 R R' S S' ≪≫ jHeadBottomFrameFS2024 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (xiSrcFrameEng_headAct13_nat _ _))

theorem jHeadBottomFrameFM1219 (R R' S S' : B) : jHeadBottomFrameLS3 R R' S S' ≪≫ jHeadBottomFrameFS2023 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct20_cancel _ _)))))))

def jHeadBottomFrameFC122 (R R' S S' : B) :=
  jHeadBottomFrameFS75 R R' S S' ≪≫ jHeadBottomFrameFS73 R R' S S' ≪≫ jHeadBottomFrameFS2024 R R' S S' ≪≫ jHeadBottomFrameFS2022 R R' S S' ≪≫ jHeadBottomFrameFS1987 R R' S S' ≪≫ jHeadBottomFrameFS1985 R R' S S' ≪≫ jHeadBottomFrameFS70 R R' S S' ≪≫ jHeadBottomFrameFS55 R R' S S' ≪≫ Iso.refl _

theorem jHeadBottomFrameFE1220 (R R' S S' : B) : jHeadBottomFrameFC121 R R' S S' = jHeadBottomFrameFC122 R R' S S' := by
  unfold jHeadBottomFrameFC121
  rw [headAct_trans_pair (jHeadBottomFrameFM1217 R R' S S')]
  rw [headAct_trans_pair (jHeadBottomFrameFM1218 R R' S S')]
  rw [headAct_trans_pair_refl (jHeadBottomFrameFM1219 R R' S S')]
  rfl

def jHeadBottomFrameFS2025 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc S' R S ⊗ₘ 𝟙 R')) (whiskerLeftIso ((braid S' (R ⊗ S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S ⊗ S') R') (headAct33 ((hexS R (S ⊗ S') R').symm : (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≅ assocInv R (S ⊗ S') R' ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S')) ((braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))))))

def jHeadBottomFrameFS2026 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (headAct33 (tensorRightIso₃₃ (hexR S' R S) R' : (assoc S' R S ⊗ₘ 𝟙 R') ≫ (braid S' (R ⊗ S) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≅ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (assoc R (S ⊗ S') R' ≫ assocInv R (S ⊗ S') R' ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))

theorem jHeadBottomFrameFM1221 (R R' S S' : B) : jHeadBottomFrameFS2022 R R' S S' ≪≫ jHeadBottomFrameFS1987 R R' S S' = jHeadBottomFrameFS2025 R R' S S' ≪≫ jHeadBottomFrameFS2026 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ (headAct33_nat _ _)))

def jHeadBottomFrameFS2027 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso (((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc R (S ⊗ S') R') (headAct33 ((hexS R (S ⊗ S') R').symm : (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S') ≫ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')) ≅ assocInv R (S ⊗ S') R' ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S')) ((braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))))

def jHeadBottomFrameFS2028 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (headAct13 ((tensorRightComp₃ (braid S (S' ⊗ R)) (assoc S' R S) (braid S' (R ⊗ S)) R').symm : ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≅ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ (braid S' (R ⊗ S) ⊗ₘ 𝟙 R')) ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ assocInv R (S ⊗ S') R' ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))))

theorem jHeadBottomFrameFM1222 (R R' S S' : B) : jHeadBottomFrameFS2024 R R' S S' ≪≫ jHeadBottomFrameFS2025 R R' S S' = jHeadBottomFrameFS2027 R R' S S' ≪≫ jHeadBottomFrameFS2028 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (xiSrcFrameEng_headAct13_nat _ _))

theorem jHeadBottomFrameFM1223 (R R' S S' : B) : jHeadBottomFrameFS73 R R' S S' ≪≫ jHeadBottomFrameFS2027 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct33_cancel _ _)))))

def jHeadBottomFrameFC123 (R R' S S' : B) :=
  jHeadBottomFrameFS75 R R' S S' ≪≫ jHeadBottomFrameFS2028 R R' S S' ≪≫ jHeadBottomFrameFS2026 R R' S S' ≪≫ jHeadBottomFrameFS1985 R R' S S' ≪≫ jHeadBottomFrameFS70 R R' S S' ≪≫ jHeadBottomFrameFS55 R R' S S' ≪≫ Iso.refl _

theorem jHeadBottomFrameFE1224 (R R' S S' : B) : jHeadBottomFrameFC122 R R' S S' = jHeadBottomFrameFC123 R R' S S' := by
  unfold jHeadBottomFrameFC122
  rw [headAct_trans_pair (jHeadBottomFrameFM1221 R R' S S')]
  rw [headAct_trans_pair (jHeadBottomFrameFM1222 R R' S S')]
  rw [headAct_trans_pair_refl (jHeadBottomFrameFM1223 R R' S S')]
  rfl

def jHeadBottomFrameFS2029 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (headAct33 ((tensorRightIso₃₃ (hexR S' R S) R').symm : ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≅ (assoc S' R S ⊗ₘ 𝟙 R') ≫ (braid S' (R ⊗ S) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (assoc R (S ⊗ S') R' ≫ assocInv R (S ⊗ S') R' ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S'))))))

def jHeadBottomFrameFS2030 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso ((braid S (S' ⊗ R) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc S' R S ⊗ₘ 𝟙 R')) (whiskerLeftIso ((braid S' (R ⊗ S) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R')) (headAct20 ((assocUnit R (S ⊗ S') R').symm : assoc R (S ⊗ S') R' ≫ assocInv R (S ⊗ S') R' ≅ 𝟙 ((R ⊗ (S ⊗ S')) ⊗ R')) (braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))))))))

theorem jHeadBottomFrameFM1225 (R R' S S' : B) : jHeadBottomFrameFS1985 R R' S S' ≪≫ jHeadBottomFrameFS70 R R' S S' = jHeadBottomFrameFS2029 R R' S S' ≪≫ jHeadBottomFrameFS2030 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (headAct_wl_pair _ ((headAct33_nat _ _).symm)))

theorem jHeadBottomFrameFM1226 (R R' S S' : B) : jHeadBottomFrameFS2026 R R' S S' ≪≫ jHeadBottomFrameFS2029 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct33_cancel _ _)))

def jHeadBottomFrameFC124 (R R' S S' : B) :=
  jHeadBottomFrameFS75 R R' S S' ≪≫ jHeadBottomFrameFS2028 R R' S S' ≪≫ jHeadBottomFrameFS2030 R R' S S' ≪≫ jHeadBottomFrameFS55 R R' S S' ≪≫ Iso.refl _

theorem jHeadBottomFrameFE1227 (R R' S S' : B) : jHeadBottomFrameFC123 R R' S S' = jHeadBottomFrameFC124 R R' S S' := by
  unfold jHeadBottomFrameFC123
  rw [headAct_trans_pair (jHeadBottomFrameFM1225 R R' S S')]
  rw [headAct_trans_pair_refl (jHeadBottomFrameFM1226 R R' S S')]
  rfl

def jHeadBottomFrameFS2031 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (whiskerLeftIso (((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R')) (whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R')) (headAct20 ((assocUnit R (S ⊗ S') R').symm : assoc R (S ⊗ S') R' ≫ assocInv R (S ⊗ S') R' ≅ 𝟙 ((R ⊗ (S ⊗ S')) ⊗ R')) (braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))))))

def jHeadBottomFrameFS2032 (R R' S S' : B) :=
  whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftIso (braid R' (S ⊗ (S' ⊗ R))) (headAct13 ((tensorRightComp₃ (braid S (S' ⊗ R)) (assoc S' R S) (braid S' (R ⊗ S)) R').symm : ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≅ (braid S (S' ⊗ R) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ (braid S' (R ⊗ S) ⊗ₘ 𝟙 R')) ((assoc R S S' ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))))

theorem jHeadBottomFrameFM1228 (R R' S S' : B) : jHeadBottomFrameFS2028 R R' S S' ≪≫ jHeadBottomFrameFS2030 R R' S S' = jHeadBottomFrameFS2031 R R' S S' ≪≫ jHeadBottomFrameFS2032 R R' S S' :=
  headAct_wl_pair _ (headAct_wl_pair _ (xiSrcFrameEng_headAct13_nat _ _))

theorem jHeadBottomFrameFM1229 (R R' S S' : B) : jHeadBottomFrameFS75 R R' S S' ≪≫ jHeadBottomFrameFS2031 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct02_cancel _ _))))

def jHeadBottomFrameFC125 (R R' S S' : B) :=
  jHeadBottomFrameFS2032 R R' S S' ≪≫ jHeadBottomFrameFS55 R R' S S' ≪≫ Iso.refl _

theorem jHeadBottomFrameFE1230 (R R' S S' : B) : jHeadBottomFrameFC124 R R' S S' = jHeadBottomFrameFC125 R R' S S' := by
  unfold jHeadBottomFrameFC124
  rw [headAct_trans_pair (jHeadBottomFrameFM1228 R R' S S')]
  rw [headAct_trans_pair_refl (jHeadBottomFrameFM1229 R R' S S')]
  rfl

theorem jHeadBottomFrameFM1231 (R R' S S' : B) : jHeadBottomFrameFS2032 R R' S S' ≪≫ jHeadBottomFrameFS55 R R' S S' = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (xiTgtFrameEng_headAct31_cancel' _ _))

def jHeadBottomFrameFC126 (R R' S S' : B) :=
  Iso.refl (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ ((braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ braid (R ⊗ (S ⊗ S')) R' ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')))

theorem jHeadBottomFrameFE1232 (R R' S S' : B) : jHeadBottomFrameFC125 R R' S S' = jHeadBottomFrameFC126 R R' S S' := by
  unfold jHeadBottomFrameFC125
  rw [headAct_trans_pair_refl (jHeadBottomFrameFM1231 R R' S S')]
  rfl

theorem jHeadBottomFrame_final_chain (R R' S S' : B) : jHeadBottomFrameFC1 R R' S S' = jHeadBottomFrameFC126 R R' S S' := by
  rw [jHeadBottomFrameFE2 R R' S S', jHeadBottomFrameFE4 R R' S S', jHeadBottomFrameFE6 R R' S S', jHeadBottomFrameFE8 R R' S S', jHeadBottomFrameFE10 R R' S S', jHeadBottomFrameFE12 R R' S S', jHeadBottomFrameFE14 R R' S S', jHeadBottomFrameFE16 R R' S S', jHeadBottomFrameFE18 R R' S S', jHeadBottomFrameFE20 R R' S S', jHeadBottomFrameFE22 R R' S S', jHeadBottomFrameFE24 R R' S S', jHeadBottomFrameFE26 R R' S S', jHeadBottomFrameFE28 R R' S S', jHeadBottomFrameFE30 R R' S S', jHeadBottomFrameFE32 R R' S S', jHeadBottomFrameFE34 R R' S S', jHeadBottomFrameFE36 R R' S S', jHeadBottomFrameFE38 R R' S S', jHeadBottomFrameFE40 R R' S S', jHeadBottomFrameFE42 R R' S S', jHeadBottomFrameFE44 R R' S S', jHeadBottomFrameFE46 R R' S S', jHeadBottomFrameFE49 R R' S S', jHeadBottomFrameFE52 R R' S S', jHeadBottomFrameFE55 R R' S S', jHeadBottomFrameFE58 R R' S S', jHeadBottomFrameFE61 R R' S S', jHeadBottomFrameFE64 R R' S S', jHeadBottomFrameFE67 R R' S S', jHeadBottomFrameFE70 R R' S S', jHeadBottomFrameFE74 R R' S S', jHeadBottomFrameFE78 R R' S S', jHeadBottomFrameFE83 R R' S S', jHeadBottomFrameFE89 R R' S S', jHeadBottomFrameFE96 R R' S S', jHeadBottomFrameFE107 R R' S S', jHeadBottomFrameFE129 R R' S S', jHeadBottomFrameFE150 R R' S S', jHeadBottomFrameFE174 R R' S S', jHeadBottomFrameFE214 R R' S S', jHeadBottomFrameFE254 R R' S S', jHeadBottomFrameFE293 R R' S S', jHeadBottomFrameFE296 R R' S S', jHeadBottomFrameFE332 R R' S S', jHeadBottomFrameFE369 R R' S S', jHeadBottomFrameFE407 R R' S S', jHeadBottomFrameFE456 R R' S S', jHeadBottomFrameFE512 R R' S S', jHeadBottomFrameFE573 R R' S S', jHeadBottomFrameFE578 R R' S S', jHeadBottomFrameFE592 R R' S S', jHeadBottomFrameFE602 R R' S S', jHeadBottomFrameFE604 R R' S S', jHeadBottomFrameFE608 R R' S S', jHeadBottomFrameFE614 R R' S S', jHeadBottomFrameFE620 R R' S S', jHeadBottomFrameFE626 R R' S S', jHeadBottomFrameFE632 R R' S S', jHeadBottomFrameFE638 R R' S S', jHeadBottomFrameFE643 R R' S S', jHeadBottomFrameFE657 R R' S S', jHeadBottomFrameFE681 R R' S S', jHeadBottomFrameFE701 R R' S S', jHeadBottomFrameFE708 R R' S S', jHeadBottomFrameFE725 R R' S S', jHeadBottomFrameFE742 R R' S S', jHeadBottomFrameFE760 R R' S S', jHeadBottomFrameFE765 R R' S S', jHeadBottomFrameFE767 R R' S S', jHeadBottomFrameFE770 R R' S S', jHeadBottomFrameFE777 R R' S S', jHeadBottomFrameFE787 R R' S S', jHeadBottomFrameFE797 R R' S S', jHeadBottomFrameFE829 R R' S S', jHeadBottomFrameFE846 R R' S S', jHeadBottomFrameFE863 R R' S S', jHeadBottomFrameFE875 R R' S S', jHeadBottomFrameFE880 R R' S S', jHeadBottomFrameFE886 R R' S S', jHeadBottomFrameFE892 R R' S S', jHeadBottomFrameFE897 R R' S S', jHeadBottomFrameFE902 R R' S S', jHeadBottomFrameFE906 R R' S S', jHeadBottomFrameFE910 R R' S S', jHeadBottomFrameFE917 R R' S S', jHeadBottomFrameFE928 R R' S S', jHeadBottomFrameFE944 R R' S S', jHeadBottomFrameFE946 R R' S S', jHeadBottomFrameFE962 R R' S S', jHeadBottomFrameFE964 R R' S S', jHeadBottomFrameFE966 R R' S S', jHeadBottomFrameFE974 R R' S S', jHeadBottomFrameFE986 R R' S S', jHeadBottomFrameFE1005 R R' S S', jHeadBottomFrameFE1026 R R' S S', jHeadBottomFrameFE1048 R R' S S', jHeadBottomFrameFE1071 R R' S S', jHeadBottomFrameFE1079 R R' S S', jHeadBottomFrameFE1108 R R' S S', jHeadBottomFrameFE1110 R R' S S', jHeadBottomFrameFE1112 R R' S S', jHeadBottomFrameFE1114 R R' S S', jHeadBottomFrameFE1119 R R' S S', jHeadBottomFrameFE1125 R R' S S', jHeadBottomFrameFE1131 R R' S S', jHeadBottomFrameFE1142 R R' S S', jHeadBottomFrameFE1153 R R' S S', jHeadBottomFrameFE1166 R R' S S', jHeadBottomFrameFE1179 R R' S S', jHeadBottomFrameFE1192 R R' S S', jHeadBottomFrameFE1194 R R' S S', jHeadBottomFrameFE1196 R R' S S', jHeadBottomFrameFE1198 R R' S S', jHeadBottomFrameFE1201 R R' S S', jHeadBottomFrameFE1204 R R' S S', jHeadBottomFrameFE1207 R R' S S', jHeadBottomFrameFE1210 R R' S S', jHeadBottomFrameFE1213 R R' S S', jHeadBottomFrameFE1216 R R' S S', jHeadBottomFrameFE1220 R R' S S', jHeadBottomFrameFE1224 R R' S S', jHeadBottomFrameFE1227 R R' S S', jHeadBottomFrameFE1230 R R' S S', jHeadBottomFrameFE1232 R R' S S']

end BraidedMonoidalBicategory
end Cattrace
