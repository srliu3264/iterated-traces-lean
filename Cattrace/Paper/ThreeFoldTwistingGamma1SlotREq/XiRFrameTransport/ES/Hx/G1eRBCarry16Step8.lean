import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.K.P35
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.Hx.G1eRBCarry16Step8Head
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.Hx.G1eRBCarry16Step8Grid
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.Hx.G1eRBCarry16Step8Height
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarTopSrc
import Cattrace.Bicategory.Monoidal.NecklaceSigma.NestJumps
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkPastSlide

/-!
# F1 (`xrs_frame_transport`), the Hx square of `g1eRBCarry16Step8` (B8) under C1q — G3's F1 assembler, 2026-10-31
(designer's brief briefs_G3/G3ASM_F1_BRIDGES_C1q.md §g1eRBCarry16Step8; data EH_BRIEF.md Part B, SCOPE_F1_DIRECT.md §10.)
κ(w7) = `kR8C` ends at height 2 (`C5` at position 4 behind `G2a`, sinks `E6 Ca Ed C7 C2`); κ(w8) = `kR9C` at height 0 (`C5` at its
slot before `M`, sinks `Ed C7 C2 E6 Ca`). `Bridge_g1eRBCarry16Step8 : kR8Word11 ≅ kR9Word10` undoes κ(w7)'s seven sink moves at `C5`'s
final position (`kR8Step11/10/9` inverted, then `bridge8F4…7`, the transported inverses of `kR8Step5…2`), crosses the HEIGHT 1-cell
equality `bridge8vWord3 = kR9Word5` (the Σ hand's word-chain lemma `height4_g1eRBCarry16Step8`, DAG `lem_xrs_b8_height_eq`), and ends
with κ(w8)'s own `kR9Step6…10` (`C5` past `G2a` (cast), `P`, `N`, `M`; `Σ(C7,Ed)`). Σ-content: the brief's six sink inversions and three box
interchangers, plus `Σ(Ed,C7)` at height 2 and `Σ(C7,Ed)` at height 0 (κ(w7)'s `kR8Step11` undone, κ(w8)'s `kR9Step10` kept), which the
Fold's bridges lemma cancels.
`hex_g1eRBCarry16Step8` is PROVED from: UGROUP4's pair-local EH cast (`castSq_g1eRBCarry16Step8_head`), the sink loop of the companion
`…Hx.G1eRBCarry16Step8Grid` (proved: twelve `sigma_far_comm` squares and cancellations), and four transport squares between the height-2
and height-0 spellings of `C5`'s moves past `Ed`, `C7`, `G1`, `G2b` over the height equalities `height0…4`. The height equalities `height1–4` are proved in the companion `…Hx.G1eRBCarry16Step8Height` (the Σ hand, DAG `lem_xrs_b8_height_eq`). Sorries (named, with rows): `transport_Ed/C7` (G3; they need the explicit height chains:
`sigma_past_cross_above` in the middle of `eqToHom (height_k)` split along the Σ hand's chain). `transport_G1/G2b` are proved (cast
uniqueness). The Fold's lemma over the six bridges is DAG `lem_xrs_frame_transport_bridges`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace XrsFrameTransport

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-! ## §1 The bridge's seven sink cells: κ(w7)'s sink moves undone at `C5`'s final position -/

/-- `kR8Step11` undone. -/
noncomputable def bridge8Step1 (d : TwoDualizableData A) (M N P : A ⟶ A) : kR8Word11 d M N P ≅ kR8Word10 d M N P :=
  (kR8Step11 d M N P).symm

/-- `kR8Step10` undone. -/
noncomputable def bridge8Step2 (d : TwoDualizableData A) (M N P : A ⟶ A) : kR8Word10 d M N P ≅ kR8Word9 d M N P :=
  (kR8Step10 d M N P).symm

/-- `kR8Step9` undone. -/
noncomputable def bridge8Step3 (d : TwoDualizableData A) (M N P : A ⟶ A) : kR8Word9 d M N P ≅ kR8Word8 d M N P :=
  (kR8Step9 d M N P).symm

/-- `kR8Step5` (`Ed` past `Ca`) undone at `C5`'s final position: the inverse of the grid's `bridge8F4`. -/
noncomputable def bridge8Step4 (d : TwoDualizableData A) (M N P : A ⟶ A) : kR8Word8 d M N P ≅ gW33 d M N P :=
  (bridge8F4 d M N P).symm

/-- `kR8Step4` (`Ed` past `E6`) undone at `C5`'s final position: the inverse of the grid's `bridge8F5`. -/
noncomputable def bridge8Step5 (d : TwoDualizableData A) (M N P : A ⟶ A) : gW33 d M N P ≅ gW23 d M N P :=
  (bridge8F5 d M N P).symm

/-- `kR8Step3` (`C2` past `Ca`) undone at `C5`'s final position: the inverse of the grid's `bridge8F6`. -/
noncomputable def bridge8Step6 (d : TwoDualizableData A) (M N P : A ⟶ A) : gW23 d M N P ≅ gW13 d M N P :=
  (bridge8F6 d M N P).symm

/-- `kR8Step2` (`C2` past `E6`) undone at `C5`'s final position: the inverse of the grid's `bridge8F7`. -/
noncomputable def bridge8Step7 (d : TwoDualizableData A) (M N P : A ⟶ A) : gW13 d M N P ≅ bridge8vWord3 d M N P :=
  (bridge8F7 d M N P).symm

/-! ## §2 The height equalities: the same event order at height 2 (`C5` under the pairs `(5,6)`, `(7,4)`) and at height 0 (above them) -/

/-- `w7 = w9` as 1-cells: the pair-local height change of `C5` against `C2`'s pair, from UGROUP4's EH cast (`sigma_past_cross_bundles` at unit braids). -/
theorem height0_g1eRBCarry16Step8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    kR8Word0 d M N P = kR9Word1 d M N P :=
  by
  obtain ⟨p, -, -⟩ := castSq_g1eRBCarry16Step8_head d M N P
  exact p

/-! ## §3a The transport of `Σ(Ed,C5)` between the heights (proved) -/

/-- Assemble a whiskered conjugacy from a brick conjugacy whose side carries two extra letters and the equality of the tails. -/
theorem xrs_hx_castConj_assemble {X Y Z₁ Z : B} {f g f' g' : X ⟶ Y} {W : f ⟶ g} {θ : f' ⟶ g'} {a : Y ⟶ Z₁} {b : Z₁ ⟶ Y}
    {c : Y ⟶ Z} {t : Y ⟶ Z} (hb : CastConj θ ((W ▷ a) ▷ b)) (h : a ≫ b ≫ c = t) : CastConj (W ▷ t) (θ ▷ c) := by
  subst h
  have h1 := hb.symm.whiskerRight c
  have h2 : CastConj (W ▷ (a ≫ b ≫ c)) (((W ▷ a) ▷ b) ▷ c) := by
    simp only [Bicategory.whiskerRight_comp, Category.assoc]
    refine (CastConj.comp_left ?_ (CastConj.comp_left ?_ (CastConj.comp_right (CastConj.refl _) ?_))).symm
    · exact (IsCastIso.associator _ _ _).inv
    · exact (IsCastIso.associator _ _ _).inv
    · exact IsCast.comp (IsCastIso.associator _ _ _) (IsCastIso.associator _ _ _)
  exact h1.trans h2

/-- The engine's splice `(α_).inv ≫ − ▷ S ≫ (α_).hom` around two conjugate whiskered bricks with different rests. -/
theorem xrs_hx_castConj_splice {X Y₁ Y₂ Y₃ Y₄ Z T : B} {f₁ : X ⟶ Y₁} {f₂ : Y₁ ⟶ Z} {g₁ : X ⟶ Y₂} {g₂ : Y₂ ⟶ Z}
    {f₁' : X ⟶ Y₃} {f₂' : Y₃ ⟶ Z} {g₁' : X ⟶ Y₄} {g₂' : Y₄ ⟶ Z} {W : f₁ ≫ f₂ ⟶ g₁ ≫ g₂}
    {θ : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'} {S S' : Z ⟶ T} (h : CastConj (W ▷ S) (θ ▷ S')) :
    CastConj ((α_ f₁ f₂ S).inv ≫ W ▷ S ≫ (α_ g₁ g₂ S).hom) ((α_ f₁' f₂' S').inv ≫ θ ▷ S' ≫ (α_ g₁' g₂' S').hom) := by
  have h₀ : CastConj (W ▷ S) ((α_ f₁ f₂ S).inv ≫ W ▷ S ≫ (α_ g₁ g₂ S).hom) :=
    CastConj.comp_left (IsCastIso.associator _ _ _).inv ((CastConj.refl _).comp_right (IsCastIso.associator _ _ _))
  exact h₀.of_both (CastConj.comp_left (IsCastIso.associator _ _ _).inv (h.comp_right (IsCastIso.associator _ _ _)))

set_option maxHeartbeats 1000000 in
/-- The brick of `Σ(Ed,C5)` at height 2 (`kR8Step1`'s, the source under `C2`'s pair) against the brick at height 0 (`kR9Step2`'s) whiskered by the two jumps of `C5`'s pair under the strands `A`, `d.dual`: `star_top_src` twice. -/
theorem xrs_hx_brick_Ed_g1eRBCarry16Step8 (d : TwoDualizableData A) :
    CastConj (tlComp₂₂ A (tlComp₂₂ d.dual (srcBottomPast d.coev (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))).hom (((srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))).hom ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) A ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))) ▷ (𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual))))) := by
  have hA := star_top_src [A] d.coev d.dual (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))
  have hB := star_top_src [] d.coev A (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))
  simp only [nestComp₂₂, nestHom] at hA hB
  exact (hB.whiskerRight _).trans hA


set_option maxHeartbeats 2000000 in
/-- `kR8Step1` (height 2) is conjugate by casts to `kR9Step2` (height 0): the brick conjugacy, the tail equality (the jumps of `C5`'s pair die at `C2`: `jumps2_eq_slides2`, `nestHom_sink`), the common prefix and the engine's α-splice. -/
theorem xrs_hx_castConj_Ed_g1eRBCarry16Step8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (kR9Step2 d M N P).hom (kR8Step1 d M N P).hom := by
  have hT : ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) A ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual)))) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual) : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⟶ unitObj B) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual := by
    have hC := jumps2_eq_slides2 A d.dual (A ⊗ d.dual)
    simp only [Word.eval, Obj.eval, Category.assoc, id_tensorHom_id, Category.id_comp] at hC
    have h6 := nestHom_sink [A, d.dual] (A ⊗ d.dual) d.coevDual
    simp only [nestHom, nestObj, slidesNest, Category.assoc, id_tensorHom_id, Category.id_comp] at h6
    simp only [Category.assoc]
    rw [reassoc_of% hC, ← reassoc_of% h6]
  have hc := xrs_hx_castConj_assemble (xrs_hx_brick_Ed_g1eRBCarry16Step8 d) hT
  simp only [kR8Step1, kR9Step2, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  iterate 11 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact xrs_hx_castConj_splice hc


/-! ## §3b The transport of `Σ(C7,C5)` between the heights: the EH cast of the pair `(C7, C5)` (UGROUP4's `xrs_isCast_EH_pair`) and the chain -/

/-- Assemble a whiskered conjugacy from a brick conjugacy whose side carries the jumps as one letter, and the equality of the tails. -/
theorem xrs_hx_castConj_assemble' {X Y Z : B} {f g f' g' : X ⟶ Y} {W : f ⟶ g} {θ : f' ⟶ g'} {j : Y ⟶ Y} {c : Y ⟶ Z} {t : Y ⟶ Z}
    (hb : CastConj θ (W ▷ j)) (h : j ≫ c = t) : CastConj (W ▷ t) (θ ▷ c) := by
  subst h
  have h1 := hb.symm.whiskerRight c
  have h2 : CastConj (W ▷ (j ≫ c)) ((W ▷ j) ▷ c) := by
    simp only [Bicategory.whiskerRight_comp, Category.assoc]
    refine (CastConj.comp_left ?_ (CastConj.comp_right (CastConj.refl _) ?_)).symm
    · exact (IsCastIso.associator _ _ _).inv
    · exact (IsCastIso.associator _ _ _)
  exact h1.trans h2

set_option maxHeartbeats 2000000 in
/-- `bridge8vStep1` (height 2: `C7` at the bottom passes `C5` under `(7,4)`) is conjugate by casts to `kR9Step3` (height 0: `C5` at the top passes `C7`): `C5`'s letter is the source at the top followed by the two jumps (`nestHom_src`), the sink passes the jumps by a cast (`isCast_sinkBottomPast_braid`, `sinkBottomPast_comp_right`), the EH cast of the pair, the tail equality (the jumps pass `Ed` — `Word.transport_isCast` — and die at `C2`: `jumps2_eq_slides2`, `nestHom_sink`), the common prefix and the α-splice. -/
theorem xrs_hx_castConj_C7_g1eRBCarry16Step8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (kR9Step3 d M N P).hom (bridge8vStep1 d M N P).hom := by
  have hEH := xrs_isCast_EH_pair d (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))
  have h1 := nestHom_src [A, d.dual] (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) d.coev
  simp only [nestHom, nestObj, jumpsNest, Category.assoc] at h1
  have hE := (Word.transport_isCast ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual) (Word.comp (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (none : Option B)))))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (none : Option B))))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (some A))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (none : Option B))))) (Word.comp (Word.assoc (Obj.atom (some A)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (none : Option B))))) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (none : Option B)))))))))) (Word.whiskerL (Obj.atom (some A)) (Word.comp (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (none : Option B))))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (none : Option B)))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some A)) (Obj.atom (none : Option B)))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some A)) (Obj.atom (none : Option B)))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (none : Option B))))))))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.id (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (none : Option B))))))))))).choose
  simp only [Word.eval, Word.fill, Obj.fill, Obj.eval, Obj.hom, Category.assoc] at hE
  have hC := jumps2_eq_slides2 A d.dual (A ⊗ d.dual)
  simp only [Word.eval, Obj.eval, Category.assoc] at hC
  have h6 := nestHom_sink [A, d.dual] (A ⊗ d.dual) d.coevDual
  simp only [nestHom, nestObj, slidesNest, Category.assoc] at h6
  have hX := isCast_sinkBottomPast_braid d.coevDual (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))))) (Word.whiskerL (Obj.atom d.dual) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))))))
  simp only [Word.eval, Obj.eval, Category.assoc] at hX
  have hJ : (assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ assocInv (A ⊗ d.dual) A (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (braid (A ⊗ d.dual) A ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ assoc A (A ⊗ d.dual) (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ assoc A d.dual (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assocInv A d.dual (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A))) : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ⟶ A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) = (assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ assocInv (A ⊗ d.dual) A (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (braid (A ⊗ d.dual) A ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ assoc A (A ⊗ d.dual) (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ assoc A d.dual (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual ⊗ d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A))) := by
    simp only [Category.assoc]
  have h1' : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ assocInv (A ⊗ d.dual) A (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (braid (A ⊗ d.dual) A ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ assoc A (A ⊗ d.dual) (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ assoc A d.dual (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (assocInv A d.dual (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (braid (A ⊗ d.dual) d.dual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual ⊗ d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A))) := by
    rw [h1, hJ]
    simp only [Category.assoc]
  have hcongr := Cattrace.CastConj.sinkBottomPast_congr d.coevDual h1'
  have hcr := Cattrace.CastConj.sinkBottomPast_comp_right d.coevDual (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) _ hX
  have hcongr' := CastConj.inv (W := sinkBottomPast d.coevDual _) (e := sinkBottomPast d.coevDual _) hcongr
  have hcr' := CastConj.inv (W := whiskerRightIso (sinkBottomPast d.coevDual (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) _) (e := sinkBottomPast d.coevDual _)
    (by simpa only [whiskerRightIso_hom] using hcr)
  simp only [whiskerRightIso_inv] at hcr'
  have hEH' : CastConj (sinkBottomPast d.coevDual (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))).inv (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))).hom :=
    ⟨rfl, hEH.choose, by
      simp only [eqToHom_refl, Category.id_comp]
      rw [← IsCast.eq_of hEH hEH.choose, Iso.trans_hom, Iso.inv_hom_id_assoc]⟩
  have hb' := (hEH'.whiskerRight _).of_both (hcongr'.symm.trans hcr')
  simp only [kR9Step3, bridge8vStep1, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  iterate 10 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine xrs_hx_castConj_splice ?_
  refine xrs_hx_castConj_assemble' hb'.symm ?_
  simp only [Category.assoc]
  rw [← reassoc_of% hE, reassoc_of% hC, ← reassoc_of% h6]


/-! ## §3 The transport squares: a move at height 2 against the same move at height 0, over the height equalities -/

/-- `Σ(Ed,C5)` at height 2 (`kR8Step1`) against height 0 (`kR9Step2`), over `height0`/`height1`: from the cast conjugacy `xrs_hx_castConj_Ed_g1eRBCarry16Step8` (its casts are the two height equalities by proof irrelevance). Proved. -/
@[reassoc]
theorem transport_Ed_g1eRBCarry16Step8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (kR8Step1 d M N P).hom ≫ eqToHom (height1_g1eRBCarry16Step8 d M N P) =
      eqToHom (height0_g1eRBCarry16Step8 d M N P) ≫ (kR9Step2 d M N P).hom :=
  by
  obtain ⟨p, q, h⟩ := xrs_hx_castConj_Ed_g1eRBCarry16Step8 d M N P
  have hp : eqToHom p = eqToHom (height0_g1eRBCarry16Step8 d M N P) := rfl
  rw [h, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, hp]

/-- `Σ(C7,C5)` at height 2 (`bridge8vStep1`) against height 0 (`kR9Step3`), over `height1`/`height2`: from the cast conjugacy `xrs_hx_castConj_C7_g1eRBCarry16Step8` (its casts are the two height equalities by proof irrelevance). Proved (the EH cast of the pair is UGROUP4's `xrs_isCast_EH_pair d R₆`, head module). -/
@[reassoc]
theorem transport_C7_g1eRBCarry16Step8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (bridge8vStep1 d M N P).hom ≫ eqToHom (height2_g1eRBCarry16Step8 d M N P) =
      eqToHom (height1_g1eRBCarry16Step8 d M N P) ≫ (kR9Step3 d M N P).hom :=
  by
  obtain ⟨p, q, h⟩ := xrs_hx_castConj_C7_g1eRBCarry16Step8 d M N P
  have hp : eqToHom p = eqToHom (height1_g1eRBCarry16Step8 d M N P) := rfl
  rw [h, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, hp]

set_option maxHeartbeats 1000000 in
/-- `C5` past `G1` at height 2 (`bridge8vStep2`) against height 0 (`kR9Step4`): both cells are casts (`kit_closure`, as the KC set proves `kR9Step4/5_isCast`), so the square is the uniqueness of casts between equal 1-cells (`IsCast.eq_of`, `eqToHom_trans`). Proved. -/
@[reassoc]
theorem transport_G1_g1eRBCarry16Step8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (bridge8vStep2 d M N P).hom ≫ eqToHom (height3_g1eRBCarry16Step8 d M N P) =
      eqToHom (height2_g1eRBCarry16Step8 d M N P) ≫ (kR9Step4 d M N P).hom :=
  by
  have h₁ : IsCastIso (bridge8vStep2 d M N P) := by
    unfold bridge8vStep2
    kit_closure
  have h₂ : IsCastIso (kR9Step4 d M N P) := by
    unfold kR9Step4
    kit_closure
  rw [IsCast.eq_of h₁ h₁.choose, IsCast.eq_of h₂ h₂.choose, eqToHom_trans, eqToHom_trans]

set_option maxHeartbeats 1000000 in
/-- `C5` past `G2b` at height 2 (`bridge8vStep3`) against height 0 (`kR9Step5`): both cells are casts (`kit_closure`, as the KC set proves `kR9Step4/5_isCast`), so the square is the uniqueness of casts between equal 1-cells (`IsCast.eq_of`, `eqToHom_trans`). Proved. -/
@[reassoc]
theorem transport_G2b_g1eRBCarry16Step8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (bridge8vStep3 d M N P).hom ≫ eqToHom (height4_g1eRBCarry16Step8 d M N P) =
      eqToHom (height3_g1eRBCarry16Step8 d M N P) ≫ (kR9Step5 d M N P).hom :=
  by
  have h₁ : IsCastIso (bridge8vStep3 d M N P) := by
    unfold bridge8vStep3
    kit_closure
  have h₂ : IsCastIso (kR9Step5 d M N P) := by
    unfold kR9Step5
    kit_closure
  rw [IsCast.eq_of h₁ h₁.choose, IsCast.eq_of h₂ h₂.choose, eqToHom_trans, eqToHom_trans]

/-! ## §4 The head's consequence, the bridge, the square -/

/-- `B8 ≫ B9` is the cast of the height change (from UGROUP4's `castSq_g1eRBCarry16Step8_head`: `sigma_past_cross_bundles C2 C5`, both braids unit braids). -/
theorem eh_g1eRBCarry16Step8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRBCarry16Step8 d M N P).hom ≫ (kR9Step1 d M N P).hom = eqToHom (height0_g1eRBCarry16Step8 d M N P) :=
  by
  obtain ⟨p, q, h⟩ := castSq_g1eRBCarry16Step8_head d M N P
  have hq : eqToHom q = 𝟙 (kR9Word0 d M N P) := eqToHom_refl _ _
  have hp : eqToHom p = eqToHom (height0_g1eRBCarry16Step8 d M N P) := rfl
  rw [h, Category.assoc, Category.assoc, hq, Category.id_comp, Iso.inv_hom_id, Category.comp_id, hp]

/-- **The bridge** `kR8Word11 ≅ kR9Word10` (brief G3ASM_F1_BRIDGES_C1q §g1eRBCarry16Step8): κ(w7)'s seven sink moves undone at `C5`'s final position, the HEIGHT equality `height4_g1eRBCarry16Step8`, then κ(w8)'s `kR9Step6…10` (`C5` past `G2a` (cast), `P`, `N`, `M`; `Σ(C7,Ed)`). -/
noncomputable def Bridge_g1eRBCarry16Step8 (d : TwoDualizableData A) (M N P : A ⟶ A) : kR8Word11 d M N P ≅ kR9Word10 d M N P :=
  bridge8Step1 d M N P ≪≫
    bridge8Step2 d M N P ≪≫
    bridge8Step3 d M N P ≪≫
    bridge8Step4 d M N P ≪≫
    bridge8Step5 d M N P ≪≫
    bridge8Step6 d M N P ≪≫
    bridge8Step7 d M N P ≪≫
    eqToIso (height4_g1eRBCarry16Step8 d M N P) ≪≫
    kR9Step6 d M N P ≪≫
    kR9Step7 d M N P ≪≫
    kR9Step8 d M N P ≪≫
    kR9Step9 d M N P ≪≫
    kR9Step10 d M N P

/-- **The Hx square of B8** (the Fold rewrites with it where it rewrites with `castSq_<step>` elsewhere; BRIDGES entry: this module, this lemma, `Bridge_g1eRBCarry16Step8`; the Fold's lemma over the six bridges is DAG `lem_xrs_frame_transport_bridges`). Proof: the head's cast, the sink loop of the Grid companion, and the four transport squares. -/
@[reassoc]
theorem hex_g1eRBCarry16Step8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRBCarry16Step8 d M N P).hom ≫ (kR9C d M N P).hom = (kR8C d M N P).hom ≫ (Bridge_g1eRBCarry16Step8 d M N P).hom :=
  by
  simp only [kR9C, kR8C, Bridge_g1eRBCarry16Step8, bridge8Step1, bridge8Step2, bridge8Step3, bridge8Step4, bridge8Step5, bridge8Step6, bridge8Step7,
    Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
  rw [reassoc_of% (eh_g1eRBCarry16Step8 d M N P), reassoc_of% (sinkLoop_g1eRBCarry16Step8 d M N P)]
  rw [← transport_Ed_g1eRBCarry16Step8_assoc, ← transport_C7_g1eRBCarry16Step8_assoc, ← transport_G1_g1eRBCarry16Step8_assoc,
    ← transport_G2b_g1eRBCarry16Step8_assoc]

end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
