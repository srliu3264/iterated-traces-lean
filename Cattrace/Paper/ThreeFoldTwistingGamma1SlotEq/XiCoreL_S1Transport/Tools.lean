import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Defs
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump

/-! # `XiCoreL_S1Transport.Tools`: shared pieces for the transport statements (T) `xcLS1_transport` and (U) `xcLS1_unitSide`

G3 worker a450e, 2026-10-27 07:50Z (lead's request: one shared module, no `sorry`). Prefix `xcLS1_t`.

1. **Whisker stripping**: `xcLS1_t_stair` — six carry steps `whiskerLeftIso^k ((α_).symm ≪≫ whiskerRightIso b _ ≪≫ α_)` at depths 16 … 11 of
   a right-nested word are the right-nested `squarePaste` staircase of the bricks whiskered into the word in the shape of `xcLS1_tSegOf₃₉`
   (`xcLS1_tReg₆ … ≪≫ (α_).symm`, `whiskerRightIso _ R`, `(xcLS1_tReg₇ …).symm`); pure coherence (`bicategory`). The instance for (T):
   `xcLS1_t_lhs_eq : Step40 ≪≫ … ≪≫ Step45 = xcLS1_tSegOf₃₉ d M N P (xcLS1_tStair d M N P)` with `xcLS1_tStair` the staircase of G4's six bricks
   (`sinkBottomPast d.coevDual (xcLS1_tE7 d)`, `g1eBSinkWAcross4`, `tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (xcLS1_tE5 d)))`,
   `tlComp₂₂ A (g1eBSinkZAcross2 …)`, `tlComp₂₂ A (g1eBSinkWAcross1 …)`, `tlComp₂₂ A (tlComp₂₂ d.dual (g1eBSinkZAcross1 …))`), so that (T) is
   `congrArg (xcLS1_tSegOf₃₉ d M N P) (_ : xcLS1_tStair d M N P = xcLS1_tCell d)` on the segment. For (U) use `xcLS1_t_stair` with its own
   depths/bricks (or a sibling generic lemma of the same proof).
2. **The letters as named words**: `xcLS1_tL1 … tL6` (the six letters of `xcLS1_HWZ`: `xcLS1_HWZ d = (((((L1.comp L2).comp L3).comp L4).comp L5).comp L6`,
   left-nested, by `rfl`; `L1` is the left-nested chain of `s2^Z`'s seven sub-letters as the station splices them), `xcLS1_tG1 … tG6` (G4's word
   39, `xcLS1_tW39 d = Word.comp G1 (… G6)` by `rfl`), `xcLS1_tF1 … tF6` (word 45), and `(xcLS1_tG6 d).eval = 𝟙 A ⊗ (𝟙 A* ⊗ xcLS1_tE7 d)`,
   `(xcLS1_tG4 d).eval = 𝟙 A ⊗ (𝟙 A* ⊗ (𝟙 A ⊗ (𝟙 A* ⊗ xcLS1_tE5 d)))` by `rfl` (`xcLS1_tE7`/`tE5` the 1-cells G4 passes to `sinkBottomPast`).
   So `Word.transport F (xcLS1_HWZ d)` is, definitionally, the left-nested `compNat` of the six letters' transports (and likewise `Word.eraseNat`).
3. **Sink forms**: `xcLS1_tSinkD1/D2/D3` — `xcLS1_tSinkBr` under one/two/three idle atom strands (`tensorLeftComp` then `tlIso`): the hole-word's
   `s.hom F ≫ ε_s` at a station with the hole at depth 1/2/3 against `𝟙 P₁ ⊗ (… ⊗ ((F ⊗ U_R) ⊙ L_R))` (depth 0 is `xcLS1_tSinkBr` itself,
   depth 2 is `xcLS1_tSinkS`'s shape); typecheck against a concrete station by `rfl` on `Obj.hom`/`Obj.eraseHom`.
4. **Bookkeeping cells as `rebr`s** (the missing twins of Jump's `*_eq_rebr`): `xcLS1_t_assocNatL/R_eq_rebr`, `xcLS1_t_assocInvNatL/M/R_eq_rebr`,
   `xcLS1_t_braidNatL_eq_rebr`, `xcLS1_t_interchange_eq_rebr` — each `(rebr_eq_cell (Cell.…) h).symm`, the eval shape of the generator
   (`Cell.eval`), so that a bracketing bridge made of these folds into one `rebr` by `rebr_trans`/`rebr_compL/compR`. (Already in the library:
   Jump's `tensorLeftComp_eq_rebr`, `tensorRightComp_eq_rebr`, `assocNat_id_id_eq_rebr`, `braidNat_id_eq_rebr`, `associator_eq_rebr`,
   `leftUnitor_eq_rebr`, `rightUnitor_eq_rebr`, `mapId_eq_rebr`, `pentagonator_eq_rebr`, `assocUnit_eq_rebr`, `assocCounit_eq_rebr`; the
   `whiskerRId` twin is `Cattrace.BraidedMonoidalBicategory.mapIdR_eq_rebr` (…Closed.HandRead.Support.AGeneric).)
5. Also recorded: `Word.transport f (Word.comp g h) = compNat (transport f g) (transport f h)` (`xcLS1_t_transport_comp`); `(compNat n₁ n₂).symm =
   squarePaste n₁.symm n₂.symm` is the library's `compNat_symm_eq_squarePaste`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

set_option maxHeartbeats 4000000 in
/-- The six carry steps, each `whiskerLeftIso^k ((α_).symm ≪≫ whiskerRightIso b _ ≪≫ α_)` at its depth, are the staircase of the bricks
(`squarePaste`, right-nested) whiskered into the word (`xcLS1_tSegOf₃₉`'s shape). Pure coherence. -/
theorem xcLS1_t_stair {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 a₀ a₁ a₂ a₃ a₄ a₅ a₆ z₀ z₁ z₂ z₃ z₄ z₅ z₆ ω : B} (c1 : p0 ⟶ p1) (c2 : p1 ⟶ p2) (c3 : p2 ⟶ p3) (c4 : p3 ⟶ p4) (c5 : p4 ⟶ p5) (c6 : p5 ⟶ p6) (c7 : p6 ⟶ p7) (c8 : p7 ⟶ p8) (c9 : p8 ⟶ p9) (c10 : p9 ⟶ p10) (c11 : p10 ⟶ a₀) (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) (f₆ : a₅ ⟶ a₆) (C₀ : a₀ ⟶ z₀) (C₁ : a₁ ⟶ z₁) (C₂ : a₂ ⟶ z₂) (C₃ : a₃ ⟶ z₃) (C₄ : a₄ ⟶ z₄) (C₅ : a₅ ⟶ z₅) (C₆ : a₆ ⟶ z₆) (f₁' : z₀ ⟶ z₁) (f₂' : z₁ ⟶ z₂) (f₃' : z₂ ⟶ z₃) (f₄' : z₃ ⟶ z₄) (f₅' : z₄ ⟶ z₅) (f₆' : z₅ ⟶ z₆) (R : z₆ ⟶ ω) (b₁ : f₁ ≫ C₁ ≅ C₀ ≫ f₁') (b₂ : f₂ ≫ C₂ ≅ C₁ ≫ f₂') (b₃ : f₃ ≫ C₃ ≅ C₂ ≫ f₃') (b₄ : f₄ ≫ C₄ ≅ C₃ ≫ f₄') (b₅ : f₅ ≫ C₅ ≅ C₄ ≫ f₅') (b₆ : f₆ ≫ C₆ ≅ C₅ ≫ f₆') :
    (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (whiskerLeftIso c11 (whiskerLeftIso f₁ (whiskerLeftIso f₂ (whiskerLeftIso f₃ (whiskerLeftIso f₄ (whiskerLeftIso f₅ ((α_ _ _ _).symm ≪≫ (whiskerRightIso b₆ R ≪≫ α_ _ _ _))))))))))))))))) ≪≫ (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (whiskerLeftIso c11 (whiskerLeftIso f₁ (whiskerLeftIso f₂ (whiskerLeftIso f₃ (whiskerLeftIso f₄ ((α_ _ _ _).symm ≪≫ (whiskerRightIso b₅ (f₆' ≫ R) ≪≫ α_ _ _ _)))))))))))))))) ≪≫ (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (whiskerLeftIso c11 (whiskerLeftIso f₁ (whiskerLeftIso f₂ (whiskerLeftIso f₃ ((α_ _ _ _).symm ≪≫ (whiskerRightIso b₄ (f₅' ≫ (f₆' ≫ R)) ≪≫ α_ _ _ _))))))))))))))) ≪≫ (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (whiskerLeftIso c11 (whiskerLeftIso f₁ (whiskerLeftIso f₂ ((α_ _ _ _).symm ≪≫ (whiskerRightIso b₃ (f₄' ≫ (f₅' ≫ (f₆' ≫ R))) ≪≫ α_ _ _ _)))))))))))))) ≪≫ (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (whiskerLeftIso c11 (whiskerLeftIso f₁ ((α_ _ _ _).symm ≪≫ (whiskerRightIso b₂ (f₃' ≫ (f₄' ≫ (f₅' ≫ (f₆' ≫ R)))) ≪≫ α_ _ _ _))))))))))))) ≪≫ whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (whiskerLeftIso c11 ((α_ _ _ _).symm ≪≫ (whiskerRightIso b₁ (f₂' ≫ (f₃' ≫ (f₄' ≫ (f₅' ≫ (f₆' ≫ R))))) ≪≫ α_ _ _ _))))))))))))))))) =
    whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (whiskerLeftIso c11 ((xcLS1_tReg₆ f₁ f₂ f₃ f₄ f₅ f₆ (C₆ ≫ R) ≪≫ (α_ _ _ _).symm) ≪≫ whiskerRightIso (squarePaste b₁ (squarePaste b₂ (squarePaste b₃ (squarePaste b₄ (squarePaste b₅ b₆))))) R ≪≫ (xcLS1_tReg₇ C₀ f₁' f₂' f₃' f₄' f₅' f₆' R).symm))))))))))) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, xcLS1_tReg₇, xcLS1_tReg₆, xcLS1_tReg₅, xcLS1_tReg₄, xcLS1_tReg₃, xcLS1_tReg₂, squarePaste_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc]
  bicategory


end Generic

section Transport

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The transport along a composite word is the pasting of the transports (by definition). -/
theorem xcLS1_t_transport_comp {X X' : B} (f : X ⟶ X') {s t r : Obj (Option B)} (g : Word s t) (h : Word t r) :
    Word.transport f (Word.comp g h) = compNat (Word.transport f g) (Word.transport f h) := rfl

/-- `a_{(u, U, U)}` with its unit constraint is the bookkeeping cell `Cell.assocNatL`. -/
theorem xcLS1_t_assocNatL_eq_rebr {s s' : Obj B} (u : Word s s') (t r : Obj B)
    (h : ((Word.whiskerR (Word.whiskerR u t) r).comp (Word.assoc s' t r)).braids = ((Word.assoc s t r).comp (Word.whiskerR u (t.tensor r))).braids) :
    assocNat u.eval (𝟙 t.eval) (𝟙 r.eval) ≪≫ whiskerLeftIso (assoc _ _ _) (tensorIsoR u.eval ((tensorFun B).mapId (t.eval, r.eval))) =
      rebr ((Word.whiskerR (Word.whiskerR u t) r).comp (Word.assoc s' t r)) ((Word.assoc s t r).comp (Word.whiskerR u (t.tensor r))) h :=
  (rebr_eq_cell (Cell.assocNatL u t r) h).symm

/-- `a_{(U, U, w)}` with its unit constraint is the bookkeeping cell `Cell.assocNatR`. -/
theorem xcLS1_t_assocNatR_eq_rebr (s t : Obj B) {r r' : Obj B} (w : Word r r')
    (h : ((Word.whiskerL (s.tensor t) w).comp (Word.assoc s t r')).braids = ((Word.assoc s t r).comp (Word.whiskerL s (Word.whiskerL t w))).braids) :
    whiskerRightIso (tensorIsoL ((tensorFun B).mapId (s.eval, t.eval)).symm w.eval) (assoc _ _ _) ≪≫ assocNat (𝟙 s.eval) (𝟙 t.eval) w.eval =
      rebr ((Word.whiskerL (s.tensor t) w).comp (Word.assoc s t r')) ((Word.assoc s t r).comp (Word.whiskerL s (Word.whiskerL t w))) h :=
  (rebr_eq_cell (Cell.assocNatR s t w) h).symm

/-- `a•_{(u, U, U)}` with its unit constraint is the bookkeeping cell `Cell.assocInvNatL`. -/
theorem xcLS1_t_assocInvNatL_eq_rebr {s s' : Obj B} (u : Word s s') (t r : Obj B)
    (h : ((Word.whiskerR u (t.tensor r)).comp (Word.assocInv s' t r)).braids = ((Word.assocInv s t r).comp (Word.whiskerR (Word.whiskerR u t) r)).braids) :
    whiskerRightIso (tensorIsoR u.eval ((tensorFun B).mapId (t.eval, r.eval)).symm) (assocInv _ _ _) ≪≫ assocInvNat u.eval (𝟙 t.eval) (𝟙 r.eval) =
      rebr ((Word.whiskerR u (t.tensor r)).comp (Word.assocInv s' t r)) ((Word.assocInv s t r).comp (Word.whiskerR (Word.whiskerR u t) r)) h :=
  (rebr_eq_cell (Cell.assocInvNatL u t r) h).symm

/-- `a•_{(U, v, U)}` is the bookkeeping cell `Cell.assocInvNatM`. -/
theorem xcLS1_t_assocInvNatM_eq_rebr (s : Obj B) {t t' : Obj B} (v : Word t t') (r : Obj B)
    (h : ((Word.whiskerL s (Word.whiskerR v r)).comp (Word.assocInv s t' r)).braids = ((Word.assocInv s t r).comp (Word.whiskerR (Word.whiskerL s v) r)).braids) :
    assocInvNat (𝟙 s.eval) v.eval (𝟙 r.eval) =
      rebr ((Word.whiskerL s (Word.whiskerR v r)).comp (Word.assocInv s t' r)) ((Word.assocInv s t r).comp (Word.whiskerR (Word.whiskerL s v) r)) h :=
  (rebr_eq_cell (Cell.assocInvNatM s v r) h).symm

/-- `a•_{(U, U, w)}` with its unit constraint is the bookkeeping cell `Cell.assocInvNatR`. -/
theorem xcLS1_t_assocInvNatR_eq_rebr (s t : Obj B) {r r' : Obj B} (w : Word r r')
    (h : ((Word.whiskerL s (Word.whiskerL t w)).comp (Word.assocInv s t r')).braids = ((Word.assocInv s t r).comp (Word.whiskerL (s.tensor t) w)).braids) :
    assocInvNat (𝟙 s.eval) (𝟙 t.eval) w.eval ≪≫ whiskerLeftIso (assocInv _ _ _) (tensorIsoL ((tensorFun B).mapId (s.eval, t.eval)) w.eval) =
      rebr ((Word.whiskerL s (Word.whiskerL t w)).comp (Word.assocInv s t r')) ((Word.assocInv s t r).comp (Word.whiskerL (s.tensor t) w)) h :=
  (rebr_eq_cell (Cell.assocInvNatR s t w) h).symm

/-- `b_{(u, U)}` at a braiding-free `u` is the bookkeeping cell `Cell.braidNatL`. -/
theorem xcLS1_t_braidNatL_eq_rebr {s s' : Obj B} (u : Word s s') (hu : u.braids = []) (t : Obj B)
    (h : ((Word.whiskerR u t).comp (Word.braid s' t)).braids = ((Word.braid s t).comp (Word.whiskerL t u)).braids) :
    braidNat u.eval (𝟙 t.eval) = rebr ((Word.whiskerR u t).comp (Word.braid s' t)) ((Word.braid s t).comp (Word.whiskerL t u)) h :=
  (rebr_eq_cell (Cell.braidNatL u hu t) h).symm

/-- The interchanger of a block with a braiding-free block is the bookkeeping cell `Cell.interchange`. -/
theorem xcLS1_t_interchange_eq_rebr {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (hb : u.braids = [] ∨ v.braids = [])
    (h : ((Word.whiskerR u t).comp (Word.whiskerL s' v)).braids = ((Word.whiskerL s v).comp (Word.whiskerR u t')).braids) :
    (blockInterchange u.eval v.eval).symm = rebr ((Word.whiskerR u t).comp (Word.whiskerL s' v)) ((Word.whiskerL s v).comp (Word.whiskerR u t')) h :=
  (rebr_eq_cell (Cell.interchange u v hb) h).symm

end Transport

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### The sink forms under idle strands -/

/-- `xcLS1_tSinkBr` under one idle atom strand `P`: `(U_P ⊗ (F ⊗ e)) ⊙ (U_P ⊗ ((U_I ⊗ e) ⊙ L_R)) ≅ U_P ⊗ ((F ⊗ U_R) ⊙ L_R)`. -/
def xcLS1_tSinkD1 (P : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R : B} (e : R ⟶ R) (ι : e ≅ 𝟙 R) :
    (𝟙 P ⊗ₘ (F ⊗ₘ e)) ≫ (𝟙 P ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit R)) ≅ 𝟙 P ⊗ₘ ((F ⊗ₘ 𝟙 R) ≫ lunit R) :=
  tensorLeftComp P _ _ ≪≫ tlIso P (xcLS1_tSinkBr F e ι)

/-- `xcLS1_tSinkBr` under two idle atom strands (`xcLS1_tSinkS`'s shape). -/
def xcLS1_tSinkD2 (P₁ P₂ : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R : B} (e : R ⟶ R) (ι : e ≅ 𝟙 R) :
    (𝟙 P₁ ⊗ₘ (𝟙 P₂ ⊗ₘ (F ⊗ₘ e))) ≫ (𝟙 P₁ ⊗ₘ (𝟙 P₂ ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit R))) ≅
      𝟙 P₁ ⊗ₘ (𝟙 P₂ ⊗ₘ ((F ⊗ₘ 𝟙 R) ≫ lunit R)) :=
  tensorLeftComp P₁ _ _ ≪≫ tlIso P₁ (xcLS1_tSinkD1 P₂ F e ι)

/-- `xcLS1_tSinkBr` under three idle atom strands. -/
def xcLS1_tSinkD3 (P₁ P₂ P₃ : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R : B} (e : R ⟶ R) (ι : e ≅ 𝟙 R) :
    (𝟙 P₁ ⊗ₘ (𝟙 P₂ ⊗ₘ (𝟙 P₃ ⊗ₘ (F ⊗ₘ e)))) ≫ (𝟙 P₁ ⊗ₘ (𝟙 P₂ ⊗ₘ (𝟙 P₃ ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit R)))) ≅
      𝟙 P₁ ⊗ₘ (𝟙 P₂ ⊗ₘ (𝟙 P₃ ⊗ₘ ((F ⊗ₘ 𝟙 R) ≫ lunit R))) :=
  tensorLeftComp P₁ _ _ ≪≫ tlIso P₁ (xcLS1_tSinkD2 P₂ P₃ F e ι)

/-! ### The letters of the station and of G4's words -/

/-- Letter 1 (`s2^Z`) of the hole-word station `xcLS1_HWZ` (the hole `u` = the pair). -/
abbrev xcLS1_tL1 (d : TwoDualizableData A) :=
((((((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv
    (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) ((Obj.atom
    (some d.dual)).tensor (Obj.atom (some A))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A)))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom
    (some A)))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A))
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR (Word.assocInv (Obj.atom none) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))) (Obj.atom (some
    A))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerR (Word.braid ((Obj.atom none).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))) (Obj.atom (some A)))
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) ((Obj.atom none).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom
    (some d.dual)).tensor (Obj.atom (some A))))))))))

/-- Letter 2 (`s3^Z`) of the hole-word station `xcLS1_HWZ` (the hole `u` = the pair). -/
abbrev xcLS1_tL2 (d : TwoDualizableData A) :=
(((((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom none) (Obj.atom (some
    A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) ((Obj.atom none).tensor (Obj.atom (some A))) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL (Obj.atom (some A))
    (Word.assocInv (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom none).tensor (Obj.atom (some A)))) ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR
    (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom none).tensor (Obj.atom (some A)))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid ((Obj.atom
    (some d.dual)).tensor (Obj.atom (some A))) ((Obj.atom none).tensor (Obj.atom (some A)))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp ((((Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.assoc (Obj.atom none) (Obj.atom
    (some A)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A)))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom none) (Word.assoc (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor (Obj.atom
    (some A))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp (Word.whiskerL
    (Obj.atom (some A)) (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom
    (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))))

/-- Letter 3 (`s4^Z`) of the hole-word station `xcLS1_HWZ` (the hole `u` = the pair). -/
abbrev xcLS1_tL3 (d : TwoDualizableData A) :=
((((((((((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assocInv (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual))
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual)))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))).comp
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some d.dual))))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))).comp (Word.whiskerL
    (Obj.atom (some A)) (Word.assocInv (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some d.dual)))))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) (Obj.atom (some
    d.dual)) (Obj.atom (some d.dual)))))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor (Obj.atom (some
    d.dual))) (Obj.atom (some d.dual))))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR
    (Word.whiskerL (Obj.atom none) (Word.assocInv (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))
    (Obj.atom (some d.dual)))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.assocInv
    (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))) (Obj.atom (some
    d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerR (Word.braid ((Obj.atom
    none).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))) (Obj.atom (some d.dual)))
    ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))).comp (((((Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) ((Obj.atom
    none).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))) ((Obj.atom (some
    d.dual)).tensor (Obj.atom (some A))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom none)
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))) ((Obj.atom (some d.dual)).tensor
    (Obj.atom (some A))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom none) (Word.assoc
    (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.assoc (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))).comp
    (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))))

/-- Letter 4 (`s5`) of the hole-word station `xcLS1_HWZ` (the hole `u` = the pair). -/
abbrev xcLS1_tL4 (d : TwoDualizableData A) :=
(Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.braid (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some
    A)))))))))).comp (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some
    A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (some
    d.dual)))))))))

/-- Letter 5 (`s6^Z`) of the hole-word station `xcLS1_HWZ` (the hole `u` = the pair). -/
abbrev xcLS1_tL5 (d : TwoDualizableData A) :=
(((((Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL
    (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) ((Obj.atom none).tensor (Obj.atom (some A))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.assocInv (Obj.atom (some A)) ((Obj.atom
    (some d.dual)).tensor ((Obj.atom none).tensor (Obj.atom (some A)))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual))
    ((Obj.atom none).tensor (Obj.atom (some A)))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some
    A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerR (Word.braid ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))) ((Obj.atom none).tensor
    (Obj.atom (some A)))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom
    (some d.dual)))))))).comp ((((Word.whiskerR (Word.assoc (Obj.atom none) (Obj.atom (some A)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))).comp
    (Word.assoc (Obj.atom none) ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))) ((Obj.atom (some d.dual)).tensor ((Obj.atom
    (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.assoc
    (Obj.atom (some A)) ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some
    d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A))
    (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))))

/-- Letter 6 (`s7`) of the hole-word station `xcLS1_HWZ` (the hole `u` = the pair). -/
abbrev xcLS1_tL6 (d : TwoDualizableData A) :=
(((((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (some d.dual))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL
    (Obj.atom (some d.dual)) (Word.assocInv (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))) (Obj.atom (some d.dual))))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assocInv
    (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))) (Obj.atom (some d.dual)))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))) (Obj.atom (some d.dual)))))))).comp
    (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerR
    (Word.braid ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))) (Obj.atom (some d.dual)))))))).comp
    ((((Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.whiskerR (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))) (Obj.atom (some
    d.dual))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.assoc (Obj.atom (some d.dual)) ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))) (Obj.atom (some
    d.dual)))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (some A)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))) (Obj.atom (some
    d.dual))))))))).comp (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some
    d.dual)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (some
    d.dual))))))))))

/-- Letter 1 (`s2^Z`) of G4's word 39 (factor 12), as a word (`xcLS1_tW39`'s factor). -/
abbrev xcLS1_tG1 (d : TwoDualizableData A) :=
(Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL
    (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))
    (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom
    A))))))) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor
    ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.assocInv ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))
    (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.whiskerR (Word.braid ((Obj.atom A).tensor ((Obj.atom d.dual).tensor
    ((Obj.atom A).tensor (Obj.atom d.dual)))) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.comp (Word.assoc
    (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor
    (Obj.atom A)))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))
    ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) ((Obj.atom
    A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A)
    (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))))))

/-- Letter 2 (`s3^Z`) of G4's word 39 (factor 13), as a word (`xcLS1_tW39`'s factor). -/
abbrev xcLS1_tG2 (d : TwoDualizableData A) :=
(Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL
    (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))
    (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom
    A)))))))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))).tensor ((Obj.atom d.dual).tensor
    ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))) (Word.assocInv ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor
    ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.whiskerR
    (Word.braid ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))) ((Obj.atom d.dual).tensor ((Obj.atom
    d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.comp (Word.assoc ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom
    d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.comp (Word.assoc (Obj.atom
    A) ((Obj.atom d.dual).tensor (Obj.atom A)) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom
    d.dual).tensor (Obj.atom A)))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom
    A)).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL
    (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom
    A)))))))))))))

/-- Letter 3 (`s4^Z`) of G4's word 39 (factor 14), as a word (`xcLS1_tW39`'s factor). -/
abbrev xcLS1_tG3 (d : TwoDualizableData A) :=
(Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.comp
    (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom
    d.dual).tensor (Obj.atom A))))) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor
    (Obj.atom A)))))) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor ((Obj.atom
    d.dual).tensor (Obj.atom A)))))) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))
    ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom
    d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.assocInv ((Obj.atom
    A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))) (Obj.atom d.dual) ((Obj.atom
    d.dual).tensor (Obj.atom A)))) (Word.whiskerR (Word.braid ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor
    ((Obj.atom A).tensor (Obj.atom d.dual)))))) (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom d.dual) ((Obj.atom
    A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))) ((Obj.atom d.dual).tensor
    (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor
    ((Obj.atom A).tensor (Obj.atom d.dual))))) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual)
    ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.whiskerL (Obj.atom
    d.dual) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))
    (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))
    (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)))))))))))))))

/-- Letter 4 (`s5`) of G4's word 39 (factor 15), as a word (`xcLS1_tW39`'s factor). -/
abbrev xcLS1_tG4 (d : TwoDualizableData A) :=
(Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A)
    (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.assoc
    (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))))))))

/-- Letter 5 (`s6^Z`) of G4's word 39 (factor 16), as a word (`xcLS1_tW39`'s factor). -/
abbrev xcLS1_tG5 (d : TwoDualizableData A) :=
(Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv
    (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))))
    (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom
    A).tensor (Obj.atom d.dual))))))))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))).tensor
    ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))))) (Word.assocInv ((Obj.atom A).tensor
    (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor
    ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom
    d.dual).tensor (Obj.atom A)))) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))))
    (Word.comp (Word.assoc ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor
    ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor
    (Obj.atom A)) (((Obj.atom A).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor
    (Obj.atom d.dual))))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom A).tensor (Obj.atom d.dual)).tensor
    ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.whiskerL (Obj.atom d.dual)
    (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom
    A).tensor (Obj.atom d.dual)))))))))))))

/-- Letter 6 (`s7`) of G4's word 39 (factor 17), as a word (`xcLS1_tW39`'s factor). -/
abbrev xcLS1_tG6 (d : TwoDualizableData A) :=
Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp
    (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom
    d.dual)))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor (Obj.atom d.dual)))) (Word.assocInv ((Obj.atom
    d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom d.dual))) (Word.whiskerR (Word.braid ((Obj.atom d.dual).tensor (Obj.atom A))
    ((Obj.atom d.dual).tensor (Obj.atom A))) (Obj.atom d.dual))) (Word.comp (Word.assoc ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor
    (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor (Obj.atom d.dual)))
    (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))))))))))

/-- Fired letter 1 (`s2`) of G4's word 45 (factor 13), as a word (`xcLS1_tW45`'s factor). -/
abbrev xcLS1_tF1 (d : TwoDualizableData A) :=
(Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor
    ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.assocInv ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A) ((Obj.atom
    d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom
    d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom
    d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor
    ((Obj.atom d.dual).tensor (Obj.atom A)))))))))

/-- Fired letter 2 (`s3`) of G4's word 45 (factor 14), as a word (`xcLS1_tW45`'s factor). -/
abbrev xcLS1_tF2 (d : TwoDualizableData A) :=
(Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor
    ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.assocInv ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom A) ((Obj.atom
    d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.whiskerR (Word.braid ((Obj.atom d.dual).tensor (Obj.atom A))
    (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom
    d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.whiskerL (Obj.atom A)
    (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))

/-- Fired letter 3 (`s4`) of G4's word 45 (factor 15), as a word (`xcLS1_tW45`'s factor). -/
abbrev xcLS1_tF3 (d : TwoDualizableData A) :=
(Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv
    (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor
    (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom
    A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.assocInv ((Obj.atom A).tensor ((Obj.atom
    d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.whiskerR (Word.braid ((Obj.atom
    A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.comp
    (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom
    A))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom
    d.dual).tensor (Obj.atom A))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom
    d.dual).tensor (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)))))))))))

/-- Fired letter 4 (`s5`) of G4's word 45 (factor 16), as a word (`xcLS1_tW45`'s factor). -/
abbrev xcLS1_tF4 (d : TwoDualizableData A) :=
(Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp
    (Word.braid (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))))))

/-- Fired letter 5 (`s6`) of G4's word 45 (factor 17), as a word (`xcLS1_tW45`'s factor). -/
abbrev xcLS1_tF5 (d : TwoDualizableData A) :=
(Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom
    d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.assocInv ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A) ((Obj.atom d.dual).tensor
    ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom
    d.dual)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.comp
    (Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom
    A).tensor (Obj.atom d.dual)))))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor
    ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))))))

/-- Fired letter 6 (`s7`) of G4's word 45 (factor 18), as a word (`xcLS1_tW45`'s factor). -/
abbrev xcLS1_tF6 (d : TwoDualizableData A) :=
Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom
    d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A)
    (((Obj.atom d.dual).tensor (Obj.atom A)).tensor (Obj.atom d.dual)))) (Word.assocInv ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor
    (Obj.atom A)) (Obj.atom d.dual))) (Word.whiskerR (Word.braid ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom A))) (Obj.atom
    d.dual))) (Word.comp (Word.assoc ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc
    (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor (Obj.atom d.dual))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom
    A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))))))))


/-- The last letter `s7` of the carried segment, as G4 writes it in `g1eBCarry39Step40` (`sinkBottomPast d.coevDual` of it). -/
abbrev xcLS1_tE7 (d : TwoDualizableData A) := (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual))) ≫ (assocInv d.dual A ((d.dual ⊗ A) ⊗ d.dual))) ≫ (assocInv (d.dual ⊗ A) (d.dual ⊗ A) d.dual)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (d.dual ⊗ A) (d.dual ⊗ A) d.dual) ≫ ((assoc d.dual A ((d.dual ⊗ A) ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))))))))

/-- The letter `s5`, as G4 writes it in `g1eBCarry39Step42`. -/
abbrev xcLS1_tE5 (d : TwoDualizableData A) := (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))


/-- The station is the left-nested composite of its six letters. -/
theorem xcLS1_tHWZ_eq (d : TwoDualizableData A) :
    xcLS1_HWZ d = (((((xcLS1_tL1 d).comp (xcLS1_tL2 d)).comp (xcLS1_tL3 d)).comp (xcLS1_tL4 d)).comp (xcLS1_tL5 d)).comp (xcLS1_tL6 d) := rfl

/-- G4's segment word is the right-nested composite of its six letters. -/
theorem xcLS1_tW39_eq (d : TwoDualizableData A) :
    xcLS1_tW39 d = Word.comp (xcLS1_tG1 d) (Word.comp (xcLS1_tG2 d) (Word.comp (xcLS1_tG3 d) (Word.comp (xcLS1_tG4 d) (Word.comp (xcLS1_tG5 d) (xcLS1_tG6 d))))) := rfl

theorem xcLS1_tW45_eq (d : TwoDualizableData A) :
    xcLS1_tW45 d = Word.comp (xcLS1_tF1 d) (Word.comp (xcLS1_tF2 d) (Word.comp (xcLS1_tF3 d) (Word.comp (xcLS1_tF4 d) (Word.comp (xcLS1_tF5 d) (xcLS1_tF6 d))))) := rfl

/-- G4's sixth factor is `s7`: `𝟙 A ⊗ (𝟙 A* ⊗ xcLS1_tE7 d)`. -/
theorem xcLS1_tG6_eval (d : TwoDualizableData A) : (xcLS1_tG6 d).eval = 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ xcLS1_tE7 d) := rfl

/-- G4's fourth factor is `s5`: `𝟙 A ⊗ (𝟙 A* ⊗ (𝟙 A ⊗ (𝟙 A* ⊗ xcLS1_tE5 d)))`. -/
theorem xcLS1_tG4_eval (d : TwoDualizableData A) : (xcLS1_tG4 d).eval = 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ xcLS1_tE5 d))) := rfl


/-! ### The staircase of G4's bricks and the reduction of (T) to the segment -/

/-- The staircase of G4's six bricks on the segment (`squarePaste`, right-nested: the sink carried back across `s7`, …, `s2^Z`). -/
def xcLS1_tStair (d : TwoDualizableData A) (M N P : A ⟶ A) : xcLS1_tSeg39 d ≅ xcLS1_tSeg45 d :=
  squarePaste (tlComp₂₂ A (tlComp₂₂ d.dual (g1eBSinkZAcross1 d M N P)))
    (squarePaste (tlComp₂₂ A (g1eBSinkWAcross1 d M N P))
      (squarePaste (tlComp₂₂ A (g1eBSinkZAcross2 d M N P))
        (squarePaste (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (xcLS1_tE5 d))))
          (squarePaste (g1eBSinkWAcross4 d M N P) (sinkBottomPast d.coevDual (xcLS1_tE7 d))))))

set_option maxHeartbeats 4000000 in
/-- G4's six carry steps are the staircase of their bricks whiskered into the word. -/
theorem xcLS1_t_lhs_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBCarry39Step40 d M N P ≪≫ g1eBCarry39Step41 d M N P ≪≫ g1eBCarry39Step42 d M N P ≪≫ g1eBCarry39Step43 d M N P ≪≫
        g1eBCarry39Step44 d M N P ≪≫ g1eBCarry39Step45 d M N P =
      xcLS1_tSegOf₃₉ d M N P (xcLS1_tStair d M N P) := by
  unfold g1eBCarry39Step40 g1eBCarry39Step41 g1eBCarry39Step42 g1eBCarry39Step43 g1eBCarry39Step44 g1eBCarry39Step45
    xcLS1_tSegOf₃₉ xcLS1_tStair
  exact xcLS1_t_stair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


end

end TwoDualizableData

end Cattrace
