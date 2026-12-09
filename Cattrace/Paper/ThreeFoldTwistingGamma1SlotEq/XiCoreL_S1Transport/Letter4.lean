import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter6
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Lift

/-! # `XiCoreL_S1Transport.Letter4`: helpers of letter 4 (`s5`, hole-free at depth 2) of the transport (T)

G3 worker a450e, 2026-10-27 09:25Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter4`; no `sorry`; prefix `xcLS1_t`.
Letter 4 (`Letter4_stmt.xcLS1_tLet4`) is HoleFree's shape under the two idle strands `A A*`: `tlComp₂₂ A (tlComp₂₂ A* (sinkBottomPast F E5))`. Its proof
is the depth-0 core `xcLS1_t_holeFree_sq F (xcLS1_tE5 d) ι3 ι4` lifted twice through an idle strand (a3502's generic lift lemma, `…S1Transport.Lift`),
then the pieces below:

* the G4-shaped hole-word `xcLS1_tL4g = A ◁ A* ◁ u ◁ xcLS1_tE5w` (`xcLS1_tE5w` the lift of G4's fired `s5` on the six strands after the pair, the inner
  word `xcLS1_tF4i` of `xcLS1_tF4`), its transport and unit removal in HoleFree's form under `whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 A*) ·)`
  (`xcLS1_tL4g_transport`, `xcLS1_tL4g_eraseNat`; by `rfl` and `Word.transport_id`);
* the braid facts of the station letter `xcLS1_tL4` against `xcLS1_tL4g` (pair filling, unit filling, erased) for the reshaping
  `xcLS1_t_squarePaste_rebr`;
* `xcLS1_t_tlComp₂₂_rebr` — `tlComp₂₂ P` of a bookkeeping `rebr` between composites is the `rebr` of the whiskered composites (`Cell.whiskerLComp`
  twice, `rebr_whiskerL`);
* `xcLS1_tL4_kappa` — the letter's first `rebr` followed by the reshaping `rebr` carried to the ten strands (`rebr_subst`) is
  `tlComp₂₂ A (tlComp₂₂ A* (slotKappaInv A A* E5))`;
* the sink forms of stations 3 and 4 are `xcLS1_tSinkD2 A A*` at the unit constraints `xcLS1_tι3`, `xcLS1_tι4` (by `rfl`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `tlComp₂₂ P` of a bookkeeping cell between two composites is the bookkeeping cell of the whiskered composites: the two tensorators
are `Cell.whiskerLComp` (`tensorLeftComp_eq_rebr`), the middle is `rebr_whiskerL`. -/
theorem xcLS1_t_tlComp₂₂_rebr (p : Obj B) {s t r s' : Obj B} (f : Word s t) (g : Word t r) (f' : Word s s') (g' : Word s' r)
    (h : (f.comp g).braids = (f'.comp g').braids)
    (h' : ((Word.whiskerL p f).comp (Word.whiskerL p g)).braids = ((Word.whiskerL p f').comp (Word.whiskerL p g')).braids) :
    tlComp₂₂ p.eval (rebr (f.comp g) (f'.comp g') h) =
      rebr ((Word.whiskerL p f).comp (Word.whiskerL p g)) ((Word.whiskerL p f').comp (Word.whiskerL p g')) h' := by
  have h₁ : ((Word.whiskerL p f).comp (Word.whiskerL p g)).braids = (Word.whiskerL p (f.comp g)).braids := by
    simp only [Word.braids, Word.braidsAux]
  have h₂ : ((Word.whiskerL p f').comp (Word.whiskerL p g')).braids = (Word.whiskerL p (f'.comp g')).braids := by
    simp only [Word.braids, Word.braidsAux]
  have h₃ : (Word.whiskerL p (f.comp g)).braids = (Word.whiskerL p (f'.comp g')).braids := by
    simp only [Word.braids, Word.braidsAux] at h' ⊢
    exact h'
  have e₁ := tensorLeftComp_eq_rebr p f g h₁
  have e₂ := tensorLeftComp_eq_rebr p f' g' h₂
  have e₃ : tlWhisk p.eval (rebr (f.comp g) (f'.comp g') h) =
      rebr (Word.whiskerL p (f.comp g)) (Word.whiskerL p (f'.comp g')) h₃ :=
    (rebr_whiskerL p (f.comp g) (f'.comp g') h h₃).symm
  unfold tlComp₂₂
  erw [e₁, e₂, e₃, rebr_symm, rebr_trans, rebr_trans]

variable {A : B}

noncomputable section

/-- G4's fired `s5` on the six strands after the pair, as a word over `B` (`xcLS1_tF4 = A ◁ A* ◁ xcLS1_tF4i`; eval `xcLS1_tE5`). -/
abbrev xcLS1_tF4i (d : TwoDualizableData A) :=
  Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A)
    (Word.comp (Word.braid (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))))

theorem xcLS1_tF4i_eval (d : TwoDualizableData A) : (xcLS1_tF4i d).eval = xcLS1_tE5 d := rfl
theorem xcLS1_tF4_eq (d : TwoDualizableData A) : xcLS1_tF4 d = Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (xcLS1_tF4i d)) := rfl

/-- `xcLS1_tF4i` as a hole-free word over `Option B`. -/
abbrev xcLS1_tE5w (d : TwoDualizableData A) :=
  Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A))
    (Word.comp (Word.braid (Obj.atom (some d.dual)) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))
      (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (some d.dual))))))

/-- The G4-shaped hole-word for letter 4: the hole whiskered on the left of the fired letter, under the idle `A A*`. -/
abbrev xcLS1_tL4g (d : TwoDualizableData A) :=
  Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom none) (xcLS1_tE5w d)))

theorem xcLS1_tL4g_proper (d : TwoDualizableData A) : (xcLS1_tL4g d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_tL4g_holes (d : TwoDualizableData A) : (xcLS1_tL4g d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- The idle 1-cells of the six strands after the pair at stations 3 and 4 (`Obj.hom`, typed at the explicit objects of `xcLS1_tE5`). -/
abbrev xcLS1_te3 (d : TwoDualizableData A) :
    A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ⟶ A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) :=
  Obj.hom (𝟙 (A ⊗ d.dual)) (xcLS1_tRh3 d)
abbrev xcLS1_te4 (d : TwoDualizableData A) :
    A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⟶ A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) :=
  Obj.hom (𝟙 (A ⊗ d.dual)) (xcLS1_tRh4 d)

/-- The unit constraints of the six idle strands after the pair at stations 3 and 4. -/
abbrev xcLS1_tι3 (d : TwoDualizableData A) : xcLS1_te3 d ≅ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) :=
  Obj.homIdIso (A ⊗ d.dual) (xcLS1_tRh3 d)
abbrev xcLS1_tι4 (d : TwoDualizableData A) : xcLS1_te4 d ≅ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) :=
  Obj.homIdIso (A ⊗ d.dual) (xcLS1_tRh4 d)

/-- The sink forms at the depth-0 core of letter 4 (HoleFree's `xcLS1_tSinkBr` at stations 4 and 3). -/
abbrev xcLS1_tσ4₀ (d : TwoDualizableData A) := xcLS1_tSinkBr d.coevDual (xcLS1_te4 d) (xcLS1_tι4 d)
abbrev xcLS1_tσ3₀ (d : TwoDualizableData A) := xcLS1_tSinkBr d.coevDual (xcLS1_te3 d) (xcLS1_tι3 d)

/-- HoleFree's transport square at `s5`: the sink's whisker of the unit swap. -/
abbrev xcLS1_tE5tr (d : TwoDualizableData A) := whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_tι3 d) (xcLS1_tι4 d) (xcLS1_tE5 d))

/-- HoleFree's erase square at `s5`: `L_X`'s naturality and the idle unit swap under `U_I ⊗ −` (typed explicitly). -/
abbrev xcLS1_tE5er (d : TwoDualizableData A) :
    ((𝟙 (unitObj B) ⊗ₘ xcLS1_te3 d) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ xcLS1_tE5 d ≅
      (𝟙 (unitObj B) ⊗ₘ xcLS1_tE5 d) ≫ ((𝟙 (unitObj B) ⊗ₘ xcLS1_te4 d) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tE5 d)).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso (xcLS1_tι3 d) (xcLS1_tι4 d) (xcLS1_tE5 d))) _ ≪≫ α_ _ _ _

/-- The transport of the G4-shaped letter 4 along the sink: under the idle `A A*`, the sink's whisker of the unit swap of `s5`. -/
theorem xcLS1_tL4g_transport (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_tL4g d) =
      whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (xcLS1_tE5tr d)) := by
  show whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (whiskerNatLeft d.coevDual (Word.transport d.coevDual (xcLS1_tE5w d)))) = _
  rw [show Word.transport d.coevDual (xcLS1_tE5w d) = Word.transport (𝟙 (A ⊗ d.dual)) (xcLS1_tE5w d) from rfl, Word.transport_id]
  rfl

/-- The unit removal of the G4-shaped letter 4: under the idle `A A*`, `L_X`'s naturality at `s5` and the idle unit swap under `U_I ⊗ −`. -/
theorem xcLS1_tL4g_eraseNat (d : TwoDualizableData A) :
    Word.eraseNat (xcLS1_tL4g d) (xcLS1_tL4g_proper d) (xcLS1_tL4g_holes d) =
      whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (xcLS1_tE5er d)) := by
  show whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual)
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tE5 d)).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B))
            (Word.eraseNat (xcLS1_tE5w d) (xcLS1_tL4g_proper d).1.1.1 (Obj.holes_le_one _ rfl))) _ ≪≫ α_ _ _ _)) = _
  rw [show Word.eraseNat (xcLS1_tE5w d) (xcLS1_tL4g_proper d).1.1.1 (Obj.holes_le_one _ rfl) =
      Word.transport (𝟙 (unitObj B)) (xcLS1_tE5w d) from rfl, Word.transport_id]
  rfl

set_option linter.unusedSimpArgs false   -- the braid proofs share one `simp` set

theorem xcLS1_tL4_br_pair (d : TwoDualizableData A) :
    (Word.fill (A ⊗ d.dual) (xcLS1_tL4 d)).braids = (Word.fill (A ⊗ d.dual) (xcLS1_tL4g d)).braids := by
  simp only [xcLS1_tL4, xcLS1_tL4g, xcLS1_tE5w, Word.fill, Word.braids, Word.braidsAux, Obj.strands, Obj.fill, List.append_assoc, List.nil_append,
    List.append_nil]
theorem xcLS1_tL4_br_unit (d : TwoDualizableData A) :
    (Word.fill (unitObj B) (xcLS1_tL4 d)).braids = (Word.fill (unitObj B) (xcLS1_tL4g d)).braids := by
  simp only [xcLS1_tL4, xcLS1_tL4g, xcLS1_tE5w, Word.fill, Word.braids, Word.braidsAux, Obj.strands, Obj.fill, List.append_assoc, List.nil_append,
    List.append_nil]
theorem xcLS1_tL4_br_fired (d : TwoDualizableData A) (hp : (xcLS1_tL4 d).Proper) (h : _) :
    ((xcLS1_tL4 d).erase hp h).braids = (xcLS1_tF4 d).braids := by
  simp only [xcLS1_tL4, xcLS1_tF4, Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole,
    Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- Letter 4's reshaped ten-strand letter: the G4-shaped hole-word with the pair substituted for the hole. -/
abbrev xcLS1_tL4gσ (d : TwoDualizableData A) := ((xcLS1_tL4g d).subst (xcLS1_tPair d)).fill (unitObj B)

theorem xcLS1_tL4σ_br (d : TwoDualizableData A) : (xcLS1_tL4σ d).braids = (xcLS1_tL4gσ d).braids := by
  simp only [xcLS1_tL4, xcLS1_tL4g, xcLS1_tE5w, xcLS1_tL4σ, xcLS1_tL4gσ, xcLS1_tPair, Word.subst, Obj.subst, Word.fill, Obj.fill, Word.braids,
    Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLS1_tL4σ_br' (d : TwoDualizableData A) :
    (Word.comp (xcLS1_tAIn3w d) (xcLS1_tL4σ d)).braids = (Word.comp (xcLS1_tAIn3w d) (xcLS1_tL4gσ d)).braids := by
  simp only [xcLS1_tL4, xcLS1_tL4g, xcLS1_tE5w, xcLS1_tL4σ, xcLS1_tL4gσ, xcLS1_tPair, Word.subst, Obj.subst, Word.fill, Obj.fill, Word.braids,
    Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- The depth-0 bookkeeping of letter 4: `slotKappaInv A A* E5` is the `rebr` of `(A ◁ A* ◁ s5) ⬝ a•` to `a• ⬝ ((A A*) ◁ s5)` (`Cell.assocInvNatR`). -/
theorem xcLS1_tL4_kappa₀ (d : TwoDualizableData A) :
    slotKappaInv A d.dual (xcLS1_tE5 d) =
      rebr (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (xcLS1_tF4i d)))
          (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (xcLS1_tR4 d)))
        (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (xcLS1_tR3 d))
          (Word.whiskerL ((Obj.atom A).tensor (Obj.atom d.dual)) (xcLS1_tF4i d)))
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) :=
  xcLS1_t_assocInvNatR_eq_rebr (Obj.atom A) (Obj.atom d.dual) (xcLS1_tF4i d) _

/-- Letter 4's first bookkeeping `rebr`, followed by the reshaping `rebr` carried to the ten strands (`rebr_subst`, accepted leaf), is
`tlComp₂₂ A (tlComp₂₂ A* (slotKappaInv A A* E5))`: `rebr_compL`, `rebr_trans`, then `xcLS1_t_tlComp₂₂_rebr` twice on `Cell.assocInvNatR`. -/
theorem xcLS1_tL4_kappa (d : TwoDualizableData A) :
    rebr (Word.comp (xcLS1_tG4 d) (xcLS1_tAIn4w d)) (Word.comp (xcLS1_tAIn3w d) (xcLS1_tL4σ d)) (xcLS1_tLet4_br d) ≪≫
      whiskerLeftIso (xcLS1_tAIn3w d).eval
        (rebr (Word.fill (A ⊗ d.dual) (xcLS1_tL4 d)) (Word.fill (A ⊗ d.dual) (xcLS1_tL4g d)) (xcLS1_tL4_br_pair d)) =
    tlComp₂₂ A (tlComp₂₂ d.dual (slotKappaInv A d.dual (xcLS1_tE5 d))) := by
  have h1 : rebr (Word.fill (A ⊗ d.dual) (xcLS1_tL4 d)) (Word.fill (A ⊗ d.dual) (xcLS1_tL4g d)) (xcLS1_tL4_br_pair d) =
      rebr (xcLS1_tL4σ d) (xcLS1_tL4gσ d) (xcLS1_tL4σ_br d) :=
    (eq_of_heq (rebr_subst (xcLS1_tPair d) (unitObj B) (xcLS1_tL4 d) (xcLS1_tL4g d) (xcLS1_tL4σ_br d) (xcLS1_tL4_br_pair d))).symm
  have h2 : rebr (Word.comp (xcLS1_tG4 d) (xcLS1_tAIn4w d)) (Word.comp (xcLS1_tAIn3w d) (xcLS1_tL4σ d)) (xcLS1_tLet4_br d) ≪≫
      whiskerLeftIso (xcLS1_tAIn3w d).eval (rebr (xcLS1_tL4σ d) (xcLS1_tL4gσ d) (xcLS1_tL4σ_br d)) =
      tlComp₂₂ A (tlComp₂₂ d.dual (slotKappaInv A d.dual (xcLS1_tE5 d))) := by
    erw [← rebr_compL (xcLS1_tAIn3w d) _ _ (xcLS1_tL4σ_br d) (xcLS1_tL4σ_br' d), rebr_trans]
    rw [xcLS1_tL4_kappa₀]
    erw [xcLS1_t_tlComp₂₂_rebr (Obj.atom d.dual) _ _ _ _ _
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]),
      xcLS1_t_tlComp₂₂_rebr (Obj.atom A) _ _ _ _ _
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])]
    rfl
  rw [h1]
  exact h2

omit [SymmetricMonoidalBicategory B] in
/-- `xcLS1_t_hf0_assemble` between the merges of a station at depth ≥ 1 (`wl G M.symm` in front, `wr M' ℓgE` at the end): the uniform letter
statement at a hole-free letter under idle strands, from the lifted HoleFree shape. -/
theorem xcLS1_t_hfM_assemble {X₀ X₁ X₂ X₃ Y₂ Y₃ : B} {G : X₀ ⟶ X₁} {a : X₁ ⟶ X₂} {a' : X₀ ⟶ X₃} {ℓ ℓg : X₃ ⟶ X₂} {H' S : X₂ ⟶ Y₂}
    {H S₀ : X₃ ⟶ Y₃} {ℓE ℓgE : Y₃ ⟶ Y₂} {Sg : X₁ ⟶ Y₂} {Sg₀ : X₀ ⟶ Y₃} {M : a ≫ S ≅ Sg} {M' : a' ≫ S₀ ≅ Sg₀}
    {κ : G ≫ a ≅ a' ≫ ℓg} {ρ : G ≫ a ≅ a' ≫ ℓ} {ρX : ℓ ≅ ℓg} {ρE : ℓE ≅ ℓgE} {σ' : H' ≅ S} {σ : H ≅ S₀}
    {SP : H ≫ ℓgE ≅ ℓg ≫ H'} (hκ : ρ ≪≫ whiskerLeftIso a' ρX = κ) :
    whiskerLeftIso G M.symm ≪≫ (α_ G a S).symm ≪≫ whiskerRightIso κ S ≪≫ α_ a' ℓg S ≪≫
      whiskerLeftIso a' (whiskerLeftIso ℓg σ'.symm ≪≫ SP.symm ≪≫ whiskerRightIso σ ℓgE) ≪≫ (α_ a' S₀ ℓgE).symm ≪≫
      whiskerRightIso M' ℓgE =
    whiskerLeftIso G M.symm ≪≫ (α_ G a S).symm ≪≫ whiskerRightIso ρ S ≪≫ α_ a' ℓ S ≪≫
      whiskerLeftIso a' (whiskerLeftIso ℓ σ'.symm ≪≫ (whiskerLeftIso H ρE ≪≫ SP ≪≫ whiskerRightIso ρX.symm H').symm ≪≫
        whiskerRightIso σ ℓE ≪≫ whiskerLeftIso S₀ ρE) ≪≫ (α_ a' S₀ ℓgE).symm ≪≫
      whiskerRightIso M' ℓgE := by
  have h := congrArg (fun z => whiskerLeftIso G M.symm ≪≫ z ≪≫ whiskerRightIso M' ℓgE) (xcLS1_t_hf0_assemble (ρE := ρE) (σ' := σ') (σ := σ) (SP := SP) hκ)
  simpa only [Iso.trans_assoc] using h

omit [SymmetricMonoidalBicategory B] in
/-- **The assembly on the skeleton.** The letter skeleton (`xcLS1_tlift_skel`, Lift) with the station letter's `rebr` `ρ`, its transport-and-erase
square `squarePaste 𝕋 𝔼` and the fired `rebr` `ρE` equals the skeleton with the G4-shaped data (`κ`, `squarePaste 𝕋g 𝔼g`, no fired `rebr`), given the
kappa identity `hκ` (the pair-grouping `rebr` followed by the reshaping `rebr` is `κ`) and the reshaping `hSP` (`xcLS1_t_squarePaste_rebr`). -/
theorem xcLS1_t_skel_assemble {X₀ X₁ X₁' X₀' X₀'' Y S₁ E₁ : B} (c : X₀ ⟶ X₁) (AIn₁ : X₁ ⟶ X₁') (s' : X₁' ⟶ Y) {Cend : X₁ ⟶ Y}
    (Mend : AIn₁ ≫ s' ≅ Cend) (AIn₀ : X₀ ⟶ X₀'') {ℓ ℓg : X₀'' ⟶ X₁'} (ρ : c ≫ AIn₁ ≅ AIn₀ ≫ ℓ) (κ : c ≫ AIn₁ ≅ AIn₀ ≫ ℓg) (ρX : ℓ ≅ ℓg)
    (hE₁ : X₁' ⟶ E₁) (hE₂ : E₁ ⟶ Y) (σend : hE₁ ≫ hE₂ ≅ s') (hS₁ : X₀'' ⟶ S₁) (hS₂ : S₁ ⟶ X₀') {tI tIg : S₁ ⟶ E₁} {tE : X₀' ⟶ Y}
    (𝕋 : hS₁ ≫ tI ≅ ℓ ≫ hE₁) (𝔼 : hS₂ ≫ tE ≅ tI ≫ hE₂) (c' : X₀' ⟶ Y) (𝕋g : hS₁ ≫ tIg ≅ ℓg ≫ hE₁) (𝔼g : hS₂ ≫ c' ≅ tIg ≫ hE₂)
    (S : X₀'' ⟶ X₀') (σstart : hS₁ ≫ hS₂ ≅ S) (ρE : tE ≅ c') {Cstart : X₀ ⟶ X₀'} (Mstart : AIn₀ ≫ S ≅ Cstart)
    (hκ : ρ ≪≫ whiskerLeftIso AIn₀ ρX = κ)
    (hSP : squarePaste 𝕋 𝔼 = whiskerLeftIso (hS₁ ≫ hS₂) ρE ≪≫ squarePaste 𝕋g 𝔼g ≪≫ whiskerRightIso ρX.symm (hE₁ ≫ hE₂)) :
    xcLS1_tlift_skel c AIn₁ s' Mend AIn₀ ℓ ρ hE₁ hE₂ σend hS₁ hS₂ tI tE 𝕋 𝔼 S σstart c' ρE Mstart =
      xcLS1_tlift_skel c AIn₁ s' Mend AIn₀ ℓg κ hE₁ hE₂ σend hS₁ hS₂ tIg c' 𝕋g 𝔼g S σstart c' (Iso.refl c') Mstart := by
  unfold xcLS1_tlift_skel
  rw [hSP]
  simp only [whiskerLeftIso_refl', Iso.trans_refl]
  exact (xcLS1_t_hfM_assemble hκ).symm

/-- **The depth-0 core of letter 4**: HoleFree's shape at `s5` as the letter skeleton with identity merges and no fired `rebr`. -/
theorem xcLS1_tL4_core (d : TwoDualizableData A) :
    sinkBottomPast d.coevDual (xcLS1_tE5 d) =
      xcLS1_tlift_skel _ _ _ (Iso.refl _) _ _ (slotKappaInv A d.dual (xcLS1_tE5 d)) _ _ (xcLS1_tσ4₀ d) _ _ _ _
        (xcLS1_tE5tr d) (xcLS1_tE5er d) _ (xcLS1_tσ3₀ d) _ (Iso.refl (xcLS1_tE5 d)) (Iso.refl _) := by
  rw [xcLS1_t_holeFree_sq d.coevDual (xcLS1_tE5 d) (xcLS1_tι3 d) (xcLS1_tι4 d)]
  simp only [xcLS1_tlift_skel, Iso.refl_symm, whiskerLeftIso_refl', whiskerRightIso_refl', Iso.refl_trans, Iso.trans_refl]

/-- **The reshaping of letter 4**: the station letter's transport-and-erase square is the G4-shaped one (`whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 A*) ·)` of
HoleFree's squares) between the two reshaping `rebr`s. -/
theorem xcLS1_tL4_SP (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_tL4 d)) (Word.eraseNat (xcLS1_tL4 d) (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) =
      whiskerLeftIso _ (rebr ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) (xcLS1_tF4 d) (xcLS1_tLet4_brE d)) ≪≫
        squarePaste (whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (xcLS1_tE5tr d)))
          (whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual) (xcLS1_tE5er d))) ≪≫
        whiskerRightIso (rebr (Word.fill (A ⊗ d.dual) (xcLS1_tL4 d)) (Word.fill (A ⊗ d.dual) (xcLS1_tL4g d)) (xcLS1_tL4_br_pair d)).symm _ := by
  rw [xcLS1_t_squarePaste_rebr d.coevDual (xcLS1_tL4 d) (xcLS1_tL4g d) (xcLS1_tL4_proper d) (xcLS1_tL4g_proper d) (xcLS1_tL4_holes d)
      (xcLS1_tL4_br_pair d) (xcLS1_tL4_br_unit d) (xcLS1_tL4_br_fired d (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)),
    xcLS1_tL4g_transport, xcLS1_tL4g_eraseNat]
  rfl

/-- The sink forms of stations 4 and 3 are `xcLS1_tSinkD2 A A*` at the idle unit constraints (by `rfl`). -/
theorem xcLS1_tσ4_eq (d : TwoDualizableData A) :
    xcLS1_tσ4 d = xcLS1_tSinkD2 A d.dual d.coevDual (xcLS1_te4 d) (xcLS1_tι4 d) := rfl
theorem xcLS1_tσ3_eq (d : TwoDualizableData A) :
    xcLS1_tσ3 d = xcLS1_tSinkD2 A d.dual d.coevDual (xcLS1_te3 d) (xcLS1_tι3 d) := rfl

end

end TwoDualizableData

end Cattrace
