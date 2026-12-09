import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.SlideConj
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.Groups

/-!
# The slide letter `s1` of side (U): `slideUnder₂T` as the hole word's square (`xcLS1_u_slide_sq`)

Node `lem_xi_core_L_s1_slot_eq`, side (U), G1 worker.

G4's brick 46 is `slideUnder₂T d.coevDual A A* Y`. Its hole word in G4's shape is the five letters `xcLS1_uMw` (the pair
`u` slides under the idle pair `(A, A*)` over the rest `Y`, `xcLS1_tYh`). The generic re-reading `xcLS1_u_slide_chain`
(`SlideGen`) and the five letter lemmas (`SlideConj`) give the slide as the sink's bridges around the pasted square of the
transport and the unit removal of `xcLS1_uMw`, with the bookkeeping cells identified with the `rebr`s of the words on the
ten strands by `rebr_subst` (the rest `Y` as one atom against its six strands).

Footprint: the bookkeeping node (`rebr`, `rebr_subst`) only; no unit leaf.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### The slide's hole word in G4's shape -/

/-- The hole (the sliding pair `u`). -/
abbrev xcLS1_uH : Obj (Option B) := Obj.atom none

/-- `a•_{A,A*,u⊗Y}`. -/
abbrev xcLS1_uL1 (d : TwoDualizableData A) :=
  Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (xcLS1_uH.tensor (xcLS1_tYh d))
/-- `a•_{A⊗A*,u,Y}`. -/
abbrev xcLS1_uL2 (d : TwoDualizableData A) := Word.assocInv (xcLS1_tPair d) xcLS1_uH (xcLS1_tYh d)
/-- `b_{A⊗A*,u} ▷ Y`. -/
abbrev xcLS1_uL3 (d : TwoDualizableData A) := Word.whiskerR (Word.braid (xcLS1_tPair d) xcLS1_uH) (xcLS1_tYh d)
/-- `a_{u,A⊗A*,Y}`. -/
abbrev xcLS1_uL4 (d : TwoDualizableData A) := Word.assoc xcLS1_uH (xcLS1_tPair d) (xcLS1_tYh d)
/-- `u ◁ a_{A,A*,Y}`. -/
abbrev xcLS1_uL5 (d : TwoDualizableData A) :=
  Word.whiskerL xcLS1_uH (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) (xcLS1_tYh d))

/-- The slide's hole word in G4's shape (right-nested). -/
abbrev xcLS1_uMw (d : TwoDualizableData A) :=
  Word.comp (xcLS1_uL1 d) (Word.comp (xcLS1_uL2 d) (Word.comp (xcLS1_uL3 d) (Word.comp (xcLS1_uL4 d) (xcLS1_uL5 d))))

theorem xcLS1_uMw_proper (d : TwoDualizableData A) : (xcLS1_uMw d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_uMw_holes (d : TwoDualizableData A) : (xcLS1_uMw d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- The erased hole word (the unit strand removed). -/
abbrev xcLS1_uMe (d : TwoDualizableData A) := (xcLS1_uMw d).erase (xcLS1_uMw_proper d) (xcLS1_uMw_holes d)
/-- The hole word with the pair substituted for the hole, on the ten strands. -/
abbrev xcLS1_uMσ (d : TwoDualizableData A) := ((xcLS1_uMw d).subst (xcLS1_tPair d)).fill (unitObj B)

/-- The rest after the slide, `A ⊗ (A* ⊗ Y)`. -/
abbrev xcLS1_uR1 (d : TwoDualizableData A) : Obj B := (Obj.atom A).tensor ((Obj.atom d.dual).tensor (xcLS1_tY d))
/-- The same as the hole word sees it. -/
abbrev xcLS1_uR1h (d : TwoDualizableData A) : Obj (Option B) :=
  (Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (xcLS1_tYh d))
/-- The associator of the sink after the slide, `a•_{A,A*,R₁}`. -/
abbrev xcLS1_uAOut1 (d : TwoDualizableData A) := Word.assocInv (Obj.atom A) (Obj.atom d.dual) (xcLS1_uR1 d)

/-- G4's `s1^Z` (the first factor of `xcLS1_tW50`). -/
abbrev xcLS1_uS1Zw (d : TwoDualizableData A) :=
  Word.comp (Word.comp (Word.comp (Word.comp
    (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (xcLS1_tY d))))
    (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (((Obj.atom A).tensor (Obj.atom d.dual)).tensor (xcLS1_tY d))))
    (Word.assocInv ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual)) (xcLS1_tY d)))
    (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual))) (xcLS1_tY d)))
    (Word.comp (Word.assoc ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual)) (xcLS1_tY d))
      (Word.comp (Word.assoc (Obj.atom A) (Obj.atom d.dual) (((Obj.atom A).tensor (Obj.atom d.dual)).tensor (xcLS1_tY d)))
        (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (xcLS1_tY d))))))

/-- The identity-like strand of the rest, `U_A ⊗ (U_A* ⊗ …)` (the hole word's `s.hom F` on `Y`). -/
abbrev xcLS1_uE (d : TwoDualizableData A) : (xcLS1_tY d).eval ⟶ (xcLS1_tY d).eval := Obj.hom d.coevDual (xcLS1_tYh d)
/-- Its unit constraint (`Obj.homIdIso`, as in `xcLS1_tSinkS`). -/
abbrev xcLS1_uι0 (d : TwoDualizableData A) : xcLS1_uE d ≅ 𝟙 (xcLS1_tY d).eval :=
  Obj.homIdIso (unitObj B) (xcLS1_tYh d)

/-! ### The braidings agree -/

theorem xcLS1_uM_brE (d : TwoDualizableData A) :
    (Word.id ((xcLS1_uMw d).src.erase)).braids = (xcLS1_uMe d).braids := rfl

theorem xcLS1_uM_brX (d : TwoDualizableData A) :
    (Word.comp (xcLS1_tAIn d) (xcLS1_uMσ d)).braids = (Word.comp (xcLS1_uS1Zw d) (xcLS1_uAOut1 d)).braids := rfl

/-- The bookkeeping of the erased chain, `U ≅ a• ⊙ U ⊙ (U ▷ Y) ⊙ U ⊙ a`. -/
abbrev xcLS1_uMeId (d : TwoDualizableData A) := rebr (Word.id _) (xcLS1_uMe d) (xcLS1_uM_brE d)
/-- The bookkeeping of the slid chain against G4's `s1^Z` with the sink's associators. -/
abbrev xcLS1_uRfin (d : TwoDualizableData A) :=
  rebr (Word.comp (xcLS1_tAIn d) (xcLS1_uMσ d)) (Word.comp (xcLS1_uS1Zw d) (xcLS1_uAOut1 d)) (xcLS1_uM_brX d)

/-! ### The rest `Y` as a hole: the words of `SlideGen` against the ten strands -/

/-- The rest as the hole. -/
abbrev xcLS1_u_hT : Obj (Option B) := Obj.atom none

abbrev xcLS1_u_hwP (d : TwoDualizableData A) :=
  Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
    (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) xcLS1_u_hT))

abbrev xcLS1_u_hwM (d : TwoDualizableData A) :=
  Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((xcLS1_tPair d).tensor xcLS1_u_hT))
    (Word.comp (Word.assocInv (xcLS1_tPair d) (xcLS1_tPair d) xcLS1_u_hT)
      (Word.comp (Word.whiskerR (Word.braid (xcLS1_tPair d) (xcLS1_tPair d)) xcLS1_u_hT)
        (Word.comp (Word.assoc (xcLS1_tPair d) (xcLS1_tPair d) xcLS1_u_hT)
          (Word.whiskerL (xcLS1_tPair d) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) xcLS1_u_hT)))))

abbrev xcLS1_u_hwS1Z (d : TwoDualizableData A) :=
  Word.comp (Word.comp (Word.comp (Word.comp (xcLS1_u_hwP d)
    (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) ((xcLS1_tPair d).tensor xcLS1_u_hT)))
    (Word.assocInv (xcLS1_tPair d) (xcLS1_tPair d) xcLS1_u_hT))
    (Word.whiskerR (Word.braid (xcLS1_tPair d) (xcLS1_tPair d)) xcLS1_u_hT))
    (Word.comp (Word.assoc (xcLS1_tPair d) (xcLS1_tPair d) xcLS1_u_hT)
      (Word.comp (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) ((xcLS1_tPair d).tensor xcLS1_u_hT))
        (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual))
          (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) xcLS1_u_hT)))))

abbrev xcLS1_u_hwAR (d : TwoDualizableData A) :=
  Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual))
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor xcLS1_u_hT))

abbrev xcLS1_u_hwE (d : TwoDualizableData A) :=
  Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) xcLS1_u_hT)
    (Word.comp (Word.id ((xcLS1_tPair d).tensor xcLS1_u_hT))
      (Word.comp (Word.whiskerR (Word.id (xcLS1_tPair d)) xcLS1_u_hT)
        (Word.comp (Word.id ((xcLS1_tPair d).tensor xcLS1_u_hT))
          (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) xcLS1_u_hT))))

abbrev xcLS1_u_hwId (d : TwoDualizableData A) :=
  Word.id ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor (xcLS1_u_hT (B := B))))

/-- The bookkeeping of the erased chain with the rest as one atom is the one on the ten strands (`rebr_subst`). -/
theorem xcLS1_u_E₀_subst (d : TwoDualizableData A) :
    xcLS1_u_E₀' A d.dual (xcLS1_tY d).eval = xcLS1_uMeId d :=
  (eq_of_heq (rebr_subst (xcLS1_tYh d) (unitObj B) (xcLS1_u_hwId d) (xcLS1_u_hwE d) (xcLS1_uM_brE d) rfl)).symm

/-- The bookkeeping of the slid chain with the rest as one atom is the one on the ten strands (`rebr_subst`). -/
theorem xcLS1_u_Rfin_subst (d : TwoDualizableData A) :
    xcLS1_u_Rfin' A d.dual A d.dual (xcLS1_tY d).eval = xcLS1_uRfin d :=
  (eq_of_heq (rebr_subst (xcLS1_tYh d) (unitObj B) (Word.comp (xcLS1_u_hwP d) (xcLS1_u_hwM d))
    (Word.comp (xcLS1_u_hwS1Z d) (xcLS1_u_hwAR d)) (xcLS1_uM_brX d) rfl)).symm

/-! ### The transport and the unit removal of the five letters -/

theorem xcLS1_u_t1 (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_uL1 d) = assocInvNat (𝟙 A) (𝟙 d.dual) (d.coevDual ⊗ₘ xcLS1_uE d) := rfl
theorem xcLS1_u_t2 (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_uL2 d) = assocInvNat (𝟙 A ⊗ₘ 𝟙 d.dual) d.coevDual (xcLS1_uE d) := rfl
theorem xcLS1_u_t3 (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_uL3 d) = whiskerNatRight (braidNat (𝟙 A ⊗ₘ 𝟙 d.dual) d.coevDual) (xcLS1_uE d) := rfl
theorem xcLS1_u_t4 (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_uL4 d) = assocNat d.coevDual (𝟙 A ⊗ₘ 𝟙 d.dual) (xcLS1_uE d) := rfl
theorem xcLS1_u_t5 (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_uL5 d) = whiskerNatLeft d.coevDual (assocNat (𝟙 A) (𝟙 d.dual) (xcLS1_uE d)) := rfl

theorem xcLS1_u_e1 (d : TwoDualizableData A) :
    Word.eraseNat (xcLS1_uL1 d) (xcLS1_uMw_proper d).1 (xcLS1_uMw_holes d) =
      assocInvNat (𝟙 A) (𝟙 d.dual) ((𝟙 (unitObj B) ⊗ₘ xcLS1_uE d) ≫ lunit _) := rfl
theorem xcLS1_u_e2 (d : TwoDualizableData A) :
    Word.eraseNat (xcLS1_uL2 d) (xcLS1_uMw_proper d).2.1 (xcLS1_uMw_holes d) =
      ρ_ _ ≪≫ Word.eraseTensL (𝟙 A ⊗ₘ 𝟙 d.dual) _ _ ≪≫ whiskerLeftIso _ (Word.eraseTriM (A ⊗ d.dual) (xcLS1_tY d).eval) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (assocInvNat (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 (unitObj B)) (xcLS1_uE d)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (Word.eraseTensR _ _ (xcLS1_uE d)).symm := rfl
theorem xcLS1_u_e3 (d : TwoDualizableData A) :
    Word.eraseNat (xcLS1_uL3 d) (xcLS1_uMw_proper d).2.2.1 (xcLS1_uMw_holes d) =
      whiskerNatRight (ρ_ _ ≪≫ whiskerLeftIso _ (braidUnitZetaIso (A ⊗ d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (braidNat (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 (unitObj B))) _ ≪≫ α_ _ _ _) (xcLS1_uE d) := rfl
theorem xcLS1_u_e4 (d : TwoDualizableData A) :
    Word.eraseNat (xcLS1_uL4 d) (xcLS1_uMw_proper d).2.2.2.1 (xcLS1_uMw_holes d) =
      ρ_ _ ≪≫ Word.eraseTensR _ _ (xcLS1_uE d) ≪≫ whiskerLeftIso _ (leftTwoUnitor (A ⊗ d.dual) (xcLS1_tY d).eval) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (assocNat (𝟙 (unitObj B)) (𝟙 A ⊗ₘ 𝟙 d.dual) (xcLS1_uE d)) _ ≪≫ α_ _ _ _ := rfl
theorem xcLS1_u_e5 (d : TwoDualizableData A) :
    Word.eraseNat (xcLS1_uL5 d) (xcLS1_uMw_proper d).2.2.2.2 (xcLS1_uMw_holes d) =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (assoc A d.dual (xcLS1_tY d).eval)).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (assocNat (𝟙 A) (𝟙 d.dual) (xcLS1_uE d))) _ ≪≫ α_ _ _ _ := rfl

/-- The square of the hole word letter by letter (`compNat_squarePaste`), the letters' transports and unit removals
evaluated. -/
theorem xcLS1_u_sq_decomp (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_uMw d))
        (Word.eraseNat (xcLS1_uMw d) (xcLS1_uMw_proper d) (xcLS1_uMw_holes d)) =
      compNat (squarePaste (assocInvNat (𝟙 A) (𝟙 d.dual) (d.coevDual ⊗ₘ xcLS1_uE d))
          (assocInvNat (𝟙 A) (𝟙 d.dual) ((𝟙 (unitObj B) ⊗ₘ xcLS1_uE d) ≫ lunit (xcLS1_tY d).eval)))
        (compNat (squarePaste (assocInvNat (𝟙 A ⊗ₘ 𝟙 d.dual) d.coevDual (xcLS1_uE d))
            (ρ_ _ ≪≫ Word.eraseTensL (𝟙 A ⊗ₘ 𝟙 d.dual) _ _ ≪≫ whiskerLeftIso _ (Word.eraseTriM (A ⊗ d.dual) (xcLS1_tY d).eval) ≪≫
              (α_ _ _ _).symm ≪≫ whiskerRightIso (assocInvNat (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 (unitObj B)) (xcLS1_uE d)) _ ≪≫ α_ _ _ _ ≪≫
              whiskerLeftIso _ (Word.eraseTensR _ _ (xcLS1_uE d)).symm))
          (compNat (squarePaste (whiskerNatRight (braidNat (𝟙 A ⊗ₘ 𝟙 d.dual) d.coevDual) (xcLS1_uE d))
              (whiskerNatRight (ρ_ _ ≪≫ whiskerLeftIso _ (braidUnitZetaIso (A ⊗ d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫
                whiskerRightIso (braidNat (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 (unitObj B))) _ ≪≫ α_ _ _ _) (xcLS1_uE d)))
            (compNat (squarePaste (assocNat d.coevDual (𝟙 A ⊗ₘ 𝟙 d.dual) (xcLS1_uE d))
                (ρ_ _ ≪≫ Word.eraseTensR _ _ (xcLS1_uE d) ≪≫ whiskerLeftIso _ (leftTwoUnitor (A ⊗ d.dual) (xcLS1_tY d).eval) ≪≫
                  (α_ _ _ _).symm ≪≫ whiskerRightIso (assocNat (𝟙 (unitObj B)) (𝟙 A ⊗ₘ 𝟙 d.dual) (xcLS1_uE d)) _ ≪≫
                  α_ _ _ _))
              (squarePaste (whiskerNatLeft d.coevDual (assocNat (𝟙 A) (𝟙 d.dual) (xcLS1_uE d)))
                (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (assoc A d.dual (xcLS1_tY d).eval)).symm ≪≫ (α_ _ _ _).symm ≪≫
                  whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (assocNat (𝟙 A) (𝟙 d.dual) (xcLS1_uE d))) _ ≪≫
                  α_ _ _ _))))) := by
  show squarePaste (compNat (Word.transport d.coevDual (xcLS1_uL1 d)) (compNat (Word.transport d.coevDual (xcLS1_uL2 d))
      (compNat (Word.transport d.coevDual (xcLS1_uL3 d)) (compNat (Word.transport d.coevDual (xcLS1_uL4 d))
        (Word.transport d.coevDual (xcLS1_uL5 d))))))
    (compNat (Word.eraseNat (xcLS1_uL1 d) (xcLS1_uMw_proper d).1 (xcLS1_uMw_holes d))
      (compNat (Word.eraseNat (xcLS1_uL2 d) (xcLS1_uMw_proper d).2.1 (xcLS1_uMw_holes d))
        (compNat (Word.eraseNat (xcLS1_uL3 d) (xcLS1_uMw_proper d).2.2.1 (xcLS1_uMw_holes d))
          (compNat (Word.eraseNat (xcLS1_uL4 d) (xcLS1_uMw_proper d).2.2.2.1 (xcLS1_uMw_holes d))
            (Word.eraseNat (xcLS1_uL5 d) (xcLS1_uMw_proper d).2.2.2.2 (xcLS1_uMw_holes d)))))) = _
  simp only [← compNat_squarePaste]
  rfl

/-! ### The slide -/

/-- `xcLS1_tSinkS` is the sink's bridge under the idle pair (`xcLS1_tSinkD2`). -/
theorem xcLS1_u_tSinkS_eq (d : TwoDualizableData A) :
    xcLS1_tSinkS d = xcLS1_tSinkD2 A d.dual d.coevDual (xcLS1_uE d) (xcLS1_uι0 d) := rfl

/-- The station-1 removal is the one of letter 5's shape. -/
theorem xcLS1_u_ι₅_eq (d : TwoDualizableData A) : xcLS1_u_ι₅ (xcLS1_uι0 d) A d.dual = xcLS1_uι1 d := rfl

/-- **The slide letter**: `slideUnder₂T` on the segment is the sink's associator merged, the sink's form, the bookkeeping of
the erased chain, the pasted square of the transport and the unit removal of the hole word `xcLS1_uMw`, the sink's bridge
at the station after the slide, and the bookkeeping of the slid chain against G4's `s1^Z`. -/
theorem xcLS1_u_slide_sq (d : TwoDualizableData A) :
    slideUnder₂T d.coevDual A d.dual (xcLS1_tY d).eval =
      (xcLS1_tAInMerge d).symm ≪≫
      whiskerLeftIso (xcLS1_tAIn d).eval
        ((xcLS1_tSinkS d).symm ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (xcLS1_uMeId d) ≪≫
          squarePaste (Word.transport d.coevDual (xcLS1_uMw d))
            (Word.eraseNat (xcLS1_uMw d) (xcLS1_uMw_proper d) (xcLS1_uMw_holes d)) ≪≫
          whiskerLeftIso _ (xcLS1_tSinkBr d.coevDual (Obj.hom d.coevDual (xcLS1_uR1h d)) (xcLS1_uι1 d))) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (xcLS1_uRfin d) _ ≪≫ α_ _ _ _ := by
  have hInner : (ρ_ _).symm ≪≫ whiskerLeftIso _ (xcLS1_u_E₀' A d.dual (xcLS1_tY d).eval) ≪≫
      compNat (xcLS1_u_K₁' (T := (xcLS1_tY d).eval) d.coevDual A d.dual)
        (compNat (xcLS1_u_K₂' (T := (xcLS1_tY d).eval) d.coevDual A d.dual)
          (compNat (xcLS1_u_K₃' (T := (xcLS1_tY d).eval) d.coevDual A d.dual)
            (compNat (xcLS1_u_K₄' (T := (xcLS1_tY d).eval) d.coevDual A d.dual)
              (xcLS1_u_K₅' d.coevDual (xcLS1_uι0 d) A d.dual)))) =
      (xcLS1_tSinkS d).symm ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (xcLS1_uMeId d) ≪≫
        squarePaste (Word.transport d.coevDual (xcLS1_uMw d))
          (Word.eraseNat (xcLS1_uMw d) (xcLS1_uMw_proper d) (xcLS1_uMw_holes d)) ≪≫
        whiskerLeftIso _ (xcLS1_tSinkBr d.coevDual (Obj.hom d.coevDual (xcLS1_uR1h d)) (xcLS1_uι1 d)) := by
    erw [xcLS1_u_sq_decomp]
    rw [xcLS1_u_K1c d.coevDual (xcLS1_uι0 d) A d.dual, xcLS1_u_K2c d.coevDual (xcLS1_uι0 d) A d.dual,
      xcLS1_u_K3c d.coevDual (xcLS1_uι0 d) A d.dual, xcLS1_u_K4c d.coevDual (xcLS1_uι0 d) A d.dual,
      xcLS1_u_K5c d.coevDual (xcLS1_uι0 d) A d.dual]
    simp only [xcLS1_u_compNat_conjSq]
    rw [← xcLS1_u_E₀_subst]
    exact (xcLS1_u_headEnd (xcLS1_tSinkS d) _ _
      (xcLS1_tSinkBr d.coevDual (Obj.hom d.coevDual (xcLS1_uR1h d)) (xcLS1_uι1 d))).symm
  rw [xcLS1_u_slide_chain d.coevDual (xcLS1_uι0 d) A d.dual, hInner, xcLS1_u_Rfin_subst]
  rfl

end

end TwoDualizableData

end Cattrace
