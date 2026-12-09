import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.Words
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter6

/-! # `XiCoreL_S1UnitSide.Squares`: the station's square in G4's shape (G1)

Support for `xcLS1_unitSide` (G1 worker ab2520c9, 2026-10-30; prefix `xcLS1_u`). The transport and the unit removal of the station in G4's
shape `xcLS1_uR` (Words) are the right-nested `compNat`s of the slide's squares and of the hole-free squares of the letters `s2 … s7`
(`xcLS1_u𝕋g`, `xcLS1_u𝔼g`; Groups' `xcLS1_uLgk_transport/_eraseNat`, HoleFree's `xcLS1_tL6g_*`), and the station's own square pasting is that
of `xcLS1_uR` conjugated by the bookkeeping cells of the erased and of the ten-strand words (`xcLS1_u_hSP`: the landed
`Letter6.xcLS1_t_squarePaste_rebr`; the pair-filled bookkeeping is carried to the ten strands in `Subst`). Footprint: the bookkeeping
node (`rebr_transport`, `rebr_eraseNat`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The erase square of a hole whiskered on the left of a hole-free letter `g` (HoleFree's shape): `L`'s naturality at `g` and the idle
unit swap under `U_I ⊗ −`. -/
abbrev xcLS1_uErSq {R R' : B} (g : R ⟶ R') {e : R ⟶ R} {e' : R' ⟶ R'} (ι : e ≅ 𝟙 R) (ι' : e' ≅ 𝟙 R') :
    ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit R) ≫ g ≅ (𝟙 (unitObj B) ⊗ₘ g) ≫ ((𝟙 (unitObj B) ⊗ₘ e') ≫ lunit R') :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat g).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso ι ι' g)) _ ≪≫ α_ _ _ _

/-- The transport of the station in G4's shape: the slide's transport, then the sink's whiskers of the unit swaps of `s2 … s7`. -/
abbrev xcLS1_u𝕋g (d : TwoDualizableData A) :=
  compNat (Word.transport d.coevDual (xcLS1_uMw d))
    (compNat (whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_uι1 d) (xcLS1_uι2 d) (xcLS1_tF1 d).eval))
      (compNat (whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_uι2 d) (xcLS1_uι3 d) (xcLS1_tF2 d).eval))
        (compNat (whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_uι3 d) (xcLS1_uι4 d) (xcLS1_tF3 d).eval))
          (compNat (whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_uι4 d) (xcLS1_uι5 d) (xcLS1_tF4 d).eval))
            (compNat (whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_uι5 d) (xcLS1_tι6 d) (xcLS1_tF5 d).eval))
              (whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_tι6 d) (xcLS1_tι6 d) (xcLS1_tE7 d))))))))

/-- The unit removal of the station in G4's shape: the slide's, then the erase squares of `s2 … s7`. -/
abbrev xcLS1_u𝔼g (d : TwoDualizableData A) :=
  compNat (Word.eraseNat (xcLS1_uMw d) (xcLS1_uMw_proper d) (xcLS1_uMw_holes d))
    (compNat (xcLS1_uErSq (xcLS1_tF1 d).eval (xcLS1_uι1 d) (xcLS1_uι2 d))
      (compNat (xcLS1_uErSq (xcLS1_tF2 d).eval (xcLS1_uι2 d) (xcLS1_uι3 d))
        (compNat (xcLS1_uErSq (xcLS1_tF3 d).eval (xcLS1_uι3 d) (xcLS1_uι4 d))
          (compNat (xcLS1_uErSq (xcLS1_tF4 d).eval (xcLS1_uι4 d) (xcLS1_uι5 d))
            (compNat (xcLS1_uErSq (xcLS1_tF5 d).eval (xcLS1_uι5 d) (xcLS1_tι6 d))
              (xcLS1_uErSq (xcLS1_tE7 d) (xcLS1_tι6 d) (xcLS1_tι6 d)))))))

theorem xcLS1_u_transport_R (d : TwoDualizableData A) : Word.transport d.coevDual (xcLS1_uR d) = xcLS1_u𝕋g d := by
  show compNat (Word.transport d.coevDual (xcLS1_uMw d)) (compNat (Word.transport d.coevDual (xcLS1_uLg2 d))
    (compNat (Word.transport d.coevDual (xcLS1_uLg3 d)) (compNat (Word.transport d.coevDual (xcLS1_uLg4 d))
      (compNat (Word.transport d.coevDual (xcLS1_uLg5 d)) (compNat (Word.transport d.coevDual (xcLS1_uLg6 d))
        (Word.transport d.coevDual (xcLS1_tL6g d))))))) = _
  rw [xcLS1_uLg2_transport, xcLS1_uLg3_transport, xcLS1_uLg4_transport, xcLS1_uLg5_transport, xcLS1_uLg6_transport,
    xcLS1_tL6g_transport]
  rfl

theorem xcLS1_u_eraseNat_R (d : TwoDualizableData A) :
    Word.eraseNat (xcLS1_uR d) (xcLS1_uR_proper d) (xcLS1_uR_holes d) = xcLS1_u𝔼g d := by
  show compNat (Word.eraseNat (xcLS1_uMw d) (xcLS1_uR_proper d).1 (xcLS1_uR_holes d))
    (compNat (Word.eraseNat (xcLS1_uLg2 d) (xcLS1_uR_proper d).2.1 _) (compNat (Word.eraseNat (xcLS1_uLg3 d) (xcLS1_uR_proper d).2.2.1 _)
      (compNat (Word.eraseNat (xcLS1_uLg4 d) (xcLS1_uR_proper d).2.2.2.1 _)
        (compNat (Word.eraseNat (xcLS1_uLg5 d) (xcLS1_uR_proper d).2.2.2.2.1 _)
          (compNat (Word.eraseNat (xcLS1_uLg6 d) (xcLS1_uR_proper d).2.2.2.2.2.1 _)
            (Word.eraseNat (xcLS1_tL6g d) (xcLS1_uR_proper d).2.2.2.2.2.2 _)))))) = _
  rw [xcLS1_uLg2_eraseNat, xcLS1_uLg3_eraseNat, xcLS1_uLg4_eraseNat, xcLS1_uLg5_eraseNat, xcLS1_uLg6_eraseNat,
    xcLS1_tL6g_eraseNat]
  rfl

/-- **The reshaping of the station's square**: the square pasting of the station's transport and unit removal is that of G4's shape
between the bookkeeping cells of the erased words and of the words filled by the pair as one strand (`Letter6.xcLS1_t_squarePaste_rebr`). -/
theorem xcLS1_u_hSP (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_HWPi d)) (Word.eraseNat (xcLS1_HWPi d) (xcLS1_feHWPip d) (xcLS1_feHWPih d)) =
      whiskerLeftIso (Obj.hom d.coevDual (xcLS1_HWPi d).src ≫ Obj.eraseHom (xcLS1_HWPi d).src)
          (rebr (xcLS1_feHWPie d) (xcLS1_uRe d) (xcLS1_uR_brE d)) ≪≫
        squarePaste (xcLS1_u𝕋g d) (xcLS1_u𝔼g d) ≪≫
        whiskerRightIso (rebr ((xcLS1_HWPi d).fill (A ⊗ d.dual)) ((xcLS1_uR d).fill (A ⊗ d.dual)) (xcLS1_uR_brX d)).symm
          (Obj.hom d.coevDual (xcLS1_HWPi d).tgt ≫ Obj.eraseHom (xcLS1_HWPi d).tgt) := by
  rw [xcLS1_t_squarePaste_rebr d.coevDual (xcLS1_HWPi d) (xcLS1_uR d) (xcLS1_feHWPip d) (xcLS1_uR_proper d) (xcLS1_feHWPih d)
    (xcLS1_uR_brX d) (xcLS1_uR_brI d) (xcLS1_uR_brE d), xcLS1_u_transport_R, xcLS1_u_eraseNat_R]
  rfl

end

end TwoDualizableData

end Cattrace
