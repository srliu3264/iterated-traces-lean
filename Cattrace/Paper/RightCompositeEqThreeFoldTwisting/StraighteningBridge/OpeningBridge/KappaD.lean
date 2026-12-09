import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells

/-!
# The right opening bridge: `κ'` typed on `d`

`kappaHeadR` is `β⁻¹ ≪≫ kappaMirror` at the upper datum of `d`; its cells are typed by the datum's projections
(`d.upperShadowDatum.coev`, …), which `simp` cannot see through inside implicit arguments. This part restates the twenty cells of
`κ°` and the transport `β` with signatures written on `d` (`d.evDual`, `d.coevDual`, `d.dual`, `T' = d.upperShadowDatum.T`) and
rebuilds `κ'` from them as `kappaHeadRD`, definitionally equal to `kappaHeadR` (`kappaHeadR_hom_eq`). The proofs of the core read
`κ'` in this form.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (N P : A ⟶ A)

/-- The transport `β_X⁻¹`'s inverse, `β_X : Sh°(X) ≅ ⟨⟨X⟩⟩`, typed on `d`: `E*_y ◁ (a°⁻¹ ; (b_{(U_{A*},X)} ▷ C*) ; a°)`
(`ShadowDatum.shadowTransportIso d.upperShadowDatum X`, definitionally). -/
def transportD (X : A ⟶ A) :
    d.evDual ≫ ((𝟙 d.dual ⊗ₘ X) ≫ (braid d.dual A ≫ d.coevDual)) ≅ d.evDual ≫ (braid d.dual A ≫ ((X ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) :=
  whiskerLeftIso d.evDual
    ((α_ (𝟙 d.dual ⊗ₘ X) (braid d.dual A) d.coevDual).symm ≪≫
      whiskerRightIso (braidNat (𝟙 d.dual) X) d.coevDual ≪≫ α_ (braid d.dual A) (X ⊗ₘ 𝟙 d.dual) d.coevDual)

theorem transportD_eq (X : A ⟶ A) :
    ShadowDatum.shadowTransportIso d.upperShadowDatum X = transportD d X := rfl

/-- (k1°) of `kappaMirror` at the upper datum of `d`, typed on `d`. -/
def kR1 : 𝟙 d.dual ⊗ₘ (N ≫ (d.upperShadowDatum.T ≫ P)) ≅
      (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫
        (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫
        (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) :=
  ShadowDatum.k1Mirror d.upperShadowDatum d.upperShadowDatum N P

/-- (k2°) of `kappaMirror` at the upper datum of `d`, typed on `d`. -/
def kR2 : (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ runitInv A) ≅
      (𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) :=
  ShadowDatum.k2Mirror d.upperShadowDatum N

/-- (k3°) of `kappaMirror` at the upper datum of `d`, typed on `d`. -/
def kR3 : (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≅
      (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) :=
  ShadowDatum.k3Mirror d.upperShadowDatum d.upperShadowDatum N

/-- (k5°) of `kappaMirror` at the upper datum of `d`, typed on `d`. -/
def kR5 : d.evDual ≫ runitInv (d.dual ⊗ A) ≅ runitInv (unitObj B) ≫ (d.evDual ⊗ₘ 𝟙 (unitObj B)) :=
  ShadowDatum.k5Mirror d.upperShadowDatum

/-- (k6°) of `kappaMirror` at the upper datum of `d`, typed on `d`. -/
def kR6 : assoc d.dual A (unitObj B) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≅
      (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ assoc d.dual A (d.dual ⊗ A) :=
  ShadowDatum.k6Mirror d.upperShadowDatum d.upperShadowDatum

/-- (k8°) of `kappaMirror` at the upper datum of `d`, typed on `d`. -/
def kR8 : assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≅
      ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A) :=
  ShadowDatum.k8Mirror d.upperShadowDatum d.upperShadowDatum N

/-- (k9°) of `kappaMirror` at the upper datum of `d`, typed on `d`. -/
def kR9 : (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≅
      (𝟙 d.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ P)) ≫ (𝟙 d.dual ⊗ₘ lunit A) :=
  ShadowDatum.k9Mirror d.upperShadowDatum P

/-- (k10°) of `kappaMirror` at the upper datum of `d`, typed on `d`. -/
def kR10 : (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ P)) ≅
      (𝟙 d.dual ⊗ₘ (𝟙 (A ⊗ d.dual) ⊗ₘ P)) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) :=
  ShadowDatum.k10Mirror d.upperShadowDatum d.upperShadowDatum P

/-- (k11°) of `kappaMirror` at the upper datum of `d`, typed on `d`. -/
def kR11 : (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 (A ⊗ d.dual) ⊗ₘ P)) ≅
      (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) :=
  ShadowDatum.k11Mirror d.upperShadowDatum d.upperShadowDatum P

/-- (k12°) of `kappaMirror` at the upper datum of `d`, typed on `d`. -/
def kR12 : assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≅
      (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc d.dual A (d.dual ⊗ A) :=
  ShadowDatum.k12Mirror d.upperShadowDatum d.upperShadowDatum P

/-- (k14°) of `kappaMirror` at the upper datum of `d`, typed on `d`. -/
def kR14 : (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫
        (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≅
      braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫
        ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) :=
  ShadowDatum.k14Mirror d.upperShadowDatum d.upperShadowDatum

/-- (k16°) of `kappaMirror` at the upper datum of `d`, typed on `d`. -/
def kR16 : assocInv (A ⊗ d.dual) A d.dual ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≅
      (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (unitObj B) A d.dual :=
  ShadowDatum.k16Mirror d.upperShadowDatum d.upperShadowDatum

/-- (k18°) of `kappaMirror` at the upper datum of `d`, typed on `d`. -/
def kR18 : lunit (A ⊗ d.dual) ≫ d.coevDual ≅ (𝟙 (unitObj B) ⊗ₘ d.coevDual) ≫ lunit (unitObj B) :=
  ShadowDatum.k18Mirror d.upperShadowDatum

/-- `κ'` typed on `d`: `β⁻¹`, then the twenty cells of `κ°` (`kR1`-`kR18`, `runitInvTensor`, `blockUnitMerge`,
`pentagonInvPairMirror`, `leftTwoUnitorAssocInv`, `unitorsAgreeIso`) whiskered into place; definitionally `kappaHeadR`. -/
def kappaHeadRD : d.dsh.obj (N ≫ (d.upperShadowDatum.T ≫ P)) ≅
    runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual ≫
      (d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B) :=
  (transportD d (N ≫ (d.upperShadowDatum.T ≫ P))).symm ≪≫
    (Iso.refl (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (N ≫ (d.upperShadowDatum.T ≫ P))) ≫ (braid d.dual A ≫ d.coevDual))) ≪⊗≫
    -- k1°
    whiskerLeftIso d.evDual (whiskerRightIso (kR1 d N P) (braid d.dual A ≫ d.coevDual)) ≪⊗≫
    -- k2°
    whiskerLeftIso d.evDual (whiskerRightIso (kR2 d N)
      ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫
        (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫
        braid d.dual A ≫ d.coevDual)) ≪⊗≫
    -- k3°
    whiskerLeftIso d.evDual (whiskerLeftIso (𝟙 d.dual ⊗ₘ runitInv A) (whiskerRightIso (kR3 d N)
      ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫
        (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ≪⊗≫
    -- k4°
    whiskerLeftIso d.evDual (whiskerRightIso (runitInvTensor d.dual A)
      ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫
        (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫
        (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)) ≪⊗≫
    -- k5°
    whiskerRightIso (kR5 d)
      (assoc d.dual A (unitObj B) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫
        (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫
        (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫
        braid d.dual A ≫ d.coevDual) ≪⊗≫
    -- k6°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso (kR6 d)
        ((𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫
          (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫
          braid d.dual A ≫ d.coevDual))) ≪⊗≫
    -- k7°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge d.evDual d.evDual)
      (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫
        (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫
        (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual)) ≪⊗≫
    -- k8°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerRightIso (kR8 d N)
        ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫
          (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ P) ≫ braid d.dual A ≫ d.coevDual))) ≪⊗≫
    -- k9°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (𝟙 d.dual ⊗ₘ assocInv A d.dual A)
            (whiskerLeftIso (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A))
              (whiskerRightIso (kR9 d P) (braid d.dual A ≫ d.coevDual))))))) ≪⊗≫
    -- k10°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (𝟙 d.dual ⊗ₘ assocInv A d.dual A)
            (whiskerRightIso (kR10 d P)
              ((𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)))))) ≪⊗≫
    -- k11°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerRightIso (kR11 d P)
            ((𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫
              braid d.dual A ≫ d.coevDual))))) ≪⊗≫
    -- k12°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A))
        (whiskerRightIso (kR12 d P)
          ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫
            (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual)))) ≪⊗≫
    -- k13°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerRightIso (blockUnitMerge (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ P))
        (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫
          (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.coevDual))) ≪⊗≫
    -- k14°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerRightIso (kR14 d) d.coevDual)))) ≪⊗≫
    -- k15°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A)))
            (whiskerRightIso (pentagonInvPairMirror A d.dual A d.dual)
              (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))))) ≪⊗≫
    -- k16°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A)))
            (whiskerLeftIso (assoc A (d.dual ⊗ A) d.dual)
              (whiskerLeftIso (𝟙 A ⊗ₘ assoc d.dual A d.dual)
                (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual))
                  (whiskerRightIso (kR16 d)
                    ((lunit A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))))))) ≪⊗≫
    -- k17°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A)))
            (whiskerLeftIso (assoc A (d.dual ⊗ A) d.dual)
              (whiskerLeftIso (𝟙 A ⊗ₘ assoc d.dual A d.dual)
                (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual))
                  (whiskerLeftIso (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual))
                    (whiskerRightIso (leftTwoUnitorAssocInv A d.dual) d.coevDual))))))))) ≪⊗≫
    -- k18°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A)))
            (whiskerLeftIso (assoc A (d.dual ⊗ A) d.dual)
              (whiskerLeftIso (𝟙 A ⊗ₘ assoc d.dual A d.dual)
                (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual))
                  (whiskerLeftIso (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) (kR18 d))))))))) ≪⊗≫
    -- k19°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A)))
            (whiskerLeftIso (assoc A (d.dual ⊗ A) d.dual)
              (whiskerLeftIso (𝟙 A ⊗ₘ assoc d.dual A d.dual)
                (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual))
                  (whiskerRightIso (blockUnitMerge d.coevDual d.coevDual) (lunit (unitObj B)))))))))) ≪⊗≫
    -- k20°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (d.evDual ⊗ₘ d.evDual)
      (whiskerLeftIso ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))
        (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A))
          (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A)))
            (whiskerLeftIso (assoc A (d.dual ⊗ A) d.dual)
              (whiskerLeftIso (𝟙 A ⊗ₘ assoc d.dual A d.dual)
                (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual))
                  (whiskerLeftIso (d.coevDual ⊗ₘ d.coevDual) unitorsAgreeIso)))))))) ≪⊗≫
    Iso.refl _)

/-- `kappaHeadR` is `kappaHeadRD`, definitionally (the upper datum's projections are `d.evDual`, `d.coevDual`, `d.dual`). -/
theorem kappaHeadR_hom_eq : (kappaHeadR d N P).hom = (kappaHeadRD d N P).hom := rfl

end TwoDualizableData

end Cattrace
