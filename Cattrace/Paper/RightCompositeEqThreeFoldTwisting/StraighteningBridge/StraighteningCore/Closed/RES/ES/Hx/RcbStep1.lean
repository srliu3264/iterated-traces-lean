import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P116
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcrRES: the bridge of `rcbStep1` (G1 hand CRB, plan (b′) 2026-10-31; G12_RES_hex_bridges.md v3, BRIDGE_SPECS_RES.md)
The CAST step `rcbStep1` respells the crossing `cyc` of κ(w)'s word as `bp ≫ cycb` (the hexagon `hexRVar₁ d.dual A (d.dual ⊗ A)` with its
two `rebr` casts, at letter 8); its two κ-ends differ as 1-cells (CROSSINGS(cyc,b | bp,cycb,b)): κ(w) = `kL0` (15 steps) and κ(w′) = `kR1`
(17 steps) share their first six Σ-bricks — Σ(Ey,E8), Σ(C2,M), the box `M` moved past the crossing (two casts of κ(w), three of κ(w′)),
Σ(C2,E6), Σ(N,Cc) — and then part: κ(w) swaps `(Ca, Cc)` by the sink-centric brick and sorts the boxes, κ(w′) by the source-centric one,
moves `Cc` past `Eb`, sorts the boxes and ends with the cast `kR1Aux3`. The Bridge is the connecting run of kit cells through the common
point after the six shared bricks: κ(w)'s steps 15..7 read backwards, the step's cast re-spelled there (`rcbStep1_aux_cast6`,
`kL0Word6 ≅ kR1Word7`), then κ(w′)'s steps 8..17. The hex square is the far commutation of the cast past each shared brick (`sigma_far_comm`
where the brick is above the crossing, `whisker_exchange` with the associator where it is below) and, across the box's passage of the
crossing, the uniqueness of casts (`IsCast.ext`); κ(w)'s tail then cancels against its inverse.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcrRES

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

omit [SymmetricMonoidalBicategory B] in
/-- Lifting a commutation of two cells through a common `whiskerLeft` layer. -/
private theorem rcbStep1_aux_lift {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : p ≅ q} {y : q ≅ r} {y' : p ≅ s} {x' : s ≅ r}
    (h : x.hom ≫ y.hom = y'.hom ≫ x'.hom) :
    (whiskerLeftIso w x).hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').hom := by
  simp only [whiskerLeftIso_hom, ← whiskerLeft_comp, h]

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation: a Σ brick `σ` on two letters ABOVE the cast `τ` (the cast acts inside the rest). -/
private theorem rcbStep1_aux_farTop {a b c e e' : B} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S S' : b ⟶ c}
    (σ : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (τ : S ≅ S') :
    (whiskerLeftIso f₁ (whiskerLeftIso f₂ τ)).hom ≫ ((α_ f₁ f₂ S').symm ≪≫ whiskerRightIso σ S' ≪≫ α_ g₁ g₂ S').hom =
      ((α_ f₁ f₂ S).symm ≪≫ whiskerRightIso σ S ≪≫ α_ g₁ g₂ S).hom ≫ (whiskerLeftIso g₁ (whiskerLeftIso g₂ τ)).hom := by
  have h := sigma_far_comm σ τ.hom
  simp only [Category.assoc] at h
  simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using h.symm

omit [SymmetricMonoidalBicategory B] in
/-- Far commutation: the respelling `X : a ≅ b₁ ≫ b₂` (one crossing letter into two) past a brick `ρ` BELOW it (on the rest). -/
private theorem rcbStep1_aux_farBelow {Y W' W T : B} {a : Y ⟶ W} {b₁ : Y ⟶ W'} {b₂ : W' ⟶ W} {S S' : W ⟶ T} (X : a ≅ b₁ ≫ b₂) (ρ : S ≅ S') :
    (whiskerRightIso X S ≪≫ α_ b₁ b₂ S).hom ≫ (whiskerLeftIso b₁ (whiskerLeftIso b₂ ρ)).hom =
      (whiskerLeftIso a ρ).hom ≫ (whiskerRightIso X S' ≪≫ α_ b₁ b₂ S').hom := by
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← associator_naturality_right, ← Category.assoc, ← whisker_exchange, Category.assoc]

/-- The step's cast (`cyc ≅ bp ≫ cycb`, the hexagon with its two `rebr`s) re-spelled at the words after shared brick 1
(`kL0Word1`, `kR1Word1`; depth 8, the letters inferred). -/
private noncomputable def rcbStep1_aux_cast1 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL0Word1 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR1Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((rcbAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) (whiskerRightIso (hexRVar₁ d.dual A (d.dual ⊗ A)) ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≪≫ (rcbAux2 d M N P)) _ ≪≫ α_ _ _ _)))))))))

/-- The step's cast (`cyc ≅ bp ≫ cycb`, the hexagon with its two `rebr`s) re-spelled at the words after shared brick 2
(`kL0Word2`, `kR1Word2`; depth 8, the letters inferred). -/
private noncomputable def rcbStep1_aux_cast2 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL0Word2 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR1Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((rcbAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) (whiskerRightIso (hexRVar₁ d.dual A (d.dual ⊗ A)) ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≪≫ (rcbAux2 d M N P)) _ ≪≫ α_ _ _ _)))))))))

/-- The step's cast (`cyc ≅ bp ≫ cycb`, the hexagon with its two `rebr`s) re-spelled at the words after shared brick 4
(`kL0Word4`, `kR1Word5`; depth 9, the letters inferred). -/
private noncomputable def rcbStep1_aux_cast4 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL0Word4 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR1Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((rcbAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) (whiskerRightIso (hexRVar₁ d.dual A (d.dual ⊗ A)) ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≪≫ (rcbAux2 d M N P)) _ ≪≫ α_ _ _ _))))))))))

/-- The step's cast (`cyc ≅ bp ≫ cycb`, the hexagon with its two `rebr`s) re-spelled at the words after shared brick 5
(`kL0Word5`, `kR1Word6`; depth 9, the letters inferred). -/
private noncomputable def rcbStep1_aux_cast5 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL0Word5 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR1Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((rcbAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) (whiskerRightIso (hexRVar₁ d.dual A (d.dual ⊗ A)) ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≪≫ (rcbAux2 d M N P)) _ ≪≫ α_ _ _ _))))))))))

/-- The step's cast (`cyc ≅ bp ≫ cycb`, the hexagon with its two `rebr`s) re-spelled at the words after shared brick 6
(`kL0Word6`, `kR1Word7`; depth 9, the letters inferred). -/
private noncomputable def rcbStep1_aux_cast6 (d : TwoDualizableData A) (M N P : A ⟶ A) : Cattrace.TwoDualizableData.RcrRES.kL0Word6 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR1Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((rcbAux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) (whiskerRightIso (hexRVar₁ d.dual A (d.dual ⊗ A)) ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≪≫ (rcbAux2 d M N P)) _ ≪≫ α_ _ _ _))))))))))

/-- Shared brick 1, Σ(Ey,E8) above the crossing: the cast commutes past it. -/
private theorem rcbStep1_aux_far1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR1Step1 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL0Step1 d M N P).hom ≫ (rcbStep1_aux_cast1 d M N P).hom := by
  unfold rcbStep1 rcbStep1_aux_cast1 Cattrace.TwoDualizableData.RcrRES.kL0Step1 Cattrace.TwoDualizableData.RcrRES.kR1Step1
  exact rcbStep1_aux_farTop _ _

/-- Shared brick 2, Σ(C2,M) below the crossing: the cast commutes past it. -/
private theorem rcbStep1_aux_far2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep1_aux_cast1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR1Step2 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL0Step2 d M N P).hom ≫ (rcbStep1_aux_cast2 d M N P).hom := by
  unfold rcbStep1_aux_cast1 rcbStep1_aux_cast2 Cattrace.TwoDualizableData.RcrRES.kL0Step2 Cattrace.TwoDualizableData.RcrRES.kR1Step2
  exact rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_farBelow _ _))))))))

/-- The box `M` moved past the crossing: two casts of κ(w) (`kL0Step3`, `kL0Step4`) against three of κ(w′) (`kR1Step3`, `kR1Step4`,
`kR1Step5`); both composites are casts between the same words, so they agree (`IsCast.ext`). -/
private theorem rcbStep1_aux_castseg (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep1_aux_cast2 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR1Step3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR1Step4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR1Step5 d M N P).hom =
      (Cattrace.TwoDualizableData.RcrRES.kL0Step3 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kL0Step4 d M N P).hom ≫ (rcbStep1_aux_cast4 d M N P).hom := by
  have c2 : IsCastIso (rcbStep1_aux_cast2 d M N P) := by unfold rcbStep1_aux_cast2 rcbAux1 rcbAux2; kit_closure
  have c4 : IsCastIso (rcbStep1_aux_cast4 d M N P) := by unfold rcbStep1_aux_cast4 rcbAux1 rcbAux2; kit_closure
  have r3 : IsCastIso (Cattrace.TwoDualizableData.RcrRES.kR1Step3 d M N P) := by unfold Cattrace.TwoDualizableData.RcrRES.kR1Step3; kit_closure
  have r4 : IsCastIso (Cattrace.TwoDualizableData.RcrRES.kR1Step4 d M N P) := by unfold Cattrace.TwoDualizableData.RcrRES.kR1Step4; kit_closure
  have r5 : IsCastIso (Cattrace.TwoDualizableData.RcrRES.kR1Step5 d M N P) := by unfold Cattrace.TwoDualizableData.RcrRES.kR1Step5; kit_closure
  have l3 : IsCastIso (Cattrace.TwoDualizableData.RcrRES.kL0Step3 d M N P) := by unfold Cattrace.TwoDualizableData.RcrRES.kL0Step3; kit_closure
  have l4 : IsCastIso (Cattrace.TwoDualizableData.RcrRES.kL0Step4 d M N P) := by unfold Cattrace.TwoDualizableData.RcrRES.kL0Step4; kit_closure
  exact IsCast.ext (IsCast.comp c2 (IsCast.comp r3 (IsCast.comp r4 r5))) (IsCast.comp l3 (IsCast.comp l4 c4))

/-- Shared brick 5, Σ(C2,E6) below the crossing (κ(w)'s step 5, κ(w′)'s step 6). -/
private theorem rcbStep1_aux_far5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep1_aux_cast4 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR1Step6 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL0Step5 d M N P).hom ≫ (rcbStep1_aux_cast5 d M N P).hom := by
  unfold rcbStep1_aux_cast4 rcbStep1_aux_cast5 Cattrace.TwoDualizableData.RcrRES.kL0Step5 Cattrace.TwoDualizableData.RcrRES.kR1Step6
  exact rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_farBelow _ _)))))))))

/-- Shared brick 6, Σ(N,Cc) above the crossing (κ(w)'s step 6, κ(w′)'s step 7). -/
private theorem rcbStep1_aux_far6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep1_aux_cast5 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR1Step7 d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kL0Step6 d M N P).hom ≫ (rcbStep1_aux_cast6 d M N P).hom := by
  unfold rcbStep1_aux_cast5 rcbStep1_aux_cast6 Cattrace.TwoDualizableData.RcrRES.kL0Step6 Cattrace.TwoDualizableData.RcrRES.kR1Step7
  exact rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_lift _ (rcbStep1_aux_farTop _ _))))

/-- **Bridge of `rcbStep1`**: κ(w)'s end word ≅ κ(w′)'s end word — κ(w)'s steps 15..7 read backwards (Σ(Ca,Ed), Σ(Ca,P), Σ(Ed,P), Σ(Ca,N),
Σ(Ca,M), Σ(N,M), Σ(Ed,M), Σ(P,M), the sink-centric Σ(Ca,Cc), all undone), the step's hexagon cast `cyc ≅ bp ≫ cycb` at the common point
(`rcbStep1_aux_cast6 : kL0Word6 ≅ kR1Word7`), then κ(w′)'s steps 8..17 (the source-centric Σ(Ca,Cc), Σ(Eb,Cc), the seven box moves, the
cast `kR1Aux3`). All kit cells of the κ-runs and the step's own cast; no placeholder. -/
noncomputable def Bridge_rcbStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    Cattrace.TwoDualizableData.RcrRES.kL0Word15 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR1Word17 d M N P :=
  (Cattrace.TwoDualizableData.RcrRES.kL0Step15 d M N P).symm ≪≫ (Cattrace.TwoDualizableData.RcrRES.kL0Step14 d M N P).symm ≪≫ (Cattrace.TwoDualizableData.RcrRES.kL0Step13 d M N P).symm ≪≫ (Cattrace.TwoDualizableData.RcrRES.kL0Step12 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step11 d M N P).symm ≪≫ (Cattrace.TwoDualizableData.RcrRES.kL0Step10 d M N P).symm ≪≫ (Cattrace.TwoDualizableData.RcrRES.kL0Step9 d M N P).symm ≪≫ (Cattrace.TwoDualizableData.RcrRES.kL0Step8 d M N P).symm ≪≫
    (Cattrace.TwoDualizableData.RcrRES.kL0Step7 d M N P).symm ≪≫ rcbStep1_aux_cast6 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR1Step8 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR1Step9 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR1Step10 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR1Step11 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR1Step12 d M N P ≪≫
    Cattrace.TwoDualizableData.RcrRES.kR1Step13 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR1Step14 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR1Step15 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR1Step16 d M N P ≪≫ Cattrace.TwoDualizableData.RcrRES.kR1Step17 d M N P

/-- **The hex square of `rcbStep1`**: the step followed by κ(w′) equals κ(w) followed by the Bridge — the cast passes the six shared bricks
(far commutations, the cast segment by the uniqueness of casts), then κ(w)'s tail cancels against its inverse in the Bridge. -/
@[reassoc]
theorem hex_rcbStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep1 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR1C d M N P).hom =
      (Cattrace.TwoDualizableData.RcrRES.kL0C d M N P).hom ≫ (Bridge_rcbStep1 d M N P).hom := by
  unfold Bridge_rcbStep1 Cattrace.TwoDualizableData.RcrRES.kL0C Cattrace.TwoDualizableData.RcrRES.kR1C
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% rcbStep1_aux_far1, reassoc_of% rcbStep1_aux_far2, reassoc_of% rcbStep1_aux_castseg, reassoc_of% rcbStep1_aux_far5,
    reassoc_of% rcbStep1_aux_far6]

end

end RcrRES

end TwoDualizableData

end Cattrace
