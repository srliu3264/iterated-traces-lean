import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Quasistrict

/-! # The 2-unitors at `(I, T)` agree through `υ_I`: the `T`-context form of `lem_unit_equivalences_agree` (`XiCoreK5bS2bR_UnitPsi`)

Blocked coherence leaf (G4 worker, 2026-10-27, for the unit layer `xcK5b_s2b_R_unit` of K5b S2b-R; the lead's decision (A) of
10:45Z). Let `B` be a monoidal bicategory (`Cattrace.MonoidalBicategory`; the weakest instance: no braiding, no axiom of `B` is used in
the statement), `I` its unit, `T` a 0-cell, `L_T : I ⊗ T → T` the left unitor with its pseudonaturality 2-cell `L_{L_T} = lunitNat (lunit T) :
(U_I ⊗ L_T) ⊙ L_T ≅ L_{I⊗T} ⊙ L_T`, `λ_{I,T} = leftTwoUnitor I T : L_I ⊗ U_T ≅ a_{I,I,T} ⊙ L_{I⊗T}` and
`μ_{I,T} = middleTwoUnitor I T : R_I ⊗ U_T ≅ a_{I,I,T} ⊙ (U_I ⊗ L_T)` Stay's 2-unitors, and `υ_I = unitorsAgree : L_I ⇒ R_I` the
invertible 2-cell of DAG node `lem_unit_equivalences_agree` (`Cattrace.Bicategory.Monoidal.UnitorsAgree`, Kelly's argument at `T = I`).

**Statement (in words).** The composite `(R_I ⊗ U_T) ⊙ L_T ⇒ (L_I ⊗ U_T) ⊙ L_T` given by `μ_{I,T} ▷ L_T`, then `a_{I,I,T} ◁ L_{L_T}`
(through `a_{I,I,T} ⊙ (U_I ⊗ L_T) ⊙ L_T` and `a_{I,I,T} ⊙ L_{I⊗T} ⊙ L_T`), then `λ_{I,T}⁻¹ ▷ L_T`, equals `(υ_I⁻¹ ⊗ U_T) ▷ L_T`
(`trWhisk (unitorsAgreeIso).symm T`); the associators `a°` of `B` are inserted where the bracketing requires. Equivalently, since `L_T` is
an equivalence: the 2-cell `L_I ⊗ U_T ⇒ R_I ⊗ U_T` obtained from `λ_{I,T} ; (a ◁ θ₁^T⁻¹) ; μ_{I,T}⁻¹`, with `θ₁^T : U_I ⊗ L_T ≅ L_{I⊗T}`
the right cancellation of `L_{L_T}` along `L_T`, is `υ_I ⊗ U_T`. 1-categorical shadow: `ρ_1 ⊗ 1_T = α ; (1 ⊗ λ_T) = α ; λ_{1⊗T} = λ_1 ⊗ 1_T`,
Kelly's argument with the rest `T`, which for `T = 1` is the proof that `λ_1 = ρ_1`.

**Why it is true.** Both sides are invertible 2-cells between the same two coherence 1-cells `(R_I ⊗ U_T) ⊙ L_T` and `(L_I ⊗ U_T) ⊙ L_T`
of `B((I ⊗ I) ⊗ T, T)`, built from the structure 2-cells of the monoidal bicategory alone: the 2-unitors `λ_{I,T}`, `μ_{I,T}`, the
pseudonaturality 2-cell `L_{L_T}`, and `υ_I`, which is itself a composite of `λ_{I,I}`, `μ_{I,I}`, `L_{L_I}`, `R_{L_I}`, `R_{R_I}`, the
units and counits of `L_I` and `R_{I⊗I}` and the associators and unitors of `B` (`unitorsAgree_eq`). Formed in the free monoidal
bicategory on the one generator `T` (hence in the free symmetric monoidal bicategory `S {T}`), they are two 2-cells between the same
parallel coherence 1-cells, so they agree by the coherence theorem for (symmetric) monoidal bicategories: DAG nodes
`gurski_osorno_cor_coherenceset` (Gurski–Osorno, Theorem coherencesmb and Corollary coherenceset: in `S X` every diagram of 2-cells
commutes) and `gurski_thm_coherence_gray_monoid` (Gordon–Power–Street, Gurski: every monoidal bicategory is equivalent to a Gray
monoid); the strict monoidal functor sending the generator to `T` carries them to the two sides in `B`. This is the same class of
input as the blocked unit leaves `braidUnitZeta_agree` (`lem_braiding_unit_2cells_agree`) and `braidNat_lunitFirst`
(`lem_braiding_naturality_lunit_first`), and it is blocked on the same question (coord/HUMAN.md question 1).

**The case `T = I` holds by the definitions, and is verified in Lean** (`Cattrace.Bicategory.Monoidal.UnitorsAgree`; the check
`lean/.sandbox/G4/xi/s2brunit/probe/PsiI.lean`, 0 sorry, 2026-10-27: `trWhisk_unitorsAgree_eq_step₂ : trWhisk unitorsAgreeIso I =
unitorsAgreeStep₂` and the instance `T := unitObj B` of the statement below as an `example`): `θ₁^I = unitorsAgreeStep₁` with
`θ₁ ▷ L_I = L_{L_I}` (`whiskerRight_rightCancel`), `θ₂ = unitorsAgreeStep₂ = λ_{I,I} ; (a ◁ θ₁⁻¹) ; μ_{I,I}⁻¹`, and `υ_I ⊗ U_I = θ₂`
because `R_{I⊗I} ◁ υ_I = θ₃ = R_{L_I}⁻¹ ; (θ₂ ▷ R_I) ; R_{R_I}` (`whiskerLeft_leftCancel`), so by the naturality of `R` at `υ_I`
(`runitNat_natural`) `(υ_I ⊗ U_I) ▷ R_I ; R_{R_I} = R_{L_I} ; (R_{I⊗I} ◁ υ_I) = θ₂ ▷ R_I ; R_{R_I}`, and `R_I` is an equivalence
(`rightCancel_whiskerRight`). So the statement is the family over `T` of a landed fact, as `braidUnitU_tensor` is of `braidUnitU`.

**Unlike the braided unit leaves, this one has a known derivation from the axioms.** `braidUnitZeta_agree` and `braidNat_lunitFirst`
have no route from Stay's axioms (no axiom of his definition constrains the braiding at the unit); the present statement is a law of the
monoidal structure alone, for which Stay's unit equations U1–U4 are a complete set (they are Gurski's axioms for a monoidal bicategory,
whose coherence theorem is proved from them), so it is dischargeable by the derivation sketched next, at the cost stated there; whether
a hand attempts it is the lead's decision after the delivery, and discharging it later touches no consumer.

**The derivation from Stay's axioms (option (B) of the lead's decision; not taken now: ≈ 4–6 h with risk, outside the braided content of S2b-R).**
Whisker both sides into `U_I ⊗ −` (faithful on 2-cells, `tensorLeft_unit_map₂_injective`); the unit equations `unit_XIZW` (U2) and
`unit_XYIW` (U3) at the objects `(I, I, I, T)` express `U_I ⊗ λ_{I,T}` and `U_I ⊗ μ_{I,T}` through the common pentagonator
`π_{I,I,I,T}`, `μ_{I,I⊗T}`, `μ_{I⊗I,T}`, `μ_{I,I} ⊗ U_T`, `ρ_{I,I} ⊗ U_T` and the naturalities of `a` at `(U_I, L_I, U_T)`, `(R_I, U_I, U_T)`,
`(U_I, R_I, U_T)`, `(U_I, U_I, L_T)`; the pentagonators cancel against `U_I ⊗ (a ◁ θ₁^T⁻¹)` by the interchange law; what remains is
compared with `(U_I ⊗ υ_I) ⊗ U_T` through the modification axioms of `μ` and `λ` along `L_I` and `R_I` in the first slot
(`middleTwoUnitor_isModif`, `leftTwoUnitor_isModif`), `unit_IYZW` (U1) at `(I, I, I, T)` for `λ_{I,I} ⊗ U_T`, and the definition of
`υ_I` through `θ₃`.

**Consumers.** The unit layer of K5b S2b-R, `xcK5b_s2b_R_unit` (`XiCoreK5bS2bR_Unit`), through the comparison (b') of the two
`I`-strand crossings `unitCross I T` (FuseCore, built on `u_I = braidUnitUIso I`) and `xcK5b_s3_unitCross I T` (XiCoreK5bS3a, built on
`ζ_I = braidUnitZetaIso I`): with `ζ_I = (b_{I,I} ◁ υ_I) ; u_I ; υ_I` (`braidUnitZeta_eq_conj`, from the leaf `braidUnitZeta_agree`), the two
`υ_I`'s are absorbed by this lemma into `μ_{I,T}`, `λ_{I,T}` and `L_{L_T}`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.Quasistrict

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-! ### The cast calculus of the quasistrict model closes the leaf (coord/HUMAN.md Q1, option (B), 2026-10-30)

Under Schommer-Pries's quasistrict model (`coord/changes/quasistrict.md`) every structure 2-cell of the monoidal bicategory that this
statement is made of is a cast — `eqToIso` of a strictness equation (`Cattrace.Bicategory.Monoidal.Quasistrict`: `isCast_middleTwoUnitor`,
`isCast_leftTwoUnitor`, `isCast_lunitNat`, the associators of `⊙` under `Bicategory.Strict`) — and so is `υ_I`, NOT because its endpoints
`L_I`, `R_I` are casts (a 2-cell between two casts is not a cast by its type alone) but because its DEFINITION is a composite of casts:
the cancellations `leftCancel`/`rightCancel` along the unit equivalences are composites of unitors, associators, the units/counits of
`L_I`, `R_{I⊗I}` (casts: `isCast_lunitEquiv_unit`, `isCast_runitEquiv_counit`) and the cell cancelled. Two casts between the same 1-cells
are equal (`IsCast.ext`). The former coherence route (Gurski–Osorno) and the U1–U4 derivation are superseded. -/

/-- The left cancellation of a cast along an equivalence with a cast counit is a cast (`leftCancel` is a composite of unitors,
associators, the whiskered counit and the whiskered cell). -/
theorem isCast_leftCancel {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} {ε : e' ≫ e ≅ 𝟙 Y} (hε : IsCastIso ε) {g h : Y ⟶ W}
    {θ : e ≫ g ⟶ e ≫ h} (hθ : IsCast θ) : IsCast (Bicategory.leftCancel ε θ) := by
  unfold Bicategory.leftCancel
  exact (IsCastIso.leftUnitor g).inv.comp ((hε.inv.whiskerRight g).comp ((IsCastIso.associator e' e g).comp
    ((hθ.whiskerLeft e').comp (((IsCastIso.associator e' e h).inv).comp ((hε.whiskerRight h).comp (IsCastIso.leftUnitor h))))))

/-- The right cancellation of a cast along an equivalence with a cast unit is a cast. -/
theorem isCast_rightCancel {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} {η : 𝟙 X ≅ e ≫ e'} (hη : IsCastIso η) {g h : W ⟶ X}
    {θ : g ≫ e ⟶ h ≫ e} (hθ : IsCast θ) : IsCast (Bicategory.rightCancel η θ) := by
  unfold Bicategory.rightCancel
  exact (IsCastIso.rightUnitor g).inv.comp ((hη.whiskerLeft g).comp (((IsCastIso.associator g e e').inv).comp
    ((hθ.whiskerRight e').comp ((IsCastIso.associator h e e').comp ((hη.inv.whiskerLeft h).comp (IsCastIso.rightUnitor h))))))

/-- `θ₁ : U_I ⊗ L_I ≅ L_{I⊗I}` is a cast. -/
theorem isCast_unitorsAgreeStep₁ : IsCastIso (unitorsAgreeStep₁ (B := B)) := by
  show IsCast (Bicategory.rightCancel _ (lunitNat (lunit (unitObj B))).hom)
  exact isCast_rightCancel (isCast_lunitEquiv_unit _) (isCast_lunitNat _)

/-- `θ₂ : L_I ⊗ U_I ≅ R_I ⊗ U_I` is a cast. -/
theorem isCast_unitorsAgreeStep₂ : IsCastIso (unitorsAgreeStep₂ (B := B)) :=
  (isCast_leftTwoUnitor _ _).trans ((isCast_unitorsAgreeStep₁.symm.whiskerLeftIso _).trans (isCast_middleTwoUnitor _ _).symm)

/-- `θ₃ : R_{I⊗I} ⊙ L_I ≅ R_{I⊗I} ⊙ R_I` is a cast. -/
theorem isCast_unitorsAgreeStep₃ : IsCastIso (unitorsAgreeStep₃ (B := B)) :=
  (isCast_runitNat _).symm.trans ((isCast_unitorsAgreeStep₂.whiskerRightIso _).trans (isCast_runitNat _))

/-- `υ_I = unitorsAgreeIso : L_I ≅ R_I` is a cast (from its definition). -/
theorem isCast_unitorsAgreeIso : IsCastIso (unitorsAgreeIso (B := B)) := by
  show IsCast (Bicategory.leftCancel _ unitorsAgreeStep₃.hom)
  exact isCast_leftCancel (isCast_runitEquiv_counit _) isCast_unitorsAgreeStep₃

/-- **The 2-unitors at `(I, T)` agree through `υ_I`** (see the module docstring): `μ_{I,T} ▷ L_T ; a° ; (a_{I,I,T} ◁ L_{L_T}) ; a°⁻¹ ;
(λ_{I,T}⁻¹ ▷ L_T) = (υ_I⁻¹ ⊗ U_T) ▷ L_T`, as 2-cells `(R_I ⊗ U_T) ⊙ L_T ⇒ (L_I ⊗ U_T) ⊙ L_T`. Formerly a blocked coherence leaf (coord/HUMAN.md question 1); proved by the cast calculus of the quasistrict model (option (B)). -/
theorem xcK5b_s2b_R_unit_psi (T : B) :
    (middleTwoUnitor (unitObj B) T).hom ▷ lunit T ≫ (α_ _ _ _).hom ≫
      assoc (unitObj B) (unitObj B) T ◁ (lunitNat (lunit T)).hom ≫ (α_ _ _ _).inv ≫
      (leftTwoUnitor (unitObj B) T).inv ▷ lunit T =
    (trWhisk (unitorsAgreeIso (B := B)).symm T).hom ▷ lunit T := by
  apply IsCast.ext
  · exact ((isCast_middleTwoUnitor _ _).whiskerRight _).comp ((IsCastIso.associator _ _ _).comp
      (((isCast_lunitNat _).whiskerLeft _).comp (((IsCastIso.associator _ _ _).inv).comp
        ((isCast_leftTwoUnitor _ _).inv.whiskerRight _))))
  · exact (IsCastIso.tensor_map₂_prod isCast_unitorsAgreeIso.symm (IsCastIso.refl _)).whiskerRight _

end MonoidalBicategory

end Cattrace
