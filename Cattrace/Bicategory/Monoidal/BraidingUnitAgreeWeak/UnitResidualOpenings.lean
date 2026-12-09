import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidPseudonatAtUnitRefs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp

/-!
# C2, part (v): the unitor-naturality letters at composite 1-cells, opened at the stock

DAG node `lem_braiding_unit_agree_weak_unit_residual` (G3, hand NL; the C2 plan in the node's note, step (v)). The written (M)
(`braidUnitAgreeW_iff_M_stock`) contains the classes `lHatBR β` of `L_{b⊙R_I}` and `rHatBL β` of `R_{b⊙L_I}` (the letters Ψ1, Ψ'1). The
pseudonaturality 2-cell of a unitor at a composite is the pasting of its 2-cells at the factors through the tensorator (`lunitNat_comp_hom`,
`runitNat_comp_hom`, `UnitNatComp`): `L_{b⊙R_I} = (χ ▷ L_I) ; α ; ((U⊗b) ◁ L_{R_I}) ; α⁻¹ ; (L_b ▷ R_I) ; α`. Read at the stock with the forced
references (`relClass_forced`), this gives

* `lHatBR_eq : lHatBR β = chiHat β ≪≫ lHatRI ≪≫ lHatB β ≪≫ mLBR β`, `rHatBL_eq : rHatBL β = chiHat' β ≪≫ rHatLI ≪≫ rHatB β ≪≫ mRBL β`,

where `mLBR β`, `mRBL β` are the mismatch classes of the forced end reference against the stock reference of the target word (`refLbR β`,
`refRbL β`) — loops of stock references, evaluated in C2 (i) together with `mStock`. The contexts `U ⊗ b`, `b ⊗ U` are the identity
(`autTransport_ub`, `autTransport_bu`).

Conventions as in `BraidPseudonatAtUnitRefs`; `I := unitObj B`; names of `LetterStock`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory LetterStock

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-! ### The pasting of a unitor-naturality cell at a composite, as an isomorphism -/

/-- `lunitNat_comp_hom` as an equation of isomorphisms. -/
theorem lunitNat_comp_iso {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    lunitNat (f ≫ g) =
      whiskerRightIso (tensorLeftComp (unitObj B) f g).symm (lunit Z) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ f) (lunitNat g) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (lunitNat f) g ≪≫ α_ _ _ _ := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom]
  exact lunitNat_comp_hom f g

/-- `runitNat_comp_hom` as an equation of isomorphisms. -/
theorem runitNat_comp_iso {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    runitNat (f ≫ g) =
      whiskerRightIso (tensorRightComp f g (unitObj B)).symm (runit Z) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (f ⊗ₘ 𝟙 (unitObj B)) (runitNat g) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (runitNat f) g ≪≫ α_ _ _ _ := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom]
  exact runitNat_comp_hom f g

/-- `L_{b⊙R_I}` as the chain of its six letters, the tensorator written as `braidUnitUChi I`. -/
theorem lunitNat_bR_eq_chain :
    lunitNat (braid I I ≫ runit I) =
      whiskerRightIso (braidUnitUChi I) (lunit I) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 I ⊗ₘ braid I I) (lunitNat (runit I)) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (lunitNat (braid I I)) (runit I) ≪≫ α_ _ _ _ := by
  rw [lunitNat_comp_iso]
  unfold braidUnitUChi
  rw [tensorLeft_mapComp_eq]

/-- `R_{b⊙L_I}` as the chain of its six letters, the tensorator written as `braidUnitZetaChi I`. -/
theorem runitNat_bL_eq_chain :
    runitNat (braid I I ≫ lunit I) =
      whiskerRightIso (braidUnitZetaChi I) (runit I) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) (runitNat (lunit I)) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (runitNat (braid I I)) (lunit I) ≪≫ α_ _ _ _ := by
  rw [runitNat_comp_iso]
  unfold braidUnitZetaChi
  rw [tensorRight_mapComp_eq]

/-! ### The three letters of each chain as classes (generic base `V`, references with a base change `κ`) -/

section Letters
variable {V : unitObj B ⊗ (unitObj B ⊗ unitObj B) ⟶ unitObj B} {V' : unitObj B ⟶ unitObj B ⊗ (unitObj B ⊗ unitObj B)}
  (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)

/-- `χ ▷ L_I` is the letter class of `χ` (right whisker, base change). -/
theorem chiL_class (ρ₁ : 𝟙 I ⊗ₘ (braid I I ≫ runit I) ≅ lunit (I ⊗ I)) (ρ₂ : (𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I) ≅ lunit (I ⊗ I))
    (κ : lunit (I ⊗ I) ≫ lunit I ≅ V) :
    relClass εV (whiskerRightIso ρ₁ (lunit I) ≪≫ κ) (whiskerRightIso ρ₂ (lunit I) ≪≫ κ) (whiskerRightIso (braidUnitUChi I) (lunit I)) =
      relClass lunitIICounit ρ₁ ρ₂ (braidUnitUChi I) := by
  rw [relClass_base_change (compCounit lunitIICounit lunitICounit) εV (compUnit lunitIIUnit lunitIUnit) κ, relClass_whiskerRight]

/-- `(U ⊗ b) ◁ L_{R_I}` is the transport along `U ⊗ b` of the letter class of `L_{R_I}` (base `L_{I⊗I} ⊙ R_I`). -/
theorem lRI_ctx_class (ρ₁ : (𝟙 I ⊗ₘ runit I) ≫ lunit I ≅ lunit (I ⊗ I) ≫ runit I) (ρ₂ : lunit (I ⊗ I) ≫ runit I ≅ lunit (I ⊗ I) ≫ runit I)
    (κ : (𝟙 I ⊗ₘ braid I I) ≫ (lunit (I ⊗ I) ≫ runit I) ≅ V) :
    relClass εV (whiskerLeftIso (𝟙 I ⊗ₘ braid I I) ρ₁ ≪≫ κ) (whiskerLeftIso (𝟙 I ⊗ₘ braid I I) ρ₂ ≪≫ κ)
        (whiskerLeftIso (𝟙 I ⊗ₘ braid I I) (lunitNat (runit I))) =
      autTransport ubCounit (relClass baseLRCounit ρ₁ ρ₂ (lunitNat (runit I))) := by
  rw [relClass_base_change (compCounit ubCounit baseLRCounit) εV (compUnit ubUnit baseLRUnit) κ, relClass_whiskerLeft]

/-- `L_b ▷ R_I` is the letter class of `L_b` (base `L_{I⊗I}`; right whisker, base change). -/
theorem lb_whiskerR_class (ρ₁ : (𝟙 I ⊗ₘ braid I I) ≫ lunit (I ⊗ I) ≅ lunit (I ⊗ I)) (ρ₂ : lunit (I ⊗ I) ≫ braid I I ≅ lunit (I ⊗ I))
    (κ : lunit (I ⊗ I) ≫ runit I ≅ V) :
    relClass εV (whiskerRightIso ρ₁ (runit I) ≪≫ κ) (whiskerRightIso ρ₂ (runit I) ≪≫ κ) (whiskerRightIso (lunitNat (braid I I)) (runit I)) =
      relClass lunitIICounit ρ₁ ρ₂ (lunitNat (braid I I)) := by
  rw [relClass_base_change (compCounit lunitIICounit runitICounit) εV (compUnit lunitIIUnit runitIUnit) κ, relClass_whiskerRight]

/-- **`L_{b⊙R_I}` summed with forced references** (generic base): `cl(ρ₀⁻¹ ; L_{b⊙R_I} ; ρ₆) = χ̂ + tr_{U⊗b}(L̂_{R_I}) + L̂_b`, the three `α_` at class 0. -/
theorem lunitNat_bR_total (ρχ₁ : 𝟙 I ⊗ₘ (braid I I ≫ runit I) ≅ lunit (I ⊗ I)) (ρχ₂ : (𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I) ≅ lunit (I ⊗ I))
    (ρl₁ : (𝟙 I ⊗ₘ runit I) ≫ lunit I ≅ lunit (I ⊗ I) ≫ runit I) (ρl₂ : lunit (I ⊗ I) ≫ runit I ≅ lunit (I ⊗ I) ≫ runit I)
    (ρb₁ : (𝟙 I ⊗ₘ braid I I) ≫ lunit (I ⊗ I) ≅ lunit (I ⊗ I)) (ρb₂ : lunit (I ⊗ I) ≫ braid I I ≅ lunit (I ⊗ I))
    (ρ₀ : (𝟙 I ⊗ₘ (braid I I ≫ runit I)) ≫ lunit I ≅ V) (ρ₁ : _ ≅ V) (ρ₂ : _ ≅ V) (ρ₃ : _ ≅ V) (ρ₄ : _ ≅ V) (ρ₅ : _ ≅ V)
    (ρ₆ : lunit (I ⊗ I) ≫ (braid I I ≫ runit I) ≅ V)
    (h₁ : ρ₁ = whiskerRightIso ρχ₂ (lunit I) ≪≫ ((whiskerRightIso ρχ₁ (lunit I)).symm ≪≫ ρ₀))
    (h₂ : ρ₂ = (α_ (𝟙 I ⊗ₘ braid I I) (𝟙 I ⊗ₘ runit I) (lunit I)).symm ≪≫ ρ₁)
    (h₃ : ρ₃ = whiskerLeftIso (𝟙 I ⊗ₘ braid I I) ρl₂ ≪≫ ((whiskerLeftIso (𝟙 I ⊗ₘ braid I I) ρl₁).symm ≪≫ ρ₂))
    (h₄ : ρ₄ = (α_ (𝟙 I ⊗ₘ braid I I) (lunit (I ⊗ I)) (runit I)).symm.symm ≪≫ ρ₃)
    (h₅ : ρ₅ = whiskerRightIso ρb₂ (runit I) ≪≫ ((whiskerRightIso ρb₁ (runit I)).symm ≪≫ ρ₄))
    (h₆ : ρ₆ = (α_ (lunit (I ⊗ I)) (braid I I) (runit I)).symm ≪≫ ρ₅) :
    relClass εV ρ₀ ρ₆ (lunitNat (braid I I ≫ runit I)) =
      relClass lunitIICounit ρχ₁ ρχ₂ (braidUnitUChi I) ≪≫ autTransport ubCounit (relClass baseLRCounit ρl₁ ρl₂ (lunitNat (runit I))) ≪≫
        relClass lunitIICounit ρb₁ ρb₂ (lunitNat (braid I I)) := by
  rw [lunitNat_bR_eq_chain, relClass_trans εV ρ₀ ρ₁ ρ₆, relClass_trans εV ρ₁ ρ₂ ρ₆, relClass_trans εV ρ₂ ρ₃ ρ₆, relClass_trans εV ρ₃ ρ₄ ρ₆,
    relClass_trans εV ρ₄ ρ₅ ρ₆]
  subst h₁ h₂ h₃ h₄ h₅ h₆
  rw [relClass_forced εV _ _ _ _ (chiL_class εV ρχ₁ ρχ₂), relClass_self_tgt, relClass_forced εV _ _ _ _ (lRI_ctx_class εV ρl₁ ρl₂),
    relClass_self_tgt, relClass_forced εV _ _ _ _ (lb_whiskerR_class εV ρb₁ ρb₂), relClass_self_tgt]
  simp only [Iso.refl_trans, Iso.trans_refl]

end Letters

section Letters'
variable {V : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B} {V' : unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B}
  (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)

/-- `χ' ▷ R_I` is the letter class of `χ'`. -/
theorem chiR_class (ρ₁ : (braid I I ≫ lunit I) ⊗ₘ 𝟙 I ≅ runit (I ⊗ I)) (ρ₂ : (braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ runit (I ⊗ I))
    (κ : runit (I ⊗ I) ≫ runit I ≅ V) :
    relClass εV (whiskerRightIso ρ₁ (runit I) ≪≫ κ) (whiskerRightIso ρ₂ (runit I) ≪≫ κ) (whiskerRightIso (braidUnitZetaChi I) (runit I)) =
      relClass runitIICounit ρ₁ ρ₂ (braidUnitZetaChi I) := by
  rw [relClass_base_change (compCounit runitIICounit runitICounit) εV (compUnit runitIIUnit runitIUnit) κ, relClass_whiskerRight]

/-- `(b ⊗ U) ◁ R_{L_I}` is the transport along `b ⊗ U` of the letter class of `R_{L_I}` (base `R_{I⊗I} ⊙ R_I`). -/
theorem rLI_ctx_class (ρ₁ : (lunit I ⊗ₘ 𝟙 I) ≫ runit I ≅ runit (I ⊗ I) ≫ runit I) (ρ₂ : runit (I ⊗ I) ≫ lunit I ≅ runit (I ⊗ I) ≫ runit I)
    (κ : (braid I I ⊗ₘ 𝟙 I) ≫ (runit (I ⊗ I) ≫ runit I) ≅ V) :
    relClass εV (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) ρ₁ ≪≫ κ) (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) ρ₂ ≪≫ κ)
        (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) (runitNat (lunit I))) =
      autTransport buCounit (relClass baseRRCounit ρ₁ ρ₂ (runitNat (lunit I))) := by
  rw [relClass_base_change (compCounit buCounit baseRRCounit) εV (compUnit buUnit baseRRUnit) κ, relClass_whiskerLeft]

/-- `R_b ▷ L_I` is the letter class of `R_b` (base `R_{I⊗I}`; right whisker, base change). -/
theorem rb_whiskerR_class (ρ₁ : (braid I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I) ≅ runit (I ⊗ I)) (ρ₂ : runit (I ⊗ I) ≫ braid I I ≅ runit (I ⊗ I))
    (κ : runit (I ⊗ I) ≫ lunit I ≅ V) :
    relClass εV (whiskerRightIso ρ₁ (lunit I) ≪≫ κ) (whiskerRightIso ρ₂ (lunit I) ≪≫ κ) (whiskerRightIso (runitNat (braid I I)) (lunit I)) =
      relClass runitIICounit ρ₁ ρ₂ (runitNat (braid I I)) := by
  rw [relClass_base_change (compCounit runitIICounit lunitICounit) εV (compUnit runitIIUnit lunitIUnit) κ, relClass_whiskerRight]

/-- **`R_{b⊙L_I}` summed with forced references** (generic base): `cl(ρ₀⁻¹ ; R_{b⊙L_I} ; ρ₆) = χ̂' + tr_{b⊗U}(R̂_{L_I}) + R̂_b`. -/
theorem runitNat_bL_total (ρχ₁ : (braid I I ≫ lunit I) ⊗ₘ 𝟙 I ≅ runit (I ⊗ I)) (ρχ₂ : (braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ runit (I ⊗ I))
    (ρl₁ : (lunit I ⊗ₘ 𝟙 I) ≫ runit I ≅ runit (I ⊗ I) ≫ runit I) (ρl₂ : runit (I ⊗ I) ≫ lunit I ≅ runit (I ⊗ I) ≫ runit I)
    (ρb₁ : (braid I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I) ≅ runit (I ⊗ I)) (ρb₂ : runit (I ⊗ I) ≫ braid I I ≅ runit (I ⊗ I))
    (ρ₀ : ((braid I I ≫ lunit I) ⊗ₘ 𝟙 I) ≫ runit I ≅ V) (ρ₁ : _ ≅ V) (ρ₂ : _ ≅ V) (ρ₃ : _ ≅ V) (ρ₄ : _ ≅ V) (ρ₅ : _ ≅ V)
    (ρ₆ : runit (I ⊗ I) ≫ (braid I I ≫ lunit I) ≅ V)
    (h₁ : ρ₁ = whiskerRightIso ρχ₂ (runit I) ≪≫ ((whiskerRightIso ρχ₁ (runit I)).symm ≪≫ ρ₀))
    (h₂ : ρ₂ = (α_ (braid I I ⊗ₘ 𝟙 I) (lunit I ⊗ₘ 𝟙 I) (runit I)).symm ≪≫ ρ₁)
    (h₃ : ρ₃ = whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) ρl₂ ≪≫ ((whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) ρl₁).symm ≪≫ ρ₂))
    (h₄ : ρ₄ = (α_ (braid I I ⊗ₘ 𝟙 I) (runit (I ⊗ I)) (lunit I)).symm.symm ≪≫ ρ₃)
    (h₅ : ρ₅ = whiskerRightIso ρb₂ (lunit I) ≪≫ ((whiskerRightIso ρb₁ (lunit I)).symm ≪≫ ρ₄))
    (h₆ : ρ₆ = (α_ (runit (I ⊗ I)) (braid I I) (lunit I)).symm ≪≫ ρ₅) :
    relClass εV ρ₀ ρ₆ (runitNat (braid I I ≫ lunit I)) =
      relClass runitIICounit ρχ₁ ρχ₂ (braidUnitZetaChi I) ≪≫ autTransport buCounit (relClass baseRRCounit ρl₁ ρl₂ (runitNat (lunit I))) ≪≫
        relClass runitIICounit ρb₁ ρb₂ (runitNat (braid I I)) := by
  rw [runitNat_bL_eq_chain, relClass_trans εV ρ₀ ρ₁ ρ₆, relClass_trans εV ρ₁ ρ₂ ρ₆, relClass_trans εV ρ₂ ρ₃ ρ₆, relClass_trans εV ρ₃ ρ₄ ρ₆,
    relClass_trans εV ρ₄ ρ₅ ρ₆]
  subst h₁ h₂ h₃ h₄ h₅ h₆
  rw [relClass_forced εV _ _ _ _ (chiR_class εV ρχ₁ ρχ₂), relClass_self_tgt, relClass_forced εV _ _ _ _ (rLI_ctx_class εV ρl₁ ρl₂),
    relClass_self_tgt, relClass_forced εV _ _ _ _ (rb_whiskerR_class εV ρb₁ ρb₂), relClass_self_tgt]
  simp only [Iso.refl_trans, Iso.trans_refl]

end Letters'

/-! ### The chains with forced references, at the stock -/

section Stock
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))

/-- The forced end reference of the chain of `L_{b⊙R_I}` started at `refUbRL β` (the word `L_{I⊗I} ⊙ (b ⊙ R_I)` read back to `L_{I⊗I} ⊙ R_I`). -/
def lbrEnd : lunit (I ⊗ I) ≫ (braid I I ≫ runit I) ≅ lunit (I ⊗ I) ≫ runit I :=
  (α_ (lunit (I ⊗ I)) (braid I I) (runit I)).symm ≪≫
    (whiskerRightIso (refLb β) (runit I) ≪≫ ((whiskerRightIso (refUbL β) (runit I)).symm ≪≫
      ((α_ (𝟙 I ⊗ₘ braid I I) (lunit (I ⊗ I)) (runit I)).symm.symm ≪≫
        (whiskerLeftIso (𝟙 I ⊗ₘ braid I I) (Iso.refl (lunit (I ⊗ I) ≫ runit I)) ≪≫ ((whiskerLeftIso (𝟙 I ⊗ₘ braid I I) refURL).symm ≪≫
          ((α_ (𝟙 I ⊗ₘ braid I I) (𝟙 I ⊗ₘ runit I) (lunit I)).symm ≪≫
            (whiskerRightIso (refUbUR β) (lunit I) ≪≫ ((whiskerRightIso (refUbR β) (lunit I)).symm ≪≫ refUbRL β))))))))

/-- The (v)-mismatch class of `L_{b⊙R_I}`: the forced end reference against the stock reference `refLbR β` of the target word (a loop of stock
references; evaluated in C2 (i)). -/
def mLBR : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)) := relClass baseLRCounit (lbrEnd β) (refLbR β) (Iso.refl (lunit (I ⊗ I) ≫ (braid I I ≫ runit I)))

/-- **`L̂_{b⊙R_I}` opened**: `lHatBR β = χ̂ + L̂_{R_I} + L̂_b + mLBR β` (the glue `α_` at class 0; the context `U ⊗ b` the identity). -/
theorem lHatBR_eq : lHatBR β = chiHat β ≪≫ lHatRI ≪≫ lHatB β ≪≫ mLBR β := by
  unfold lHatBR mLBR chiHat lHatRI lHatB
  rw [relClass_shift baseLRCounit (refUbRL β) (lbrEnd β) (refLbR β),
    lunitNat_bR_total baseLRCounit (refUbR β) (refUbUR β) refURL (Iso.refl _) (refUbL β) (refLb β) (refUbRL β) _ _ _ _ _ (lbrEnd β)
      rfl rfl rfl rfl rfl rfl, autTransport_ub β]
  simp only [Iso.trans_assoc]

/-- The forced end reference of the chain of `R_{b⊙L_I}` started at `refbLUR β`. -/
def rblEnd : runit (I ⊗ I) ≫ (braid I I ≫ lunit I) ≅ runit (I ⊗ I) ≫ runit I :=
  (α_ (runit (I ⊗ I)) (braid I I) (lunit I)).symm ≪≫
    (whiskerRightIso (refRb β) (lunit I) ≪≫ ((whiskerRightIso (refbUR β) (lunit I)).symm ≪≫
      ((α_ (braid I I ⊗ₘ 𝟙 I) (runit (I ⊗ I)) (lunit I)).symm.symm ≪≫
        (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) refRL ≪≫ ((whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) refLUR).symm ≪≫
          ((α_ (braid I I ⊗ₘ 𝟙 I) (lunit I ⊗ₘ 𝟙 I) (runit I)).symm ≪≫
            (whiskerRightIso (refbULU β) (runit I) ≪≫ ((whiskerRightIso (refbLU β) (runit I)).symm ≪≫ refbLUR β))))))))

/-- The (v)-mismatch class of `R_{b⊙L_I}`. -/
def mRBL : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) := relClass baseRRCounit (rblEnd β) (refRbL β) (Iso.refl (runit (I ⊗ I) ≫ (braid I I ≫ lunit I)))

/-- **`R̂_{b⊙L_I}` opened**: `rHatBL β = χ̂' + R̂_{L_I} + R̂_b + mRBL β`. -/
theorem rHatBL_eq : rHatBL β = chiHat' β ≪≫ rHatLI ≪≫ rHatB β ≪≫ mRBL β := by
  unfold rHatBL mRBL chiHat' rHatLI rHatB
  rw [relClass_shift baseRRCounit (refbLUR β) (rblEnd β) (refRbL β),
    runitNat_bL_total baseRRCounit (refbLU β) (refbULU β) refLUR refRL (refbUR β) (refRb β) (refbLUR β) _ _ _ _ _ (rblEnd β)
      rfl rfl rfl rfl rfl rfl, autTransport_bu β]
  simp only [Iso.trans_assoc]

end Stock

/-! ### C2, part (ii): `R_{b•}`, `L_{b•}` opened by the vmate ledgers at the stock -/

section LettersII
variable {V : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B} {V' : unitObj B ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B}
  (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)

/-- The `η^b`-piece of `R_{b•}`: `((b• ⊗ U) ⊙ R_{I⊗I}) ◁ η^b` is the transport along `(b• ⊗ U) ⊙ R_{I⊗I}` of the letter class of `η^b` (base `𝟙`). -/
theorem etaBInvCtx_class (ρ₁ : 𝟙 (I ⊗ I) ≅ 𝟙 (I ⊗ I)) (ρ₂ : braid I I ≫ braidInv I I ≅ 𝟙 (I ⊗ I))
    (κ : ((braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I)) ≫ 𝟙 (I ⊗ I) ≅ V) :
    relClass εV (whiskerLeftIso ((braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I)) ρ₁ ≪≫ κ)
        (whiskerLeftIso ((braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I)) ρ₂ ≪≫ κ)
        (whiskerLeftIso ((braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I)) (braidUnit I I)) =
      autTransport (compCounit bInvUCounit runitIICounit) (relClass (λ_ (𝟙 (I ⊗ I))) ρ₁ ρ₂ (braidUnit I I)) := by
  rw [relClass_base_change (compCounit (compCounit bInvUCounit runitIICounit) (λ_ (𝟙 (I ⊗ I)))) εV
      (compUnit (compUnit bInvUUnit runitIIUnit) (λ_ (𝟙 (I ⊗ I))).symm) κ, relClass_whiskerLeft]

/-- The `R_b⁻¹`-piece of `R_{b•}`: `((b• ⊗ U) ◁ R_b⁻¹) ▷ b•` is minus the transport along `b• ⊗ U` of the letter class of `R_b`. -/
theorem rbInvPiece_class (ρ₁ : (braid I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I) ≅ runit (I ⊗ I)) (ρ₂ : runit (I ⊗ I) ≫ braid I I ≅ runit (I ⊗ I))
    (κ : ((braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I)) ≫ braidInv I I ≅ V) :
    relClass εV (whiskerRightIso (whiskerLeftIso (braidInv I I ⊗ₘ 𝟙 I) ρ₂) (braidInv I I) ≪≫ κ)
        (whiskerRightIso (whiskerLeftIso (braidInv I I ⊗ₘ 𝟙 I) ρ₁) (braidInv I I) ≪≫ κ)
        (whiskerRightIso (whiskerLeftIso (braidInv I I ⊗ₘ 𝟙 I) (runitNat (braid I I)).symm) (braidInv I I)) =
      (autTransport bInvUCounit (relClass runitIICounit ρ₁ ρ₂ (runitNat (braid I I)))).symm := by
  rw [relClass_base_change (compCounit (compCounit bInvUCounit runitIICounit) (braidCounit I I)) εV
      (compUnit (compUnit bInvUUnit runitIIUnit) (braidUnit I I)) κ, relClass_whiskerRight, relClass_whiskerLeft, relClass_symm,
    autTransport_symm]

/-- The `ε^{b⊗U}`-piece of `R_{b•}`: `(ε^{b⊗U} ▷ R_{I⊗I}) ▷ b•` is the letter class of `ε^{b⊗U}` (base `𝟙`). -/
theorem epsBUPiece_class (ρ₁ : (braidInv I I ⊗ₘ 𝟙 I) ≫ (braid I I ⊗ₘ 𝟙 I) ≅ 𝟙 ((I ⊗ I) ⊗ I)) (ρ₂ : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I))
    (κ : (𝟙 ((I ⊗ I) ⊗ I) ≫ runit (I ⊗ I)) ≫ braidInv I I ≅ V) :
    relClass εV (whiskerRightIso (whiskerRightIso ρ₁ (runit (I ⊗ I))) (braidInv I I) ≪≫ κ)
        (whiskerRightIso (whiskerRightIso ρ₂ (runit (I ⊗ I))) (braidInv I I) ≪≫ κ)
        (whiskerRightIso (whiskerRightIso (whiskerRightEquivCounit (braidCounit I I) I) (runit (I ⊗ I))) (braidInv I I)) =
      relClass (λ_ (𝟙 ((I ⊗ I) ⊗ I))) ρ₁ ρ₂ (whiskerRightEquivCounit (braidCounit I I) I) := by
  rw [relClass_base_change (compCounit (compCounit (λ_ (𝟙 ((I ⊗ I) ⊗ I))) runitIICounit) (braidCounit I I)) εV
      (compUnit (compUnit (λ_ (𝟙 ((I ⊗ I) ⊗ I))).symm runitIIUnit) (braidUnit I I)) κ, relClass_whiskerRight, relClass_whiskerRight]

/-- **`R_{b•}` summed with forced references** (generic base), from the vmate ledger `runitNat_braidInv_class`:
`cl(ρ₁⁻¹ ; R_{b•} ; (λ_⁻¹ ▷ b• ; ρC)) = tr(η̂_b) − tr_{b•⊗U}(R̂_b) + ε̂^{b⊗U}`. -/
theorem runitNat_bInv_total (ρη₁ : 𝟙 (I ⊗ I) ≅ 𝟙 (I ⊗ I)) (ρη₂ : braid I I ≫ braidInv I I ≅ 𝟙 (I ⊗ I))
    (ρRb₁ : (braid I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I) ≅ runit (I ⊗ I)) (ρRb₂ : runit (I ⊗ I) ≫ braid I I ≅ runit (I ⊗ I))
    (ρε₁ : (braidInv I I ⊗ₘ 𝟙 I) ≫ (braid I I ⊗ₘ 𝟙 I) ≅ 𝟙 ((I ⊗ I) ⊗ I)) (ρε₂ : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I))
    (ρ₁ : (braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I) ≅ V) (ρA : _ ≅ V) (ρB : _ ≅ V) (ρC : _ ≅ V)
    (hA : ρA = whiskerLeftIso ((braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I)) ρη₂ ≪≫
      ((whiskerLeftIso ((braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I)) ρη₁).symm ≪≫
        ((ρ_ ((braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I))).symm.symm ≪≫ ρ₁)))
    (hB : ρB = whiskerRightIso (whiskerLeftIso (braidInv I I ⊗ₘ 𝟙 I) ρRb₁) (braidInv I I) ≪≫
      ((whiskerRightIso (whiskerLeftIso (braidInv I I ⊗ₘ 𝟙 I) ρRb₂) (braidInv I I)).symm ≪≫
        ((whiskerRightIso (α_ (braidInv I I ⊗ₘ 𝟙 I) (runit (I ⊗ I)) (braid I I)) (braidInv I I)).symm ≪≫
          ((α_ ((braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I)) (braid I I) (braidInv I I)).symm.symm ≪≫ ρA))))
    (hC : ρC = whiskerRightIso (whiskerRightIso ρε₂ (runit (I ⊗ I))) (braidInv I I) ≪≫
      ((whiskerRightIso (whiskerRightIso ρε₁ (runit (I ⊗ I))) (braidInv I I)).symm ≪≫
        ((whiskerRightIso (α_ (braidInv I I ⊗ₘ 𝟙 I) (braid I I ⊗ₘ 𝟙 I) (runit (I ⊗ I))).symm (braidInv I I)).symm ≪≫ ρB))) :
    relClass εV ρ₁ ((whiskerRightIso (λ_ (runit (I ⊗ I))) (braidInv I I)).symm ≪≫ ρC) (runitNat (braidInv I I)) =
      autTransport (compCounit bInvUCounit runitIICounit) (relClass (λ_ (𝟙 (I ⊗ I))) ρη₁ ρη₂ (braidUnit I I)) ≪≫
        (autTransport bInvUCounit (relClass runitIICounit ρRb₁ ρRb₂ (runitNat (braid I I)))).symm ≪≫
        relClass (λ_ (𝟙 ((I ⊗ I) ⊗ I))) ρε₁ ρε₂ (whiskerRightEquivCounit (braidCounit I I) I) := by
  rw [runitNat_braidInv_class εV ρ₁ ρA ρB ρC]
  subst hA hB hC
  rw [relClass_forced εV _ _ _ _ (etaBInvCtx_class εV ρη₁ ρη₂), relClass_forced εV _ _ _ _ (rbInvPiece_class εV ρRb₁ ρRb₂),
    relClass_forced εV _ _ _ _ (epsBUPiece_class εV ρε₁ ρε₂)]

end LettersII

section LettersII'
variable {V : unitObj B ⊗ (unitObj B ⊗ unitObj B) ⟶ unitObj B ⊗ unitObj B} {V' : unitObj B ⊗ unitObj B ⟶ unitObj B ⊗ (unitObj B ⊗ unitObj B)}
  (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)

/-- The `η^b`-piece of `L_{b•}`. -/
theorem etaUbInvCtx_class (ρ₁ : 𝟙 (I ⊗ I) ≅ 𝟙 (I ⊗ I)) (ρ₂ : braid I I ≫ braidInv I I ≅ 𝟙 (I ⊗ I))
    (κ : ((𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I)) ≫ 𝟙 (I ⊗ I) ≅ V) :
    relClass εV (whiskerLeftIso ((𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I)) ρ₁ ≪≫ κ)
        (whiskerLeftIso ((𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I)) ρ₂ ≪≫ κ)
        (whiskerLeftIso ((𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I)) (braidUnit I I)) =
      autTransport (compCounit ubInvCounit lunitIICounit) (relClass (λ_ (𝟙 (I ⊗ I))) ρ₁ ρ₂ (braidUnit I I)) := by
  rw [relClass_base_change (compCounit (compCounit ubInvCounit lunitIICounit) (λ_ (𝟙 (I ⊗ I)))) εV
      (compUnit (compUnit ubInvUnit lunitIIUnit) (λ_ (𝟙 (I ⊗ I))).symm) κ, relClass_whiskerLeft]

/-- The `L_b⁻¹`-piece of `L_{b•}`: minus the transport along `U ⊗ b•` of the letter class of `L_b`. -/
theorem lbInvPiece_class (ρ₁ : (𝟙 I ⊗ₘ braid I I) ≫ lunit (I ⊗ I) ≅ lunit (I ⊗ I)) (ρ₂ : lunit (I ⊗ I) ≫ braid I I ≅ lunit (I ⊗ I))
    (κ : ((𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I)) ≫ braidInv I I ≅ V) :
    relClass εV (whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) ρ₂) (braidInv I I) ≪≫ κ)
        (whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) ρ₁) (braidInv I I) ≪≫ κ)
        (whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (lunitNat (braid I I)).symm) (braidInv I I)) =
      (autTransport ubInvCounit (relClass lunitIICounit ρ₁ ρ₂ (lunitNat (braid I I)))).symm := by
  rw [relClass_base_change (compCounit (compCounit ubInvCounit lunitIICounit) (braidCounit I I)) εV
      (compUnit (compUnit ubInvUnit lunitIIUnit) (braidUnit I I)) κ, relClass_whiskerRight, relClass_whiskerLeft, relClass_symm,
    autTransport_symm]

/-- The `ε^{U⊗b}`-piece of `L_{b•}`. -/
theorem epsUbPiece_class (ρ₁ : (𝟙 I ⊗ₘ braidInv I I) ≫ (𝟙 I ⊗ₘ braid I I) ≅ 𝟙 (I ⊗ (I ⊗ I))) (ρ₂ : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)))
    (κ : (𝟙 (I ⊗ (I ⊗ I)) ≫ lunit (I ⊗ I)) ≫ braidInv I I ≅ V) :
    relClass εV (whiskerRightIso (whiskerRightIso ρ₁ (lunit (I ⊗ I))) (braidInv I I) ≪≫ κ)
        (whiskerRightIso (whiskerRightIso ρ₂ (lunit (I ⊗ I))) (braidInv I I) ≪≫ κ)
        (whiskerRightIso (whiskerRightIso (whiskerLeftEquivCounit I (braidCounit I I)) (lunit (I ⊗ I))) (braidInv I I)) =
      relClass (λ_ (𝟙 (I ⊗ (I ⊗ I)))) ρ₁ ρ₂ (whiskerLeftEquivCounit I (braidCounit I I)) := by
  rw [relClass_base_change (compCounit (compCounit (λ_ (𝟙 (I ⊗ (I ⊗ I)))) lunitIICounit) (braidCounit I I)) εV
      (compUnit (compUnit (λ_ (𝟙 (I ⊗ (I ⊗ I)))).symm lunitIIUnit) (braidUnit I I)) κ, relClass_whiskerRight, relClass_whiskerRight]

/-- **`L_{b•}` summed with forced references** (generic base), from `lunitNat_braidInv_class`. -/
theorem lunitNat_bInv_total (ρη₁ : 𝟙 (I ⊗ I) ≅ 𝟙 (I ⊗ I)) (ρη₂ : braid I I ≫ braidInv I I ≅ 𝟙 (I ⊗ I))
    (ρLb₁ : (𝟙 I ⊗ₘ braid I I) ≫ lunit (I ⊗ I) ≅ lunit (I ⊗ I)) (ρLb₂ : lunit (I ⊗ I) ≫ braid I I ≅ lunit (I ⊗ I))
    (ρε₁ : (𝟙 I ⊗ₘ braidInv I I) ≫ (𝟙 I ⊗ₘ braid I I) ≅ 𝟙 (I ⊗ (I ⊗ I))) (ρε₂ : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)))
    (ρ₁ : (𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I) ≅ V) (ρA : _ ≅ V) (ρB : _ ≅ V) (ρC : _ ≅ V)
    (hA : ρA = whiskerLeftIso ((𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I)) ρη₂ ≪≫
      ((whiskerLeftIso ((𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I)) ρη₁).symm ≪≫
        ((ρ_ ((𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I))).symm.symm ≪≫ ρ₁)))
    (hB : ρB = whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) ρLb₁) (braidInv I I) ≪≫
      ((whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) ρLb₂) (braidInv I I)).symm ≪≫
        ((whiskerRightIso (α_ (𝟙 I ⊗ₘ braidInv I I) (lunit (I ⊗ I)) (braid I I)) (braidInv I I)).symm ≪≫
          ((α_ ((𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I)) (braid I I) (braidInv I I)).symm.symm ≪≫ ρA))))
    (hC : ρC = whiskerRightIso (whiskerRightIso ρε₂ (lunit (I ⊗ I))) (braidInv I I) ≪≫
      ((whiskerRightIso (whiskerRightIso ρε₁ (lunit (I ⊗ I))) (braidInv I I)).symm ≪≫
        ((whiskerRightIso (α_ (𝟙 I ⊗ₘ braidInv I I) (𝟙 I ⊗ₘ braid I I) (lunit (I ⊗ I))).symm (braidInv I I)).symm ≪≫ ρB))) :
    relClass εV ρ₁ ((whiskerRightIso (λ_ (lunit (I ⊗ I))) (braidInv I I)).symm ≪≫ ρC) (lunitNat (braidInv I I)) =
      autTransport (compCounit ubInvCounit lunitIICounit) (relClass (λ_ (𝟙 (I ⊗ I))) ρη₁ ρη₂ (braidUnit I I)) ≪≫
        (autTransport ubInvCounit (relClass lunitIICounit ρLb₁ ρLb₂ (lunitNat (braid I I)))).symm ≪≫
        relClass (λ_ (𝟙 (I ⊗ (I ⊗ I)))) ρε₁ ρε₂ (whiskerLeftEquivCounit I (braidCounit I I)) := by
  rw [lunitNat_braidInv_class εV ρ₁ ρA ρB ρC]
  subst hA hB hC
  rw [relClass_forced εV _ _ _ _ (etaUbInvCtx_class εV ρη₁ ρη₂), relClass_forced εV _ _ _ _ (lbInvPiece_class εV ρLb₁ ρLb₂),
    relClass_forced εV _ _ _ _ (epsUbPiece_class εV ρε₁ ρε₂)]

end LettersII'

section StockII
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))

/-- The forced reference `ρC` of the vmate ledger of `R_{b•}` at the stock (started at `refbInvUR β`; the equivalence letters self-referenced). -/
def rbiEndC : (𝟙 ((I ⊗ I) ⊗ I) ≫ runit (I ⊗ I)) ≫ braidInv I I ≅ runit (I ⊗ I) :=
  whiskerRightIso (whiskerRightIso (Iso.refl (𝟙 ((I ⊗ I) ⊗ I))) (runit (I ⊗ I))) (braidInv I I) ≪≫
    ((whiskerRightIso (whiskerRightIso (whiskerRightEquivCounit (braidCounit I I) I ≪≫ Iso.refl _) (runit (I ⊗ I))) (braidInv I I)).symm ≪≫
      ((whiskerRightIso (α_ (braidInv I I ⊗ₘ 𝟙 I) (braid I I ⊗ₘ 𝟙 I) (runit (I ⊗ I))).symm (braidInv I I)).symm ≪≫
        (whiskerRightIso (whiskerLeftIso (braidInv I I ⊗ₘ 𝟙 I) (refbUR β)) (braidInv I I) ≪≫
          ((whiskerRightIso (whiskerLeftIso (braidInv I I ⊗ₘ 𝟙 I) (refRb β)) (braidInv I I)).symm ≪≫
            ((whiskerRightIso (α_ (braidInv I I ⊗ₘ 𝟙 I) (runit (I ⊗ I)) (braid I I)) (braidInv I I)).symm ≪≫
              ((α_ ((braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I)) (braid I I) (braidInv I I)).symm.symm ≪≫
                (whiskerLeftIso ((braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I)) ((braidUnit I I).symm ≪≫ Iso.refl _) ≪≫
                  ((whiskerLeftIso ((braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I)) (Iso.refl (𝟙 (I ⊗ I)))).symm ≪≫
                    ((ρ_ ((braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I))).symm.symm ≪≫ refbInvUR β)))))))))

/-- The (ii)-mismatch class of `R_{b•}`: the forced end reference against the stock reference `refRbInv β`. -/
def mRBI : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  relClass runitIICounit ((whiskerRightIso (λ_ (runit (I ⊗ I))) (braidInv I I)).symm ≪≫ rbiEndC β) (refRbInv β)
    (Iso.refl (runit (I ⊗ I) ≫ braidInv I I))

/-- **`R̂_{b•}` opened at the stock**: `rHatBInv β = −rHatB β + mRBI β` (the `η^b`- and `ε^{b⊗U}`-pieces are self-referenced, class 0; the context
`b• ⊗ U` is the identity). -/
theorem rHatBInv_eq : rHatBInv β = (rHatB β).symm ≪≫ mRBI β := by
  unfold rHatBInv mRBI rHatB
  rw [relClass_shift runitIICounit (refbInvUR β) ((whiskerRightIso (λ_ (runit (I ⊗ I))) (braidInv I I)).symm ≪≫ rbiEndC β) (refRbInv β),
    runitNat_bInv_total runitIICounit (Iso.refl _) ((braidUnit I I).symm ≪≫ Iso.refl _) (refbUR β) (refRb β)
      (whiskerRightEquivCounit (braidCounit I I) I ≪≫ Iso.refl _) (Iso.refl _) (refbInvUR β) _ _ (rbiEndC β) rfl rfl rfl,
    relClass_self_tgt (λ_ (𝟙 (I ⊗ I))) (Iso.refl _) (braidUnit I I), autTransport_refl,
    relClass_self_src (λ_ (𝟙 ((I ⊗ I) ⊗ I))) (Iso.refl _) (whiskerRightEquivCounit (braidCounit I I) I), autTransport_bInvU β]
  simp only [Iso.refl_trans, Iso.trans_refl]

/-- The forced reference `ρC` of the vmate ledger of `L_{b•}` at the stock (started at `refUbInvL β`). -/
def lbiEndC : (𝟙 (I ⊗ (I ⊗ I)) ≫ lunit (I ⊗ I)) ≫ braidInv I I ≅ lunit (I ⊗ I) :=
  whiskerRightIso (whiskerRightIso (Iso.refl (𝟙 (I ⊗ (I ⊗ I)))) (lunit (I ⊗ I))) (braidInv I I) ≪≫
    ((whiskerRightIso (whiskerRightIso (whiskerLeftEquivCounit I (braidCounit I I) ≪≫ Iso.refl _) (lunit (I ⊗ I))) (braidInv I I)).symm ≪≫
      ((whiskerRightIso (α_ (𝟙 I ⊗ₘ braidInv I I) (𝟙 I ⊗ₘ braid I I) (lunit (I ⊗ I))).symm (braidInv I I)).symm ≪≫
        (whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (refUbL β)) (braidInv I I) ≪≫
          ((whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (refLb β)) (braidInv I I)).symm ≪≫
            ((whiskerRightIso (α_ (𝟙 I ⊗ₘ braidInv I I) (lunit (I ⊗ I)) (braid I I)) (braidInv I I)).symm ≪≫
              ((α_ ((𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I)) (braid I I) (braidInv I I)).symm.symm ≪≫
                (whiskerLeftIso ((𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I)) ((braidUnit I I).symm ≪≫ Iso.refl _) ≪≫
                  ((whiskerLeftIso ((𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I)) (Iso.refl (𝟙 (I ⊗ I)))).symm ≪≫
                    ((ρ_ ((𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I))).symm.symm ≪≫ refUbInvL β)))))))))

/-- The (ii)-mismatch class of `L_{b•}`. -/
def mLBI : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  relClass lunitIICounit ((whiskerRightIso (λ_ (lunit (I ⊗ I))) (braidInv I I)).symm ≪≫ lbiEndC β) (refLbInv β)
    (Iso.refl (lunit (I ⊗ I) ≫ braidInv I I))

/-- **`L̂_{b•}` opened at the stock**: `lHatBInv β = −lHatB β + mLBI β`. -/
theorem lHatBInv_eq : lHatBInv β = (lHatB β).symm ≪≫ mLBI β := by
  unfold lHatBInv mLBI lHatB
  rw [relClass_shift lunitIICounit (refUbInvL β) ((whiskerRightIso (λ_ (lunit (I ⊗ I))) (braidInv I I)).symm ≪≫ lbiEndC β) (refLbInv β),
    lunitNat_bInv_total lunitIICounit (Iso.refl _) ((braidUnit I I).symm ≪≫ Iso.refl _) (refUbL β) (refLb β)
      (whiskerLeftEquivCounit I (braidCounit I I) ≪≫ Iso.refl _) (Iso.refl _) (refUbInvL β) _ _ (lbiEndC β) rfl rfl rfl,
    relClass_self_tgt (λ_ (𝟙 (I ⊗ I))) (Iso.refl _) (braidUnit I I), autTransport_refl,
    relClass_self_src (λ_ (𝟙 (I ⊗ (I ⊗ I)))) (Iso.refl _) (whiskerLeftEquivCounit I (braidCounit I I)), autTransport_ubInv β]
  simp only [Iso.refl_trans, Iso.trans_refl]

end StockII

end Cattrace.BraidedMonoidalBicategory
