import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR2

/-!
# Transport bridges, the `hexS` side: the transport of `hexSVar₁` along `V ⊗ −` and `− ⊗ V`

Generic kit lemmas for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; both proved by LA's
scripts mirrored, with `hexSVarFirst` added to the first unfolding). LA's BrickTransportR2 (lower module, md5 02853787) transports the variation `hexRVar₁ X Y Z` of the hexagon `R`
(`trWhisk_hexRVar₁`, `tlWhisk_hexRVar₁`); the mirror node's strands pass from the right, its block crossings `b_{X⊗Y,Z}` open by the variation
`hexSVar₁` of the hexagon `S`, and the mirrors of SU2's YB-R / YB-L bricks (BrickYangBaxterTransportR) need the same two transports for `hexSVar₁`.
The statements are the letterwise mirrors of LA's at the same argument lists (BB's `cs/s3/gm.py`); the rest of LA's kit (`trWhisk_*`, `tlWhisk_*`,
`tensorRightComp₅`, `tensorLeftComp₅`, the variations' transports) is generic in both slots and is cited.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **The transport of `hexSVar₁ Z Y X` along `V ⊗ −`**: the (V1)/(V3) mates of `tensorLeftIso₃₃ V (hexS Z Y X)` along the transported cells
`whiskerLeftEquivCounit V (assocUnit Z Y X).symm` and `whiskerLeftEquivUnit V (assocCounit X Z Y).symm` (this is `hexSVar₁TensorLeft X Y Z V` of
BrickYangBaxterTransportR, written out), followed by the five-letter tensorator `tensorLeftComp₅ V …`.

Source: the letterwise mirror of LA's `trWhisk_hexRVar₁ X Y Z V` (BrickTransportR2), at the same arguments (`trWhisk e V ↦ tlWhisk V eᵐ`,
`hexRVar₁ X Y Z ↦ hexSVar₁ Z Y X`, `tensorRightIso₃₃ (hexR X Y Z) V ↦ tensorLeftIso₃₃ V (hexS Z Y X)`, `assocUnit Y Z X ↦ (assocCounit X Z Y).symm`,
`assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `tensorRightComp₅ a b c d e V ↦ tensorLeftComp₅ V aᵐ bᵐ cᵐ dᵐ eᵐ`).

**Proof (in words).** LA's proof of `tlWhisk_hexRVar₁` (the `V ⊗ −` twin in BrickTransportR2, l. 276–288) with `hexR` replaced by `hexS`: unfold
`hexSVar₁` — it is `varSrcLast (assocCounit X Z Y).symm (hexSVarFirst Z Y X) ≪⊗≫ Iso.refl _` with `hexSVarFirst Z Y X = varSrcFirst (assocUnit Z Y X).symm
(hexS Z Y X)` (Weak/Braided.lean; ONE more definition to unfold than for `hexRVar₁`) — push `tlWhisk V` through `≪⊗≫`/`≪≫` (`tlWhisk_trans`), through
the two variations (`tlWhisk_varSrcLast`, `tlWhisk_varSrcFirst`: the transport of a variation is the variation of the transported square along the
transported unit/counit, `whiskerLeftEquivUnit V η`, `whiskerLeftEquivCounit V ε` — both lemmas are stated for arbitrary `η`, `ε`, so they apply to the
`.symm` cells) and through the five-letter re-association (`tlWhisk_assoc₅`); `varSrcFirst_src_assoc` moves the associator into the square; then
`ext` and the definitions (`varSrcLast`, `varSrcFirst`, `tensorLeftIso₃₃`, `tensorLeftComp₃`, `tensorLeftComp₅`, `tlWhisk`) with the cancellations
`Iso.hom_inv_id_assoc`, `hom_inv_whiskerRight_assoc` close the goal by `simp only`. No axiom of the braiding is used. -/
theorem tlWhisk_hexSVar₁ (X Y Z V : B) :
    tlWhisk V (hexSVar₁ Z Y X) = (varSrcLast (whiskerLeftEquivUnit V ((assocCounit X Z Y).symm)) (varSrcFirst (whiskerLeftEquivCounit V ((assocUnit Z Y X).symm)) (tensorLeftIso₃₃ V (hexS Z Y X))) ≪⊗≫
      (Iso.refl ((𝟙 V ⊗ₘ assoc Z Y X) ≫ (𝟙 V ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 V ⊗ₘ assocInv Z X Y) ≫ (𝟙 V ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)) ≫ (𝟙 V ⊗ₘ assoc X Z Y)))) ≪≫ tensorLeftComp₅ V (assoc Z Y X) (𝟙 Z ⊗ₘ braid Y X) (assocInv Z X Y) (braid Z X ⊗ₘ 𝟙 Y) (assoc X Z Y) := by
  simp only [hexSVar₁, hexSVarFirst, bicategoricalIsoComp, tlWhisk_trans, Iso.trans_refl, tlWhisk_varSrcLast, tlWhisk_varSrcFirst, tlWhisk_assoc₅]
  rw [varSrcFirst_src_assoc]
  ext
  simp only [varSrcLast, varSrcFirst, tensorLeftIso₃₃, tensorLeftComp₃, tensorLeftComp₅, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]

/-- **The transport of `hexSVar₁ Z Y X` along `− ⊗ V`** (the `tensorRightIso₃₃` twin; this is `hexSVar₁TensorRight V X Y Z` written out, followed by
`tensorRightComp₅ … V`).

Source: the letterwise mirror of LA's `tlWhisk_hexRVar₁ V X Y Z` (BrickTransportR2), at the same arguments.

**Proof (in words).** LA's proof of `trWhisk_hexRVar₁` (BrickTransportR2, l. 259–271) with `hexR` replaced by `hexS`, as for `tlWhisk_hexSVar₁`:
unfold `hexSVar₁` and `hexSVarFirst`, push `trWhisk · V` through the composite (`trWhisk_trans_weak`), the variations (`trWhisk_varSrcLast`,
`trWhisk_varSrcFirst`) and the re-association (`trWhisk_assoc₅`); `varSrcFirst_src_assoc`; `ext`; the definitions and the two cancellations by `simp only`. -/
theorem trWhisk_hexSVar₁ (V X Y Z : B) :
    trWhisk (hexSVar₁ Z Y X) V = (varSrcLast (whiskerRightEquivUnit ((assocCounit X Z Y).symm) V) (varSrcFirst (whiskerRightEquivCounit ((assocUnit Z Y X).symm) V) (tensorRightIso₃₃ (hexS Z Y X) V)) ≪⊗≫
      (Iso.refl ((assoc Z Y X ⊗ₘ 𝟙 V) ≫ ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 V) ≫ (assocInv Z X Y ⊗ₘ 𝟙 V) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ≫ (assoc X Z Y ⊗ₘ 𝟙 V)))) ≪≫ tensorRightComp₅ (assoc Z Y X) (𝟙 Z ⊗ₘ braid Y X) (assocInv Z X Y) (braid Z X ⊗ₘ 𝟙 Y) (assoc X Z Y) V := by
  simp only [hexSVar₁, hexSVarFirst, bicategoricalIsoComp, trWhisk_trans_weak, Iso.trans_refl, trWhisk_varSrcLast, trWhisk_varSrcFirst, trWhisk_assoc₅]
  rw [varSrcFirst_src_assoc]
  ext
  simp only [varSrcLast, varSrcFirst, tensorRightIso₃₃, tensorRightComp₃, tensorRightComp₅, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, trWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]

end BraidedMonoidalBicategory
end Cattrace
