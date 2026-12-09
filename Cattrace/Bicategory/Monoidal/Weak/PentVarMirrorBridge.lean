import Cattrace.Bicategory.Monoidal.SlotUnitForms.TriangleCoherence
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarCloseRebracketSwap
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute

/-!
# The bridge between Stay's `pentVar₂` and the mirrored `pentVar₂Mirror` (weak)

G1 hand BB, 2026-11-18, for `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (the mirror chain `CyclicShiftMirrorSyllepsisMate`): node F's
openings carry Stay's pentagon variations `pentVar₁`/`pentVar₂` (built from `π = pentagonator`), while the mirror chain's cells are built from
`π• = pentRev` — `cyclicShiftMirrorPentR3 R R' S S' = (pentVar₂Mirror S' R R' S).symm` (the mirror Region5r, L1ᵐ). Where a mirror step spells the
chain's cell as F's, the two variations of the pentagon must be related; `pentVar₂ X Y Z W : a_{X,Y,Z⊗W} ⊙ (X ⊗ a•_{Y,Z,W}) ≅ a•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ W) ⊙ a_{X,Y⊗Z,W}`
and `pentVar₂Mirror X Y Z W : a•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ W) ≅ a_{X,Y,Z⊗W} ⊙ (X ⊗ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W}` differ exactly by the (V3) variation along
`a_{X,Y⊗Z,W} ⊣ a•_{X,Y⊗Z,W}` (and by `π• = π^•`, which `pentVar₂Mirror_hom` has already de-mated).

* `pentVar₂Mirror_hom_weak` (the weak twin of TriangleCoherence's `pentVar₂Mirror_hom`): RETIRED 2026-12-02 with G3's re-bind set; where it is named below, read `pentVar₂Mirror_hom`;
* `pentVar₂Mirror_eq_varSrcLast_pentVar₂_symm` (B): `pentVar₂Mirror X Y Z W = varSrcLast (assocUnit X (Y ⊗ Z) W) (α ≪≫ (pentVar₂ X Y Z W).symm) ≪≫ α` —
  unfold both (`pentVar₂ = varTgtLast (varSrcFirst π⁻¹)`), the right side's hom is `η_{X,Y⊗Z,W}` inserted at the end, then `pentVar₂⁻¹`'s cells
  `whiskerLeftEquivUnit X η_{Y,Z,W}`, `a•_{X⊗Y,Z,W} ◁ π`, `ε_{X⊗Y,Z,W} ▷ a_{X,Y,Z⊗W}` whiskered by `a•_{X,Y⊗Z,W}` — literally the chain of
  `pentVar₂Mirror_hom_weak`; coherence (`bicategory`) closes;
* `varSrcLast_symm_varTgtLast` (generic): the (V4)/(V3) round trip `varSrcLast ε.symm (varTgtLast η θ) = θ` as an equation of isomorphisms (the
  library's hom-level `varSrcLast_varTgtLast_cancel`, PentVarCloseRebracketSwap);
* `pentVar₂_eq_pentVar₂Mirror_bridge` (A): `pentVar₂ X Y Z W = varSrcLast (assocCounit X (Y ⊗ Z) W).symm (α ≪≫ (pentVar₂Mirror X Y Z W).symm) ≪≫ α` —
  from (B) by the inverse laws of the variations (`varSrcLast_symm`, FullMateVarCommute) and the round trip with the triangle `assocCounit_inv_assocUnit_inv_right X (Y ⊗ Z) W`.

In the mirror chain, with the mirror Region5r's L1ᵐ, (A) reads `pentVar₂ S' R R' S = varSrcLast (assocCounit S' (R ⊗ R') S).symm (α ≪≫
cyclicShiftMirrorPentR3 R R' S S') ≪≫ α` (one `rw`, stated where it is used). Binder `MonoidalBicategoryWeak` throughout; dup_cross: a BINDER-only
group with `pentVar₂Mirror_hom` is expected and accepted (the lead, 04:3xZ).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace MonoidalBicategory

section Bridge

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- (B) `pentVar₂Mirror` is Stay's `pentVar₂` inverted and varied by (V3) along `a_{X,Y⊗Z,W} ⊣ a•_{X,Y⊗Z,W}`: `pentVar₂Mirror_hom_weak`'s chain is
`η_{X,Y⊗Z,W}` inserted, then the cells of `pentVar₂⁻¹` whiskered by `a•_{X,Y⊗Z,W}`. -/
theorem pentVar₂Mirror_eq_varSrcLast_pentVar₂_symm (X Y Z W : B) :
    pentVar₂Mirror X Y Z W =
      varSrcLast (assocUnit X (Y ⊗ Z) W) (α_ _ _ _ ≪≫ (pentVar₂ X Y Z W).symm) ≪≫ α_ _ _ _ := by
  ext
  rw [pentVar₂Mirror_hom]
  simp only [varSrcLast, pentVar₂, varTgtLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

end Bridge

section RoundTrip

variable {C : Type u} [Bicategory.{w, v} C] {X Y W : C}

/-- The (V4)/(V3) round trip: for an adjoint equivalence `e ⊣ e'` with unit `η`, counit `ε` and the (inverse) left triangle identity, reversing
the last target factor and then reversing it back is the identity on 2-cells — the library's `varSrcLast_varTgtLast_cancel`
(PentVarCloseRebracketSwap) as an equation of isomorphisms. -/
theorem varSrcLast_symm_varTgtLast {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y)
    (tri : e ◁ ε.inv ≫ (α_ e e' e).inv ≫ η.inv ▷ e = (ρ_ e).hom ≫ (λ_ e).inv) {F : W ⟶ Y} {G' : W ⟶ X} (θ : F ≅ G' ≫ e) :
    varSrcLast ε.symm (varTgtLast η θ) = θ := by
  ext
  simpa only [varSrcLast, varTgtLast, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom] using
    varSrcLast_varTgtLast_cancel ε.symm η tri θ.hom

end RoundTrip

section BridgeA

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- (A) Stay's `pentVar₂` is the mirrored `pentVar₂Mirror` inverted and varied by (V3) along `a•_{X,Y⊗Z,W} ⊣ a_{X,Y⊗Z,W}` — the bridge the mirror
chain needs where its `pentRev`-built cell (`cyclicShiftMirrorPentR3`, L1ᵐ) is spelled as node F's `pentVar₂`. From (B) by the inverse laws of the
variations and the round trip with the left triangle of `a` at `(X, Y⊗Z, W)`. -/
theorem pentVar₂_eq_pentVar₂Mirror_bridge (X Y Z W : B) :
    pentVar₂ X Y Z W =
      varSrcLast (assocCounit X (Y ⊗ Z) W).symm (α_ _ _ _ ≪≫ (pentVar₂Mirror X Y Z W).symm) ≪≫ α_ _ _ _ := by
  rw [pentVar₂Mirror_eq_varSrcLast_pentVar₂_symm, Iso.trans_symm, BraidedMonoidalBicategory.varSrcLast_symm, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.self_symm_id_assoc,
    varSrcLast_symm_varTgtLast (assocUnit X (Y ⊗ Z) W) (assocCounit X (Y ⊗ Z) W) (assocCounit_inv_assocUnit_inv_right X (Y ⊗ Z) W),
    Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

end BridgeA

end MonoidalBicategory

end Cattrace
