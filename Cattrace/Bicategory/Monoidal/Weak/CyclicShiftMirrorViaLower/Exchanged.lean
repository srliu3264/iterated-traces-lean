import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower

/-!
# (u6) at the exchanged letters, solved for its last three factors: the frames form `Φ` of the lower swap is the mirror form

Corollary module of DAG node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak` ((u6); G1 hand UA, 2026-12-02), written for G4's
junction (J) of the bridge (U) (`lean/.sandbox/G4/u_bridge_UC/J_FIT_REQUEST.md`; G1's answer
`lean/.sandbox/G1/direct_plans/U6/J_FIT_ANSWER.md` §1). The definitions `thetaMirrorViaLowerPhiFrames`, `thetaMirrorViaLowerPhiMirror` and
the fact `thetaMirrorViaLower_exchanged` are G4 hand UC's typed text (`lean/.sandbox/G4/u_bridge_UC/scratch/PhiCheck.lean`, md5 993e515a:
`phiFrames`, `phiMirror`, `thetaMirrorViaLower_exchanged`), copied with G1's names; the equality is G1's.

The statement (u6), `cyclicShiftMirrorBraid R R' S S' = thetaMirrorViaLower R R' S S'`, holds for all four 0-cells; at `(S, S', R, R')` its
right-hand side is the five-factor chain `A ; B ; C ; D ; E` with

* `A = b_{R'⊗S,S'⊗R} ◁ π_{S,R}`, `π_{S,R} = cyclicShiftMirrorAsBraided S S' R R'`;
* `B = (braidNat (braid R' S) (braid S' R))⁻¹ ▷ (P_{R,S} ⊙ (b_{R',R} ⊗ b_{S',S}))`;
* `C = (b_{R',S} ⊗ b_{S',R}) ◁ Θ_{R,S} ▷ (b_{R',R} ⊗ b_{S',S})`, `Θ_{R,S} = cyclicShiftBraid R R' S S'`;
* `D = ((b_{R',S} ⊗ b_{S',R}) ⊙ P_{S,R}) ◁ (braidNat (braid S' S) (braid R' R))⁻¹`;
* `E = π_{R,S}⁻¹ ▷ b_{S⊗S',R⊗R'}`, `π_{R,S} = cyclicShiftMirrorAsBraided R R' S S'`

(`thetaMirrorViaLower_exchanged`, by `rfl`). Hence the composite `Φ = E⁻¹ ; D⁻¹ ; C⁻¹` — `π_{R,S}`, then the pseudonaturality cell of the
braiding at the two pair crossings `b_{S',S}`, `b_{R',R}`, then `Θ_{R,S}⁻¹` between the pair braidings: the three event-free cells of the
tail of the lower swap as G4's bridge composes them — equals `(Θ^{mir}_{S,R})⁻¹ ; A ; B`:

  `thetaMirrorViaLowerPhiFrames R R' S S' = thetaMirrorViaLowerPhiMirror R R' S S'`

as 2-cells `P^{mir}_{R,S} ⊙ b_{S⊗S',R⊗R'} ⟹ (b_{R',S} ⊗ b_{S',R}) ⊙ b_{S⊗R',R⊗S'} ⊙ P_{R,S} ⊙ (b_{R',R} ⊗ b_{S',S})`.

DEPENDENCE: the proof cites `cyclicShiftMirrorBraid_eq_viaLower` (the landed statement of (u6), a named `sorry` until G1's node is
proved) and nothing else beyond algebra of isomorphisms; `#print axioms` shows `sorryAx` through it until then.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Φ` by the frames: `E⁻¹ ; D⁻¹ ; C⁻¹` — `π_{R,S} ▷ b_{S⊗S',R⊗R'}`, the cell `braidNat (braid S' S) (braid R' R)` behind
`(b_{R',S} ⊗ b_{S',R}) ⊙ P_{S,R}`, and `Θ_{R,S}⁻¹` between the braidings of the pairs. (G4 hand UC's `phiFrames`.) -/
def thetaMirrorViaLowerPhiFrames (R R' S S' : B) :
    cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') ≅
      (braid R' S ⊗ₘ braid S' R) ≫ braid (S ⊗ R') (R ⊗ S') ≫ cyclicShift R R' S S' ≫ (braid R' R ⊗ₘ braid S' S) :=
  whiskerRightIso (cyclicShiftMirrorAsBraided R R' S S') (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    whiskerLeftIso ((braid R' S ⊗ₘ braid S' R) ≫ cyclicShift S S' R R') (braidNat (braid S' S) (braid R' R)) ≪⊗≫
    whiskerLeftIso (braid R' S ⊗ₘ braid S' R)
      (whiskerRightIso (cyclicShiftBraid R R' S S').symm (braid R' R ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

/-- `Φ` by the mirror cell: `(Θ^{mir}_{S,R})⁻¹`, `A = b_{R'⊗S,S'⊗R} ◁ π_{S,R}`, `B = (braidNat (braid R' S) (braid S' R))⁻¹ ▷ …`.
(G4 hand UC's `phiMirror`.) -/
def thetaMirrorViaLowerPhiMirror (R R' S S' : B) :
    cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') ≅
      (braid R' S ⊗ₘ braid S' R) ≫ braid (S ⊗ R') (R ⊗ S') ≫ cyclicShift R R' S S' ≫ (braid R' R ⊗ₘ braid S' S) :=
  (cyclicShiftMirrorBraid S S' R R').symm ≪≫
    whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorAsBraided S S' R R') ≪⊗≫
    whiskerRightIso (braidNat (braid R' S) (braid S' R)).symm (cyclicShift R R' S S' ≫ (braid R' R ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

/-- The five factors of `thetaMirrorViaLower S S' R R'` are the cells `A`, `B`, `C`, `D`, `E` of the module docstring: the landed
definition at the exchanged letters, by `rfl`. (G4 hand UC's kernel fact.) -/
theorem thetaMirrorViaLower_exchanged (R R' S S' : B) :
    thetaMirrorViaLower S S' R R' =
      whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorAsBraided S S' R R') ≪⊗≫
        whiskerRightIso (braidNat (braid R' S) (braid S' R)).symm
          (cyclicShift R R' S S' ≫ (braid R' R ⊗ₘ braid S' S)) ≪⊗≫
        whiskerLeftIso (braid R' S ⊗ₘ braid S' R)
          (whiskerRightIso (cyclicShiftBraid R R' S S') (braid R' R ⊗ₘ braid S' S)) ≪⊗≫
        whiskerLeftIso ((braid R' S ⊗ₘ braid S' R) ≫ cyclicShift S S' R R')
          (braidNat (braid S' S) (braid R' R)).symm ≪⊗≫
        whiskerRightIso (cyclicShiftMirrorAsBraided R R' S S').symm (braid (S ⊗ S') (R ⊗ R')) :=
  rfl

/-- **(u6) at the exchanged letters, solved for its last three factors.** `E⁻¹ ; D⁻¹ ; C⁻¹ = (Θ^{mir}_{S,R})⁻¹ ; A ; B`:
`π_{R,S}`, `braidNat (braid S' S) (braid R' R)` and `Θ_{R,S}⁻¹` between the braidings of the pairs are the inverse mirror comparison
`(cyclicShiftMirrorBraid S S' R R')⁻¹`, `π_{S,R}` and the whole cell `(braidNat (braid R' S) (braid S' R))⁻¹`.

**Source.** The agents' statement (G1 hand UA for G4's junction (J), `lean/.sandbox/G1/direct_plans/U6/J_FIT_ANSWER.md` §1; typed by G4
hand UC): a corollary of DAG node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`.

**Proof (complete, in words).** By (u6) at `(S, S', R, R')`, `cyclicShiftMirrorBraid S S' R R' = thetaMirrorViaLower S S' R R'`, and the
right-hand side is `A ; B ; C ; D ; E` by definition (`thetaMirrorViaLower_exchanged`). So `(Θ^{mir}_{S,R})⁻¹ ; A ; B` is
`E⁻¹ ; D⁻¹ ; C⁻¹ ; B⁻¹ ; A⁻¹ ; A ; B`; `A⁻¹ ; A` and then `B⁻¹ ; B` cancel (`whiskerLeft_inv_hom`, `hom_inv_whiskerRight`, and the
structural isomorphisms between them, `Iso.inv_hom_id`), and what is left is `E⁻¹ ; D⁻¹ ; C⁻¹` up to associators of `B` (`bicategory`).
This uses the named `sorry` of (u6) (`cyclicShiftMirrorBraid_eq_viaLower`) and no other unproved statement. -/
theorem thetaMirrorViaLowerPhiFrames_eq_phiMirror (R R' S S' : B) :
    thetaMirrorViaLowerPhiFrames R R' S S' = thetaMirrorViaLowerPhiMirror R R' S S' := by
  unfold thetaMirrorViaLowerPhiFrames thetaMirrorViaLowerPhiMirror
  rw [cyclicShiftMirrorBraid_eq_viaLower S S' R R']
  unfold thetaMirrorViaLower
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_inv_hom_assoc,
    hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
