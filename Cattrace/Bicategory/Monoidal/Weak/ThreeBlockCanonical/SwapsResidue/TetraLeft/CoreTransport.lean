import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidNaturality
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft.CoreModif
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft.CoreTransportPasting

/-!
# The slot transport of the `Ξ`–`ν` core of brick G along a 1-cell

DAG node `lem_three_block_swaps_residue_tetra_left` (region S3 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraLeft/CoreTransport`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof of
Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the monoidal
symmetry map"). The statement is the agent's. Text written by `lean/.sandbox/G2/tetra_left_t1/gen/gen_level1.py`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- REGION T1-transport, explicit form (DAG node `lem_three_block_swaps_residue_tetra_left`; objects `S T P Q`, a 1-cell `f : P ⟶ Q`):
on the word `b_{S⊗T,P} ⊙ a•_{P,S,T} ⊙ b_{P⊗S,T} ⊙ (U_T ⊗ (f ⊗ U_S)) ⊙ a•_{T,Q,S}`, carrying `f` to the left across the word — by `b_{(f⊗U_S,U_T)}⁻¹`, the
naturality of `a•` at `(f, U_S, U_T)` (inverse) with the unit constraint `tensorIdRight`, `b_{(U_{S⊗T},f)}⁻¹` — then the unit of `a` at
`(S, T, Q)` and the core `cyclicShiftXiSyllepsisLCore S T Q`, then carrying `f` to the right again — by `tensorIdLeft⁻¹`, the naturality of
`a` at `(U_S, U_T, f)`, `b_{(U_S,U_T⊗f)}` — is: the naturality of `a•` at `(U_T, f, U_S)`, the unit of `a` at `(S, T, P)` and the core
`cyclicShiftXiSyllepsisLCore S T P`. (In the left tetrahedron: `S = Z`, `T = X'`, `f = a•_{Bx,Y,Z'} : Bx ⊗ By ⟶ (Bx ⊗ Y) ⊗ Z'`; the cells on the
left are factors of `swapBotBlockL`, `rebracketPre` and `swapsResidueLinkLeft`.)

Proof. The pasting lemma `xiSyllepsisCore_transport_pasting` with: `hUnit` = `braidNat_unitLeft` (the unit constraint moved through
the naturality cell of `b`), inverted; `hEta` = `assocUnit_isModif (𝟙 S) (𝟙 T) f`; `hMod` = `cyclicShiftXiSyllepsisLCore_isModif S T f`
(the modification axiom of the core in its third slot). -/
theorem cyclicShiftXiSyllepsisLCore_transport (S T : B) {P Q : B} (f : P ⟶ Q) :
    (𝟙 ((braid (S ⊗ T) P) ≫ (assocInv P S T) ≫ (braid (P ⊗ S) T) ≫ (𝟙 T ⊗ₘ (f ⊗ₘ 𝟙 S)) ≫ (assocInv T Q S)) ⊗≫ ((braid (S ⊗ T) P) ≫ (assocInv P S T)) ◁ ((braidNat (f ⊗ₘ 𝟙 S) (𝟙 T)).inv ▷ ((assocInv T Q S))) ⊗≫ ((braid (S ⊗ T) P)) ◁ ((assocInvNat f (𝟙 S) (𝟙 T)).inv ▷ ((braid (Q ⊗ S) T) ≫ (assocInv T Q S))) ⊗≫ ((braid (S ⊗ T) P)) ◁ ((tensorIdRight f S T).hom ▷ ((assocInv Q S T) ≫ (braid (Q ⊗ S) T) ≫ (assocInv T Q S))) ⊗≫ (braidNat (𝟙 (S ⊗ T)) f).inv ▷ ((assocInv Q S T) ≫ (braid (Q ⊗ S) T) ≫ (assocInv T Q S)) ⊗≫ ((𝟙 (S ⊗ T) ⊗ₘ f)) ◁ ((assocUnit S T Q).hom ▷ ((braid (S ⊗ T) Q) ≫ (assocInv Q S T) ≫ (braid (Q ⊗ S) T) ≫ (assocInv T Q S))) ⊗≫ ((𝟙 (S ⊗ T) ⊗ₘ f) ≫ (assoc S T Q)) ◁ (cyclicShiftXiSyllepsisLCore S T Q).hom ⊗≫ (tensorIdLeft S T f).inv ▷ ((assoc S T Q) ≫ (braid S (T ⊗ Q))) ⊗≫ (assocNat (𝟙 S) (𝟙 T) f).hom ▷ ((braid S (T ⊗ Q))) ⊗≫ ((assoc S T P)) ◁ (braidNat (𝟙 S) (𝟙 T ⊗ₘ f)).hom ⊗≫ 𝟙 ((assoc S T P) ≫ (braid S (T ⊗ P)) ≫ ((𝟙 T ⊗ₘ f) ⊗ₘ 𝟙 S)) : (braid (S ⊗ T) P) ≫ (assocInv P S T) ≫ (braid (P ⊗ S) T) ≫ (𝟙 T ⊗ₘ (f ⊗ₘ 𝟙 S)) ≫ (assocInv T Q S) ⟶ (assoc S T P) ≫ (braid S (T ⊗ P)) ≫ ((𝟙 T ⊗ₘ f) ⊗ₘ 𝟙 S)) =
      𝟙 ((braid (S ⊗ T) P) ≫ (assocInv P S T) ≫ (braid (P ⊗ S) T) ≫ (𝟙 T ⊗ₘ (f ⊗ₘ 𝟙 S)) ≫ (assocInv T Q S)) ⊗≫ ((braid (S ⊗ T) P) ≫ (assocInv P S T) ≫ (braid (P ⊗ S) T)) ◁ (assocInvNat (𝟙 T) f (𝟙 S)).hom ⊗≫ (assocUnit S T P).hom ▷ ((braid (S ⊗ T) P) ≫ (assocInv P S T) ≫ (braid (P ⊗ S) T) ≫ (assocInv T P S) ≫ ((𝟙 T ⊗ₘ f) ⊗ₘ 𝟙 S)) ⊗≫ ((assoc S T P)) ◁ ((cyclicShiftXiSyllepsisLCore S T P).hom ▷ (((𝟙 T ⊗ₘ f) ⊗ₘ 𝟙 S))) ⊗≫ 𝟙 ((assoc S T P) ≫ (braid S (T ⊗ P)) ≫ ((𝟙 T ⊗ₘ f) ⊗ₘ 𝟙 S)) := by
  have hU := braidNat_unitLeft (A := S) (A' := T) f
  have hE : ((𝟙 S ⊗ₘ 𝟙 T) ⊗ₘ f) ◁ (assocUnit S T Q).hom ≫ (compNat (assocNat (𝟙 S) (𝟙 T) f) (assocInvNat (𝟙 S) (𝟙 T) f)).hom =
      (idNat ((𝟙 S ⊗ₘ 𝟙 T) ⊗ₘ f)).hom ≫ (assocUnit S T P).hom ▷ ((𝟙 S ⊗ₘ 𝟙 T) ⊗ₘ f) :=
    assocUnit_isModif (𝟙 S) (𝟙 T) f
  have hM := cyclicShiftXiSyllepsisLCore_isModif S T f
  unfold IsModif at hM
  refine xiSyllepsisCore_transport_pasting
      (braidNat (f ⊗ₘ 𝟙 S) (𝟙 T))
      (assocInvNat f (𝟙 S) (𝟙 T))
      (tensorIdRight f S T)
      (braidNat (𝟙 (S ⊗ T)) f)
      (assocUnit S T Q)
      (cyclicShiftXiSyllepsisLCore S T Q)
      (tensorIdLeft S T f)
      (assocNat (𝟙 S) (𝟙 T) f)
      (braidNat (𝟙 S) (𝟙 T ⊗ₘ f))
      (assocInvNat (𝟙 S) (𝟙 T) f)
      (braidNat (𝟙 S ⊗ₘ 𝟙 T) f)
      (assocInvNat (𝟙 T) f (𝟙 S))
      (assocUnit S T P)
      (cyclicShiftXiSyllepsisLCore S T P)
      ?hUnit ?hEta ?hMod
  case hUnit =>
    rw [hU]
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
    bicategory
  case hEta =>
    refine Eq.trans ?_ (Eq.trans (congrArg (fun t => (ρ_ (((𝟙 S ⊗ₘ 𝟙 T) ⊗ₘ f))).inv ≫ t ≫ (α_ (assoc S T P) (assocInv S T P) (((𝟙 S ⊗ₘ 𝟙 T) ⊗ₘ f))).hom) hE) ?_)
    · simp only [compNat_hom]
      bicategory
    · simp only [idNat_hom]
      bicategory
  case hMod =>
    refine Eq.trans ?_ (Eq.trans hM ?_)
    · bicategory
    · simp only [compNat_hom]
      bicategory

end BraidedMonoidalBicategory

end Cattrace
