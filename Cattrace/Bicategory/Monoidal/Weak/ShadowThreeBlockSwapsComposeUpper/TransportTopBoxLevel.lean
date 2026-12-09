import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper

/-!
# The openings of transport (B°) in TB's generic shapes

Steps S2 (ii) and S4 of the upper transport (B°), `lem_three_block_swaps_transport_top_upper` (G1 hand IV; a `lean.parts` module of that
node, beside `TransportTopHoms` and `TransportTopJunction`). G2 built the partial openings of `ShadowThreeBlockOpeningUpper` cell for cell in
the generic shapes of G4 hand TB's `Weak.ThreeBlockCells.BraidNatSlotComp` (`lem_three_block_s2_cells`): at the instance of (B°),
`(f₁, f₂, g, k) = (C'_P, 𝟙_{P'} ⊗ Q, C'_R, 𝟙_{R'} ⊗ F)` with `F = M ⊙ (T_S ⊙ N)`, `θ = innerOpenMirror dR dS M N` and the five opened letters
`(w₁, …, w₅) = (R•_I, C'_R ⊗ C'_S, (1 ⊗ M) ⊗ (1 ⊗ N), a_{R',S,S'⊗P}, 𝟙_{R'} ⊗ f°)`, `f° = blockCloseMirror dS P`,

* the opening half of `ω°^{top}_1` (`omegaTopOpenMirror`, the letters after the braiding, first slot opened) is `botOpenGen` and the
  opening half of `ω°^{bot}_3` (`omegaBotOpenMirror` at `(dP, dR, dS; Q, M, N)`, the letters before the braiding, second slot opened) is
  `topOpenGen`, each whiskered into the necklace;
* the closing halves (`omegaTopTailMirror` / `omegaBotTailMirror` after their strand shifts) are `botCloseGen` / `topCloseGen` at
  `(X, f, g, k) = (R ⊗ R', E'_R, f° ⊗ 𝟙_{P'}, E'_P)`, `θ = closeOpenMirror dP dS`, the five closed letters
  `(v₁, …, v₅) = (a_{S,S'⊗P,P'}, U_S ⊗ a_{S',P,P'}, a•_{S,S',P⊗P'}, E'_S ⊗ E'_P, R_I)` (the bottom one followed by `evalTailMirror`).

So the C- and box-level content of (B°) is TB's `braidNat_two_open_five_inv` and its E-level content TB's `braidNat_two_close_three_inv`, applied
as they stand; this module records the four identifications (coherence of `⊙`, `bicategory`). Source: the agent's bookkeeping for
Campbell–Ponto, proof of Proposition 6.11 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The opening half of `ω°^{top}_1` is TB's `botOpenGen` (the opened letters after the braiding, in the first slot), whiskered. -/
theorem omegaTopOpenMirror_hom_gen :
    (omegaTopOpenMirror dR dS dP M N Q).hom =
      𝟙 _ ⊗≫
        runitInv (unitObj B) ◁
          ((botOpenGen dP.coev (𝟙 dP.dual ⊗ₘ Q) dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (runitInv (unitObj B))
              (dR.coev ⊗ₘ dS.coev) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P))
              (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (innerOpenMirror dR dS M N)).hom ▷
            (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [omegaTopOpenMirror, omegaTopOpenRestMirror, botOpenGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The opening half of `ω°^{bot}_3 = omegaBotMirror dP dR dS Q M N` is TB's `topOpenGen` (the opened letters before the braiding, in the
second slot), whiskered. -/
theorem omegaBotOpenMirror_hom_gen :
    (omegaBotOpenMirror dP dR dS Q M N).hom =
      𝟙 _ ⊗≫
        runitInv (unitObj B) ◁
          ((topOpenGen dP.coev (𝟙 dP.dual ⊗ₘ Q) dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (runitInv (unitObj B))
              (dR.coev ⊗ₘ dS.coev) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P))
              (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (innerOpenMirror dR dS M N)).hom ▷
            (cyclicShiftMirror P dP.dual R dR.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [omegaBotOpenMirror, omegaBotOpenRestMirror, topOpenGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The tail of `ω°^{top}_1`: the strand shift of `f°` in the second strand, then TB's `botCloseGen` (the closed letters after the
braiding, in the first slot), whiskered. -/
theorem omegaTopTailMirror_hom_gen :
    (omegaTopTailMirror dR dS dP).hom =
      𝟙 _ ⊗≫
        (strandShiftSecondMirror R dR.dual P dP.dual (S ⊗ (dS.dual ⊗ P)) (blockCloseMirror dS P)).hom ▷
          ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫
        cyclicShiftMirror R dR.dual (S ⊗ (dS.dual ⊗ P)) dP.dual ◁
          ((botCloseGen dR.ev (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) dP.ev (assoc S (dS.dual ⊗ P) dP.dual)
              (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual)) (dS.ev ⊗ₘ dP.ev) (runit (unitObj B))
              (closeOpenMirror dP dS)).hom ▷ runit (unitObj B)) ⊗≫ 𝟙 _ := by
  simp only [omegaTopTailMirror, botCloseGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The tail of `ω°^{bot}_3 = omegaBotMirror dP dR dS Q M N`: the strand shift of `f°` in the first strand, TB's `topCloseGen` (the closed
letters before the braiding, in the second slot) and `evalTailMirror`, whiskered. -/
theorem omegaBotTailMirror_hom_gen :
    (omegaBotTailMirror dP dR dS).hom =
      𝟙 _ ⊗≫
        (strandShiftFirstMirror P dP.dual R dR.dual (S ⊗ (dS.dual ⊗ P)) (blockCloseMirror dS P)).hom ▷
          ((dR.ev ⊗ₘ dP.ev) ≫ runit (unitObj B)) ⊗≫
        cyclicShiftMirror (S ⊗ (dS.dual ⊗ P)) dP.dual R dR.dual ◁
          ((topCloseGen dR.ev (blockCloseMirror dS P ⊗ₘ 𝟙 dP.dual) dP.ev (assoc S (dS.dual ⊗ P) dP.dual)
              (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) (assocInv S dS.dual (P ⊗ dP.dual)) (dS.ev ⊗ₘ dP.ev) (runit (unitObj B))
              (closeOpenMirror dP dS)).hom ▷ runit (unitObj B)) ⊗≫
        cyclicShiftMirror (S ⊗ (dS.dual ⊗ P)) dP.dual R dR.dual ◁
          ((𝟙 (R ⊗ dR.dual) ⊗ₘ (assoc S (dS.dual ⊗ P) dP.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual P dP.dual) ≫
              assocInv S dS.dual (P ⊗ dP.dual))) ◁ (evalTailMirror dP dR dS).hom) ⊗≫ 𝟙 _ := by
  simp only [omegaBotTailMirror, topCloseGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


/-! ### The mirrored swap at the opened words (the mirror of TB's `sigmaOpenBot` for the TOP swap) -/

section OpenedSwapMirror

variable (B)

/-- The prefix of the opened mirrored top swap, `R•_I ⊙ (R•_I ⊗ U_I) ≅ R•_I ⊙ (U_I ⊗ R•_I) ⊙ b_{I,I⊗I}`: the (s1°) unit cell
`braidUnitRunitInvIso⁻¹` inserts `b_{I,I}` after `R•_I`, and the pseudonaturality cell of `b` at `(U_I, R•_I)` carries it past `R•_I ⊗ U_I`
(the first two cells of `unitSwapTopPreMirror`, `CompatCells`). Mirror of G4's `sigmaOpenTopPre`. -/
def sigmaOpenTopPreMirror :
    runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅ runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ braid (unitObj B) (unitObj B ⊗ unitObj B) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso braidUnitRunitInvIso.symm (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (braidNat (𝟙 (unitObj B)) (runitInv (unitObj B))).symm ≪⊗≫
    Iso.refl _

variable {B}

/-- **The mirrored top swap at the opened passenger words** `σ°^{open}_1 : Ω°^{top}_open ≅ Ω°^{bot}_open`, between the target of
`omegaTopOpenMirror dR dS dP M N Q` (the opened word of `Ψ°^{top}_1`: the `S`-pair's closing letter `1_{R'} ⊗ f°`, `f° = blockCloseMirror dS P`, in
the FIRST slot before `P^{mir}_{R,P}`) and the target of `omegaBotOpenMirror dP dR dS Q M N` (the opened word of `Ψ°^{bot}_3`, `1_{R'} ⊗ f°` in
the second slot before `P^{mir}_{P,R}`): `sigmaOpenTopPreMirror` at the prefix, then the pseudonaturality cells of `b` (inverted, as (s1°)/(s2°) of
`sigmaMirror`) at the four letters `(C'_P, C'_R ⊗ C'_S)`, `(1 ⊗ Q, (1 ⊗ M) ⊗ (1 ⊗ N))`, `(U_{P'⊗R}, a_{R',S,S'⊗P})`, `(U_{P'⊗R}, 1_{R'} ⊗ f°)`, then
(s3°) `Θ^{mir}_{R,P} = cyclicShiftMirrorBraid R R' P P'` and (s4°) `s4Mirror dR dP`, each whiskered into its place and glued by `≪⊗≫`. It is
`σ°^{top}_1 = sigmaMirror dR dP F Q`, `F = M ⊙ (T_S ⊙ N)`, with the (s1°)/(s2°) cells at the compound letters `(C'_P ⊙ (1 ⊗ Q), C'_R ⊙ (1 ⊗ F))`
decomposed along the opened word (`fiveLetterNat⁻¹`). Mirror of G4's `sigmaOpenTop`; the second-slot twin of SU's `sigmaOpenBotMirror`. -/
def sigmaOpenTopMirror :
    runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) ≅
      runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ≫ cyclicShiftMirror P dP.dual R dR.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ runit (unitObj B) :=
  Iso.refl _ ≪⊗≫
    -- the prefix: `b_{I,I⊗I}` created
    whiskerRightIso (sigmaOpenTopPreMirror B) (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≪⊗≫
    -- the C-level: `b` at `(C'_P, C'_R ⊗ C'_S)`
    whiskerLeftIso (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B))) (whiskerRightIso (braidNat dP.coev (dR.coev ⊗ₘ dS.coev)).symm ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- the box level: `b` at `(1 ⊗ Q, (1 ⊗ M) ⊗ (1 ⊗ N))`
    whiskerLeftIso (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev))) (whiskerRightIso (braidNat (𝟙 dP.dual ⊗ₘ Q) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))).symm ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- the strand level, first letter: `b` at `(U_{P'⊗R}, a_{R',S,S'⊗P})`
    whiskerLeftIso (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)))) (whiskerRightIso (braidNat (𝟙 (dP.dual ⊗ R)) (assoc dR.dual S (dS.dual ⊗ P))).symm (((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- the strand level, second letter: `b` at `(U_{P'⊗R}, 1_{R'} ⊗ f°)`
    whiskerLeftIso (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P))) (whiskerRightIso (braidNat (𝟙 (dP.dual ⊗ R)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)).symm (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- (s3°): `Θ^{mir}_{R,P}`
    whiskerLeftIso (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P))) (whiskerRightIso (cyclicShiftMirrorBraid R dR.dual P dP.dual) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≪⊗≫
    -- (s4°)
    whiskerLeftIso (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) ≫ cyclicShiftMirror P dP.dual R dR.dual) (s4Mirror dR dP) ≪⊗≫
    Iso.refl _

end OpenedSwapMirror

/-! ### The opening half of transport (B°) -/

/-- **Transport (B°), the opening half**: `σ°^{top}_1 ; omegaBotOpenMirror₃ = omegaTopOpenMirror₁ ; σ°^{open}_1` — the mirrored top swap commutes
with the inner opening of the `S`-pair (steps S2-S4 of `lem_three_block_swaps_transport_top_upper` for the cells (w1°)-(w3°) of both openings).

**Proof.** (1) The (s1°)/(s2°) cells of `σ°^{top}_1 = sigmaMirror dR dP F Q` — `b_{(C'_P, C'_R)}⁻¹` and `b_{(1 ⊗ Q, 1 ⊗ F)}⁻¹` — paste (`squarePaste`) to
the cell `b_{(u_P, u_R)}⁻¹` at the compound letters `u_P = C'_P ⊙ (1_{P'} ⊗ Q)`, `u_R = C'_R ⊙ (1_{R'} ⊗ F)`. (2) The cells of `omegaBotOpenMirror₃`
that act before the braiding — `unitBlockMerge⁻¹`, `compTensorLeftId` — regroup `(C'_P ⊗ C'_R) ⊙ ((1 ⊗ Q) ⊗ (1 ⊗ F))` as `C'_P ⊗ u_R` with the passive
block `1 ⊗ Q` after it; `innerOpenMirror dR dS M N` acts in the SECOND slot and crosses the braiding by `braidNat_natural`, landing as `innerOpenMirror`
in the first slot `(−) ⊗ C'_P` after the braiding — the cells `blockUnitMerge⁻¹`, `compTensorRightId`, `map₂ (innerOpenMirror ×ₘ 𝟙)` of
`omegaTopOpenMirror₁`. (3) The cell `b_{(u_P, u_R^{open})}⁻¹` at the opened word `u_R^{open} = R•_I ⊙ (C'_R ⊗ C'_S) ⊙ ((1 ⊗ M) ⊗ (1 ⊗ N)) ⊙ a ⊙ (1 ⊗ f°)`
decomposes along its factors, `u_P` padded by unit 1-cells, into the five letters' cells of `sigmaOpenTopMirror`; the interchangers moving the passive
block `1 ⊗ Q` pass by `braidNat_natural`. (4) `Θ^{mir}_{R,P}` and (s4°) act after the braiding, disjoint from every opening cell: `whisker_exchange`.
The left side is then the right side cell for cell. ∎ Proved from TB's `braidNat_two_open_five_inv` AS IT STANDS (the second-slot form: in (B°) the
opened letters are in the second slot of `omegaBotOpenMirror₃ = topOpenGen` before the braiding and in the first slot of `omegaTopOpenMirror₁ = botOpenGen`
after it), the two hom forms `omegaTopOpenMirror_hom_gen` / `omegaBotOpenMirror_hom_gen` and two `whisker_exchange`s for (4) — TB's
`stbs_transportA_open_weak` mirrored step by step. Source: Campbell–Ponto, proof of Proposition 6.11 (`iterated_traces.tex` l. 1111); the agent's lemma. -/
theorem stbsm_transportTop_open_weak :
    (sigmaTopMirror dR dS dP M N Q).hom ≫ (omegaBotOpenMirror dP dR dS Q M N).hom =
      (omegaTopOpenMirror dR dS dP M N Q).hom ≫ (sigmaOpenTopMirror dR dS dP M N Q).hom := by
  rw [omegaTopOpenMirror_hom_gen, omegaBotOpenMirror_hom_gen]
  calc (sigmaTopMirror dR dS dP M N Q).hom ≫ (𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((topOpenGen dP.coev (𝟙 dP.dual ⊗ₘ Q) dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (runitInv (unitObj B)) (dR.coev ⊗ₘ dS.coev) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (innerOpenMirror dR dS M N)).hom ▷ (cyclicShiftMirror P dP.dual R dR.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))) ⊗≫ 𝟙 _)
      = braidUnitRunitInvIso.inv ▷ ((dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫ runitInv (unitObj B) ◁ ((squarePaste (braidNat dP.coev dR.coev) (braidNat (𝟙 dP.dual ⊗ₘ Q) (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))))).inv ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫ runitInv (unitObj B) ◁ (((dP.coev ⊗ₘ dR.coev) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))))) ◁ ((α_ (braid (dP.dual ⊗ R) (dR.dual ⊗ P)) (cyclicShiftMirror R dR.dual P dP.dual) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (cyclicShiftMirrorBraid R dR.dual P dP.dual).hom ▷ ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (α_ (cyclicShiftMirror P dP.dual R dR.dual) (braid (R ⊗ dR.dual) (P ⊗ dP.dual)) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).hom ≫ cyclicShiftMirror P dP.dual R dR.dual ◁ (s4Mirror dR dP).hom) ≫ (topOpenGen dP.coev (𝟙 dP.dual ⊗ₘ Q) dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (runitInv (unitObj B)) (dR.coev ⊗ₘ dS.coev) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (innerOpenMirror dR dS M N)).hom ▷ (cyclicShiftMirror P dP.dual R dR.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
        simp only [sigmaTopMirror, sigmaMirror, s1Mirror, s2Mirror, squarePaste, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
          Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory
    _ = braidUnitRunitInvIso.inv ▷ ((dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫ runitInv (unitObj B) ◁ ((squarePaste (braidNat dP.coev dR.coev) (braidNat (𝟙 dP.dual ⊗ₘ Q) (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))))).inv ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫ runitInv (unitObj B) ◁ ((topOpenGen dP.coev (𝟙 dP.dual ⊗ₘ Q) dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (runitInv (unitObj B)) (dR.coev ⊗ₘ dS.coev) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (innerOpenMirror dR dS M N)).hom ▷ (braid (dP.dual ⊗ R) (dR.dual ⊗ P) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P))) ◁ ((α_ (braid (dP.dual ⊗ R) (dR.dual ⊗ P)) (cyclicShiftMirror R dR.dual P dP.dual) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (cyclicShiftMirrorBraid R dR.dual P dP.dual).hom ▷ ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (α_ (cyclicShiftMirror P dP.dual R dR.dual) (braid (R ⊗ dR.dual) (P ⊗ dP.dual)) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).hom ≫ cyclicShiftMirror P dP.dual R dR.dual ◁ (s4Mirror dR dP).hom)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (topOpenGen dP.coev (𝟙 dP.dual ⊗ₘ Q) dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (runitInv (unitObj B)) (dR.coev ⊗ₘ dS.coev) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (innerOpenMirror dR dS M N)).hom ((α_ (braid (dP.dual ⊗ R) (dR.dual ⊗ P)) (cyclicShiftMirror R dR.dual P dP.dual) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (cyclicShiftMirrorBraid R dR.dual P dP.dual).hom ▷ ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (α_ (cyclicShiftMirror P dP.dual R dR.dual) (braid (R ⊗ dR.dual) (P ⊗ dP.dual)) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).hom ≫ cyclicShiftMirror P dP.dual R dR.dual ◁ (s4Mirror dR dP).hom)]
    _ = braidUnitRunitInvIso.inv ▷ ((dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫ runitInv (unitObj B) ◁ (((squarePaste (braidNat dP.coev dR.coev) (braidNat (𝟙 dP.dual ⊗ₘ Q) (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))))).inv ≫ (topOpenGen dP.coev (𝟙 dP.dual ⊗ₘ Q) dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (runitInv (unitObj B)) (dR.coev ⊗ₘ dS.coev) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (innerOpenMirror dR dS M N)).hom ▷ braid (dP.dual ⊗ R) (dR.dual ⊗ P)) ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫ runitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P))) ◁ ((α_ (braid (dP.dual ⊗ R) (dR.dual ⊗ P)) (cyclicShiftMirror R dR.dual P dP.dual) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (cyclicShiftMirrorBraid R dR.dual P dP.dual).hom ▷ ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (α_ (cyclicShiftMirror P dP.dual R dR.dual) (braid (R ⊗ dR.dual) (P ⊗ dP.dual)) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).hom ≫ cyclicShiftMirror P dP.dual R dR.dual ◁ (s4Mirror dR dP).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = braidUnitRunitInvIso.inv ▷ ((dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫ runitInv (unitObj B) ◁ ((braid (unitObj B) (unitObj B) ◁ (botOpenGen dP.coev (𝟙 dP.dual ⊗ₘ Q) dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (runitInv (unitObj B)) (dR.coev ⊗ₘ dS.coev) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (innerOpenMirror dR dS M N)).hom ≫ (fiveLetterNat dP.coev (𝟙 dP.dual ⊗ₘ Q) (runitInv (unitObj B)) (dR.coev ⊗ₘ dS.coev) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)).inv) ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫ runitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P))) ◁ ((α_ (braid (dP.dual ⊗ R) (dR.dual ⊗ P)) (cyclicShiftMirror R dR.dual P dP.dual) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (cyclicShiftMirrorBraid R dR.dual P dP.dual).hom ▷ ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (α_ (cyclicShiftMirror P dP.dual R dR.dual) (braid (R ⊗ dR.dual) (P ⊗ dP.dual)) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).hom ≫ cyclicShiftMirror P dP.dual R dR.dual ◁ (s4Mirror dR dP).hom)) ⊗≫ 𝟙 _ := by
        rw [braidNat_two_open_five_inv]
    _ = 𝟙 _ ⊗≫ ((braidUnitRunitInvIso.inv ▷ (((dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (runitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ◁ ((botOpenGen dP.coev (𝟙 dP.dual ⊗ₘ Q) dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (runitInv (unitObj B)) (dR.coev ⊗ₘ dS.coev) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (innerOpenMirror dR dS M N)).hom ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) : runitInv (unitObj B) ≫ (((dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⟶ (runitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ≫ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ⊗≫ runitInv (unitObj B) ◁ ((fiveLetterNat dP.coev (𝟙 dP.dual ⊗ₘ Q) (runitInv (unitObj B)) (dR.coev ⊗ₘ dS.coev) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)).inv ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫ runitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P))) ◁ ((α_ (braid (dP.dual ⊗ R) (dR.dual ⊗ P)) (cyclicShiftMirror R dR.dual P dP.dual) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (cyclicShiftMirrorBraid R dR.dual P dP.dual).hom ▷ ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (α_ (cyclicShiftMirror P dP.dual R dR.dual) (braid (R ⊗ dR.dual) (P ⊗ dP.dual)) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).hom ≫ cyclicShiftMirror P dP.dual R dR.dual ◁ (s4Mirror dR dP).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((runitInv (unitObj B) ◁ ((botOpenGen dP.coev (𝟙 dP.dual ⊗ₘ Q) dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (runitInv (unitObj B)) (dR.coev ⊗ₘ dS.coev) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (innerOpenMirror dR dS M N)).hom ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ≫ braidUnitRunitInvIso.inv ▷ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) : runitInv (unitObj B) ≫ (((dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⟶ (runitInv (unitObj B) ≫ braid (unitObj B) (unitObj B)) ≫ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R))) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ⊗≫ runitInv (unitObj B) ◁ ((fiveLetterNat dP.coev (𝟙 dP.dual ⊗ₘ Q) (runitInv (unitObj B)) (dR.coev ⊗ₘ dS.coev) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)).inv ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫ runitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dR.coev ⊗ₘ dS.coev)) ≫ ((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ assoc dR.dual S (dS.dual ⊗ P)) ≫ (𝟙 (dP.dual ⊗ R) ⊗ₘ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P))) ◁ ((α_ (braid (dP.dual ⊗ R) (dR.dual ⊗ P)) (cyclicShiftMirror R dR.dual P dP.dual) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).inv ≫ (cyclicShiftMirrorBraid R dR.dual P dP.dual).hom ▷ ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (α_ (cyclicShiftMirror P dP.dual R dR.dual) (braid (R ⊗ dR.dual) (P ⊗ dP.dual)) ((dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))).hom ≫ cyclicShiftMirror P dP.dual R dR.dual ◁ (s4Mirror dR dP).hom)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange braidUnitRunitInvIso.inv ((botOpenGen dP.coev (𝟙 dP.dual ⊗ₘ Q) dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (runitInv (unitObj B)) (dR.coev ⊗ₘ dS.coev) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (innerOpenMirror dR dS M N)).hom ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))]
    _ = (𝟙 _ ⊗≫ runitInv (unitObj B) ◁ ((botOpenGen dP.coev (𝟙 dP.dual ⊗ₘ Q) dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (runitInv (unitObj B)) (dR.coev ⊗ₘ dS.coev) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (innerOpenMirror dR dS M N)).hom ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫ 𝟙 _) ≫ (sigmaOpenTopMirror dR dS dP M N Q).hom := by
        simp only [sigmaOpenTopMirror, sigmaOpenTopPreMirror, fiveLetterNat, squarePaste, bicategoricalIsoComp, Iso.trans_hom,
          Iso.trans_inv, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
          whiskerRightIso_inv]
        bicategory

/-! ### The (w5°) renesting cells of `ω°^{bot}` as `cyclicShiftThreeMirrorFirstIso` -/

/-- `omegaBotRebracketFrontMirror ≫ omegaBotRebracketBackMirror` as its cells: the prefix renesting `runitInvUnitSplit`, `assocNat⁻¹` at the
coevaluations and at the boxes, then — whiskered under the renested prefix — the strand-level renesting `cyclicShiftThreeMirrorFirstIso R R' P P' S S'`
(`rebracketPreMirror`, `braidNat (𝟙 R') ρ°`, `rebracketPostAMirror`, `rebracketPostBMirror`: the same four cells by definition, `Strands`), over the
evaluations. -/
theorem omegaBotRebracketMirror_hom_firstIso :
    (omegaBotRebracketFrontMirror dR dS dP M N Q).hom ≫ (omegaBotRebracketBackMirror dR dS dP M N Q).hom =
      𝟙 _ ⊗≫ runitInvUnitSplit.hom ▷ ((dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ≫ omegaBotSuffixMirror dR dS dP) ⊗≫
        (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁ ((assocNat dR.coev dS.coev dP.coev).inv ▷ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ≫ omegaBotSuffixMirror dR dS dP)) ⊗≫
        (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev)) ◁ ((assocNat (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q)).inv ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ≫ omegaBotSuffixMirror dR dS dP)) ⊗≫
        (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ◁
          ((cyclicShiftThreeMirrorFirstIso R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [omegaBotRebracketFrontMirror, omegaBotRebracketBackMirror, cyclicShiftThreeMirrorFirstIso, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end Cattrace.ShadowDatum
