import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.ContextIsos
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidPseudonatAtUnitMain
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HexRefs
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper

/-!
# The letter stock: canonical references and the named letter classes of (W) at the unit

G3 hand BU, 2026-11-17 (the lead's item of 23:05Z; the refined convention (A), `lean/.sandbox/G3/braiding_unit_plan_BU/PLAN.md` §12;
NL's finding C1_LEDGER_PLAN.md §6–§7). One table for the three streams — NL's ledgers and (M) (`BraidPseudonatAtUnitMain`), BL's
`H_class` (`Shuffle22AtUnit`, `HexagonClassesAtUnit`), the monoidal unit identities T1 / T2(I) / T3.

## The calculus
`relClass ε ρ₁ ρ₂ θ` (NL, `AutClassConjInvariant`) is the class in `Aut(𝟙 X)` of a letter `θ : w₁ ≅ w₂` read through references `ρᵢ : wᵢ ≅ V` to a
base `V` with inverse data `ε`. Along a chain the classes telescope (`relClass_trans`), so the holonomy of a loop of letters is independent of the
references; the defect of (W) is the holonomy of `wL ; wR⁻¹`, and NL's `(M) := [Σ_L − Σ_R = m]` with free letter references is an iff. The content
is in the LETTER classes at a FIXED canonical stock of references, and in `m`, the class of a loop of stock references (PLAN §12.1–12.3).

## The stock (PLAN §12.2 (A1)): one reference per word, a function of the word
Parameters, exactly as in `HexagonClassesAtUnit`: `β : b ≅ 𝟙 (I⊗I)`, `b₂a : b_{I⊗I,I} ≅ a`, `b₂'ā : b_{I,I⊗I} ≅ a•`.
Stock cells: `β`, `b₂a`, `b₂'ā` and their tensor forms (`Shuffle22.trivUb/trivbU/…`, `trivbInvU`, `trivUbInv`, `braidInvTriv`; at I⁴ `bb` with
`tL₁/tL₂/tR₁/tR₂`); the unitor cells `θ₁ = unitorsAgreeStep₁`, `υ = unitorsAgreeIso`, `ρ_{I,I} = rightTwoUnitor I I`, `μ_{I,I} = middleTwoUnitor I I`,
`λ_{I,I} = leftTwoUnitor I I` and their tensor forms `U ⊗ υ`, `υ ⊗ U`; the constraint cells `ι`, `χ` of `⊗` (glue of the second kind: loops vanish by
the pseudofunctor axioms of `tensorFun`, not by `relClass_glue`); the equivalence data `ε^a η^a ε^b η^b ε^L η^L ε^R η^R` self-referenced
(consistent by the triangle identities, `relClass_leftTriangle`, `braid_leftTriangle_class`).

## Bases (one per (source, target); NL's pinned inverse data where it exists)
| type | base `V` | `ε` |
|---|---|---|
| `(I⊗I)⊗I ⟶ I⊗(I⊗I)` | `a` | `(assocUnit I I I).symm` (`rHat`) |
| `I⊗(I⊗I) ⟶ (I⊗I)⊗I` | `a•` | `assocCounit I I I` (`sHat`) |
| `(I⊗I)⊗I ⟶ I⊗I` | `R_{I⊗I}` | `runitIICounit` (NL) |
| `I⊗(I⊗I) ⟶ I⊗I` | `L_{I⊗I}` | `lunitIICounit` (NL) |
| `I⊗I ⟶ I` | `R_I` | `runitICounit` (NL) |
| `(I⊗I)⊗I ⟶ I` | `R_{I⊗I} ⊙ R_I` | `baseRRCounit` (here; NL's `wCounit` base `R_{I⊗I} ⊙ b ⊙ R_I` differs by `β`: `relClass_base_change`) |
| `I⊗(I⊗I) ⟶ I` | `L_{I⊗I} ⊙ R_I` | `baseLRCounit` (here) |

## The reference function on the words of the ledgers (`ref…` below)
Every reference is a composite of stock cells and bicategory glue; the route is FIXED here (PLAN §12.2 (A2)): the words `a ⊙ (U ⊗ R_I)`,
`a ⊙ (U ⊗ L_I)`, `a ⊙ L_{I⊗I}`, `R_I ⊗ U`, `L_I ⊗ U` are referenced through `ρ_{I,I}⁻¹`, `a ◁ (U ⊗ υ) ; ρ_{I,I}⁻¹` (`assocTensorLunit`), `Ω_I⁻¹`,
`μ_{I,I} ; …`, `λ_{I,I} ; …`; the mirror words `a• ⊙ (R_I ⊗ U)`, `a• ⊙ (L_I ⊗ U)`, `U ⊗ L_I`, `U ⊗ R_I` through `assocInvRunitTensorUnit`,
`refAInvLU` (= `leftTwoUnitorAssocInv I I` of `ShadowRearrangementUpper`, imported and cited: `a• ◁ λ_{I,I} ; ε^a ▷ _ ; λ_`), `θ₁`, `(U ⊗ υ⁻¹) ; θ₁`; a braiding letter `b` inside a word is removed by `β` (`b₂`, `b₂'` by `b₂a`, `b₂'ā`; `b ⊗ U`, `U ⊗ b` by
BL's `trivbU`, `trivUb`), `L_I` by `υ`.

## Status of every letter of (W) (PLAN §12.3): R = reference (class 0 at the stock, proved below where the form allows), U = unknown
(a named class below), C = cancels in pairs (named below for NL's statements), S = spent constituent of a stock cell (named below), G = glue
| letter | Lean cell | status | name here / where |
|---|---|---|---|
| `R_{I,I,I}`, `S_{I,I,I}` | `hexR I I I`, `hexS I I I` | U | BL's `rHatOf β b₂'ā`, `sHatOf β b₂a` (`HexagonClassesAtUnit`); related by `H_class` |
| `b_{(R_I,U)}` (Φ8) | `braidNat (runit I) (𝟙 I)` | U | `bHatRU β b₂a` — evaluated against `bHatLU` by `braidNat_natural (𝟙 (𝟙 I)) υ` |
| `b_{(U,L_I)}` (Φ'8) | `braidNat (𝟙 I) (lunit I)` | U | `bHatUL β b₂'ā` — against `bHatUR` |
| `b_{(L_I,U)}`, `b_{(U,R_I)}` | `braidNat (lunit I) (𝟙 I)`, `braidNat (𝟙 I) (runit I)` | S (inside `b₂a`, `b₂'ā`) | `bHatLU β b₂a`, `bHatUR β b₂'ā` |
| `R_b` (R2, R6, Φ5 piece), `L_b` (Ψ1 piece, Φ'6 piece) | `runitNat (braid I I)`, `lunitNat (braid I I)` | C (`wR2_add_wR6`) | `rHatB β`, `lHatB β` |
| `R_{b•}` (Φ5), `L_{b•}` (Φ'6) | `runitNat (braidInv I I)`, `lunitNat (braidInv I I)` | U (composite letters; C2 against `rHatB`/`lHatB` by the vmate ledger + the triangle) | `rHatBInv β`, `lHatBInv β` |
| `η^b, ε^b` (Φ2, Φ9, Φ'2, Φ'9), `ε^a, η^a` (Φ1, Φ7, Φ11, Φ'1, Φ'5) | `braidUnit/Counit`, `assocUnit/Counit` and whiskers | self-referenced (0) | `relClass_self_tgt/src`, `braid_leftTriangle_class` |
| `ρ_{I,I}` (Φ4, Φ6, Ω_I), `μ_{I,I}` (Φ10, Φ'10), `λ_{I,I}` (Φ'4, Φ'7), `θ₁` (Ω_I), `υ` (Ω_I, θ₃) | `rightTwoUnitor I I`, `middleTwoUnitor I I`, `leftTwoUnitor I I`, `unitorsAgreeStep₁`, `unitorsAgreeIso` | R | `rhoHat`, `muHat`, `lambdaHat`, `thetaHat₁`, `upsilonHat` = 0 (`…_eq_refl`) |
| `θ₂` | `unitorsAgreeStep₂` | U, T2(I) `θ₂ = υ ⊗ U` ⇒ 0 | `thetaHat₂` |
| `θ₃` (L6, R4) | `unitorsAgreeStep₃` | U, determined by its definition from `thetaHat₂`, `rHatRI`, `rHatLI` | `thetaHat₃` |
| `R_{R_I}` (Ψ'4), `R_{L_I}` (θ₃), `L_{R_I}` (Ψ1 via `lunitNat_comp`), `L_{L_I}` (Ψ4) | `runitNat (runit I)`, `runitNat (lunit I)`, `lunitNat (runit I)`, `lunitNat (lunit I)` | U — the unit-coherence unknowns; relations T1 (ρ, μ, `R_{R_I}`, `U⊗υ⁻¹`), T3 (λ, ρ, `L_{R_I}`, `R_{L_I}`) | `rHatRI`, `rHatLI`, `lHatRI`, `lHatLI` |
| `χ`, `χ'` (Ψ2, Ψ'2), `ι` | `braidUnitUChi`, `braidUnitZetaChi`, `(tensorFun B).mapId/mapComp` | G (second kind) | — |
| I⁴ level, through (H) (`H_class`): the hexagon words tensored by `U` | `hexSSrc/hexSTgt/hexRSrc/hexRTgt` under `− ⊗ U`, `U ⊗ −` | references | BL's `Shuffle22.refSSrcR b₂a`, `refSTgtR β`, `refSSrcL b₂a`, `refSTgtL β`, `refRSrcL b₂'ā`, `refRTgtL β`, `refRSrcR b₂'ā`, `refRTgtR β` (`Shuffle22HexRefs`) |
| I⁴ level: the words of `Dleft`/`Dright` | `wR1, wR2, wR3, wP, wR14, wR13, wR12, wQ` | references (one route per word, (A2)) | BL's `Shuffle22.ρR1 b₂a`, `ρR2 β b₂a`, `ρR3α β`, `ρP b₂a`, `ρR14 b₂'ā`, `ρR13 β b₂'ā`, `ρR12α β`, `ρQ b₂'ā` (`Shuffle22HexRefs`) |
| I⁴ level: the two junction loops (`ι`/`χ`), B1 (i)/(ii) `hexRSrcNat/hexRTgtNat` at `(L_I,U,U)`, `hexSSrcNat/hexSTgtNat` at `(U,U,L_I)` (§12.3 `â_{(L_I,U,U)}`, …), `π̂₃`/`π̂₄` in L1/L4 (§12.4 (v)) | — | G (predicted 0) / U at the I⁴ bases `wW₁/wW₂` | BL's, next in `Shuffle22HexRefs`/`Shuffle22Classes` — NOT here |
| I⁴ bases (BL, `Shuffle22HexFacesL`) | `V₁ = a₁ ⊙ a₃ : ((I⊗I)⊗I)⊗I ⟶ I⊗(I⊗(I⊗I))`, `V₂ = a•₃ ⊙ a•₁` | bases | BL's `Shuffle22.εV₁ ηV₁ εV₂ ηV₂` |
| I⁴ hexagon words | `hexRSrc (I⊗I) I I`, `hexRTgt (I⊗I) I I`, `hexSSrc I I (I⊗I)`, `hexSTgt I I (I⊗I)` | references | BL's `refR₂Src bb`, `refR₂Tgt b₂a` (b₂a twice, `pentagonator I I I I`), `refS₂Src bb`, `refS₂Tgt b₂'ā` (`pentRev I I I I`); factored `ρP' b₂a`, `ρQ' b₂'ā` |
| `R_{I⊗I,I,I}`, `S_{I,I,I⊗I}` | `hexR (I⊗I) I I`, `hexS I I (I⊗I)` | U — related to r̂/ŝ by B1 (i)/(ii) at the stock: `tr4R (rHat₂ b₂a bb) = rHatOf β b₂'ā + (unit letters)`, `tr4Y₂ (sHat₂ b₂'ā bb) = trA (sHatOf β b₂a) + (…)` (C2 needs both: (H) alone gives `2·(r̂ − trA ŝ)`) | BL's `rHat₂ b₂a bb`, `sHat₂ b₂'ā bb` |
| I⁴ junction classes in `Aut(𝟙 ((I⊗(I⊗I))⊗I))` | `ρP` vs `ρP'`, `ρQ` vs `ρQ'`, `refR3` vs `ρR3α`, `refR12` vs `ρR12α` | G (predicted 0; §12.4 (v)) | BL's `jP b₂a ε₁`, `jQ b₂'ā ε₂`, `jR3 β ε₁`, `jR12 β ε₂`; results `relClass_fL1`, `relClass_fL4_symm` |
| (H) dressed (BL, `Shuffle22Dressed`) | pinned counits `εRI2 εLI2 εRI3 εLI3` of `R_{I⊗(I⊗I)}, L_{I⊗(I⊗I)}, R_{(I⊗I)⊗I}, L_{(I⊗I)⊗I}` | bases | `hexR_III_eq_hexS_dressed_class`: `tr_{a₂}(tr_L r̂) + tr_{P₁₄}(tr_R r̂) − tr_{P₃}(tr_L ŝ) − tr_R ŝ = jR12 − jR3 + jQ − jP + tr_{a•⊗U}(r̂₂) − tr_{a₂⊙(U⊗a)}(ŝ₂)` |
| canonical contexts out of `X₀ = (I⊗(I⊗I))⊗I` (lead 00:04Z) | `X₀ ⟶ (I⊗I)⊗I`: `T_W = a₂ ⊙ L_{(I⊗I)⊗I}`; `X₀ ⟶ I⊗(I⊗I)`: `T_W ⊙ a`; `X₀ ⟶ ((I⊗I)⊗I)⊗I`: `a• ⊗ U`; `X₀ ⟶ I⊗(I⊗(I⊗I))`: `a₂ ⊙ (U ⊗ a)` | canonical | BL's `εTW := compCounit εC2 εLI3`, `ηTW` (BL's module); the context isos `kappa₀`, `ctxR2`, `ctxR3 β`, `ctxR14 b₂'ā` are in `ContextIsos` §3 |
| I⁴ → A_W transports (this module, below) | `(I⊗I)⊗I ⟶ ((I⊗I)⊗I)⊗I`: `R•_{(I⊗I)⊗I}`; `⟶ I⊗((I⊗I)⊗I)` (hub): `L•_{(I⊗I)⊗I}`; `⟶ X₀`: `L• ⊙ a•₂ = T_W⁻¹`; `⟶ I⊗(I⊗(I⊗I))`: `L• ⊙ (U⊗a)` | bases | `runitInvIIICounit/Unit`, `tr4R`; `lunitInvIIICounit/Unit`, `tr4H`; `baseX₀Counit/Unit`, `tr4X₀`; `baseY₂Counit/Unit`, `tr4Y₂`; `twInvTW : T_W⁻¹ ⊙ T_W ≅ 𝟙` (so `tr4X₀ ∘ tr_{T_W} = id` by `autTransport_eq_self_of_iso_id`) |
| BL's Identify (`Shuffle22Identify`): pinned `εLUU ηLUU εUUL ηUUL` of `LUU = (L_I⊗U)⊗U`, `UUL = U⊗(U⊗L_I)` | `hexRSrcNat (lunit I) (𝟙 I) (𝟙 I)`, `hexRTgtNat …`, `hexSSrcNat (𝟙 I) (𝟙 I) (lunit I)`, `hexSTgtNat …` — the `(L_I,U,U)`-naturality letters of §12.3 | U (unit-coherence unknowns of the hexagon modifications) | `nRSrc b₂'ā bb σ₁L`, `nRTgt β b₂a σ₁L` in `Aut(𝟙 (((I⊗I)⊗I)⊗I))`; `nSSrc b₂a bb σ₂L`, `nSTgt β b₂'ā σ₂L` in `Aut(𝟙 (I⊗(I⊗(I⊗I))))`; `identify_rHat₂ : rHat₂ b₂a bb = −nRSrc + autTransport εLUU r̂ + nRTgt`, `identify_sHat₂` (with `εUUL`, `trA ŝ`) |
| BL's Canonical (`Shuffle22Canonical`) | `TW := a₂ ≫ L_{(I⊗I)⊗I}`, `TWinv := L•_{(I⊗I)⊗I} ≫ a•₂` (abbrevs) | canonical (= this module's `tr4X₀` base) | `εTW := baseX₀Unit.symm`, `ηTW := baseX₀Counit.symm`, `εTWinv := twInvTW`, `ηTWinv := baseX₀Unit` (aliases of this module's defs); `autTransport_TW`, `autTransport_TWinv_TW` |
| the I⁴ context isomorphisms (`ContextIsosI4`, BU) | K0 `κ₀ : (a•⊗U) ⊙ R_{(I⊗I)⊗I} ≅ T_W`; K2 `κR2 : R_{I⊗(I⊗I)} ≅ T_W ⊙ a`; K3 `κR3 β : P₃ ⊙ L_{I⊗(I⊗I)} ≅ T_W ⊙ a`; K14 `κR14 b₂'ā : P₁₄ ⊙ R_{(I⊗I)⊗I} ≅ T_W`; S1 `σ₁L : LUU ⊙ a ≅ (a₁ ⊙ a₃) ⊙ UUL`; S2 `σ₂L : UUL ⊙ a• ≅ (a•₃ ⊙ a•₁) ⊙ LUU`; K4 `κ₄ : LUU ≅ R_{(I⊗I)⊗I}`; K5 `κ₅ : UUL ≅ L_{I⊗(I⊗I)}` | context isos (not references) | consumed by `autTransport_eq_of_iso` in BL's `H_W`; BL's derived `κ₀' : TWinv ⊙ (a•⊗U) ≅ R•_{(I⊗I)⊗I}`, `κY2 : TWinv ⊙ (a₂ ⊙ (U⊗a)) ≅ L• ⊙ (U⊗a)`, `κ₄' : R• ⊙ LUU ≅ 𝟙`, `κ₅' : (L• ⊙ (U⊗a)) ⊙ UUL ≅ a` (`Shuffle22HW`) |
| (H) in `A_W` (BL, `Shuffle22HW`) | — | results | `H_W : 2·(r̂ − trA ŝ) = tr4X₀(jR12 − jR3 + jQ − jP) + tr4R (rHat₂ b₂a bb) − tr4Y₂ (sHat₂ b₂'ā bb)`; `H_W_identified : r̂ − trA ŝ = tr4X₀(jR12 − jR3 + jQ − jP) + tr4R (nRTgt − nRSrc) − tr4Y₂ (nSTgt − nSSrc)` (hypotheses `W₁' W₂' ε₁ η₁ ε₂`: inverse data of `wW₁`, `wW₂`) |
| NL's UnitResidualZeros (status column UPDATED) | `thetaHat₃`, `lHatLI`, `lHatRI`, `rHatB β`, `lHatB β`, `rHatBInv β`, `lHatBInv β`, `chiHat β`, `chiHat' β` | = 0 PROVED (`…_eq_refl`: `thetaHat₃_eq_refl` by `runit_whiskerLeft_unitorsAgree`; `lHatLI_eq_refl`, `lHatRI_eq_refl` by θ₁'s spec and `DualPair.lunitNat_natural`; `rHatB/lHatB/rHatBInv/lHatBInv_eq_refl` by `runitNat_natural₂`/`lunitNat_natural₂` + `runitNat_id`/`lunitNat_id`; `chiHat_eq_refl` by tensorFun's axioms (`chi_loop_eq_refl`); `chiHat'_eq_refl` by `chiR_pf` + `unit_loop_T2` (T2(I) `unitorsAgreeStep₂_hom_eq`)); `lHatBR β = lHatRI` (`lHatBR_eq_lHatRI`), `rHatBL β = rHatRI` (`rHatBL_eq_rHatRI`); NL's mismatch classes `mLBR mRBL mRBI mLBI` (Openings), `mRBI = mLBI = 0` | `braidUnitAgreeW_iff_M_reduced : braidUnitAgreeW B ↔ −trA (sHatOf β b₂a) − bHatRU β b₂a + rHatOf β b₂'ā + trA (bHatUL β b₂'ā) − mStock β b₂a b₂'ā = 0` |
| REMAINING UNKNOWNS of the reduced (M) (PLAN §13) | `mStock` (i), `bHatRU`/`bHatUL` (iii), the four `j`'s (predicted 0), the four `n`-letters | U | owners: NL (i), (iii); the j's and n's: NL or BL (lead); then `r̂ − trA ŝ` by `H_W_identified` and `abel` |
| NL's classes at the stock (`BraidPseudonatAtUnitRefs`) | `braidUnitUChi I`, `braidUnitZetaChi I`, `lunitNat (b ≫ R_I)`, `runitNat (b ≫ L_I)`; the mismatch loop | G (χ̂, χ̂'; tensorFun's axioms, χ̂' also T2(I)) / U (= `lHatRI`, `rHatRI` by `…_natural₂`) / m | NL's `chiHat β`, `chiHat' β`, `lHatBR β`, `rHatBL β`, `mStock β b₂a b₂'ā`, `stockData`, `braidUnitAgreeW_iff_M_stock`; `UnitResidualOpenings`: `lHatBR_eq`, `rHatBL_eq`, `rHatBInv_eq`, `lHatBInv_eq` |

## NL's precisions (23:29Z) and the `RefData` interface (NL's `prep/refs/RefDataScratch.lean`, 16cebe65)
(i) The self-referenceable letters (`ε̂_a, η̂_a, η̂^{b⊗U}, η̂^{U⊗b}, η̂_b`) stay PARAMETRIC classes `relClass ε ρ₁ ρ₂ letter` in NL's lemmas; the stock
instantiates them with the letter itself (`ρ₂ := letter⁻¹ ≪≫ ρ₁`, class 0 by `relClass_self_tgt`): the self-referenced fields of `RefData` are the
existing names `assocCounit I I I` (`ρe₁`), `(assocUnit I I I).symm` (`ρa₂`), `buCounit` (`ρh₂`), `ubCounit` (`ρh'₂`), `(braidUnit I I).symm` (`ρη₂`),
`Iso.refl _` (`ρe₂ ρa₁ ρh₁ ρh'₁ ρη₁`), with the endo bases `V₂ V₃ V₄ := 𝟙 _`, `ε := λ_ (𝟙 _)`, `η := (λ_ (𝟙 _)).symm`.
(ii) The composite letters `R_{b•}` (Φ5, `runitNat (braidInv I I)`) and `L_{b•}` (Φ'6, `lunitNat (braidInv I I)`) are kept by NL as NAMED
UNKNOWNS `rHatBInv β`, `lHatBInv β` (references `refbInvUR β` / `refRbInv β`, `refUbInvL β` / `refLbInv β`); opening them by the vmate ledger
(`runitNat_braidInv_class` / `lunitNat_braidInv_class`: `η̂_b`, `R̂_b` / `L̂_b`, `ε̂^{b⊗U}` / `ε̂^{U⊗b}` pieces) costs a further mismatch class, so
C2 evaluates them against `rHatB β` / `lHatB β` by that ledger and the triangle identity.
(iii) `RefData` field → stock name: `V₁ ε₁ η₁` = `runit (I⊗I)`, `runitIICounit`, `runitIIUnit`; `V₅ ε₅ η₅` = `lunit (I⊗I)`, `lunitIICounit`, `lunitIIUnit`;
`V₆ ε₆ η₆` = `lunit (I⊗I) ≫ runit I`, `baseLRCounit`, `baseLRUnit`; `V₇ ε₇ η₇` = `runit (I⊗I) ≫ runit I`, `baseRRCounit`, `baseRRUnit`;
`ρSS ρST ρRS ρRT` = BL's `refSSrc b₂a`, `refSTgt β`, `refRSrc b₂'ā`, `refRTgt β`; `ρρ₁ ρρ₂` = `Iso.refl _`, `refAUR`; `ρμ₁ ρμ₂` = `refRU`, `refAUL`;
`ρla₁ ρla₂` = `refLU`, `refAL`; `ρR₁ ρR₂` = `refbInvUR β`, `refRbInv β`; `ρRb₁ ρRb₂` = `refbUR β`, `refRb β`; `ρb₁ ρb₂` = `refRUb β`, `refB₂UR b₂a`;
`ρL₁ ρL₂` = `refUbInvL β`, `refLbInv β`; `ρb'₁ ρb'₂` = `refULb β`, `refB₂'LU b₂'ā`; `ρχ₁ ρχ₂` = `refUbR β`, `refUbUR β`; `ρχ'₁ ρχ'₂` = `refbLU β`, `refbULU β`;
`ρLn₁ ρLn₂` = `refUbRL β`, `refLbR β`; `ρLL₁ ρLL₂` = `refULL`, `refLL`; `ρRn₁ ρRn₂` = `refbLUR β`, `refRbL β`; `ρRR₁ ρRR₂` = `refRUR`, `Iso.refl _`;
`ρθ₁` = `refRL`; `ρ₀Φ ρ₀Φ'` = `refPhi₀ β`, `refPhi'₀ β`. Every value is compositional (A2): a `b` inside a word is removed by `β` (`refbR β`, `refbL β`
for the words `b ⊙ R_I`, `b ⊙ L_I` of type `I⊗I ⟶ I`, base `R_I`), tensor forms by `tensorLeftIso₁₁ / tensorRightIso₁₁` of the inner reference.

Imports: `ContextIsos` (hence `HexagonClassesAtUnit`, `Bridge`, `UnitorsAgree`, `Weak.Sylleptic`, `NecklaceSinkMoves`), NL's Main for the
pinned inverse data and `relClass_self_tgt/src`, BL's `Shuffle22HexRefs` for the I⁴ names cited above, `ShadowRearrangementUpper` for
`leftTwoUnitorAssocInv`; never the parent statement module `BraidingUnitAgreeWeak`. Nothing the library has is restated here.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.LetterStock

open MonoidalBicategory Cattrace.Bicategory Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-! ### Bases for the two types into `I` -/

/-- Inverse data of the base `R_{I⊗I} ⊙ R_I : (I⊗I)⊗I ⟶ I` (NL's `wCounit` uses `R_{I⊗I} ⊙ b ⊙ R_I`; the base change is `β`). -/
def baseRRCounit : (runit (I ⊗ I) ≫ runit I) ≫ (runitInv I ≫ runitInv (I ⊗ I)) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  compCounit runitIICounit runitICounit

/-- Inverse data of the base `L_{I⊗I} ⊙ R_I : I⊗(I⊗I) ⟶ I`. -/
def baseLRCounit : (lunit (I ⊗ I) ≫ runit I) ≫ (runitInv I ≫ lunitInv (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  compCounit lunitIICounit runitICounit

/-! ### The reference function, type `(I⊗I)⊗I ⟶ I⊗I` (base `R_{I⊗I}`) -/

/-- `a ⊙ (U ⊗ R_I) ≅ R_{I⊗I}`: `ρ_{I,I}⁻¹`. -/
def refAUR : assoc I I I ≫ (𝟙 I ⊗ₘ runit I) ≅ runit (I ⊗ I) := (rightTwoUnitor I I).symm
/-- `a ⊙ (U ⊗ L_I) ≅ R_{I⊗I}`: `a ◁ (U ⊗ υ) ; ρ_{I,I}⁻¹` (`assocTensorLunit`). -/
def refAUL : assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≅ runit (I ⊗ I) := assocTensorLunit
/-- `a ⊙ L_{I⊗I} ≅ R_{I⊗I}`: `Ω_I⁻¹`. -/
def refAL : assoc I I I ≫ lunit (I ⊗ I) ≅ runit (I ⊗ I) := (omegaI (B := B)).symm
/-- `R_I ⊗ U ≅ R_{I⊗I}`: `μ_{I,I}` then `refAUL` (so `μ̂ = 0`). -/
def refRU : (runit I ⊗ₘ 𝟙 I) ≅ runit (I ⊗ I) := middleTwoUnitor I I ≪≫ refAUL
/-- `L_I ⊗ U ≅ R_{I⊗I}`: `λ_{I,I}` then `refAL` (so `λ̂ = 0`). -/
def refLU : (lunit I ⊗ₘ 𝟙 I) ≅ runit (I ⊗ I) := leftTwoUnitor I I ≪≫ refAL
/-- `(R_I ⊗ U) ⊙ b ≅ R_{I⊗I}`: `β` then `refRU`. -/
def refRUb (β : braid I I ≅ 𝟙 (I ⊗ I)) : (runit I ⊗ₘ 𝟙 I) ≫ braid I I ≅ runit (I ⊗ I) :=
  whiskerLeftIso _ β ≪≫ ρ_ _ ≪≫ refRU
/-- `(L_I ⊗ U) ⊙ b ≅ R_{I⊗I}`: `β` then `refLU`. -/
def refLUb (β : braid I I ≅ 𝟙 (I ⊗ I)) : (lunit I ⊗ₘ 𝟙 I) ≫ braid I I ≅ runit (I ⊗ I) :=
  whiskerLeftIso _ β ≪≫ ρ_ _ ≪≫ refLU
/-- `b₂ ⊙ (U ⊗ R_I) ≅ R_{I⊗I}`: `b₂a` then `refAUR`. -/
def refB₂UR (b₂a : braid (I ⊗ I) I ≅ assoc I I I) : braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ runit I) ≅ runit (I ⊗ I) :=
  whiskerRightIso b₂a _ ≪≫ refAUR
/-- `b₂ ⊙ (U ⊗ L_I) ≅ R_{I⊗I}`: `b₂a` then `refAUL`. -/
def refB₂UL (b₂a : braid (I ⊗ I) I ≅ assoc I I I) : braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ lunit I) ≅ runit (I ⊗ I) :=
  whiskerRightIso b₂a _ ≪≫ refAUL
/-- `(b ⊗ U) ⊙ R_{I⊗I} ≅ R_{I⊗I}`: BL's `trivbU β` then `λ_`. -/
def refbUR (β : braid I I ≅ 𝟙 (I ⊗ I)) : (braid I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I) ≅ runit (I ⊗ I) :=
  whiskerRightIso (Shuffle22.trivbU β) _ ≪≫ λ_ _
/-- `R_{I⊗I} ⊙ b ≅ R_{I⊗I}`: `β` then `ρ_`. -/
def refRb (β : braid I I ≅ 𝟙 (I ⊗ I)) : runit (I ⊗ I) ≫ braid I I ≅ runit (I ⊗ I) := whiskerLeftIso _ β ≪≫ ρ_ _

/-! ### The reference function, type `I⊗(I⊗I) ⟶ I⊗I` (base `L_{I⊗I}`) -/

/-- `U ⊗ L_I ≅ L_{I⊗I}`: `θ₁`. -/
def refUL : (𝟙 I ⊗ₘ lunit I) ≅ lunit (I ⊗ I) := unitorsAgreeStep₁
/-- `U ⊗ R_I ≅ L_{I⊗I}`: `U ⊗ υ⁻¹` then `θ₁`. -/
def refUR : (𝟙 I ⊗ₘ runit I) ≅ lunit (I ⊗ I) := tensorLeftIso₁₁ I unitorsAgreeIso.symm ≪≫ unitorsAgreeStep₁
/-- `a• ⊙ (L_I ⊗ U) ≅ L_{I⊗I}`: `a• ◁ λ_{I,I} ; (ε^a ▷ L_{I⊗I}) ; λ_` (the cell `leftTwoUnitorAssocInv I I` of `ShadowRearrangementUpper`). -/
def refAInvLU : assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I) ≅ lunit (I ⊗ I) := leftTwoUnitorAssocInv I I
/-- `a• ⊙ (R_I ⊗ U) ≅ L_{I⊗I}`: `assocInvRunitTensorUnit` (`a• ◁ μ_{I,I} ; ε^a ▷ _ ; λ_ ; θ₁`). -/
def refAInvRU : assocInv I I I ≫ (runit I ⊗ₘ 𝟙 I) ≅ lunit (I ⊗ I) := assocInvRunitTensorUnit
/-- `(U ⊗ L_I) ⊙ b ≅ L_{I⊗I}`: `β` then `refUL`. -/
def refULb (β : braid I I ≅ 𝟙 (I ⊗ I)) : (𝟙 I ⊗ₘ lunit I) ≫ braid I I ≅ lunit (I ⊗ I) :=
  whiskerLeftIso _ β ≪≫ ρ_ _ ≪≫ refUL
/-- `(U ⊗ R_I) ⊙ b ≅ L_{I⊗I}`: `β` then `refUR`. -/
def refURb (β : braid I I ≅ 𝟙 (I ⊗ I)) : (𝟙 I ⊗ₘ runit I) ≫ braid I I ≅ lunit (I ⊗ I) :=
  whiskerLeftIso _ β ≪≫ ρ_ _ ≪≫ refUR
/-- `b₂' ⊙ (L_I ⊗ U) ≅ L_{I⊗I}`: `b₂'ā` then `refAInvLU`. -/
def refB₂'LU (b₂'ā : braid I (I ⊗ I) ≅ assocInv I I I) : braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ lunit (I ⊗ I) :=
  whiskerRightIso b₂'ā _ ≪≫ refAInvLU
/-- `b₂' ⊙ (R_I ⊗ U) ≅ L_{I⊗I}`: `b₂'ā` then `refAInvRU`. -/
def refB₂'RU (b₂'ā : braid I (I ⊗ I) ≅ assocInv I I I) : braid I (I ⊗ I) ≫ (runit I ⊗ₘ 𝟙 I) ≅ lunit (I ⊗ I) :=
  whiskerRightIso b₂'ā _ ≪≫ refAInvRU
/-- `(U ⊗ b) ⊙ L_{I⊗I} ≅ L_{I⊗I}`: BL's `trivUb β` then `λ_`. -/
def refUbL (β : braid I I ≅ 𝟙 (I ⊗ I)) : (𝟙 I ⊗ₘ braid I I) ≫ lunit (I ⊗ I) ≅ lunit (I ⊗ I) :=
  whiskerRightIso (Shuffle22.trivUb β) _ ≪≫ λ_ _
/-- `L_{I⊗I} ⊙ b ≅ L_{I⊗I}`: `β` then `ρ_`. -/
def refLb (β : braid I I ≅ 𝟙 (I ⊗ I)) : lunit (I ⊗ I) ≫ braid I I ≅ lunit (I ⊗ I) := whiskerLeftIso _ β ≪≫ ρ_ _

/-! ### The reference function, types `I⊗I ⟶ I` (base `R_I`), `(I⊗I)⊗I ⟶ I` (base `R_{I⊗I} ⊙ R_I`), `I⊗(I⊗I) ⟶ I` (base `L_{I⊗I} ⊙ R_I`) -/

/-- `L_I ≅ R_I`: `υ`. -/
def refLI : lunit I ≅ runit I := unitorsAgreeIso
/-- `R_{I⊗I} ⊙ L_I ≅ R_{I⊗I} ⊙ R_I`: `R_{I⊗I} ◁ υ`. -/
def refRL : runit (I ⊗ I) ≫ lunit I ≅ runit (I ⊗ I) ≫ runit I := whiskerLeftIso _ refLI
/-- `(R_I ⊗ U) ⊙ R_I ≅ R_{I⊗I} ⊙ R_I`: `refRU ▷ R_I`. -/
def refRUR : (runit I ⊗ₘ 𝟙 I) ≫ runit I ≅ runit (I ⊗ I) ≫ runit I := whiskerRightIso refRU _
/-- `(L_I ⊗ U) ⊙ R_I ≅ R_{I⊗I} ⊙ R_I`: `refLU ▷ R_I`. -/
def refLUR : (lunit I ⊗ₘ 𝟙 I) ≫ runit I ≅ runit (I ⊗ I) ≫ runit I := whiskerRightIso refLU _
/-- `L_{I⊗I} ⊙ L_I ≅ L_{I⊗I} ⊙ R_I`: `L_{I⊗I} ◁ υ`. -/
def refLL : lunit (I ⊗ I) ≫ lunit I ≅ lunit (I ⊗ I) ≫ runit I := whiskerLeftIso _ refLI
/-- `(U ⊗ R_I) ⊙ L_I ≅ L_{I⊗I} ⊙ R_I`: `refUR ▷ L_I` then `refLL`. -/
def refURL : (𝟙 I ⊗ₘ runit I) ≫ lunit I ≅ lunit (I ⊗ I) ≫ runit I := whiskerRightIso refUR _ ≪≫ refLL
/-- `(U ⊗ L_I) ⊙ L_I ≅ L_{I⊗I} ⊙ R_I`: `refUL ▷ L_I` then `refLL`. -/
def refULL : (𝟙 I ⊗ₘ lunit I) ≫ lunit I ≅ lunit (I ⊗ I) ≫ runit I := whiskerRightIso refUL _ ≪≫ refLL

/-! ### The unknowns: named letter classes at the stock references -/

/-- `b̂_{(R_I,U)}` (Φ8): the class of `braidNat (runit I) (𝟙 I) : (R_I ⊗ U) ⊙ b ≅ b₂ ⊙ (U ⊗ R_I)` at the stock, in `Aut(𝟙 ((I⊗I)⊗I))`. -/
def bHatRU (β : braid I I ≅ 𝟙 (I ⊗ I)) (b₂a : braid (I ⊗ I) I ≅ assoc I I I) : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  relClass runitIICounit (refRUb β) (refB₂UR b₂a) (braidNat (runit I) (𝟙 I))
/-- `b̂_{(U,L_I)}` (Φ'8): the class of `braidNat (𝟙 I) (lunit I) : (U ⊗ L_I) ⊙ b ≅ b₂' ⊙ (L_I ⊗ U)` at the stock, in `Aut(𝟙 (I⊗(I⊗I)))`. -/
def bHatUL (β : braid I I ≅ 𝟙 (I ⊗ I)) (b₂'ā : braid I (I ⊗ I) ≅ assocInv I I I) : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  relClass lunitIICounit (refULb β) (refB₂'LU b₂'ā) (braidNat (𝟙 I) (lunit I))
/-- `b̂_{(L_I,U)}`: the class of `braidNat (lunit I) (𝟙 I)`, a constituent of `b₂a` (`braidTensorUnitLeftIso`): determined by the stock. -/
def bHatLU (β : braid I I ≅ 𝟙 (I ⊗ I)) (b₂a : braid (I ⊗ I) I ≅ assoc I I I) : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  relClass runitIICounit (refLUb β) (refB₂UL b₂a) (braidNat (lunit I) (𝟙 I))
/-- `b̂_{(U,R_I)}`: the class of `braidNat (𝟙 I) (runit I)`, a constituent of `b₂'ā` (`braidTensorUnitRightIso`): determined by the stock. -/
def bHatUR (β : braid I I ≅ 𝟙 (I ⊗ I)) (b₂'ā : braid I (I ⊗ I) ≅ assocInv I I I) : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  relClass lunitIICounit (refURb β) (refB₂'RU b₂'ā) (braidNat (𝟙 I) (runit I))
/-- `R̂_b` (R2, R6, the `R_b⁻¹` piece of `R_{b•}` in Φ5): the class of `runitNat (braid I I) : (b ⊗ U) ⊙ R_{I⊗I} ≅ R_{I⊗I} ⊙ b`; cancels (`wR2_add_wR6`). -/
def rHatB (β : braid I I ≅ 𝟙 (I ⊗ I)) : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  relClass runitIICounit (refbUR β) (refRb β) (runitNat (braid I I))
/-- `L̂_b` (the `L_b⁻¹` piece of `L_{b•}` in Φ'6, Ψ1): the class of `lunitNat (braid I I) : (U ⊗ b) ⊙ L_{I⊗I} ≅ L_{I⊗I} ⊙ b`. -/
def lHatB (β : braid I I ≅ 𝟙 (I ⊗ I)) : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  relClass lunitIICounit (refUbL β) (refLb β) (lunitNat (braid I I))
/-- `θ̂₂`: the class of `unitorsAgreeStep₂ : L_I ⊗ U ≅ R_I ⊗ U` at `refLU`, `refRU`; T2(I) (`θ₂ = υ ⊗ U`) evaluates it. -/
def thetaHat₂ : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  relClass runitIICounit refLU refRU unitorsAgreeStep₂
/-- `θ̂₃` (L6, R4): the class of `unitorsAgreeStep₃ : R_{I⊗I} ⊙ L_I ≅ R_{I⊗I} ⊙ R_I` at `refRL`, `𝟙`; determined by its definition
`R_{L_I}⁻¹ ; (θ₂ ▷ R_I) ; R_{R_I}` from `thetaHat₂`, `rHatLI`, `rHatRI` (`relClass_trans`, `relClass_whiskerRight`). -/
def thetaHat₃ : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  relClass baseRRCounit refRL (Iso.refl _) unitorsAgreeStep₃
/-- `R̂_{R_I}` (Ψ'4): the class of `runitNat (runit I) : (R_I ⊗ U) ⊙ R_I ≅ R_{I⊗I} ⊙ R_I`; a unit-coherence unknown (T1). -/
def rHatRI : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  relClass baseRRCounit refRUR (Iso.refl _) (runitNat (runit I))
/-- `R̂_{L_I}` (inside θ₃): the class of `runitNat (lunit I) : (L_I ⊗ U) ⊙ R_I ≅ R_{I⊗I} ⊙ L_I`; a unit-coherence unknown (T3). -/
def rHatLI : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  relClass baseRRCounit refLUR refRL (runitNat (lunit I))
/-- `L̂_{R_I}` (Ψ1, through `lunitNat_comp`): the class of `lunitNat (runit I) : (U ⊗ R_I) ⊙ L_I ≅ L_{I⊗I} ⊙ R_I`; a unit-coherence unknown (T3). -/
def lHatRI : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  relClass baseLRCounit refURL (Iso.refl _) (lunitNat (runit I))
/-- `L̂_{L_I}` (Ψ4): the class of `lunitNat (lunit I) : (U ⊗ L_I) ⊙ L_I ≅ L_{I⊗I} ⊙ L_I`; a unit-coherence unknown (θ₁'s defining cell). -/
def lHatLI : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  relClass baseLRCounit refULL refLL (lunitNat (lunit I))

/-! ### The reference letters: class 0 at the stock -/

/-- `ρ̂_{I,I}`: the class of `rightTwoUnitor I I : R_{I⊗I} ≅ a ⊙ (U ⊗ R_I)` at `𝟙`, `refAUR`. -/
def rhoHat : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  relClass runitIICounit (Iso.refl _) refAUR (rightTwoUnitor I I)
/-- `μ̂_{I,I}`: the class of `middleTwoUnitor I I : R_I ⊗ U ≅ a ⊙ (U ⊗ L_I)` at `refRU`, `refAUL`. -/
def muHat : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  relClass runitIICounit refRU refAUL (middleTwoUnitor I I)
/-- `λ̂_{I,I}`: the class of `leftTwoUnitor I I : L_I ⊗ U ≅ a ⊙ L_{I⊗I}` at `refLU`, `refAL`. -/
def lambdaHat : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  relClass runitIICounit refLU refAL (leftTwoUnitor I I)
/-- `θ̂₁`: the class of `unitorsAgreeStep₁ : U ⊗ L_I ≅ L_{I⊗I}` at `refUL`, `𝟙`. -/
def thetaHat₁ : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  relClass lunitIICounit refUL (Iso.refl _) unitorsAgreeStep₁
/-- `υ̂`: the class of `unitorsAgreeIso : L_I ≅ R_I` at `refLI`, `𝟙`. -/
def upsilonHat : 𝟙 (I ⊗ I) ≅ 𝟙 (I ⊗ I) :=
  relClass runitICounit refLI (Iso.refl _) unitorsAgreeIso

theorem muHat_eq_refl : muHat (B := B) = Iso.refl _ := relClass_self_src runitIICounit refAUL (middleTwoUnitor I I)

theorem lambdaHat_eq_refl : lambdaHat (B := B) = Iso.refl _ := relClass_self_src runitIICounit refAL (leftTwoUnitor I I)

theorem rhoHat_eq_refl : rhoHat (B := B) = Iso.refl _ := by
  have h := relClass_self_tgt runitIICounit (Iso.refl (runit (I ⊗ I))) (rightTwoUnitor I I)
  rw [Iso.trans_refl] at h
  exact h

theorem thetaHat₁_eq_refl : thetaHat₁ (B := B) = Iso.refl _ := by
  have h := relClass_self_src lunitIICounit (Iso.refl (lunit (I ⊗ I))) unitorsAgreeStep₁
  rw [Iso.trans_refl] at h
  exact h

theorem upsilonHat_eq_refl : upsilonHat (B := B) = Iso.refl _ := by
  have h := relClass_self_src runitICounit (Iso.refl (runit I)) unitorsAgreeIso
  rw [Iso.trans_refl] at h
  exact h

/-! ### Additions for NL's `RefData` (23:3xZ): units of the two composite bases, the `b•`-words, the tensorator words, the Ψ-level words,
the chain starts. Nothing above is changed. -/

/-- Unit of `baseRRCounit`'s inverse data. -/
def baseRRUnit : 𝟙 I ≅ (runitInv I ≫ runitInv (I ⊗ I)) ≫ (runit (I ⊗ I) ≫ runit I) := compUnit runitIIUnit runitIUnit
/-- Unit of `baseLRCounit`'s inverse data. -/
def baseLRUnit : 𝟙 I ≅ (runitInv I ≫ lunitInv (I ⊗ I)) ≫ (lunit (I ⊗ I) ≫ runit I) := compUnit lunitIIUnit runitIUnit

/-- `(b• ⊗ U) ⊙ R_{I⊗I} ≅ R_{I⊗I}` (`ρR₁`): the cell `ctxD3 β` of `ContextIsos`. -/
def refbInvUR (β : braid I I ≅ 𝟙 (I ⊗ I)) : (braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I) ≅ runit (I ⊗ I) := ctxD3 β
/-- `R_{I⊗I} ⊙ b• ≅ R_{I⊗I}` (`ρR₂`): `braidInvTriv β` then `ρ_`. -/
def refRbInv (β : braid I I ≅ 𝟙 (I ⊗ I)) : runit (I ⊗ I) ≫ braidInv I I ≅ runit (I ⊗ I) :=
  whiskerLeftIso _ (braidInvTriv β) ≪≫ ρ_ _
/-- `(U ⊗ b•) ⊙ L_{I⊗I} ≅ L_{I⊗I}` (`ρL₁`): the cell `ctxC3 β` of `ContextIsos`. -/
def refUbInvL (β : braid I I ≅ 𝟙 (I ⊗ I)) : (𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I) ≅ lunit (I ⊗ I) := ctxC3 β
/-- `L_{I⊗I} ⊙ b• ≅ L_{I⊗I}` (`ρL₂`): `braidInvTriv β` then `ρ_`. -/
def refLbInv (β : braid I I ≅ 𝟙 (I ⊗ I)) : lunit (I ⊗ I) ≫ braidInv I I ≅ lunit (I ⊗ I) :=
  whiskerLeftIso _ (braidInvTriv β) ≪≫ ρ_ _

/-- `b ⊙ R_I ≅ R_I` (type `I⊗I ⟶ I`, base `R_I`): `β` then `λ_`. -/
def refbR (β : braid I I ≅ 𝟙 (I ⊗ I)) : braid I I ≫ runit I ≅ runit I := whiskerRightIso β _ ≪≫ λ_ _
/-- `b ⊙ L_I ≅ R_I`: `β`, `λ_`, then `υ`. -/
def refbL (β : braid I I ≅ 𝟙 (I ⊗ I)) : braid I I ≫ lunit I ≅ runit I := whiskerRightIso β _ ≪≫ λ_ _ ≪≫ refLI
/-- `U ⊗ (b ⊙ R_I) ≅ L_{I⊗I}` (`ρχ₁`, the source of `χ = braidUnitUChi I`): `U ⊗ refbR β` then `refUR`. -/
def refUbR (β : braid I I ≅ 𝟙 (I ⊗ I)) : (𝟙 I ⊗ₘ (braid I I ≫ runit I)) ≅ lunit (I ⊗ I) :=
  tensorLeftIso₁₁ I (refbR β) ≪≫ refUR
/-- `(U ⊗ b) ⊙ (U ⊗ R_I) ≅ L_{I⊗I}` (`ρχ₂`, the target of `χ`): BL's `trivUb β`, `λ_`, then `refUR`. -/
def refUbUR (β : braid I I ≅ 𝟙 (I ⊗ I)) : (𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I) ≅ lunit (I ⊗ I) :=
  whiskerRightIso (Shuffle22.trivUb β) _ ≪≫ λ_ _ ≪≫ refUR
/-- `(b ⊙ L_I) ⊗ U ≅ R_{I⊗I}` (`ρχ'₁`, the source of `χ' = braidUnitZetaChi I`): `refbL β ⊗ U` then `refRU`. -/
def refbLU (β : braid I I ≅ 𝟙 (I ⊗ I)) : ((braid I I ≫ lunit I) ⊗ₘ 𝟙 I) ≅ runit (I ⊗ I) :=
  tensorRightIso₁₁ (refbL β) I ≪≫ refRU
/-- `(b ⊗ U) ⊙ (L_I ⊗ U) ≅ R_{I⊗I}` (`ρχ'₂`, the target of `χ'`): BL's `trivbU β`, `λ_`, then `refLU`. -/
def refbULU (β : braid I I ≅ 𝟙 (I ⊗ I)) : (braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ runit (I ⊗ I) :=
  whiskerRightIso (Shuffle22.trivbU β) _ ≪≫ λ_ _ ≪≫ refLU

/-- `(U ⊗ (b ⊙ R_I)) ⊙ L_I ≅ L_{I⊗I} ⊙ R_I` (`ρLn₁`, the source of `L_{b⊙R_I}`): `refUbR β ▷ L_I` then `refLL`. -/
def refUbRL (β : braid I I ≅ 𝟙 (I ⊗ I)) : (𝟙 I ⊗ₘ (braid I I ≫ runit I)) ≫ lunit I ≅ lunit (I ⊗ I) ≫ runit I :=
  whiskerRightIso (refUbR β) _ ≪≫ refLL
/-- `L_{I⊗I} ⊙ (b ⊙ R_I) ≅ L_{I⊗I} ⊙ R_I` (`ρLn₂`): `L_{I⊗I} ◁ refbR β`. -/
def refLbR (β : braid I I ≅ 𝟙 (I ⊗ I)) : lunit (I ⊗ I) ≫ (braid I I ≫ runit I) ≅ lunit (I ⊗ I) ≫ runit I :=
  whiskerLeftIso _ (refbR β)
/-- `((b ⊙ L_I) ⊗ U) ⊙ R_I ≅ R_{I⊗I} ⊙ R_I` (`ρRn₁`, the source of `R_{b⊙L_I}`): `refbLU β ▷ R_I`. -/
def refbLUR (β : braid I I ≅ 𝟙 (I ⊗ I)) : ((braid I I ≫ lunit I) ⊗ₘ 𝟙 I) ≫ runit I ≅ runit (I ⊗ I) ≫ runit I :=
  whiskerRightIso (refbLU β) _
/-- `R_{I⊗I} ⊙ (b ⊙ L_I) ≅ R_{I⊗I} ⊙ R_I` (`ρRn₂`): `R_{I⊗I} ◁ refbL β`. -/
def refRbL (β : braid I I ≅ 𝟙 (I ⊗ I)) : runit (I ⊗ I) ≫ (braid I I ≫ lunit I) ≅ runit (I ⊗ I) ≫ runit I :=
  whiskerLeftIso _ (refbL β)

/-- The start reference of the Φ-chain to NL's base `U ⊗ L_I` (`ρ₀Φ`): BL's `trivUb β`, `λ_`, then the stock's base change `refUR ≪≫ refUL.symm`
(`= U ⊗ υ⁻¹` after the `θ₁ θ₁⁻¹` cancellation). -/
def refPhi₀ (β : braid I I ≅ 𝟙 (I ⊗ I)) : (𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I) ≅ 𝟙 I ⊗ₘ lunit I :=
  whiskerRightIso (Shuffle22.trivUb β) _ ≪≫ λ_ _ ≪≫ refUR ≪≫ refUL.symm
/-- The start reference of the Φ'-chain to NL's base `R_I ⊗ U` (`ρ₀Φ'`): BL's `trivbU β`, `λ_`, then the stock's base change `refLU ≪≫ refRU.symm`
(its loop against `θ₂` is `thetaHat₂`, against `υ ⊗ U` the same by T2(I)). -/
def refPhi'₀ (β : braid I I ≅ 𝟙 (I ⊗ I)) : (braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ runit I ⊗ₘ 𝟙 I :=
  whiskerRightIso (Shuffle22.trivbU β) _ ≪≫ λ_ _ ≪≫ refLU ≪≫ refRU.symm

/-- `R̂_{b•}` (Φ5): the class of the composite letter `runitNat (braidInv I I) : (b• ⊗ U) ⊙ R_{I⊗I} ≅ R_{I⊗I} ⊙ b•` at `refbInvUR β`, `refRbInv β`. -/
def rHatBInv (β : braid I I ≅ 𝟙 (I ⊗ I)) : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  relClass runitIICounit (refbInvUR β) (refRbInv β) (runitNat (braidInv I I))
/-- `L̂_{b•}` (Φ'6): the class of the composite letter `lunitNat (braidInv I I) : (U ⊗ b•) ⊙ L_{I⊗I} ≅ L_{I⊗I} ⊙ b•` at `refUbInvL β`, `refLbInv β`. -/
def lHatBInv (β : braid I I ≅ 𝟙 (I ⊗ I)) : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  relClass lunitIICounit (refUbInvL β) (refLbInv β) (lunitNat (braidInv I I))

/-! ### The I⁴ → A_W transports (PLAN §12.8.2; lead 23:55Z/00:09Z): one base 1-cell `T : (I⊗I)⊗I ⟶ Y` per I⁴ object `Y`, pinned
counit/unit, transport `autTransport counit : Aut(𝟙 Y) → A_W`. NL's `tr₂ = tr4R`, `tr₂' = tr4Y₂`; an (H) at `X₀` comes down by `tr4X₀`. -/

/-- Base of `(I⊗I)⊗I ⟶ ((I⊗I)⊗I)⊗I`: `R•_{(I⊗I)⊗I}`; its counit, pinned. -/
def runitInvIIICounit : runitInv ((I ⊗ I) ⊗ I) ≫ runit ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) ((I ⊗ I) ⊗ I)
/-- Its unit, pinned. -/
def runitInvIIIUnit : 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) ≅ runit ((I ⊗ I) ⊗ I) ≫ runitInv ((I ⊗ I) ⊗ I) :=
  Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) ((I ⊗ I) ⊗ I)
/-- `Aut(𝟙 (((I⊗I)⊗I)⊗I)) → A_W` along `R•_{(I⊗I)⊗I}` (NL's `tr₂`, for `rHat₂`). -/
def tr4R (u : 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) ≅ 𝟙 (((I ⊗ I) ⊗ I) ⊗ I)) : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  autTransport runitInvIIICounit u

/-- Base of `(I⊗I)⊗I ⟶ I⊗((I⊗I)⊗I)` (the hub, target of BL's `wW₁/wW₂`): `L•_{(I⊗I)⊗I}`; its counit, pinned. -/
def lunitInvIIICounit : lunitInv ((I ⊗ I) ⊗ I) ≫ lunit ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) ((I ⊗ I) ⊗ I)
/-- Its unit, pinned. -/
def lunitInvIIIUnit : 𝟙 (I ⊗ ((I ⊗ I) ⊗ I)) ≅ lunit ((I ⊗ I) ⊗ I) ≫ lunitInv ((I ⊗ I) ⊗ I) :=
  Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) ((I ⊗ I) ⊗ I)
/-- `Aut(𝟙 (I⊗((I⊗I)⊗I))) → A_W` along `L•_{(I⊗I)⊗I}`. -/
def tr4H (u : 𝟙 (I ⊗ ((I ⊗ I) ⊗ I)) ≅ 𝟙 (I ⊗ ((I ⊗ I) ⊗ I))) : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  autTransport lunitInvIIICounit u

/-- Base of `(I⊗I)⊗I ⟶ X₀ = (I⊗(I⊗I))⊗I`: `L•_{(I⊗I)⊗I} ⊙ a•₂ = T_W⁻¹` (the inverse of BL's `T_W = a₂ ⊙ L_{(I⊗I)⊗I}`); counit, pinned. -/
def baseX₀Counit :
    (lunitInv ((I ⊗ I) ⊗ I) ≫ assocInv I (I ⊗ I) I) ≫ (assoc I (I ⊗ I) I ≫ lunit ((I ⊗ I) ⊗ I)) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  compCounit lunitInvIIICounit (assocCounit I (I ⊗ I) I)
/-- Its unit, pinned. -/
def baseX₀Unit :
    𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ≅ (assoc I (I ⊗ I) I ≫ lunit ((I ⊗ I) ⊗ I)) ≫ (lunitInv ((I ⊗ I) ⊗ I) ≫ assocInv I (I ⊗ I) I) :=
  compUnit lunitInvIIIUnit (assocUnit I (I ⊗ I) I)
/-- `Aut(𝟙 X₀) → A_W` along `T_W⁻¹` (= `tr4H ∘ tr_{a•₂}`); brings an (H) stated at `X₀` down to `A_W`. -/
def tr4X₀ (u : 𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ≅ 𝟙 ((I ⊗ (I ⊗ I)) ⊗ I)) : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  autTransport baseX₀Counit u
/-- **`T_W⁻¹ ⊙ T_W ≅ 𝟙`** (the same cell as `baseX₀Counit`, under its role name): with it, `autTransport_eq_self_of_iso_id` gives
`tr4X₀ (tr_{T_W} u) = u`, i.e. `tr4X₀ ∘ tr_{T_W} = id` on `A_W`. -/
def twInvTW :
    (lunitInv ((I ⊗ I) ⊗ I) ≫ assocInv I (I ⊗ I) I) ≫ (assoc I (I ⊗ I) I ≫ lunit ((I ⊗ I) ⊗ I)) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  baseX₀Counit

/-- Base of `(I⊗I)⊗I ⟶ Y₂ = I⊗(I⊗(I⊗I))`: `L•_{(I⊗I)⊗I} ⊙ (U ⊗ a)`, through the hub; counit, pinned. -/
def baseY₂Counit :
    (lunitInv ((I ⊗ I) ⊗ I) ≫ (𝟙 I ⊗ₘ assoc I I I)) ≫ ((𝟙 I ⊗ₘ assocInv I I I) ≫ lunit ((I ⊗ I) ⊗ I)) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  compCounit lunitInvIIICounit (whiskerLeftEquivCounit I (assocUnit I I I).symm)
/-- Its unit, pinned. -/
def baseY₂Unit :
    𝟙 (I ⊗ (I ⊗ (I ⊗ I))) ≅ ((𝟙 I ⊗ₘ assocInv I I I) ≫ lunit ((I ⊗ I) ⊗ I)) ≫ (lunitInv ((I ⊗ I) ⊗ I) ≫ (𝟙 I ⊗ₘ assoc I I I)) :=
  compUnit lunitInvIIIUnit (whiskerLeftEquivUnit I (assocCounit I I I).symm)
/-- `Aut(𝟙 (I⊗(I⊗(I⊗I)))) → A_W` along `L• ⊙ (U ⊗ a)` (NL's `tr₂'`, for `sHat₂`). -/
def tr4Y₂ (u : 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) ≅ 𝟙 (I ⊗ (I ⊗ (I ⊗ I)))) : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  autTransport baseY₂Counit u

end Cattrace.BraidedMonoidalBicategory.LetterStock
