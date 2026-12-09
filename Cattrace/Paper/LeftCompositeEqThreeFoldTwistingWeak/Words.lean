import Cattrace.Paper.PenumbraMapsB
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.TwoDualizableWeak
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak
import Cattrace.Paper.ThreeFoldTwistingMapWeak

/-!
# `lem_left_composite_eq_3_fold_twisting_weak`, part `Words`: the nodes and arrows of Figure 7.2 over a WEAK symmetric monoidal bicategory

The dictionary (step 1 of the theorem's docstring, `Cattrace.Paper.LeftCompositeEqThreeFoldTwistingWeak`): the 1-cells `I → I` of weak `B`
that are the nodes of Figure 7.2 (`fig:compare_3_shadows`, `II-comparing_sided_trace_to_symmetric.tex`) and the 2-cells that are its arrows,
written from the landed declarations only — the penumbra functors `d.sh`, `d.dsh`, `d.csh`, `d.esh` (`def_penumbra_functors_B`), the maps
`d.kappaCsh`, `d.lambdaEsh` (`def_penumbra_maps_B`, `[H1]-[H5]`, `[G1]-[G6]`), the factors (θ1) `thetaInsert`, (θ2) `gammaLower`, (θ3) `thetaRemove`
of `thetaLower` (`def_shadow_isomorphism_either_side_lower`), the symmetry `β_` of `T = B(I, I)` over the weak class
(`def_unit_endomorphism_category_weak`), the stages `twistStage1/3/5` and the words `twistC1`, `twistC2_weak`, `twistWord3a`, `twistC4_weak`,
`twistC5` of `def_3_fold_twisting_map_weak` with `gamma1_weak`, `gamma2_weak`, and the triangles `d.T`, `d.TStar`, `d.triangle`,
`d.triangleStarIso`. Every structure cell (tensorator `tensorRightComp`/`tensorLeftComp`, unit constraint `mapId`, unitors, associators) is a
GENUINE cell of Stay's classes; nothing is a cast.

## The two spellings and the design (sandbox PLAN.md §0)

The shadow world (`κ_csh`, `θ`, `γ_T`, `λ_esh`) lives on MERGED words `d.sh.obj W ≫ Q`, one factor `W ⊗ₘ 𝟙 A*` per block; τ's world
(`γ₁_weak`, `(P_C)²`, `γ₂_weak`) lives on the SPLIT words `twistC1 = C ⊙ X_M ⊙ X_D ⊙ X_N ⊙ X_D ⊙ X_P ⊙ C*`, `twistC5 = E* ⊙ Y_P ⊙ Y_{T*} ⊙ Y_N ⊙ Y_T ⊙
Y_M ⊙ E`. The interior nodes of the shadow side of the figure (`Z4`, `Y4`, `Y5`, `A3`, `A4`, `B1`) are spelled MERGED here, so that the regions
(F3), (F9), (F12), (F14), (F15) are each one landed naturality lemma and (F4) is functoriality (`…Weak.RegionsA`); the two passages from the
merged to the split spelling are the two arrows the figure labels with the triangle cells that τ's stages also insert, `B1 → C1` ("△*",
`lcwB1toC1`, region (F1)) and `Y5 → A6` ("(△*)△", `lcwY5toA6`, region (F17)), each the genuine tensorator cells followed by the triangle cell
(`…Weak.RegionsB`; both begin with `eqToIso` of the `rfl` value `csh_obj`/`esh_obj`, as `twistStage1`/`twistStage5` do, so that the
`bicategory` tactic reads the 1-cells in their expanded form — the cell is the identity). `A6 = lcwC5Slot d.T` is split with the slot `𝟙 A* ⊗ₘ Z` between `Y_T` and `Y_M` (the frame of the family `σ_Z` of
`γ₂_weak`, hand PL's); the γ₁-world nodes `B2`, `B3`, `B4` and `Z5`, `A5` are the frames of PL's families `ρ_Z`, `Ψ_Z` (module
`Cattrace.Paper.CompareThreeShadowsPentagonWeak` and its parts) and are not declared here.

Notation (the paper's): `T = d.T`, `T* = d.TStar`, `△ = d.triangle`, `△* = d.triangleStarIso`, `Q = ⟨⟨P⟩⟩ = d.dsh.obj P`, `X_f = f ⊗ₘ 𝟙 A*`,
`Y_f = 𝟙 A* ⊗ₘ f`, `S⁰ = M ⊙ T ⊙ N` (the block of `Z3`), `S = M ⊙ (T ⊙ T*) ⊙ (N ⊙ T)` (the block of `A3`, `A4`, `B1`; `D = T ⊙ T*`),
`R⁰ = N ⊙ T ⊙ M` (the block of `Y3`, `Y4`, `Y5`). Composition is diagrammatic. All names carry the prefix `lcw` (left composite, weak).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

noncomputable section

/-! ### The lower shadow datum, the blocks and the triangle cells on them -/

/-- The lower shadow datum `(A*, C, E, △_A)` of `d`, at which `θ = thetaLower` and `γ_{M,N} = gammaLower` are taken (its `T` is `d.T`). -/
abbrev lcwLowerDatum : ShadowDatum .lower A := d.toOneDualizableData.toShadowDatum

/-- `Q = ⟨⟨P⟩⟩ = E*_8 ⊙ b' ⊙ X_P ⊙ C*_2`, the closed block that changes places with the shadow block under `γ_T`. -/
abbrev lcwQ : unitObj B ⟶ unitObj B := d.dsh.obj P

/-- `S⁰ = M ⊙ (T_A ⊙ N)`: the block of `Z3` (the triangle `T` drawn as `C_5, E_6`). -/
abbrev lcwS0 : A ⟶ A := M ≫ (d.T ≫ N)

/-- `S = M ⊙ (T_A ⊙ (T*_A ⊙ (N ⊙ T_A)))`, right-nested: the block of the merged `A3`, `A4` and `B1` (`D = T ⊙ T*` drawn as `C_5, E_6, E*_b, C*_a`;
the second `T` as `C_c, E_d`). It is the source word of PL's merge bridge `pentLSMerge_weak : d.sh.obj S ≅ pentLS` (INTERFACE.md §10.1) and, with
`T ⊙ X` in the place of the last `T`, of PL's box-slot bridge `gamma1SlotBoxMerge_weak X` (§10.2). -/
abbrev lcwS : A ⟶ A := M ≫ (d.T ≫ (d.TStar ≫ (N ≫ d.T)))

/-- `R⁰ = N ⊙ (T_A ⊙ M)`: the block of `Y3`, `Y4`, `Y5` (the triangle `T` drawn as `C_1, E_x`). -/
abbrev lcwR0 : A ⟶ A := N ≫ (d.T ≫ M)

/-- The figure's "△" (`Z2 → Z3`, inside the block): the (θ1) cell `M ◁ (l°_N⁻¹ ; (△_A ▷ N)) : M ⊙ N ⇒ M ⊙ (T ⊙ N)`
(`ShadowDatum.insertTriangle` at the lower datum). -/
def lcwIns1 : M ≫ N ⟶ lcwS0 d M N := (ShadowDatum.insertTriangle (lcwLowerDatum d) M N).hom

/-- The figure's "(△*)△" (`Z3 → A3`, inside the block): `△*_A` inserted between `T` and `N` as `T ◁ (l°_N⁻¹ ; (△* ▷ N))`, then `△_A` inserted
after `N` in the mirror form `T ◁ (T* ◁ (r°_N⁻¹ ; (N ◁ △)))`: `M ⊙ (T ⊙ N) ⇒ M ⊙ (T ⊙ (T* ⊙ N)) ⇒ M ⊙ (T ⊙ (T* ⊙ (N ⊙ T)))`. -/
def lcwIns2 : lcwS0 d M N ⟶ lcwS d M N :=
  M ◁ (d.T ◁ ((λ_ N).inv ≫ d.triangleStarIso.hom ▷ N)) ≫
    M ◁ (d.T ◁ (d.TStar ◁ ((ρ_ N).inv ≫ N ◁ d.triangle.hom)))

/-- The figure's "△(△*)△" (`Z2 → A3`, `B9 → B1`, inside the block): `lcwIns1 ; lcwIns2 : M ⊙ N ⇒ S`. -/
def lcwIns : M ≫ N ⟶ lcwS d M N := lcwIns1 d M N ≫ lcwIns2 d M N

/-- The figure's "△⁻¹" (`Y3 → X5`, `Y4 → X4`, `Y5 → Y6`, inside the block): the (θ3) cell `N ◁ ((△_A⁻¹ ▷ M) ; l°_M) : N ⊙ (T ⊙ M) ⇒ N ⊙ M`
(`ShadowDatum.removeTriangle` at the lower datum). -/
def lcwRem : lcwR0 d M N ⟶ N ≫ M := (ShadowDatum.removeTriangle (lcwLowerDatum d) N M).hom

theorem lcwIns1_def : lcwIns1 d M N = M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N) := rfl

theorem lcwRem_def : lcwRem d M N = N ◁ (d.triangle.inv ▷ M ≫ (λ_ M).hom) := rfl

/-! ### The nodes of the shadow side (merged) and the slot frame of `A6` -/

/-- `B9 = ⟨⟨(M ⊙ N) ⊙ P⟩`, the source of the left composite and of `τ`. -/
abbrev lcwB9 : unitObj B ⟶ unitObj B := d.csh.obj ((M ≫ N) ≫ P)

/-- `Z2 = ⟨M ⊙ N⟩ ⊙ Q`, the target of `κ_csh`. -/
abbrev lcwZ2 : unitObj B ⟶ unitObj B := d.sh.obj (M ≫ N) ≫ lcwQ d P

/-- `Z3 = ⟨S⁰⟩ ⊙ Q`, the target of (θ1) ▷ Q. -/
abbrev lcwZ3 : unitObj B ⟶ unitObj B := d.sh.obj (lcwS0 d M N) ≫ lcwQ d P

/-- `Y3 = ⟨R⁰⟩ ⊙ Q`, the target of (θ2) ▷ Q. -/
abbrev lcwY3 : unitObj B ⟶ unitObj B := d.sh.obj (lcwR0 d M N) ≫ lcwQ d P

/-- `X5 = ⟨N ⊙ M⟩ ⊙ Q`, the target of (θ3) ▷ Q. -/
abbrev lcwX5 : unitObj B ⟶ unitObj B := d.sh.obj (N ≫ M) ≫ lcwQ d P

/-- `X4 = Q ⊙ ⟨N ⊙ M⟩`, the target of `γ_T`, the source of `λ_esh`. -/
abbrev lcwX4 : unitObj B ⟶ unitObj B := lcwQ d P ≫ d.sh.obj (N ≫ M)

/-- `Y6 = ⟨P ⊙ (N ⊙ M)⟩⟩`, the target of the left composite and of `τ`. -/
abbrev lcwY6 : unitObj B ⟶ unitObj B := d.esh.obj (P ≫ (N ≫ M))

/-- `Y4 = Q ⊙ ⟨R⁰⟩` (merged). -/
abbrev lcwY4 : unitObj B ⟶ unitObj B := lcwQ d P ≫ d.sh.obj (lcwR0 d M N)

/-- `Y5 = ⟨P ⊙ R⁰⟩⟩` (merged): the target of `λ_esh(P, R⁰)`. -/
abbrev lcwY5 : unitObj B ⟶ unitObj B := d.esh.obj (P ≫ lcwR0 d M N)

/-- `Z4 = Q ⊙ ⟨S⁰⟩` (merged). -/
abbrev lcwZ4 : unitObj B ⟶ unitObj B := lcwQ d P ≫ d.sh.obj (lcwS0 d M N)

/-- `A3 = ⟨S⟩ ⊙ Q` (merged): the source of PL's `ρ'` and of the pentagon (F10). -/
abbrev lcwA3 : unitObj B ⟶ unitObj B := d.sh.obj (lcwS d M N) ≫ lcwQ d P

/-- `A4 = Q ⊙ ⟨S⟩` (merged): the source of PL's `P_C^{A4}`. -/
abbrev lcwA4 : unitObj B ⟶ unitObj B := lcwQ d P ≫ d.sh.obj (lcwS d M N)

/-- `B1 = ⟨⟨S ⊙ P⟩` (merged): `C1` with the second `T*` not yet inserted; the source of PL's `ρ_U`. -/
abbrev lcwB1 : unitObj B ⟶ unitObj B := d.csh.obj (lcwS d M N ≫ P)

/-- The slot frame of `γ₂_weak`'s family `σ_Z`: `C5^Z = E* ⊙ Y_P ⊙ Y_{T*} ⊙ Y_N ⊙ Y_T ⊙ Y_Z ⊙ Y_M ⊙ E`, the slot `Y_Z = 𝟙 A* ⊗ₘ Z` on the
segment between the triangle `(C_c, E_d)` and `M` (the quasistrict `twistC5Slot`, re-declared over the weak class). -/
abbrev lcwC5Slot (Z : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ Z) ≫
    (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- `A6 = C5^{T_A}`: `C5` with the triangle `(C_1, E_x)` carried on the segment before `M`. -/
abbrev lcwA6 : unitObj B ⟶ unitObj B := lcwC5Slot d M N P d.T

/-- The frame `C5^Z` on a 2-cell of the slot. -/
def lcwC5SlotMap {Z Z' : A ⟶ A} (π : Z ⟶ Z') : lcwC5Slot d M N P Z ⟶ lcwC5Slot d M N P Z' :=
  d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((𝟙 d.dual ⊗ₘ d.T) ◁
    ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ π) ▷ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev))))))

/-- At `Z = U_A` the slot is `U_{A*} ⊗ U_A`, removed by the unit constraint `ι` and the left unitor: `C5^{U_A} ≅ C5` (the quasistrict `unitBoxC5`). -/
def lcwUnitBoxC5 : lcwC5Slot d M N P (𝟙 A) ≅ twistC5 d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (𝟙 d.dual ⊗ₘ P) (whiskerLeftIso (𝟙 d.dual ⊗ₘ d.TStar) (whiskerLeftIso (𝟙 d.dual ⊗ₘ N)
    (whiskerLeftIso (𝟙 d.dual ⊗ₘ d.T)
      (whiskerRightIso ((tensorFun B).mapId (d.dual, A)) ((𝟙 d.dual ⊗ₘ M) ≫ d.ev) ≪≫ λ_ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev))))))

/-! ### The arrows of the shadow side -/

/-- (θ1) on `⟨−⟩`: `⟨lcwIns1⟩ : ⟨M ⊙ N⟩ ⇒ ⟨S⁰⟩` (`thetaInsert` at the lower datum, `.hom`). -/
abbrev lcwTheta1 : d.sh.obj (M ≫ N) ⟶ d.sh.obj (lcwS0 d M N) := d.sh.map (lcwIns1 d M N)

/-- (θ2) `γ_{M,N} = κ ; σ ; κ⁻¹ : ⟨S⁰⟩ ⇒ ⟨R⁰⟩` (`gammaLower` at the lower datum, `.hom`; the figure's "γ" `Z3 ↔ Y3`, a rearrangement in `B`). -/
abbrev lcwTheta2 : d.sh.obj (lcwS0 d M N) ⟶ d.sh.obj (lcwR0 d M N) :=
  (ShadowDatum.gammaLower (lcwLowerDatum d) (lcwLowerDatum d) M N).hom

/-- (θ3) on `⟨−⟩`: `⟨lcwRem⟩ : ⟨R⁰⟩ ⇒ ⟨N ⊙ M⟩` (`thetaRemove` at the lower datum, `.hom`). -/
abbrev lcwTheta3 : d.sh.obj (lcwR0 d M N) ⟶ d.sh.obj (N ≫ M) := d.sh.map (lcwRem d M N)

/-- `θ_{M,N} = (θ1) ; (θ2) ; (θ3)` (`thetaLower_hom`), on `d.sh`. -/
theorem lcwTheta_eq :
    (ShadowDatum.thetaLower (lcwLowerDatum d) (lcwLowerDatum d) M N).hom =
      lcwTheta1 d M N ≫ lcwTheta2 d M N ≫ lcwTheta3 d M N := rfl

/-- `γ_T = γ_{W,Q}`: the symmetry of `T = B(I, I)` between a shadow block `W` and `Q` — the Eckmann–Hilton 2-cell `unitEndSymmetry W Q`
(`def_unit_endomorphism_symmetry`), which is `(β_ W Q).hom` for the weak braided/symmetric instances of `T` by `rfl`
(`EndMonoidal.braiding_hom_def_weak`; written by name so that the regions rest on the naturality theorem
`unitEndSymmetry_naturality_left_weak` alone and not on the instance's `symmetry` field); the figure's "γ" at `X5 ↔ X4`, `Z3 ↔ Z4`,
`Y3 ↔ Y4`, `A3 ↔ A4` (two closed blocks change places). -/
abbrev lcwGammaT (W : unitObj B ⟶ unitObj B) : W ≫ lcwQ d P ⟶ lcwQ d P ≫ W := unitEndSymmetry W (lcwQ d P)

/-- `γ_T` is the braiding of `T` over the weak class, `(β_ W Q).hom`, on the nose. -/
theorem lcwGammaT_eq_braiding (W : unitObj B ⟶ unitObj B) : lcwGammaT d P W = (β_ W (lcwQ d P)).hom := rfl

/-- a1 `B9 → Z2`: `κ_csh(M ⊙ N, P) = [H1]-[H5]` (the figure's "C_E"). -/
abbrev lcwB9toZ2 : lcwB9 d M N P ⟶ lcwZ2 d M N P := d.kappaCsh (M ≫ N) P

/-- a2 `Z2 → Z3`: `(θ1) ▷ Q` ("△"). -/
abbrev lcwZ2toZ3 : lcwZ2 d M N P ⟶ lcwZ3 d M N P := lcwTheta1 d M N ▷ lcwQ d P

/-- a3 `Z3 → Y3`: `(θ2) ▷ Q` ("γ", the shadow rearrangement). -/
abbrev lcwZ3toY3 : lcwZ3 d M N P ⟶ lcwY3 d M N P := lcwTheta2 d M N ▷ lcwQ d P

/-- a4 `Y3 → X5`: `(θ3) ▷ Q` ("△⁻¹"). -/
abbrev lcwY3toX5 : lcwY3 d M N P ⟶ lcwX5 d M N P := lcwTheta3 d M N ▷ lcwQ d P

/-- a5 `X5 → X4`: `γ_T` at `⟨N ⊙ M⟩`. -/
abbrev lcwX5toX4 : lcwX5 d M N P ⟶ lcwX4 d M N P := lcwGammaT d P (d.sh.obj (N ≫ M))

/-- a6 `X4 → Y6`: `λ_esh(P, N ⊙ M) = [G1]-[G6]` (the figure's "P_C"). -/
abbrev lcwX4toY6 : lcwX4 d M N P ⟶ lcwY6 d M N P := d.lambdaEsh P (N ≫ M)

/-- The left composite `L = κ_csh ; (θ ▷ Q) ; γ_T ; λ_esh`, written as the theorem's left-hand side writes it (the whiskering of `T` with its
implicit 1-cells the `d.sh`-forms, the symmetry `β_`), equals the path `a1 ; a2 ; a3 ; a4 ; a5 ; a6` of the figure. -/
theorem lcwLeft_eq :
    d.kappaCsh (M ≫ N) P ≫
        MonoidalCategoryStruct.whiskerRight (X₁ := d.sh.obj (M ≫ N)) (X₂ := d.sh.obj (N ≫ M))
          (ShadowDatum.thetaLower (lcwLowerDatum d) (lcwLowerDatum d) M N).hom (lcwQ d P) ≫
        (β_ (d.sh.obj (N ≫ M)) (lcwQ d P)).hom ≫ d.lambdaEsh P (N ≫ M) =
      lcwB9toZ2 d M N P ≫ lcwZ2toZ3 d M N P ≫ lcwZ3toY3 d M N P ≫ lcwY3toX5 d M N P ≫ lcwX5toX4 d M N P ≫
        lcwX4toY6 d M N P := by
  change d.kappaCsh (M ≫ N) P ≫ (lcwTheta1 d M N ≫ lcwTheta2 d M N ≫ lcwTheta3 d M N) ▷ lcwQ d P ≫
    lcwGammaT d P (d.sh.obj (N ≫ M)) ≫ d.lambdaEsh P (N ≫ M) = _
  rw [Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight]
  simp only [Category.assoc]

/-- a7 `B9 → C1`: `δδ = twistStage1` ("△(△*)△(△*)"). -/
abbrev lcwB9toC1 : lcwB9 d M N P ⟶ twistC1 d M N P := (twistStage1 d M N P).hom

/-- a8 `C1 → C2`: `γ₁_weak`. -/
abbrev lcwC1toC2 : twistC1 d M N P ⟶ twistC2_weak d M N P := (gamma1_weak d M N P).hom

/-- a9a `C2 → C3`: `P_C` on `C*_7 ⊙ C_1` (`twistStage3a`). -/
abbrev lcwC2toC3 : twistC2_weak d M N P ⟶ twistWord3a d M N P := twistStage3a d M N P

/-- a9b `C3 → C4`: `P_C` on `C*_2 ⊙ C_5` (`twistStage3b`). -/
abbrev lcwC3toC4 : twistWord3a d M N P ⟶ twistC4_weak d M N P := twistStage3b d M N P

/-- a9 `C2 → C4`: `(P_C)² = twistStage3` (the curved arrow). -/
abbrev lcwC2toC4 : twistC2_weak d M N P ⟶ twistC4_weak d M N P := twistStage3 d M N P

/-- a10 `C4 → C5`: `γ₂_weak`. -/
abbrev lcwC4toC5 : twistC4_weak d M N P ⟶ twistC5 d M N P := (gamma2_weak d M N P).hom

/-- a11 `Y6 → C5`: `ε = (△*)△ = twistStage5⁻¹` (invertible: `twistStage5` is an isomorphism, `△*` by `lem_triangle_star_invertible`). -/
abbrev lcwY6toC5 : lcwY6 d M N P ⟶ twistC5 d M N P := (twistStage5 d M N P).inv

/-- `τ_{M,N,P} = a7 ; a8 ; a9 ; a10 ; ε⁻¹`, by definition. -/
theorem lcwTau_eq :
    threeFoldTwistingMap_weak d M N P =
      lcwB9toC1 d M N P ≫ lcwC1toC2 d M N P ≫ lcwC2toC4 d M N P ≫ lcwC4toC5 d M N P ≫ (twistStage5 d M N P).hom := rfl

/-- a12 `Z2 → A3`: `⟨lcwIns⟩ ▷ Q` ("△(△*)△"). -/
abbrev lcwZ2toA3 : lcwZ2 d M N P ⟶ lcwA3 d M N P := d.sh.map (lcwIns d M N) ▷ lcwQ d P

/-- a13 `Z3 → A3`: `⟨lcwIns2⟩ ▷ Q` ("(△*)△"). -/
abbrev lcwZ3toA3 : lcwZ3 d M N P ⟶ lcwA3 d M N P := d.sh.map (lcwIns2 d M N) ▷ lcwQ d P

/-- a14 `B9 → B1`: `⟨⟨lcwIns ▷ P⟩` ("△(△*)△" inside `X_{(M ⊙ N) ⊙ P}`). -/
abbrev lcwB9toB1 : lcwB9 d M N P ⟶ lcwB1 d M N P := d.csh.map (lcwIns d M N ▷ P)

/-- a15 `B1 → A3`: `κ_csh(S, P) = [H1]-[H5]` at `(S, P)` (the figure's "C_E" `B1 → A3`). -/
abbrev lcwB1toA3 : lcwB1 d M N P ⟶ lcwA3 d M N P := d.kappaCsh (lcwS d M N) P

/-- a16 `Z3 → Z4`: `γ_T` at `⟨S⁰⟩`. -/
abbrev lcwZ3toZ4 : lcwZ3 d M N P ⟶ lcwZ4 d M N P := lcwGammaT d P (d.sh.obj (lcwS0 d M N))

/-- a17 `Y3 → Y4`: `γ_T` at `⟨R⁰⟩`. -/
abbrev lcwY3toY4 : lcwY3 d M N P ⟶ lcwY4 d M N P := lcwGammaT d P (d.sh.obj (lcwR0 d M N))

/-- a18 `A3 → A4`: `γ_T` at `⟨S⟩` (the `γ_T` of the pentagon (F10)). -/
abbrev lcwA3toA4 : lcwA3 d M N P ⟶ lcwA4 d M N P := lcwGammaT d P (d.sh.obj (lcwS d M N))

/-- a19 `Z4 → Y4`: `Q ◁ (θ2)`. -/
abbrev lcwZ4toY4 : lcwZ4 d M N P ⟶ lcwY4 d M N P := lcwQ d P ◁ lcwTheta2 d M N

/-- a20 `Y4 → X4`: `Q ◁ (θ3)` ("△⁻¹"). -/
abbrev lcwY4toX4 : lcwY4 d M N P ⟶ lcwX4 d M N P := lcwQ d P ◁ lcwTheta3 d M N

/-- a21 `Y4 → Y5`: `λ_esh(P, R⁰) = [G1]-[G6]` with `R⁰ = N ⊙ (T ⊙ M)` on the strand (the figure's "P_C" `Y4 → Y5`). -/
abbrev lcwY4toY5 : lcwY4 d M N P ⟶ lcwY5 d M N P := d.lambdaEsh P (lcwR0 d M N)

/-- a22 `Y5 → Y6`: `⟨P ◁ lcwRem⟩⟩` ("△⁻¹" on the esh word). -/
abbrev lcwY5toY6 : lcwY5 d M N P ⟶ lcwY6 d M N P := d.esh.map (P ◁ lcwRem d M N)

/-- a26 `Z4 → A4`: `Q ◁ ⟨lcwIns2⟩` ("△(△*)" of the figure, read as the insertions `(△*)△` inside the block). -/
abbrev lcwZ4toA4 : lcwZ4 d M N P ⟶ lcwA4 d M N P := lcwQ d P ◁ d.sh.map (lcwIns2 d M N)

/-! ### The two passages from the merged to the split spelling -/

/-- a23 `Y5 → A6` ("(△*)△" on the esh word, the figure's `Y5 ≅ A6`): the block `Y_{P ⊙ (N ⊙ (T ⊙ M))}` split by the tensorator
`tensorLeftComp⁻¹` three times, `U ⊗ T*` inserted between `Y_P` and `Y_N` by `l°⁻¹ ; (twistTStarRemove⁻¹ ▷ −)` (the inverse of `△*⁻¹` with the
unit constraint `ι`), `U ⊗ T` inserted between `Y_N` and the carried `Y_T` by `l°⁻¹ ; (twistTRemove⁻¹ ▷ −)`: every cell genuine (the
quasistrict `pentLEshT`, re-declared). -/
def lcwY5toA6 : lcwY5 d M N P ≅ lcwA6 d M N P :=
  eqToIso (d.esh_obj _) ≪≫
    whiskerLeftIso d.evDual (whiskerRightIso
      ((tensorLeftComp d.dual P (N ≫ (d.T ≫ M))).symm ≪≫
        whiskerLeftIso (𝟙 d.dual ⊗ₘ P) ((tensorLeftComp d.dual N (d.T ≫ M)).symm ≪≫
          whiskerLeftIso (𝟙 d.dual ⊗ₘ N) (tensorLeftComp d.dual d.T M).symm))
      d.ev) ≪⊗≫
    whiskerLeftIso d.evDual (whiskerLeftIso (𝟙 d.dual ⊗ₘ P) (whiskerRightIso
      ((λ_ (𝟙 d.dual ⊗ₘ N)).symm ≪≫ whiskerRightIso (twistTStarRemove d).symm (𝟙 d.dual ⊗ₘ N))
      ((𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ≪⊗≫
    whiskerLeftIso d.evDual (whiskerLeftIso (𝟙 d.dual ⊗ₘ P) (whiskerLeftIso (𝟙 d.dual ⊗ₘ d.TStar) (whiskerLeftIso (𝟙 d.dual ⊗ₘ N)
      ((λ_ ((𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev)).symm ≪≫
        whiskerRightIso (twistTRemove d).symm ((𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))))) ≪⊗≫
    Iso.refl _

/-- a24 `A6 → C5` ("△⁻¹" on the slot): the slot's `T` removed by `△⁻¹` in the frame, then the unit box `C5^{U_A} ≅ C5`. -/
def lcwA6toC5 : lcwA6 d M N P ⟶ twistC5 d M N P :=
  lcwC5SlotMap d M N P d.triangle.inv ≫ (lcwUnitBoxC5 d M N P).hom

/-- `A6 → C5` on the nose: `twistTRemove` on the slot's `U ⊗ T`, then `l°`. -/
theorem lcwA6toC5_eq :
    lcwA6toC5 d M N P =
      d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((𝟙 d.dual ⊗ₘ d.T) ◁
        ((twistTRemove d).hom ▷ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev) ≫ (λ_ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)).hom))))) := by
  simp only [lcwA6toC5, lcwC5SlotMap, lcwUnitBoxC5, twistTRemove, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.symm_hom, Category.assoc, ← whiskerLeft_comp, comp_whiskerRight]

/-- The block `X_S` split into `X_M ⊙ X_D ⊙ X_N ⊙ X_T` by the tensorator `tensorRightComp⁻¹` three times, with the associator `a°` of `⊙`
under `− ⊗ U` first so that `D = T ⊙ T*` stays one factor (the pattern of PL's `pentLSMerge_weak` on the `⟨−⟩` word). -/
def lcwSplitS : (lcwS d M N ⊗ₘ 𝟙 d.dual) ≅
    (M ⊗ₘ 𝟙 d.dual) ≫ ((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) :=
  (tensorRightComp M (d.T ≫ (d.TStar ≫ (N ≫ d.T))) d.dual).symm ≪≫
    whiskerLeftIso (M ⊗ₘ 𝟙 d.dual)
      (tensorRightIso₁₁ (α_ d.T d.TStar (N ≫ d.T)).symm d.dual ≪≫
        (tensorRightComp (d.T ≫ d.TStar) (N ≫ d.T) d.dual).symm ≪≫
        whiskerLeftIso ((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) (tensorRightComp N d.T d.dual).symm)

/-- a25 `B1 → C1` ("△*" on the second `T`): the block `X_{S ⊙ P}` split by `tensorRightComp⁻¹` into `X_M ⊙ X_D ⊙ X_N ⊙ X_T ⊙ X_P` (`lcwSplitS`), then
`△*_A` completing the second `T` to `D` in the mirror form `(r°_T⁻¹ ; (T ◁ △*)) ⊗ U` (the form of `twistDelta`): the passage from the merged `B1`
to the split `C1`, every cell genuine. Its relation to PL's slot route (`gamma1SlotBoxMerge_weak`, `twistC1SlotMap_weak`, `gamma1SlotC1Open_weak`) is
the content of (F2), PL's INTERFACE.md §10.2. -/
def lcwB1toC1 : lcwB1 d M N P ≅ twistC1 d M N P :=
  eqToIso (d.csh_obj _) ≪≫
    whiskerLeftIso d.coev (whiskerRightIso
      ((tensorRightComp (lcwS d M N) P d.dual).symm ≪≫ whiskerRightIso (lcwSplitS d M N) (P ⊗ₘ 𝟙 d.dual))
      d.coevDual) ≪⊗≫
    whiskerLeftIso d.coev (whiskerLeftIso (M ⊗ₘ 𝟙 d.dual) (whiskerLeftIso ((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual)
      (whiskerLeftIso (N ⊗ₘ 𝟙 d.dual) (whiskerRightIso
        (tensorRightIso₁₁ ((ρ_ d.T).symm ≪≫ whiskerLeftIso d.T d.triangleStarIso) d.dual)
        ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ≪⊗≫
    Iso.refl _

end

end TwoDualizableData

end Cattrace
