import Cattrace.Paper.Penumbra
import Cattrace.Paper.PenumbraDualPair
import Cattrace.Paper.Umbra
import Cattrace.Monoidal.Trace
import Cattrace.Bicategory.TwistedTrace
import Cattrace.Bicategory.TwistedTraceLeftDual
import Cattrace.Bicategory.EulerCharacteristic
import Cattrace.Paper.ShadowOfSymmetricMonoidalData
import Cattrace.Paper.UmbraOfSymmetricMonoidalData
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Cattrace.Bicategory.Morita
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.DoubleCategory.ShulmanSymmetric
import Cattrace.Bicategory.Bimod.ModAlgSymmetricMonoidal
import Cattrace.Paper.MonoidalToUmbraWeak

/-!
# Challenge

The target statements, verbatim, with `sorry` proofs, importing only the modules that define what the
statements use (`stages/2-statements.md` §4). Written by the maintainer when the target statements compile;
checked by Lean comparator at the end. Each statement is the one of the module named in `GOAL.md`, under its
fully qualified name, and `tools/target_types.sh check` compares the elaborated types. A target module holds
its target theorem only (`dag/README.md` § Modules), so this file never imports one.

Locked so far:
- Lemma 5.2, `Cattrace.penumbra_dualPair` (module `Cattrace.Targets.PenumbraDual`);
- Theorem 5.5, `Cattrace.umbra_iteratedTrace_comm` (module `Cattrace.Targets.MainUmbra`);
- Proposition 6.11, `Cattrace.shadowOfSymmetricMonoidal` (module `Cattrace.Targets.ShadowOfSymmetricMonoidal`); its
  construction is `Cattrace.Paper.ShadowOfSymmetricMonoidalData`, hence that import;
- Theorem 6.18, `Cattrace.umbraOfSymmetricMonoidal` (module `Cattrace.Targets.MonoidalToUmbra`); its construction is
  `Cattrace.Paper.UmbraOfSymmetricMonoidalData`, hence that import;
- Theorem 1.1, `Cattrace.iteratedTrace_comm` (module `Cattrace.Targets.MainTheorem`): Theorem 5.5 at the umbra of
  Theorem 6.18, using the same imports;
- Lemma 4.11, `Cattrace.eulerChar_shadow_eq_trace_eulerChar` (module `Cattrace.Targets.EulerCharShadow`), which also
  uses the Euler characteristic of `Cattrace.Bicategory.EulerCharacteristic`;
- Theorem 4.16, `Cattrace.lefschetzReciprocity` (module `Cattrace.Targets.LefschetzReciprocity`), with the second shadow
  on its right-hand side as the human ruled on 2026-10-30 (`coord/HUMAN.md` question 2, `GOAL.md`); the mate is
  Mathlib's `Bicategory.mateEquiv`, hence that import. Locked 2026-10-30;
- Definitions 6.3 and 6.10 for the Morita bicategory, `Cattrace.moritaSymmetricMonoidal` (module
  `Cattrace.Targets.MoritaSymmetricMonoidal`; the human's target of 2026-11-11): a DEFINITION HOLE of the comparator
  (`definition_names`), whose name, type and universe levels the solution's constant must match, with the theorem
  `Cattrace.Morita.symmetricMonoidal_def` pinning it to Shulman's Theorem 5.1 at `D₀ = AlgCat k`
  (`Cattrace.DoubleCategory.ShulmanSymmetric`) over `Mod_alg(k)`'s symmetric monoidal structure
  (`Cattrace.Bicategory.Bimod.ModAlgSymmetricMonoidal`), hence those imports and `Cattrace.Bicategory.Morita` for the
  carrier; which structure the row means (`⊗ = ⊗_k`, unit `k`) is checked by the review of `coord/targets-review.md`
  through the companion `Cattrace.Bicategory.Morita.SymmetricMonoidalData`, as the comparator cannot check a hole's
  meaning. Locked 2026-11-13;
- Theorem 1.1 in weak form, `Cattrace.iteratedTrace_comm_weak` (module `Cattrace.Targets.MainTheoremWeak`; the human's
  target of 2026-11-11): the statement of Theorem 1.1 over a symmetric monoidal bicategory in the FULLY WEAK sense
  (`Cattrace.SymmetricMonoidalBicategoryWeak`, Stay's definitions) with 2-dualizability data `TwoDualizableDataWeak`,
  for the umbra `umbra_weak` of the weak Theorem 6.18 (`Cattrace.Paper.MonoidalToUmbraWeak`, hence that import) and
  its two shadow structures; otherwise word for word the quasistrict statement above. Locked 2026-11-14.
-/

universe w v u v' u'

open CategoryTheory Bicategory

section monoidal_value_category
open MonoidalCategory
variable {B : Type u} [Bicategory.{w, v} B] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]

/-- **Lemma 5.2** (Campbell–Ponto, `lem:penumbra_dual`): if `(N, M)` is a dual pair of 1-cells in `B(A, A)`
and `P` is a penumbra on `B` valued in the monoidal category `T`, then `(⟨N⟩, ⟨⟨M⟩⟩)` is a dual pair in `T`,
with coevaluation `I → ⟨⟨U_A⟩ → ⟨⟨N ⊙ M⟩ → ⟨N⟩ ⊗ ⟨⟨M⟩⟩` and evaluation `⟨⟨M⟩⟩ ⊗ ⟨N⟩ → ⟨M ⊙ N⟩⟩ → ⟨U_A⟩⟩ → I`
as in the paper's proof: the two conjuncts are the duality identities (D1) and (D2) of Definition 2.1 for
these two maps. -/
theorem Cattrace.penumbra_dualPair (P : Penumbra B T) {A : B} {N M : A ⟶ A} (adj : N ⊣ M) :
    ((P.iota_csh A ≫ (P.csh A).map adj.unit ≫ P.kappa_csh N M) ▷ (P.sh A).obj N ≫
        (α_ ((P.sh A).obj N) ((P.dsh A).obj M) ((P.sh A).obj N)).hom ≫
        (P.sh A).obj N ◁ (P.lambda_esh M N ≫ (P.esh A).map adj.counit ≫ P.iota_esh A) =
      (λ_ ((P.sh A).obj N)).hom ≫ (ρ_ ((P.sh A).obj N)).inv) ∧
    ((P.dsh A).obj M ◁ (P.iota_csh A ≫ (P.csh A).map adj.unit ≫ P.kappa_csh N M) ≫
        (α_ ((P.dsh A).obj M) ((P.sh A).obj N) ((P.dsh A).obj M)).inv ≫
        (P.lambda_esh M N ≫ (P.esh A).map adj.counit ≫ P.iota_esh A) ▷ (P.dsh A).obj M =
      (ρ_ ((P.dsh A).obj M)).hom ≫ (λ_ ((P.dsh A).obj M)).inv) := by
  sorry

section
variable [SymmetricCategory T]

/-- **Theorem 5.5** (Campbell–Ponto, `thm:main_umbra`): for an umbra `U` on `B` valued in the symmetric
monoidal category `T`, `M` left dualizable (left dual `*M`, `adjM`) and `N` right dualizable (right dual `N*`,
`adjN`) in `B(A, A)`, and a 2-cell `φ : M ⊙ N → N ⊙ M`:
`tr(tr_M(φ) : ⟨N⟩ → ⟨N⟩) = tr(tr_N(φ) : ⟨⟨M⟩⟩ → ⟨⟨M⟩⟩)` in `T(I, I)`, the outer traces taken with the dual
pairs `(⟨N⟩, ⟨⟨N*⟩⟩)` and `(⟨*M⟩, ⟨⟨M⟩⟩)` of Lemma 5.2. -/
theorem Cattrace.umbra_iteratedTrace_comm (U : Umbra B T) {A : B} {M N Mstar Nstar : A ⟶ A}
    (adjM : Mstar ⊣ M) (adjN : N ⊣ Nstar) (φ : M ≫ N ⟶ N ≫ M) :
    (penumbraDualPair U.toPenumbra adjN).trace (U.shShadow.twistedTraceLeft adjM φ) =
      (penumbraDualPair U.toPenumbra adjM).traceDual (U.dshShadow.twistedTrace adjN φ) := by
  sorry

end

end monoidal_value_category

section
open Cattrace Cattrace.ShadowOfSymmetricMonoidal
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **Proposition 6.11** (Campbell–Ponto, `prop:shadow`): a symmetric monoidal bicategory all of whose 0-cells are
1-dualizable (the chosen data `data`) has a shadow valued in `B(I, I)`: the functor `sh data` (the composite of `C`,
`M ⊗ U` and `E`) with the isomorphism `theta data` (Figure 10) satisfies the five shadow axioms of Definition 2.12:
naturality in each variable, the hexagon, and the two unit triangles. -/
theorem Cattrace.shadowOfSymmetricMonoidal (data : ∀ A : B, OneDualizableData A) :
    (∀ {R S : B} {M M' : R ⟶ S} (f : M ⟶ M') (N : S ⟶ R),
        (sh data R).map (f ▷ N) ≫ (theta data M' N).hom =
          (theta data M N).hom ≫ (sh data S).map (N ◁ f)) ∧
    (∀ {R S : B} (M : R ⟶ S) {N N' : S ⟶ R} (g : N ⟶ N'),
        (sh data R).map (M ◁ g) ≫ (theta data M N').hom =
          (theta data M N).hom ≫ (sh data S).map (g ▷ M)) ∧
    (∀ {R S T' : B} (M : R ⟶ S) (N : S ⟶ T') (P : T' ⟶ R),
        (theta data (M ≫ N) P).hom ≫ (sh data T').map (α_ P M N).inv =
          (sh data R).map (α_ M N P).hom ≫ (theta data M (N ≫ P)).hom ≫
            (sh data S).map (α_ N P M).hom ≫ (theta data N (P ≫ M)).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (theta data M (𝟙 C)).hom ≫ (sh data C).map (λ_ M).hom = (sh data C).map (ρ_ M).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (theta data (𝟙 C) M).hom ≫ (sh data C).map (ρ_ M).hom = (sh data C).map (λ_ M).hom) := by
  sorry

end

section
open Cattrace Cattrace.PenumbraFunctorsB Cattrace.PenumbraMapsB Cattrace.UmbraOfSymmetricMonoidal
open scoped Cattrace.EndMonoidal
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **Theorem 6.18** (Campbell–Ponto, `thm:monoidal_to_umbra`): a symmetric monoidal bicategory in which every
0-cell is 2-dualizable (the chosen data `data`) carries an umbra valued in the symmetric monoidal category
`B(I, I)`: the four functors of Figure 19 with its structure maps satisfy the penumbra axioms of Definition 5.1
(the twelve naturalities and (P1)-(P8)), the two shadows are those of Proposition 6.11 built from `(C, E)` and
from `(E*, C*)`, and the big square of Definition 5.3 commutes; the 31 conjuncts, for the named data. -/
theorem Cattrace.umbraOfSymmetricMonoidal (data : ∀ A : B, TwoDualizableData A) :
    -- (1)-(12): the six binary maps are natural in each variable (Definition 5.1)
    (∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
        (dsh data A).map f ▷ (csh data A).obj N ≫ lambda_dsh data M' N =
          lambda_dsh data M N ≫ (dsh data A).map (f ▷ N)) ∧
    (∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
        (dsh data A).obj M ◁ (csh data A).map g ≫ lambda_dsh data M N' =
          lambda_dsh data M N ≫ (dsh data A).map (M ◁ g)) ∧
    (∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
        kappa_dsh data M N ≫ (esh data A).map f ▷ (dsh data A).obj N =
          (dsh data A).map (f ▷ N) ≫ kappa_dsh data M' N) ∧
    (∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
        kappa_dsh data M N ≫ (esh data A).obj M ◁ (dsh data A).map g =
          (dsh data A).map (M ◁ g) ≫ kappa_dsh data M N') ∧
    (∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
        (dsh data A).map f ▷ (sh data A).obj N ≫ lambda_esh data M' N =
          lambda_esh data M N ≫ (esh data A).map (f ▷ N)) ∧
    (∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
        (dsh data A).obj M ◁ (sh data A).map g ≫ lambda_esh data M N' =
          lambda_esh data M N ≫ (esh data A).map (M ◁ g)) ∧
    (∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
        kappa_csh data M N ≫ (sh data A).map f ▷ (dsh data A).obj N =
          (csh data A).map (f ▷ N) ≫ kappa_csh data M' N) ∧
    (∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
        kappa_csh data M N ≫ (sh data A).obj M ◁ (dsh data A).map g =
          (csh data A).map (M ◁ g) ≫ kappa_csh data M N') ∧
    (∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
        (csh data A).map f ▷ (sh data A).obj N ≫ lambda_sh data M' N =
          lambda_sh data M N ≫ (sh data A).map (f ▷ N)) ∧
    (∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
        (csh data A).obj M ◁ (sh data A).map g ≫ lambda_sh data M N' =
          lambda_sh data M N ≫ (sh data A).map (M ◁ g)) ∧
    (∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
        kappa_sh data M N ≫ (sh data A).map f ▷ (esh data A).obj N =
          (sh data A).map (f ▷ N) ≫ kappa_sh data M' N) ∧
    (∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
        kappa_sh data M N ≫ (sh data A).obj M ◁ (esh data A).map g =
          (sh data A).map (M ◁ g) ≫ kappa_sh data M N') ∧
    -- (13)-(20): the penumbra axioms (P1)-(P8) (Definition 5.1, figure `def:penumbra`)
    (∀ {A : B} (M N P : A ⟶ A),
        kappa_csh data M N ▷ (sh data A).obj P ≫
            (α_ ((sh data A).obj M) ((dsh data A).obj N) ((sh data A).obj P)).hom ≫
            (sh data A).obj M ◁ lambda_esh data N P =
          lambda_sh data (M ≫ N) P ≫ (sh data A).map (α_ M N P).hom ≫ kappa_sh data M (N ≫ P)) ∧
    (∀ {A : B} (M N P : A ⟶ A),
        (dsh data A).obj M ◁ kappa_csh data N P ≫
            (α_ ((dsh data A).obj M) ((sh data A).obj N) ((dsh data A).obj P)).inv ≫
            lambda_esh data M N ▷ (dsh data A).obj P =
          lambda_dsh data M (N ≫ P) ≫ (dsh data A).map (α_ M N P).inv ≫ kappa_dsh data (M ≫ N) P) ∧
    (∀ {A : B} (M N P : A ⟶ A),
        (csh data A).map (α_ M N P).hom ≫ kappa_csh data M (N ≫ P) ≫
            (sh data A).obj M ◁ kappa_dsh data N P =
          kappa_csh data (M ≫ N) P ≫ kappa_sh data M N ▷ (dsh data A).obj P ≫
            (α_ ((sh data A).obj M) ((esh data A).obj N) ((dsh data A).obj P)).hom) ∧
    (∀ {A : B} (P N M : A ⟶ A),
        lambda_dsh data P N ▷ (sh data A).obj M ≫ lambda_esh data (P ≫ N) M =
          (α_ ((dsh data A).obj P) ((csh data A).obj N) ((sh data A).obj M)).hom ≫
            (dsh data A).obj P ◁ lambda_sh data N M ≫ lambda_esh data P (N ≫ M) ≫
            (esh data A).map (α_ P N M).inv) ∧
    (∀ {A : B} (M : A ⟶ A),
        iota_csh data A ▷ (sh data A).obj M ≫ lambda_sh data (𝟙 A) M ≫ (sh data A).map (λ_ M).hom =
          (λ_ ((sh data A).obj M)).hom) ∧
    (∀ {A : B} (M : A ⟶ A),
        (dsh data A).obj M ◁ iota_csh data A ≫ lambda_dsh data M (𝟙 A) ≫ (dsh data A).map (ρ_ M).hom =
          (ρ_ ((dsh data A).obj M)).hom) ∧
    (∀ {A : B} (M : A ⟶ A),
        kappa_sh data M (𝟙 A) ≫ (sh data A).obj M ◁ iota_esh data A ≫ (ρ_ ((sh data A).obj M)).hom =
          (sh data A).map (ρ_ M).hom) ∧
    (∀ {A : B} (M : A ⟶ A),
        kappa_dsh data (𝟙 A) M ≫ iota_esh data A ▷ (dsh data A).obj M ≫ (λ_ ((dsh data A).obj M)).hom =
          (dsh data A).map (λ_ M).hom) ∧
    -- (21)-(25): `⟨−⟩` with `θ` is a shadow (Definition 2.12; umbra condition (1), Proposition 6.11)
    (∀ {R S : B} {M M' : R ⟶ S} (f : M ⟶ M') (N : S ⟶ R),
        (sh data R).map (f ▷ N) ≫ (theta data M' N).hom =
          (theta data M N).hom ≫ (sh data S).map (N ◁ f)) ∧
    (∀ {R S : B} (M : R ⟶ S) {N N' : S ⟶ R} (g : N ⟶ N'),
        (sh data R).map (M ◁ g) ≫ (theta data M N').hom =
          (theta data M N).hom ≫ (sh data S).map (g ▷ M)) ∧
    (∀ {R S T' : B} (M : R ⟶ S) (N : S ⟶ T') (P : T' ⟶ R),
        (theta data (M ≫ N) P).hom ≫ (sh data T').map (α_ P M N).inv =
          (sh data R).map (α_ M N P).hom ≫ (theta data M (N ≫ P)).hom ≫
            (sh data S).map (α_ N P M).hom ≫ (theta data N (P ≫ M)).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (theta data M (𝟙 C)).hom ≫ (sh data C).map (λ_ M).hom = (sh data C).map (ρ_ M).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (theta data (𝟙 C) M).hom ≫ (sh data C).map (ρ_ M).hom = (sh data C).map (λ_ M).hom) ∧
    -- (26)-(30): `⟨⟨−⟩⟩` with `θ'` is a shadow (umbra condition (1), the second shadow)
    (∀ {R S : B} {M M' : R ⟶ S} (f : M ⟶ M') (N : S ⟶ R),
        (dsh data R).map (f ▷ N) ≫ (thetaDsh data M' N).hom =
          (thetaDsh data M N).hom ≫ (dsh data S).map (N ◁ f)) ∧
    (∀ {R S : B} (M : R ⟶ S) {N N' : S ⟶ R} (g : N ⟶ N'),
        (dsh data R).map (M ◁ g) ≫ (thetaDsh data M N').hom =
          (thetaDsh data M N).hom ≫ (dsh data S).map (g ▷ M)) ∧
    (∀ {R S T' : B} (M : R ⟶ S) (N : S ⟶ T') (P : T' ⟶ R),
        (thetaDsh data (M ≫ N) P).hom ≫ (dsh data T').map (α_ P M N).inv =
          (dsh data R).map (α_ M N P).hom ≫ (thetaDsh data M (N ≫ P)).hom ≫
            (dsh data S).map (α_ N P M).hom ≫ (thetaDsh data N (P ≫ M)).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (thetaDsh data M (𝟙 C)).hom ≫ (dsh data C).map (λ_ M).hom = (dsh data C).map (ρ_ M).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (thetaDsh data (𝟙 C) M).hom ≫ (dsh data C).map (ρ_ M).hom = (dsh data C).map (λ_ M).hom) ∧
    -- (31): the umbra axiom `eq:big_square` (Definition 5.3, condition (2))
    (∀ {A : B} (M N P : A ⟶ A),
        kappa_csh data (M ≫ N) P ≫ (theta data M N).hom ▷ (dsh data A).obj P ≫
            (β_ ((sh data A).obj (N ≫ M)) ((dsh data A).obj P)).hom ≫ lambda_esh data P (N ≫ M) =
          (csh data A).map (α_ M N P).hom ≫ kappa_csh data M (N ≫ P) ≫
            (sh data A).obj M ◁ (thetaDsh data N P).hom ≫
            (β_ ((sh data A).obj M) ((dsh data A).obj (P ≫ N))).hom ≫ lambda_esh data (P ≫ N) M ≫
            (esh data A).map (α_ P N M).hom) := by
  sorry

end

section
open Cattrace Cattrace.UmbraOfSymmetricMonoidal
open scoped Cattrace.EndMonoidal
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **Theorem 1.1** (Campbell–Ponto, `thm:main_bzn`): in a symmetric monoidal bicategory all of whose 0-cells are
2-dualizable (the chosen data `data`), for endomorphism 1-cells `X` (left dualizable, `adjX`) and `Y` (right
dualizable, `adjY`) of a 0-cell `A` and a 2-cell `φ : X ⊙ Y → Y ⊙ X`, the two iterated traces agree,
`tr(tr_X(φ)) = tr(tr_Y(φ))` in `B(I, I)`: Theorem 5.5 for the umbra of Theorem 6.18, whose shadows and outer
traces these are. -/
theorem Cattrace.iteratedTrace_comm (data : ∀ A : B, TwoDualizableData A) {A : B} {X Y Xstar Ystar : A ⟶ A}
    (adjX : Xstar ⊣ X) (adjY : Y ⊣ Ystar) (φ : X ≫ Y ⟶ Y ≫ X) :
    (penumbraDualPair (umbra data).toPenumbra adjY).trace
        ((shShadowStructure data).twistedTraceLeft adjX φ) =
      (penumbraDualPair (umbra data).toPenumbra adjX).traceDual
        ((dshShadowStructure data).twistedTrace adjY φ) := by
  sorry

end

section
open Cattrace Cattrace.UmbraOfSymmetricMonoidal
open scoped Cattrace.EndMonoidal
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **Lemma 4.11** (Campbell–Ponto, `thm:lunts_1`): in a symmetric monoidal bicategory all of whose 0-cells are
2-dualizable (the chosen data `data`), if `M ∈ B(A, A)` is right dualizable (right dual `N`, `adj`) then
`χ(⟨M⟩) = tr(χ(M) : ⟨U_A⟩ → ⟨U_A⟩)` in `B(I, I)`: the Euler characteristic of the shadow of `M`, taken with
the dual pair `(⟨M⟩, ⟨⟨N⟩⟩)` of Lemma 5.2, equals the trace, with the dual pair of the unit, of the Euler
characteristic of `M` as an endomorphism of `⟨U_A⟩`; shadow and traces are those of the umbra of Theorem 6.18. -/
theorem Cattrace.eulerChar_shadow_eq_trace_eulerChar (data : ∀ A : B, TwoDualizableData A) {A : B} {M N : A ⟶ A}
    (adj : M ⊣ N) :
    (penumbraDualPair (umbra data).toPenumbra adj).dim =
      (penumbraDualPair (umbra data).toPenumbra (Bicategory.Adjunction.id A)).trace
        ((umbra data).shShadow.eulerChar adj) := by
  sorry

end

section
open Cattrace
open scoped Cattrace.EndMonoidal
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **Theorem 4.16, Lefschetz reciprocity** (Campbell–Ponto, `thm:mate`): in a symmetric monoidal bicategory all of
whose 0-cells are 2-dualizable (the chosen data `data`), for a dual pair `(M, N)` (`adj : M ⊣ N`), `Q` left dualizable
with left dual `*Q` (`adjQ : Qstar ⊣ Q`), all in `B(A, A)`, and a 2-cell `f : Q ⊙ M → M ⊙ Q`:
`tr(tr_Q(f) : ⟨M⟩ → ⟨M⟩) = tr(tr_N(f*) : ⟨⟨Q⟩⟩ → ⟨⟨Q⟩⟩)` in `B(I, I)`, where `f* = mateEquiv adj adj f` is the mate of
`f` (Definition 2.18), the twisted traces are those of the umbra of Theorem 6.18 (`tr_Q(f)` with the first shadow,
`tr_N(f*)` with the second), and the outer traces are taken with Lemma 5.2's dual pairs `(⟨M⟩, ⟨⟨N⟩⟩)` and
`(⟨*Q⟩, ⟨⟨Q⟩⟩)`, the right-hand one through the second member (`traceDual`). The right-hand side is read with the
second shadow `⟨⟨−⟩⟩`, as the paper's proof proves it and as the human ruled on 2026-10-30 (`coord/HUMAN.md`
question 2; `GOAL.md`). -/
theorem Cattrace.lefschetzReciprocity (data : ∀ A : B, TwoDualizableData A) {A : B} {M N Q Qstar : A ⟶ A}
    (adj : M ⊣ N) (adjQ : Qstar ⊣ Q) (f : Q ≫ M ⟶ M ≫ Q) :
    (penumbraDualPair (UmbraOfSymmetricMonoidal.umbra data).toPenumbra adj).trace
        ((UmbraOfSymmetricMonoidal.umbra data).shShadow.twistedTraceLeft adjQ f) =
      (penumbraDualPair (UmbraOfSymmetricMonoidal.umbra data).toPenumbra adjQ).traceDual
        ((UmbraOfSymmetricMonoidal.umbra data).dshShadow.twistedTraceLeft adj (mateEquiv adj adj f)) := by
  sorry

end

section morita
open Cattrace

/-- **Definitions 6.3 and 6.10 for the Morita bicategory** (Campbell–Ponto, `iterated_traces.tex` l. 278-283 and 983;
`GOAL.md`, row "Definitions 6.3 and 6.10, for the Morita bicategory"; the human's target of 2026-11-11, `SETUP.md`): for a
commutative ring `k`, `Morita k` — the bicategory whose 0-cells are the `k`-algebras, 1-cells the bimodules on which `k`
acts centrally, 2-cells the bimodule maps, `⊙` the tensor product over the middle algebra and `U_A = _A A_A`
(`Cattrace.Bicategory.Morita`, the horizontal bicategory of `Mod_alg(k)`) — is a symmetric monoidal bicategory in the
fully weak sense of Stay (`Cattrace.SymmetricMonoidalBicategoryWeak`, no strictness), with `⊗ = ⊗_k` on algebras and
bimodules. A definition hole: the solution provides the structure under this name and type. -/
noncomputable instance Cattrace.moritaSymmetricMonoidal (k : Type u) [CommRing k] :
    SymmetricMonoidalBicategoryWeak (Morita k) :=
  sorry

/-- The structure is Shulman's Theorem 5.1 (`Cattrace.DoubleCategory.Horizontal.symmetricMonoidalBicategoryWeak`,
a fibrant symmetric monoidal double category has a symmetric monoidal horizontal bicategory) at `D₀ = AlgCat k`, on the
nose: the pin of the hole to the construction the row names. -/
theorem Cattrace.Morita.symmetricMonoidal_def {k : Type u} [CommRing k] :
    moritaSymmetricMonoidal k = DoubleCategory.Horizontal.symmetricMonoidalBicategoryWeak := by
  sorry

end morita

section
open Cattrace Cattrace.UmbraOfSymmetricMonoidal
open scoped Cattrace.EndMonoidal
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Theorem 1.1, weak form** (Campbell–Ponto, `thm:main_bzn`; `GOAL.md`, last row; the human's target of 2026-11-11):
in a symmetric monoidal bicategory in the fully weak sense of Definitions 6.3 and 6.10 (Stay, no strictness) all of whose
0-cells are 2-dualizable (the chosen weak data `data`), for endomorphism 1-cells `X` (left dualizable, `adjX`) and `Y`
(right dualizable, `adjY`) of a 0-cell `A` and a 2-cell `φ : X ⊙ Y → Y ⊙ X`, the two iterated traces agree,
`tr(tr_X(φ)) = tr(tr_Y(φ))` in `B(I, I)`: Theorem 5.5 for the umbra of the weak Theorem 6.18, whose shadows and outer
traces these are. -/
theorem Cattrace.iteratedTrace_comm_weak (data : ∀ A : B, TwoDualizableDataWeak A) {A : B} {X Y Xstar Ystar : A ⟶ A}
    (adjX : Xstar ⊣ X) (adjY : Y ⊣ Ystar) (φ : X ≫ Y ⟶ Y ≫ X) :
    (penumbraDualPair (umbra_weak data).toPenumbra adjY).trace
        ((shShadowStructure_weak data).twistedTraceLeft adjX φ) =
      (penumbraDualPair (umbra_weak data).toPenumbra adjX).traceDual
        ((dshShadowStructure_weak data).twistedTrace adjY φ) := by
  sorry

end
