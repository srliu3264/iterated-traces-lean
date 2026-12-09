import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings
import Cattrace.Bicategory.Monoidal.ScalarBoxNatural
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells

/-!
# The left second merger from the scalar-head unit square and three rotation-free statements

Four definitions, three propositions and five theorems, all proved, no `sorry` (typed and proved by SHEAF G4 hand IN3, 2026-12-02). The
module is typed over `[SymmetricMonoidalBicategoryWeak B]`, the class its theorems bind (three formal lemmas apart: `bigSq_t2_box_aux`,
`bigSq_t2_unit_aux` hold in any bicategory, `bigSq_t2_chase` for any functor). Data: `d : TwoDualizableData A`, `M N P : A ⟶ A`. The
notation is that of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`: `C = d.coev`, `E = d.ev`, `E* = d.evDual`,
`F_P = genSink d P`, the scalar `s_P = E* ⊙ F_P` (it is `⟨⟨P⟩⟩`), `[s]` the scalar box `Cattrace.ScalarBox.scalarBox s`, `Z(c, e)` the lower zigzag.

The module reduces the proposition `LeftSecondMerger d M N P` of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements` (the last three
cells of the left normal form are the scalar box carried past `M`, `bigSqOpenLo d P` behind `N ⊙ M`, and `bigSqOmegaL d M N P`) to four
propositions, of which three hold no rotation.

## The cells

* `bigSqOp d s : [s] ≅ Z(s ⊙ C, E)` — the opening cell: `bigSqBoxSwap A s` (the box read to the left of the strand through `u_A`), a
  right unitor inverted, the triangle `△ = d.triangle` in the unit box behind `bigSqBoxLeft s`, `bigSqZigHeadScalar C E s` inverted (the
  scalar merged into the head of the source).
* `bigSqSrcPC d P : s_P ⊙ C ⟶ bigSqSrcLo d P` — the re-bracketing `bigSqScalarLoIso d P`, an associator, the counit
  `d.coevCounit : C* ⊙ C ⟶ 1` behind `bigSqSrcLo d P`, a right unitor.
* `bigSqEvHead d P = (lowerEvents d).withSource (s_P ⊙ C)` — the raw events `(A*, s_P ⊙ C, E)`
  (`ShadowEvents.withSource`, `Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource`).
* `bigSqT2Tgt d M N P : s_P ⊙ (lowerEvents d).sh (N ⊙ M) ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩` — a unit box and the triangle inserted in front of `N ⊙ M`, an
  associator, `ShadowEvents.shSourceMapSrc (bigSqEvHead d P) (lowerEvents d) (bigSqSrcPC d P) U_A (N ⊙ M)`, then the last three cells of
  `bigSqOmegaL d M N P` (the removal of the triangle, `bigSqSeamAssoc`, `bigSqSeam`).

## The statements

* `ScalarBoxNatUnit X s : Prop := (Cattrace.ScalarBox.scalarBoxNat (𝟙 X) s).hom = (ρ_ [s]).hom ≫ (λ_ [s]).inv` — no datum: the scalar box passes the
  identity 1-cell by the two unitors. Not proved in this module.
* `OpenLoSourceSlot d P : Prop := bigSqOpenLo d P = (bigSqOp d s_P).hom ≫ ShadowEvents.zigSourceMap (bigSqEvHead d P) (bigSqSrcPC d P)` —
  no `N`, no `M`: `bigSqOpenLo` is the opening cell followed by `bigSqSrcPC` in the source slot of the zigzag. Not proved in this module.
* `LeftSecondMergerTgt d M N P : Prop := d.lambdaEsh P (N ≫ M) = bigSqT2Tgt d M N P`. Not proved in this module.
* The fourth is `ScalarHeadUnitSquare d s X op` of `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings`, for a scalar `s`, a box `X`
  and an opening cell `op : [s] ≅ Z(s ⊙ C, E)`; it holds the raw rotation
  `ShadowEvents.gammaLower (lowerEvents d) ((lowerEvents d).withSource (s ⊙ C)) X U_A`.

## The theorems

* `bigSq_scBox_unit_split` — from `ScalarBoxNatUnit S s`, for raw `c`, `e`:
  `(Cattrace.ScalarBox.scBox c e s N M).hom = shLoMap (N ◁ (scalarBoxNat M s).hom ≫ a⁻¹ ≫ (N ⊙ M) ◁ r⁻¹) ≫ (Cattrace.ScalarBox.scBox c e s (N ⊙ M) U).hom ≫
  shLoMap r ▷ s`: the extraction of a scalar box standing before `M` is the extraction of the box standing before a unit box.
  Proof: `Cattrace.ScalarBox.scBoxEnd_natural` (`Cattrace.Bicategory.Monoidal.ScalarBoxNatural`) and `bigSq_t2_unit_aux`.
* `LeftSecondMerger_of_squares : ScalarHeadUnitSquare d s_P (N ⊙ M) (bigSqOp d s_P) → OpenLoSourceSlot d P → ScalarBoxNatUnit A s_P →
  LeftSecondMergerTgt d M N P → LeftSecondMerger d M N P`. Proof: `bigSq_t2_chase` at the functor `d.sh`, with `bigSq_t2_box_aux` (after
  `OpenLoSourceSlot`), the naturality of the raw rotation in the source of its second pair
  `ShadowEvents.gammaLower_natural_sourceSnd (lowerEvents d) (bigSqEvHead d P) (bigSqSrcPC d P) (N ⊙ M) U_A`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSource`), two cancellations of an isomorphism with its inverse,
  `bigSq_scBox_unit_split` and the other three hypotheses.

**Source.** No document states it. It is a step of the direct route for the weak big square: the second level of the chase that proves
the two normal forms equal.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-! ### Formal lemmas -/

/-- The source box maps of `LeftSecondMerger` (any bicategory): "the box past `M`, the 2-cell `o ; z` behind `N ⊙ M`, re-bracket, a unit box" is "the
box past `M`, re-bracket, a unit box, then `o` and `z` in front of the unit box". -/
theorem bigSq_t2_box_aux {B' : Type u} [Bicategory.{w, v} B'] {a b c : B'}
    (N : a ⟶ b) (M : b ⟶ c) {S' : b ⟶ b} {S Y Z : c ⟶ c}
    (nM : S' ≫ M ⟶ M ≫ S) (o : S ⟶ Y) (z : Y ⟶ Z) :
    N ◁ nM ≫ N ◁ (M ◁ (o ≫ z)) ≫ ((α_ N M Z).inv ≫ (N ≫ M) ◁ (ρ_ Z).inv) =
      (N ◁ nM ≫ (α_ N M S).inv ≫ (N ≫ M) ◁ (ρ_ S).inv) ≫ (N ≫ M) ◁ (o ▷ 𝟙 c) ≫ (N ≫ M) ◁ (z ▷ 𝟙 c) := by
  bicategory

/-- The box maps of the two scalar-box extractions (any bicategory): if the box passes the identity 1-cell by the two unitors, then
"the box past `M`, re-bracket" is "the box past `M`, re-bracket, a unit box, the box past the unit box, re-bracket, the unit box away". -/
theorem bigSq_t2_unit_aux {B' : Type u} [Bicategory.{w, v} B'] {a b c : B'}
    (N : a ⟶ b) (M : b ⟶ c) {S' : b ⟶ b} {S : c ⟶ c}
    (nM : S' ≫ M ⟶ M ≫ S) (n1 : S ≫ 𝟙 c ⟶ 𝟙 c ≫ S) (h1 : n1 = (ρ_ S).hom ≫ (λ_ S).inv) :
    N ◁ nM ≫ (α_ N M S).inv =
      (N ◁ nM ≫ (α_ N M S).inv ≫ (N ≫ M) ◁ (ρ_ S).inv) ≫ ((N ≫ M) ◁ n1 ≫ (α_ (N ≫ M) (𝟙 c) S).inv) ≫
        (ρ_ (N ≫ M)).hom ▷ S := by
  subst h1
  bicategory

/-- **The assembly of the second-level chase of `LeftSecondMerger`**, for any functor `F : D ⥤ C` (here `⟨−⟩ = d.sh`). -/
theorem bigSq_t2_chase {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {p0 p1 p2 p3 p4 p5 : D} {t0 t1 t3 t5 t6 t7 z : C}
    {cr : p0 ⟶ p1} {op2 : p1 ⟶ p2} {pre3 : p2 ⟶ p3} {a0 : p0 ⟶ p4} {o1 : p4 ⟶ p5} {z1 : p5 ⟶ p3}
    {Γ3 : F.obj p3 ⟶ t3} {Γ5 : F.obj p5 ⟶ t5} {srcσ : t5 ⟶ t3} {tail3 : t3 ⟶ z}
    {u1 : t5 ⟶ t6} {u1i : t6 ⟶ t5} {u2 : t6 ⟶ t7} {u2i : t7 ⟶ t6}
    {v : F.obj p4 ⟶ t0} {rhoS : t0 ⟶ t1} {β : t1 ⟶ t7} {scB : F.obj p0 ⟶ t1} {lam : t7 ⟶ z}
    (hbox : cr ≫ op2 ≫ pre3 = a0 ≫ o1 ≫ z1)
    (hsrc : F.map z1 ≫ Γ3 = Γ5 ≫ srcσ)
    (hS1 : F.map o1 ≫ Γ5 ≫ u1 ≫ u2 = v ≫ rhoS ≫ β)
    (hu1 : u1 ≫ u1i = 𝟙 _) (hu2 : u2 ≫ u2i = 𝟙 _)
    (hsb : scB = F.map a0 ≫ v ≫ rhoS)
    (htgt : lam = u2i ≫ u1i ≫ srcσ ≫ tail3) :
    scB ≫ β ≫ lam = F.map cr ≫ F.map op2 ≫ F.map pre3 ≫ Γ3 ≫ tail3 := by
  have h5 : F.map o1 ≫ Γ5 = v ≫ rhoS ≫ β ≫ u2i ≫ u1i := by
    have : (F.map o1 ≫ Γ5 ≫ u1 ≫ u2) ≫ u2i ≫ u1i = F.map o1 ≫ Γ5 := by
      simp only [Category.assoc]
      rw [reassoc_of% hu2, hu1, Category.comp_id]
    rw [← this, hS1]; simp only [Category.assoc]
  calc scB ≫ β ≫ lam = F.map a0 ≫ (v ≫ rhoS ≫ β ≫ u2i ≫ u1i) ≫ srcσ ≫ tail3 := by
        rw [hsb, htgt]; simp only [Category.assoc]
    _ = F.map a0 ≫ F.map o1 ≫ (F.map z1 ≫ Γ3) ≫ tail3 := by
        rw [← h5, hsrc]; simp only [Category.assoc]
    _ = F.map (cr ≫ op2 ≫ pre3) ≫ Γ3 ≫ tail3 := by
        rw [hbox]; simp only [Functor.map_comp, Category.assoc]
    _ = F.map cr ≫ F.map op2 ≫ F.map pre3 ≫ Γ3 ≫ tail3 := by
        simp only [Functor.map_comp, Category.assoc]

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **`Cattrace.ScalarBox.scalarBoxNat` at the identity 1-cell is the two unitors** (a proposition; NOT proved here; rotation-free, no datum):
`[s] ⊙ U_X ≅ U_X ⊙ [s]` by `scalarBoxNat (𝟙 X) s` is `ρ ; λ⁻¹`. -/
def ScalarBoxNatUnit (X : B) (s : unitObj B ⟶ unitObj B) : Prop :=
  (Cattrace.ScalarBox.scalarBoxNat (𝟙 X) s).hom = (ρ_ (Cattrace.ScalarBox.scalarBox (X := X) s)).hom ≫ (λ_ (Cattrace.ScalarBox.scalarBox (X := X) s)).inv

/-- **The extraction of a scalar box standing before `M` is the extraction of the box standing before a unit box** (from
`ScalarBoxNatUnit` and `Cattrace.ScalarBox.scBoxEnd_natural`): `scBox(s; N, M) = ⟨cross_M ; re-bracket ; unit box⟩ ; scBox(s; N ⊙ M, U) ; ⟨ρ⟩ ▷ s`.
Rotation-free, raw. -/
theorem bigSq_scBox_unit_split {S S' X : B} (c : unitObj B ⟶ S ⊗ S') (e : S' ⊗ S ⟶ unitObj B) (s : unitObj B ⟶ unitObj B)
    (N : S ⟶ X) (M : X ⟶ S) (hU : ScalarBoxNatUnit S s) :
    (Cattrace.ScalarBox.scBox c e s N M).hom =
      Cattrace.ScalarBox.shLoMap c e (N ◁ (Cattrace.ScalarBox.scalarBoxNat M s).hom ≫ (α_ N M (Cattrace.ScalarBox.scalarBox s)).inv ≫
          (N ≫ M) ◁ (ρ_ (Cattrace.ScalarBox.scalarBox s)).inv) ≫
        (Cattrace.ScalarBox.scBox c e s (N ≫ M) (𝟙 S)).hom ≫ Cattrace.ScalarBox.shLoMap c e (ρ_ (N ≫ M)).hom ▷ s := by
  unfold Cattrace.ScalarBox.scBox
  simp only [Iso.trans_hom, Cattrace.ScalarBox.shLoMapIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [← Cattrace.ScalarBox.scBoxEnd_natural c e s (ρ_ (N ≫ M)).hom]
  have h := congrArg (fun t => Cattrace.ScalarBox.shLoMap c e t ≫ (Cattrace.ScalarBox.scBoxEnd c e s (N ≫ M)).hom)
    (bigSq_t2_unit_aux N M (Cattrace.ScalarBox.scalarBoxNat M s).hom (Cattrace.ScalarBox.scalarBoxNat (𝟙 S) s).hom hU)
  simp only [Cattrace.ScalarBox.shLoMap_comp, Category.assoc] at h ⊢
  exact h

variable {A : B} (d : TwoDualizableData A) (M N P : A ⟶ A)

noncomputable section

/-! ### The opening cell `op` and the merger in the source slot -/

/-- **`op`** (the parameter of `ScalarHeadUnitSquare`): the scalar box opened into the lower zigzag with the scalar-headed
source, `[s] ≅ Z(s ⊙ C, E)` — the box read to the left of the strand through `u_A` (`bigSqBoxSwap`), a unit box behind it (`ρ⁻¹`), the
triangle `△_A : U ≅ Z(C, E)` in that unit box, the scalar merged into the head of the source (`bigSqZigHeadScalar⁻¹`: one tensorator, the
unit of `L`). -/
def bigSqOp (s : unitObj B ⟶ unitObj B) :
    Cattrace.ScalarBox.scalarBox (X := A) s ≅ ((lowerEvents d).withSource (s ≫ d.coev)).T :=
  bigSqBoxSwap A s ≪≫ (ρ_ (bigSqBoxLeft (X := A) s)).symm ≪≫ whiskerLeftIso (bigSqBoxLeft (X := A) s) d.triangle ≪≫
    (bigSqZigHeadScalar d.coev d.ev s).symm

/-- **`P_C` in the source slot**: `⟨⟨P⟩⟩ ⊙ C = (E* ⊙ b′ ⊙ X_P ⊙ C*) ⊙ C ⟹ E* ⊙ b′ ⊙ X_P` — the re-bracketing `bigSqScalarLoIso`, an
associator, the counit `P_C = d.coevCounit : C* ⊙ C ⟹ 1` (the first cell of `λ_esh`), the unitor. NOT an isomorphism. Triangle-free. -/
def bigSqSrcPC : (d.evDual ≫ genSink d P) ≫ d.coev ⟶ bigSqSrcLo d P :=
  (bigSqScalarLoIso d P).hom ▷ d.coev ≫ (α_ (bigSqSrcLo d P) d.coevDual d.coev).hom ≫
    bigSqSrcLo d P ◁ d.coevCounit ≫ (ρ_ (bigSqSrcLo d P)).hom

/-- The pair `(⟨⟨P⟩⟩ ⊙ C, E)`: the genuine pair with the scalar `⟨⟨P⟩⟩` at the HEAD of its source (the second pair of `ScalarHeadUnitSquare`). -/
abbrev bigSqEvHead : ShadowEvents A := (lowerEvents d).withSource ((d.evDual ≫ genSink d P) ≫ d.coev)

/-! ### The statements -/

/-- **`openLo` is `op` followed by `P_C` in the source slot** (a proposition; NOT proved here; rotation-free, no `N`, no `M`):
`bigSqOpenLo d P = (bigSqOp d ⟨⟨P⟩⟩).hom ≫ Z(bigSqSrcPC d P, E)`, 2-cells `[⟨⟨P⟩⟩] ⟹ Z(E* b′ X_P, E)`; the mirror of `RhoSinkSlot`.
Left (`bigSqOpenLo`): the scalar re-bracketed as `(E* b′ X_P) ⊙ C*`, the box read to the left of the strand (`bigSqBoxSwap`), the split
`L•((G ⊙ C*) ⊗ U)L ≅ (L•(G ⊗ U)a) ⊙ 𝖯*`, then `δ° : 𝖯* ⟹ 𝖰` = "`△_A` then `ε_P`". Right: the box read to the left of the strand at the
scalar `⟨⟨P⟩⟩` itself, a unit box, `△_A` in it, the scalar merged into the head of the source, then `P_C` in the source slot
(`ShadowEvents.zigSourceMap`). -/
def OpenLoSourceSlot : Prop :=
  bigSqOpenLo d P = (bigSqOp d (d.evDual ≫ genSink d P)).hom ≫ ShadowEvents.zigSourceMap (bigSqEvHead d P) (bigSqSrcPC d P)

/-- The target reading of the right side of `LeftSecondMerger`: from `⟨⟨P⟩⟩ ⊙ ⟨N ⊙ M⟩` — insert a unit box and the triangle in front of `N ⊙ M`
(`△_A`), read `⟨⟨P⟩⟩` as the head of the closure source (an associator), `P_C` at the closure source (`bigSqSrcPC`), then the tail of `Ω_L`:
remove the triangle (`△_A⁻¹`), `bigSqSeamAssoc`, the seam of `λ_esh(P, N ⊙ M)`. -/
def bigSqT2Tgt : (d.evDual ≫ genSink d P) ≫ (lowerEvents d).sh (N ≫ M) ⟶ d.esh.obj (P ≫ (N ≫ M)) :=
  (d.evDual ≫ genSink d P) ◁ (Cattrace.ScalarBox.shLoMapIso d.coev d.ev
      (λ_ (d.T ≫ (N ≫ M)) ≪≫ whiskerRightIso d.triangle.symm (N ≫ M) ≪≫ λ_ (N ≫ M))).inv ≫
    (α_ (d.evDual ≫ genSink d P) d.coev
      (((𝟙 A ≫ ((lowerEvents d).T ≫ (N ≫ M))) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))).inv ≫
    ShadowEvents.shSourceMapSrc (bigSqEvHead d P) (lowerEvents d) (bigSqSrcPC d P) (𝟙 A) (N ≫ M) ≫
    (bigSqEvLo d P).shMap ((λ_ ((lowerEvents d).T ≫ (N ≫ M))).hom ≫ d.triangle.inv ▷ (N ≫ M) ≫ (λ_ (N ≫ M)).hom) ≫
    (bigSqSeamAssoc d P (N ≫ M)).hom ≫ bigSqSeam d P (N ≫ M)

/-- **The target of `LeftSecondMerger`: `λ_esh(P, N ⊙ M)` read through the closure source** (a proposition; NOT proved here;
rotation-free: no `Γ`): `d.lambdaEsh P (N ≫ M) = bigSqT2Tgt d M N P`, 2-cells `⟨⟨P⟩⟩ ⊙ ⟨N ⊙ M⟩ ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩`. -/
def LeftSecondMergerTgt : Prop :=
  d.lambdaEsh P (N ≫ M) = bigSqT2Tgt d M N P

/-! ### The reduction -/

/-- **`LeftSecondMerger` from the scalar-head unit square**: `LeftSecondMerger` follows from
`ScalarHeadUnitSquare` at the scalar `⟨⟨P⟩⟩`, the box `N ⊙ M` and the opening cell
`bigSqOp d ⟨⟨P⟩⟩`, from `OpenLoSourceSlot`, `ScalarBoxNatUnit` and `LeftSecondMergerTgt` — by the naturality of
the raw rotation in the source of its second pair (`ShadowEvents.gammaLower_natural_sourceSnd`, for `P_C` in the source slot),
`Cattrace.ScalarBox.scBoxEnd_natural` (in `bigSq_scBox_unit_split`), `bigSq_t2_box_aux`, and the functoriality of `⟨−⟩`. -/
theorem LeftSecondMerger_of_squares
    (hS1 : ScalarHeadUnitSquare d (d.evDual ≫ genSink d P) (N ≫ M) (bigSqOp d (d.evDual ≫ genSink d P)))
    (hOpen : OpenLoSourceSlot d P)
    (hUnit : ScalarBoxNatUnit A (d.evDual ≫ genSink d P))
    (hTgt : LeftSecondMergerTgt d M N P) :
    LeftSecondMerger d M N P := by
  have hOpen' : bigSqOpenLo d P =
      (bigSqOp d (d.evDual ≫ genSink d P)).hom ≫ ShadowEvents.zigSourceMap (bigSqEvHead d P) (bigSqSrcPC d P) := hOpen
  have hbox : N ◁ (Cattrace.ScalarBox.scalarBoxNat M (d.evDual ≫ genSink d P)).hom ≫ N ◁ (M ◁ bigSqOpenLo d P) ≫
        ((α_ N M (MonoidalBicategory.triangleOneCell (bigSqSrcLo d P) d.ev)).inv ≫
          (N ≫ M) ◁ (ρ_ (MonoidalBicategory.triangleOneCell (bigSqSrcLo d P) d.ev)).inv) =
      (N ◁ (Cattrace.ScalarBox.scalarBoxNat M (d.evDual ≫ genSink d P)).hom ≫
          (α_ N M (Cattrace.ScalarBox.scalarBox (X := A) (d.evDual ≫ genSink d P))).inv ≫
          (N ≫ M) ◁ (ρ_ (Cattrace.ScalarBox.scalarBox (X := A) (d.evDual ≫ genSink d P))).inv) ≫
        (N ≫ M) ◁ ((bigSqOp d (d.evDual ≫ genSink d P)).hom ▷ 𝟙 A) ≫
        (N ≫ M) ◁ (ShadowEvents.zigSourceMap (bigSqEvHead d P) (bigSqSrcPC d P) ▷ 𝟙 A) := by
    rw [hOpen']
    exact bigSq_t2_box_aux N M (Cattrace.ScalarBox.scalarBoxNat M (d.evDual ≫ genSink d P)).hom
      (bigSqOp d (d.evDual ≫ genSink d P)).hom (ShadowEvents.zigSourceMap (bigSqEvHead d P) (bigSqSrcPC d P))
  have hu1 : (α_ (d.evDual ≫ genSink d P) d.coev
        (((𝟙 A ≫ ((lowerEvents d).T ≫ (N ≫ M))) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))).hom ≫
      (α_ (d.evDual ≫ genSink d P) d.coev
        (((𝟙 A ≫ ((lowerEvents d).T ≫ (N ≫ M))) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))).inv = 𝟙 _ := Iso.hom_inv_id _
  have hu2 : (d.evDual ≫ genSink d P) ◁ (Cattrace.ScalarBox.shLoMapIso d.coev d.ev
        (λ_ (d.T ≫ (N ≫ M)) ≪≫ whiskerRightIso d.triangle.symm (N ≫ M) ≪≫ λ_ (N ≫ M))).hom ≫
      (d.evDual ≫ genSink d P) ◁ (Cattrace.ScalarBox.shLoMapIso d.coev d.ev
        (λ_ (d.T ≫ (N ≫ M)) ≪≫ whiskerRightIso d.triangle.symm (N ≫ M) ≪≫ λ_ (N ≫ M))).inv = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id]
  exact bigSq_t2_chase d.sh
    (cr := N ◁ (Cattrace.ScalarBox.scalarBoxNat M (d.evDual ≫ genSink d P)).hom)
    (op2 := N ◁ (M ◁ bigSqOpenLo d P))
    (pre3 := (α_ N M (MonoidalBicategory.triangleOneCell (bigSqSrcLo d P) d.ev)).inv ≫
      (N ≫ M) ◁ (ρ_ (MonoidalBicategory.triangleOneCell (bigSqSrcLo d P) d.ev)).inv)
    (a0 := N ◁ (Cattrace.ScalarBox.scalarBoxNat M (d.evDual ≫ genSink d P)).hom ≫
      (α_ N M (Cattrace.ScalarBox.scalarBox (X := A) (d.evDual ≫ genSink d P))).inv ≫
      (N ≫ M) ◁ (ρ_ (Cattrace.ScalarBox.scalarBox (X := A) (d.evDual ≫ genSink d P))).inv)
    (o1 := (N ≫ M) ◁ ((bigSqOp d (d.evDual ≫ genSink d P)).hom ▷ 𝟙 A))
    (z1 := (N ≫ M) ◁ (ShadowEvents.zigSourceMap (bigSqEvHead d P) (bigSqSrcPC d P) ▷ 𝟙 A))
    (u1i := (α_ (d.evDual ≫ genSink d P) d.coev
      (((𝟙 A ≫ ((lowerEvents d).T ≫ (N ≫ M))) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))).inv)
    (u2i := (d.evDual ≫ genSink d P) ◁ (Cattrace.ScalarBox.shLoMapIso d.coev d.ev
      (λ_ (d.T ≫ (N ≫ M)) ≪≫ whiskerRightIso d.triangle.symm (N ≫ M) ≪≫ λ_ (N ≫ M))).inv)
    (tail3 := (bigSqEvLo d P).shMap ((λ_ ((lowerEvents d).T ≫ (N ≫ M))).hom ≫ d.triangle.inv ▷ (N ≫ M) ≫ (λ_ (N ≫ M)).hom) ≫
      (bigSqSeamAssoc d P (N ≫ M)).hom ≫ bigSqSeam d P (N ≫ M))
    hbox
    (ShadowEvents.gammaLower_natural_sourceSnd (lowerEvents d) (bigSqEvHead d P) (bigSqSrcPC d P) (N ≫ M) (𝟙 A))
    hS1 hu1 hu2
    (bigSq_scBox_unit_split d.coev d.ev (d.evDual ≫ genSink d P) N M hUnit)
    hTgt

end

end TwoDualizableData

end Cattrace
