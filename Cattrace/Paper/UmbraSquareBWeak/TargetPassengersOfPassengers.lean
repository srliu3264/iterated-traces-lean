import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSnd
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells

/-!
# The target passengers from the two passenger squares of the raw rotation

Three definitions, one proposition and four theorems, all proved, no `sorry` (typed and proved by SHEAF G4 hand IN3, 2026-12-02). The
module is typed over `[SymmetricMonoidalBicategoryWeak B]`, the class its theorems bind (three formal lemmas apart: `bigSq_tgt_src_aux`,
`bigSq_tgt_curl_aux` hold in any bicategory, `bigSq_tgt_chase` for any functor). Data: `d : TwoDualizableData A`, `M N P : A ⟶ A`. The
notation is that of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`: `C = d.coev`, `E = d.ev`, `E* = d.evDual`, `b′ = braid A* A`,
`X_f = f ⊗ U_{A*}`.

The module reduces the proposition `TargetPassengers d M N P` of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`,

`⟨N ◁ (bigSqCurlBr d P M).hom⟩ ≫ (bigSqTransfer d N (lambdaEshRest d M) P).hom ≫ bigSqRemTail d M N P ≫ ⟨a_{P,N,M}⟩⟩ = bigSqOmegaL d M N P`,

to three propositions. Both sides hold a raw rotation whose second pair is the base pair with one passenger; each rotation is
brought to the one rotation `ShadowEvents.gammaLower (lowerEvents d) (bigSqEvBase d) (N ⊙ M) P` at the base pair.

* `bigSqEvBase d = (A*, E* ⊙ b′, E) : ShadowEvents A` — the base pair: the braided source of the upper datum and the sink `E`.
* `bigSqTgtPassLeft d M N P`, `bigSqTgtPassRight d M N P : (bigSqEvBase d).sh (P ⊙ (T ⊙ (N ⊙ M))) ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩` — the two readings of
  the base word. Left: a re-bracketing, the passenger `M` out of the box into the closure sink (`ShadowEvents.shPassSnk` inverted),
  the sink 2-cell `bigSqSnkNu d M` (through `ShadowEvents.shSinkMapSrc`), `bigSqRemTail d M N P`, `⟨a_{P,N,M}⟩⟩`. Right: a unit box behind
  `P`, a re-bracketing, the passenger `P` out of the box into the closure source (`ShadowEvents.shPassSrc` inverted), the source
  re-bracketed, then the last three cells of `bigSqOmegaL d M N P` (the removal of the triangle, `bigSqSeamAssoc`, `bigSqSeam`).
* `TargetPassengersTgt d M N P : Prop := bigSqTgtPassLeft d M N P = bigSqTgtPassRight d M N P` — no rotation. Not proved in this module.
* `TargetPassengers_of_passengers : ShadowEvents.GammaPassSnkSnd (lowerEvents d) (bigSqEvBase d) M N P →
  ShadowEvents.GammaPassSrcSnd (lowerEvents d) (bigSqEvBase d) P (N ⊙ M) U_A → TargetPassengersTgt d M N P → TargetPassengers d M N P`.
  The two passenger propositions (`Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`) say that the raw rotation with a
  passenger in the sink, or in the source, of its second pair is the rotation with the passenger in the box. Proof: the assembly
  `bigSq_tgt_chase` at the functor `d.sh`, with `bigSq_tgt_curl_aux` and `bigSq_tgt_src_aux` for the box 2-cells and three naturalities
  of the raw rotation: in the sink of its second pair at `bigSqSnkNu d M` (`ShadowEvents.gammaLower_natural_sinkSnd`,
  `Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSnd`), in the source of its second pair at the re-bracketing of
  `E* ⊙ b′ ⊙ X_P` (`ShadowEvents.gammaLower_natural_sourceSnd`, `Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSource`), in its
  second box at the unitor `P ≅ P ⊙ U_A` (`ShadowEvents.gammaLower_natural_right`,
  `Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural`).

The passenger cells of the zigzag are `Cattrace.ZigzagBraided.passLoSnk`, `Cattrace.ZigzagBraided.passLoSrc` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`) and
`Cattrace.ZigzagBraided.zbLoMapSrc`, `Cattrace.ZigzagBraided.zbLoMapSnk` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`).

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

/-- The two source box maps of `TargetPassengers` agree (any bicategory): "`s ; p⁻¹` under `N ⊙ M`, the passenger `q` in, the passenger `q⁻¹`
out, re-bracket" is "re-bracket, a unit box, `s`, `p⁻¹`, re-bracket, the unit box away". -/
theorem bigSq_tgt_src_aux {B' : Type u} [Bicategory.{w, v} B'] {a b c : B'}
    (N : a ⟶ b) (M : b ⟶ c) {Z Z' T₀ : c ⟶ c} {P : c ⟶ c}
    (s : Z ⟶ Z') (pinv : Z' ⟶ T₀ ≫ P)
    {W : b ⟶ c} (q : M ≫ T₀ ⟶ W) (qinv : W ⟶ M ≫ T₀) (hq : q ≫ qinv = 𝟙 _) :
    (N ◁ (M ◁ (s ≫ pinv) ≫ (α_ M T₀ P).inv ≫ q ▷ P)) ≫
        (N ◁ (qinv ▷ P ≫ (α_ M T₀ P).hom) ≫ (α_ N M (T₀ ≫ P)).inv) =
      ((α_ N M Z).inv ≫ (N ≫ M) ◁ (ρ_ Z).inv) ≫ ((N ≫ M) ◁ (s ▷ 𝟙 c)) ≫
        ((N ≫ M) ◁ (pinv ▷ 𝟙 c ≫ (α_ T₀ P (𝟙 c)).hom)) ≫ (N ≫ M) ◁ (T₀ ◁ (ρ_ P).hom) := by
  have e1 : (N ◁ (M ◁ (s ≫ pinv) ≫ (α_ M T₀ P).inv ≫ q ▷ P)) ≫
        (N ◁ (qinv ▷ P ≫ (α_ M T₀ P).hom) ≫ (α_ N M (T₀ ≫ P)).inv) =
      N ◁ (M ◁ (s ≫ pinv)) ≫ N ◁ ((α_ M T₀ P).inv ≫ (q ≫ qinv) ▷ P ≫ (α_ M T₀ P).hom) ≫
        (α_ N M (T₀ ≫ P)).inv := by
    simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc]
  rw [e1, hq]
  bicategory

/-- The box 2-cell `N ◁ curl′_br` split at its last factor (any bicategory). -/
theorem bigSq_tgt_curl_aux {B' : Type u} [Bicategory.{w, v} B'] {a b c : B'}
    (N : a ⟶ b) (M : b ⟶ c) {Z T₀ P : c ⟶ c} {W W' : b ⟶ c}
    (sp : Z ⟶ T₀ ≫ P) (q : M ≫ T₀ ⟶ W) (k : W ⟶ W') :
    N ◁ (M ◁ sp ≫ (α_ M T₀ P).inv ≫ (q ≫ k) ▷ P) =
      N ◁ (M ◁ sp ≫ (α_ M T₀ P).inv ≫ q ▷ P) ≫ N ◁ (k ▷ P) := by
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc]

/-- **The assembly of the second-level chase of `TargetPassengers`**, for any functor `F : D ⥤ C` (here `⟨−⟩ = d.sh`). -/
theorem bigSq_tgt_chase {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {p0 p1 p1' p2 p3 p4 p5 : D} {t1 t1' t2 t2' t3 t4 t5 t5' z : C}
    {curl : p0 ⟶ p1'} {c1 : p0 ⟶ p1} {c2 : p1 ⟶ p1'}
    {Γ1 : F.obj p1' ⟶ t1'} {Γ2 : F.obj p1 ⟶ t1} {srcψ : t1 ⟶ t1'}
    {pre2 : p1 ⟶ p2} {G : F.obj p2 ⟶ t2} {post2 : t2 ⟶ t2'} {passSnkInv : t2' ⟶ t1}
    {pre3 : p0 ⟶ p3} {Γ3 : F.obj p3 ⟶ t3} {tail3 : t3 ⟶ z}
    {tχ : p3 ⟶ p4} {Γ4 : F.obj p4 ⟶ t4} {srcχ : t3 ⟶ t4} {srcχi : t4 ⟶ t3}
    {pre4 : p4 ⟶ p5} {G' : F.obj p5 ⟶ t5} {post4 : t5 ⟶ t5'} {passSrcInv : t5' ⟶ t4}
    {r : p2 ⟶ p5} {ri : p5 ⟶ p2} {postr : t2 ⟶ t5} {rT : t1' ⟶ z}
    (hcurl : curl = c1 ≫ c2)
    (hsink : F.map c2 ≫ Γ1 = Γ2 ≫ srcψ)
    (hpS : Γ2 = F.map pre2 ≫ G ≫ post2 ≫ passSnkInv)
    (hsrc : F.map tχ ≫ Γ4 = Γ3 ≫ srcχ) (hχ : srcχ ≫ srcχi = 𝟙 _)
    (hpC : Γ4 = F.map pre4 ≫ G' ≫ post4 ≫ passSrcInv)
    (hright : F.map r ≫ G' = G ≫ postr) (hr : ri ≫ r = 𝟙 _)
    (hsrcside : c1 ≫ pre2 = pre3 ≫ tχ ≫ pre4 ≫ ri)
    (htgt : post2 ≫ passSnkInv ≫ srcψ ≫ rT = postr ≫ post4 ≫ passSrcInv ≫ srcχi ≫ tail3) :
    F.map curl ≫ Γ1 ≫ rT = F.map pre3 ≫ Γ3 ≫ tail3 := by
  have hΓ3 : Γ3 = F.map tχ ≫ Γ4 ≫ srcχi := by
    rw [← Category.assoc, hsrc, Category.assoc, hχ, Category.comp_id]
  have hG' : G' = F.map ri ≫ G ≫ postr := by
    rw [← hright, ← Category.assoc, ← F.map_comp, hr, F.map_id, Category.id_comp]
  calc F.map curl ≫ Γ1 ≫ rT = F.map c1 ≫ (F.map c2 ≫ Γ1) ≫ rT := by
        rw [hcurl]; simp only [Functor.map_comp, Category.assoc]
    _ = F.map (c1 ≫ pre2) ≫ G ≫ (post2 ≫ passSnkInv ≫ srcψ ≫ rT) := by
        rw [hsink, hpS]; simp only [Functor.map_comp, Category.assoc]
    _ = F.map pre3 ≫ F.map tχ ≫ F.map pre4 ≫ (F.map ri ≫ G ≫ postr) ≫ post4 ≫ passSrcInv ≫ srcχi ≫ tail3 := by
        rw [hsrcside, htgt]; simp only [Functor.map_comp, Category.assoc]
    _ = F.map pre3 ≫ Γ3 ≫ tail3 := by
        rw [← hG', hΓ3, hpC]; simp only [Category.assoc]

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

noncomputable section

/-! ### The base pair and the two target readings -/

/-- The BASE pair `(E* ⊙ b′, E)` of `TargetPassengers`: raw lower events with the braided source of the upper datum and the genuine sink. Both
second pairs of `TargetPassengers` are this pair with one passenger: `(E* b′, b′ ⊙ X_M b E) ≅ (E* b′, (U ⊗ M) ⊙ E)` (the passenger `M` in the sink)
and `(E* ⊙ b′ ⊙ X_P, E)` (the passenger `P` in the source). -/
abbrev bigSqEvBase : ShadowEvents A := ⟨d.dual, d.evDual ≫ braid d.dual A, d.ev⟩

/-- **The target reading of the LEFT side of `TargetPassengers`** on the base word `Sh_{(E* b′, E)}(P ⊙ (T ⊙ (N ⊙ M)))`: re-bracket, the passenger
`M` out of the box into the closure sink (`shPassSnk⁻¹`: one tensorator, `braidNat M U`), the sink 2-cell `bigSqSnkNu d M`
(`ν_{A*,A}⁻¹`, `braidNat U M`), then `rem △ ; nuClose ; seam` (`bigSqRemTail`) and `⟨a_{P,N,M}⟩⟩`. -/
def bigSqTgtPassLeft :
    (bigSqEvBase d).sh (P ≫ ((lowerEvents d).T ≫ (N ≫ M))) ⟶ d.esh.obj (P ≫ (N ≫ M)) :=
  (bigSqEvBase d).shMap (P ◁ (α_ (lowerEvents d).T N M).inv ≫ (α_ P ((lowerEvents d).T ≫ N) M).inv) ≫
    ((bigSqEvBase d).shPassSnk M (P ≫ ((lowerEvents d).T ≫ N))).inv ≫
    ShadowEvents.shSinkMapSrc ((bigSqEvBase d).withSink ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)) (lowerEvents d) (bigSqSnkNu d M).hom P N ≫
    bigSqRemTail d M N P ≫ d.esh.map (α_ P N M).hom

/-- **The target reading of the RIGHT side of `TargetPassengers`** (the tail of `Ω_L`) on the same base word: a unit box behind `P`, re-bracket,
the passenger `P` out of the box into the closure source (`shPassSrc⁻¹`: one tensorator), the source re-bracketed
`(E* ⊙ b′) ⊙ X_P ≅ E* ⊙ (b′ ⊙ X_P)`, then the tail of `Ω_L`: the removal of the triangle `△_A⁻¹`, `bigSqSeamAssoc`, the seam of
`λ_esh(P, N ⊙ M)`. -/
def bigSqTgtPassRight :
    (bigSqEvBase d).sh (P ≫ ((lowerEvents d).T ≫ (N ≫ M))) ⟶ d.esh.obj (P ≫ (N ≫ M)) :=
  (bigSqEvBase d).shMap ((ρ_ P).inv ▷ ((lowerEvents d).T ≫ (N ≫ M))) ≫
    (bigSqEvBase d).shMap (α_ P (𝟙 A) ((lowerEvents d).T ≫ (N ≫ M))).hom ≫
    ((bigSqEvBase d).shPassSrc P (𝟙 A ≫ ((lowerEvents d).T ≫ (N ≫ M)))).inv ≫
    (α_ d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).hom ▷
      (((𝟙 A ≫ ((lowerEvents d).T ≫ (N ≫ M))) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ≫
    (bigSqEvLo d P).shMap ((λ_ ((lowerEvents d).T ≫ (N ≫ M))).hom ≫ d.triangle.inv ▷ (N ≫ M) ≫ (λ_ (N ≫ M)).hom) ≫
    (bigSqSeamAssoc d P (N ≫ M)).hom ≫ bigSqSeam d P (N ≫ M)

/-- **The two target readings of `TargetPassengers` agree** (a proposition; NOT proved here; rotation-free: no `Γ`):
`bigSqTgtPassLeft d M N P = bigSqTgtPassRight d M N P`, 2-cells
`Sh_{(E* b′, E)}(P ⊙ (T ⊙ (N ⊙ M))) ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩` between words of ONE closed loop.
Left: the passenger `M` leaves the box through the crossing `b` (`braidNat M U`), a pair `b′ ⊙ b` is opened before `E` (`ν_{A*,A}⁻¹`), `M`
passes `b′` (`braidNat U M`), `△_A⁻¹`, the pair `b ⊙ b′` in front of `M` is closed (`ν_{A,A*}`, in `nuOpen⁻¹`), `M` is merged behind
`P ⊙ N` (tensorator), the box passes `b′` (`braidNat U (−)⁻¹`), `ν_{A*,A}` closes `b′ ⊙ b`, `⟨a⟩⟩`.
Right: `P` leaves the box into the source (tensorator), `△_A⁻¹`, `P` is merged in front of `N ⊙ M` (tensorator), the box passes `b′`,
`ν_{A*,A}` closes `b′ ⊙ b`. -/
def TargetPassengersTgt : Prop :=
  bigSqTgtPassLeft d M N P = bigSqTgtPassRight d M N P

/-! ### The reduction -/

/-- **`TargetPassengers` from the two passengers**: `TargetPassengers` follows from `ShadowEvents.GammaPassSnkSnd` (the passenger `M`
in the sink of
the base pair, boxes `N`, `P`) and `ShadowEvents.GammaPassSrcSnd` (the passenger `P` in the source of the base pair, boxes `N ⊙ M`, `U`) and from
`TargetPassengersTgt` — by the naturality of the raw rotation in the sink of its second pair
(`gammaLower_natural_sinkSnd`, for `bigSqSnkNu d M`), in the source of its second pair (`gammaLower_natural_sourceSnd`, for the
re-bracketing of `E* ⊙ b′ ⊙ X_P`) and in its second box (`gammaLower_natural_right`, for `P ≅ P ⊙ U`), `bigSq_tgt_src_aux`, and the
functoriality of `⟨−⟩`. -/
theorem TargetPassengers_of_passengers
    (hSnk : ShadowEvents.GammaPassSnkSnd (lowerEvents d) (bigSqEvBase d) M N P)
    (hSrc : ShadowEvents.GammaPassSrcSnd (lowerEvents d) (bigSqEvBase d) P (N ≫ M) (𝟙 A))
    (hTgt : TargetPassengersTgt d M N P) :
    TargetPassengers d M N P := by
  have hχ : ShadowEvents.shSourceMapSrc (bigSqEvLo d P) (lowerEvents d) (α_ d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).inv (𝟙 A) (N ≫ M) ≫
      (α_ d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).hom ▷
        (((𝟙 A ≫ ((lowerEvents d).T ≫ (N ≫ M))) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) = 𝟙 _ := by
    unfold ShadowEvents.shSourceMapSrc
    rw [← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight]
  have hr : (N ≫ M) ◁ ((bigSqEvBase d).T ◁ (ρ_ P).hom) ≫ (N ≫ M) ◁ ((bigSqEvBase d).T ◁ (ρ_ P).inv) = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id,
      Bicategory.whiskerLeft_id]
  exact bigSq_tgt_chase d.sh
    (curl := N ◁ (bigSqCurlBr d P M).hom)
    (c1 := N ◁ (M ◁ (Cattrace.ZigzagBraided.zbLoMapSrc (α_ d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).inv d.ev ≫
        (Cattrace.ZigzagBraided.passLoSrc (d.evDual ≫ braid d.dual A) d.ev P).inv) ≫
      (α_ M (bigSqEvBase d).T P).inv ≫ (Cattrace.ZigzagBraided.passLoSnk M (d.evDual ≫ braid d.dual A) d.ev).hom ▷ P))
    (c2 := N ◁ (Cattrace.ZigzagBraided.zbLoMapSnk (d.evDual ≫ braid d.dual A) (bigSqSnkNu d M).hom ▷ P))
    (pre2 := N ◁ ((Cattrace.ZigzagBraided.passLoSnk M (d.evDual ≫ braid d.dual A) d.ev).inv ▷ P ≫ (α_ M (bigSqEvBase d).T P).hom) ≫
      (α_ N M ((bigSqEvBase d).T ≫ P)).inv)
    (pre3 := (α_ N M (MonoidalBicategory.triangleOneCell (bigSqSrcLo d P) d.ev)).inv ≫
      (N ≫ M) ◁ (ρ_ (MonoidalBicategory.triangleOneCell (bigSqSrcLo d P) d.ev)).inv)
    (tχ := (N ≫ M) ◁ (Cattrace.ZigzagBraided.zbLoMapSrc (α_ d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).inv d.ev ▷ 𝟙 A))
    (srcχi := (α_ d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).hom ▷
      (((𝟙 A ≫ ((lowerEvents d).T ≫ (N ≫ M))) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))
    (pre4 := (N ≫ M) ◁ ((Cattrace.ZigzagBraided.passLoSrc (d.evDual ≫ braid d.dual A) d.ev P).inv ▷ 𝟙 A ≫ (α_ (bigSqEvBase d).T P (𝟙 A)).hom))
    (r := (N ≫ M) ◁ ((bigSqEvBase d).T ◁ (ρ_ P).inv)) (ri := (N ≫ M) ◁ ((bigSqEvBase d).T ◁ (ρ_ P).hom))
    (rT := bigSqRemTail d M N P ≫ d.esh.map (α_ P N M).hom)
    (bigSq_tgt_curl_aux N M
      (Cattrace.ZigzagBraided.zbLoMapSrc (α_ d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).inv d.ev ≫
        (Cattrace.ZigzagBraided.passLoSrc (d.evDual ≫ braid d.dual A) d.ev P).inv)
      (Cattrace.ZigzagBraided.passLoSnk M (d.evDual ≫ braid d.dual A) d.ev).hom
      (Cattrace.ZigzagBraided.zbLoMapSnk (d.evDual ≫ braid d.dual A) (bigSqSnkNu d M).hom))
    (ShadowEvents.gammaLower_natural_sinkSnd (lowerEvents d) ((bigSqEvBase d).withSink ((𝟙 d.dual ⊗ₘ M) ≫ d.ev))
      (bigSqSnkNu d M).hom N P)
    (congrArg Iso.hom hSnk)
    (ShadowEvents.gammaLower_natural_sourceSnd (lowerEvents d) (bigSqEvLo d P)
      (α_ d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).inv (N ≫ M) (𝟙 A))
    hχ
    (congrArg Iso.hom hSrc)
    (ShadowEvents.gammaLower_natural_right (lowerEvents d) (bigSqEvBase d) (N ≫ M) (ρ_ P).inv)
    hr
    (bigSq_tgt_src_aux N M (Cattrace.ZigzagBraided.zbLoMapSrc (α_ d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).inv d.ev)
      (Cattrace.ZigzagBraided.passLoSrc (d.evDual ≫ braid d.dual A) d.ev P).inv
      (Cattrace.ZigzagBraided.passLoSnk M (d.evDual ≫ braid d.dual A) d.ev).hom (Cattrace.ZigzagBraided.passLoSnk M (d.evDual ≫ braid d.dual A) d.ev).inv
      (Iso.hom_inv_id _))
    hTgt

end

end TwoDualizableData

end Cattrace
