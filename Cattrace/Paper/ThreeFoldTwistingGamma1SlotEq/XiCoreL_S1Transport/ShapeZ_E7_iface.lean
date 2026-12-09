import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ_E7_Defs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ8

/-! # `XiCoreL_S1Transport.ShapeZ_E7_iface`: the last end of the Z brick in three-row form (interface)

INTERFACE (G1 worker, Z taker, 2026-10-27 11:35Z; one `sorry`, `xcLS1_tz_Z7inner_eq`; prefix `xcLS1_tz_`, helpers `xcLS1_tz_e7_…`). Piece A of
the Z shape (`Shapes_stmt.xcLS1_t_Z_sq`) reads G4's last end cell `sinkAcrossZ7F F Z W T E'` (BrickNatSink) as `tlComp₂₂ W` of the inner cell
`xcLS1_tz_Z7inner` (`ShapeZ_E7_Defs.xcLS1_tz_sinkAcrossZ7F_eq`, by definition), and consumes the inner cell in the form below: the
hole-free letter `E'` as the column `xcLS1_tz_COL₇` (already `(sinkBottomPast F E')⁻¹` by `ShapeZ_E7_Defs.xcLS1_tz_col₇`), the a-letter
`a(u,Z,T)` as the column `xcLS1_tz_COL₆a`, the two composed along the letters (`compNat`), the left unitor of `E'` in front, G4's regrouping
`α ≪≫ _ ◁ tensorLeftComp` of `Φ ⊙ (U ⊗ (U ⊗ E'))` behind. The taker replaces only the `sorry`.

## Route
`xcLS1_tz_Z7inner` by definition is `λ⁻¹ ≪≫ (sinkNestCounitF)⁻¹ ▷ _ ≪≫ α ≪≫ Φ ◁ (α⁻¹ ≪≫ (sinkRegroup F Z T)⁻¹ ▷ E' ≪≫ (sinkBottomPast F E')⁻¹) ≪≫
α⁻¹ ≪≫ (α ≪≫ _ ◁ tensorLeftComp) ▷ _`.
* `(sinkBottomPast F E')⁻¹ = xcLS1_tz_COL₇ …` is `ShapeZ_E7_Defs.xcLS1_tz_col₇` (HoleFree's `xcLS1_t_holeFree_sq` at `ι := xcLS1_tιTens ιZ ιT`,
  `ι' := ιn'`, rearranged in `ShapeZ5.xcLS1_tz_holeFree_sP`).
* `sinkRegroup F Z T` is `ShapeW1.xcLS1_tw_sinkRegroup_eq` (landed): `wl a•_{y₁,y₂,ZT} core ≪≫ α⁻¹ ≪≫ wr (pentRev)⁻¹ ≪≫ α ≪≫ wl α ≪≫ α⁻¹ ≪≫
  wl (tensorRightComp₃ a• (F ⊗ U_Z) L_Z T)`, with `core = sf0⁻¹ ≪≫ ρ⁻¹ ≪≫ S₁ ≪≫ wl (wl (trIso ℓIso T))` (`ShapeW1.xcLS1_tw_core_eq`, backwards),
  `S₁ = squarePaste (assocInvNat F U_Z U_T) (xcLS1_tw_E₁core Z T)`.
* **The mate.** `squarePaste (assocNat F U_Z U_T) (E₆₀ Z T) = ρ ≪≫ λ⁻¹ ≪≫ wr (assocUnit (y₁⊗y₂) Z T) ≪≫ α ≪≫ wl (assoc (y₁⊗y₂) Z T) (S₁⁻¹ ≪≫ ρ)`
  is `ShapeZ8.xcLS1_tz_mate₀` (the general-rest form of `ShapeW_B7_Mate.xcLS1_tw_B7_mate₀`), `E₆₀ = ShapeZ8.xcLS1_tz_E₆₀ Z T` the `𝔼`-square at
  the idle rest `U_T`. The statement's squares at the idle cells, `assocNat F eZ eT` and `xcLS1_tz_E₆e eZ eT`, are the `U`-ones conjugated by the
  unit constraints (`assocNat_natural` with `ιZ`, `ιT`; `ShapeZ6.xcLS1_tz_eraseTensR_nat`; the W twins `ShapeW_B7_Mate.xcLS1_tw_B7_assocNat_idle`,
  `xcLS1_tw_B7_eraseTensR_idle` for one idle cell), and `xcLS1_tw_B7_squarePaste_conj` floats the conjugations out of the pasting — the
  frames `tf₆`, `ef₆` and the sink form `xcLS1_tSinkBr F (eZ ⊗ eT) (xcLS1_tιTens ιZ ιT)` (`xcLS1_tw_B7_sinkBr_cocycle`/`ShapeZ5.xcLS1_tz_SinkBr_conj`
  against `xcLS1_tw_sf0 = xcLS1_tSinkBr F (U_Z ⊗ U_T) (mapId)`) absorb them.
* **The bookkeeping.** The `assocUnit (y₁⊗y₂) Z T` of the mate meets the `assocCounit (y₁⊗y₂) Z T` of `xcLS1_tz_A₆a` across `S₁⁻¹`:
  the right triangle of `a ⊣ a•` (`(assocEquiv B).app _`'s `right_triangle`, or `assoc_left_triangle` after an exchange). The rest of `A₆a`
  (`sinkNestCounitF`, `pentRev`, the associators) is G4's cell verbatim; the frames `hC₆`, `hC'₆` are `(tensorRightComp _ _ T).symm`
  (`StageAcrossTools.homComp_hole_rest`) against `tensorRightComp₃`; `ρ_`/`λ_` as in `ShapeZ7.xcLS1_tz_col₂_generic` (the twin identity of the
  first end, `ShapeZ7.xcLS1_tz_col₂`, whose generic form may be adapted). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

section E7Helpers

/-! ### Generic lemmas: the assembly of the last end, the unit-conjugation prefix `P`, the mate against the pentagon and the counit,
column 6 for abstract frames (helpers `xcLS1_tz_e7_…` of the taker; pure bicategory, no monoidal structure) -/

section E7Generic
omit [SymmetricMonoidalBicategory B]

variable {P Q R S U : B}

/-- The last end's shape: `λ⁻¹ ≫ c ▷ _ ≫ α ≫ Φ ◁ (α⁻¹ ≫ r ▷ s₂ ≫ m) ≫ α⁻¹` is `x ◁ λ⁻¹ ≫ compNat (ρ ≫ K) m` with `K = λ⁻¹ ≫ c ▷ x ≫ α ≫ Φ ◁ r`. -/
theorem xcLS1_tz_e7_assemble {x : P ⟶ Q} {Φ : P ⟶ S} {Φi : S ⟶ P} {y : S ⟶ Q} {s₂ : Q ⟶ R} {t₂ : S ⟶ U} {z : U ⟶ R}
    (c : 𝟙 P ≅ Φ ≫ Φi) (r : Φi ≫ x ≅ y) (m : y ≫ s₂ ≅ t₂ ≫ z) :
    (λ_ (x ≫ s₂)).symm ≪≫ whiskerRightIso c (x ≫ s₂) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso Φ ((α_ _ _ _).symm ≪≫ whiskerRightIso r s₂ ≪≫ m) ≪≫ (α_ _ _ _).symm =
      whiskerLeftIso x (λ_ s₂).symm ≪≫
        compNat (ρ_ x ≪≫ (λ_ x).symm ≪≫ whiskerRightIso c x ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso Φ r) m := by
  ext
  simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

/-- With a trailing factor. -/
theorem xcLS1_tz_e7_assemble' {x : P ⟶ Q} {Φ : P ⟶ S} {Φi : S ⟶ P} {y : S ⟶ Q} {s₂ : Q ⟶ R} {t₂ : S ⟶ U} {z : U ⟶ R}
    (c : 𝟙 P ≅ Φ ≫ Φi) (r : Φi ≫ x ≅ y) (m : y ≫ s₂ ≅ t₂ ≫ z) {Ω : P ⟶ R} (k : (Φ ≫ t₂) ≫ z ≅ Ω) :
    (λ_ (x ≫ s₂)).symm ≪≫ whiskerRightIso c (x ≫ s₂) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso Φ ((α_ _ _ _).symm ≪≫ whiskerRightIso r s₂ ≪≫ m) ≪≫ (α_ _ _ _).symm ≪≫ k =
      whiskerLeftIso x (λ_ s₂).symm ≪≫
        compNat (ρ_ x ≪≫ (λ_ x).symm ≪≫ whiskerRightIso c x ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso Φ r) m ≪≫ k := by
  have h := congrArg (fun e => e ≪≫ k) (xcLS1_tz_e7_assemble c r m)
  simpa only [Iso.trans_assoc] using h

section P
variable {X₀ X₁ X₂ X₃ X₅ : B} {Φ : X₀ ⟶ X₅} {Φi : X₅ ⟶ X₀} (c : 𝟙 X₀ ≅ Φ ≫ Φi)

/-- The unit `c : 𝟙 ≅ Φ ⊙ Φ•` inserted in front of `y`. -/
def xcLS1_tz_e7_P {Y : B} (y : X₀ ⟶ Y) : y ≅ Φ ≫ (Φi ≫ y) := (λ_ y).symm ≪≫ whiskerRightIso c y ≪≫ α_ Φ Φi y

/-- `P` is natural: an iso of `y` passes through it under `Φ ◁ Φ• ◁ −`. -/
theorem xcLS1_tz_e7_P_nat {Y : B} {y y' : X₀ ⟶ Y} (f : y ≅ y') :
    f ≪≫ xcLS1_tz_e7_P c y' = xcLS1_tz_e7_P c y ≪≫ whiskerLeftIso Φ (whiskerLeftIso Φi f) := by
  ext
  simp only [xcLS1_tz_e7_P, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- `xcLS1_tz_e7_P_nat` with a trailing factor. -/
theorem xcLS1_tz_e7_P_nat' {Y : B} {y y' : X₀ ⟶ Y} {Ω : X₀ ⟶ Y} (f : y ≅ y') (k : Φ ≫ (Φi ≫ y') ≅ Ω) :
    f ≪≫ xcLS1_tz_e7_P c y' ≪≫ k = xcLS1_tz_e7_P c y ≪≫ whiskerLeftIso Φ (whiskerLeftIso Φi f) ≪≫ k := by
  have h := congrArg (fun e => e ≪≫ k) (xcLS1_tz_e7_P_nat c f)
  simpa only [Iso.trans_assoc] using h

/-- `P` whiskered on the right. -/
theorem xcLS1_tz_e7_P_wr {Y Z : B} (y : X₀ ⟶ Y) (s : Y ⟶ Z) :
    whiskerRightIso (xcLS1_tz_e7_P c y) s =
      xcLS1_tz_e7_P c (y ≫ s) ≪≫ whiskerLeftIso Φ (α_ Φi y s).symm ≪≫ (α_ Φ (Φi ≫ y) s).symm := by
  ext
  simp only [xcLS1_tz_e7_P, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight]
  bicategory

/-- **The unit conjugation commutes with the pasting**: a square whose top-left is `P c (a₁ ≫ A) ≪≫ Φ ◁ W` pasted with `m` is `P c _`
of the pasting of `Φ• ◁ (a₁ ◁ m)` with `W ▷ q`. -/
theorem xcLS1_tz_e7_sP_P {a₁ : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {A : X₁ ⟶ X₃} {p : X₅ ⟶ X₃} {q : X₃ ⟶ X₂}
    (W : Φi ≫ (a₁ ≫ A) ≅ p) (m : b ≫ 𝟙 X₂ ≅ A ≫ q) :
    squarePaste (xcLS1_tz_e7_P c (a₁ ≫ A) ≪≫ whiskerLeftIso Φ W) m =
      xcLS1_tz_e7_P c ((a₁ ≫ b) ≫ 𝟙 X₂) ≪≫
        whiskerLeftIso Φ (whiskerLeftIso Φi (α_ _ _ _ ≪≫ whiskerLeftIso a₁ m ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso W q) := by
  unfold squarePaste
  rw [whiskerRightIso_trans', xcLS1_tz_e7_P_wr]
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc (whiskerLeftIso a₁ m), ← Iso.trans_assoc (α_ _ _ _), xcLS1_tz_e7_P_nat']
  ext
  simp only [xcLS1_tz_e7_P, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    whiskerLeft_comp]
  bicategory
end P

section Heart
variable {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : B}

/-- **The mate of the a-letter under the pentagon and the counit**: with `m` the mated square (`η` in front of `n`), the pasting with the
bookkeeping `W = α⁻¹ ≪≫ (α ≪≫ pr) ▷ A ≪≫ α ≪≫ p ◁ ε ≪≫ ρ` is the pentagon applied to the un-mated `n` (the right triangle of `A ⊣ a₂`). -/
theorem xcLS1_tz_e7_mateP {a₁ : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {u : X₅ ⟶ X₆} {v : X₆ ⟶ X₀} {p : X₅ ⟶ X₃} {A : X₁ ⟶ X₃} {a₂ : X₃ ⟶ X₁}
    {q : X₃ ⟶ X₂} {c₀ : X₁ ⟶ X₄} {d₀ d₀' : X₄ ⟶ X₂}
    (η : 𝟙 X₁ ≅ A ≫ a₂) (ε : a₂ ≫ A ≅ 𝟙 X₃)
    (hT : a₂ ◁ η.hom ≫ (α_ _ _ _).inv ≫ ε.hom ▷ a₂ = (ρ_ a₂).hom ≫ (λ_ a₂).inv)
    (pr : u ≫ (v ≫ a₁) ≅ p ≫ a₂) (C' : b ≅ c₀ ≫ d₀) (θ : d₀' ≅ d₀) (n : a₂ ≫ (c₀ ≫ d₀') ≅ q) :
    whiskerLeftIso (u ≫ v)
        (α_ _ _ _ ≪≫
          whiskerLeftIso a₁ (whiskerRightIso (C' ≪≫ whiskerLeftIso c₀ θ.symm) (𝟙 X₂) ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
            whiskerRightIso η (c₀ ≫ d₀') ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso A n) ≪≫
          (α_ _ _ _).symm) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _ ≪≫ pr) A ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso p ε ≪≫ ρ_ _) q =
    whiskerLeftIso (u ≫ v) (α_ _ _ _ ≪≫ whiskerLeftIso a₁ (whiskerRightIso C' (𝟙 X₂) ≪≫ ρ_ _)) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso u (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso pr (c₀ ≫ d₀) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso p (whiskerLeftIso a₂ (whiskerLeftIso c₀ θ.symm) ≪≫ n) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
  calc _ = 𝟙 _ ⊗≫ (u ≫ v) ◁ a₁ ◁ C'.hom ▷ 𝟙 X₂ ⊗≫
          ((u ≫ (v ≫ a₁)) ◁ ((c₀ ◁ θ.inv) ▷ 𝟙 X₂ ≫ (ρ_ (c₀ ≫ d₀')).hom ≫ (λ_ (c₀ ≫ d₀')).inv ≫ η.hom ▷ (c₀ ≫ d₀') ≫
            (α_ A a₂ (c₀ ≫ d₀')).hom ≫ A ◁ n.hom) ≫ pr.hom ▷ (A ≫ q)) ⊗≫
          p ◁ ε.hom ▷ q ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (u ≫ v) ◁ a₁ ◁ C'.hom ▷ 𝟙 X₂ ⊗≫
          (pr.hom ▷ ((c₀ ≫ d₀) ≫ 𝟙 X₂) ≫ (p ≫ a₂) ◁ ((c₀ ◁ θ.inv) ▷ 𝟙 X₂ ≫ (ρ_ (c₀ ≫ d₀')).hom ≫ (λ_ (c₀ ≫ d₀')).inv ≫
            η.hom ▷ (c₀ ≫ d₀') ≫ (α_ A a₂ (c₀ ≫ d₀')).hom ≫ A ◁ n.hom)) ⊗≫
          p ◁ ε.hom ▷ q ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (u ≫ v) ◁ a₁ ◁ C'.hom ▷ 𝟙 X₂ ⊗≫ pr.hom ▷ ((c₀ ≫ d₀) ≫ 𝟙 X₂) ⊗≫
          p ◁ a₂ ◁ ((c₀ ◁ θ.inv) ▷ 𝟙 X₂ ≫ (ρ_ (c₀ ≫ d₀')).hom ≫ (λ_ (c₀ ≫ d₀')).inv) ⊗≫
          p ◁ a₂ ◁ η.hom ▷ (c₀ ≫ d₀') ⊗≫
          p ◁ ((a₂ ≫ A) ◁ n.hom ≫ ε.hom ▷ q) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (u ≫ v) ◁ a₁ ◁ C'.hom ▷ 𝟙 X₂ ⊗≫ pr.hom ▷ ((c₀ ≫ d₀) ≫ 𝟙 X₂) ⊗≫
          p ◁ a₂ ◁ ((c₀ ◁ θ.inv) ▷ 𝟙 X₂ ≫ (ρ_ (c₀ ≫ d₀')).hom ≫ (λ_ (c₀ ≫ d₀')).inv) ⊗≫
          p ◁ a₂ ◁ η.hom ▷ (c₀ ≫ d₀') ⊗≫
          p ◁ (ε.hom ▷ (a₂ ≫ (c₀ ≫ d₀')) ≫ 𝟙 X₃ ◁ n.hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (u ≫ v) ◁ a₁ ◁ C'.hom ▷ 𝟙 X₂ ⊗≫ pr.hom ▷ ((c₀ ≫ d₀) ≫ 𝟙 X₂) ⊗≫
          p ◁ a₂ ◁ (c₀ ◁ θ.inv) ▷ 𝟙 X₂ ⊗≫
          p ◁ ((a₂ ◁ η.hom ≫ (α_ a₂ A a₂).inv ≫ ε.hom ▷ a₂) ▷ (c₀ ≫ d₀')) ⊗≫ p ◁ n.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hT]
        bicategory
end Heart

section Col6
variable {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : B}

/-- **Column 6, generically.** -/
theorem xcLS1_tz_e7_col₆_generic
    {x : X₀ ⟶ X₂} {a₁ : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {Φ : X₀ ⟶ X₅} {u : X₅ ⟶ X₆} {v : X₆ ⟶ X₀} {p : X₅ ⟶ X₃} {A : X₁ ⟶ X₃} {a₂ : X₃ ⟶ X₁}
    {q : X₃ ⟶ X₂} {c₀ c₁ : X₁ ⟶ X₄} {d₀ d₀' d₁ : X₄ ⟶ X₂} {A' : X₄ ⟶ X₇} {c₂ c₂₀ : X₃ ⟶ X₇} {d₂ d₂₀ : X₇ ⟶ X₂}
    (C : x ≅ a₁ ≫ b) (c : 𝟙 X₀ ≅ Φ ≫ (u ≫ v)) (η : 𝟙 X₁ ≅ A ≫ a₂) (ε : a₂ ≫ A ≅ 𝟙 X₃)
    (hT : a₂ ◁ η.hom ≫ (α_ _ _ _).inv ≫ ε.hom ▷ a₂ = (ρ_ a₂).hom ≫ (λ_ a₂).inv)
    (pr : u ≫ (v ≫ a₁) ≅ p ≫ a₂) (C' : b ≅ c₀ ≫ d₀) (θ : d₀' ≅ d₀) (R₃ : a₁ ≫ (c₀ ≫ d₀) ≅ x)
    (hR : R₃ = whiskerLeftIso a₁ C'.symm ≪≫ C.symm)
    (sf0 : c₂₀ ≫ d₂₀ ≅ q) (S₁ : (c₂₀ ≫ d₂₀) ≫ 𝟙 X₂ ≅ a₂ ≫ (c₀ ≫ d₀'))
    (T₀ : c₀ ≫ A' ≅ A ≫ c₂₀) (E₀ : d₀' ≫ 𝟙 X₂ ≅ A' ≫ d₂₀)
    (hM : squarePaste T₀ E₀ =
      ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso η _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso A (S₁.symm ≪≫ ρ_ _))
    (κ₁ : c₁ ≅ c₀) (κ₂ : c₂ ≅ c₂₀) (κ₃ : d₁ ≅ d₀') (κ₄ : d₂ ≅ d₂₀)
    (T₆ : c₁ ≫ A' ≅ A ≫ c₂) (hT₆ : T₆ = xcLS1_tz_fr κ₁ T₀ κ₂)
    (E₆ : d₁ ≫ 𝟙 X₂ ≅ A' ≫ d₂) (hE₆ : E₆ = xcLS1_tz_fr κ₃ E₀ κ₄)
    (σ : c₂ ≫ d₂ ≅ q) (hσ : σ = whiskerLeftIso c₂ κ₄ ≪≫ whiskerRightIso κ₂ d₂₀ ≪≫ sf0)
    (tf : c₀ ≅ c₁) (htf : tf ≪≫ κ₁ = Iso.refl c₀) (ef : d₀ ≅ d₁) (hef : ef ≪≫ κ₃ = θ.symm) :
    ρ_ x ≪≫ xcLS1_tz_e7_P c x ≪≫
      whiskerLeftIso Φ
        (whiskerLeftIso p (sf0.symm ≪≫ (ρ_ _).symm ≪≫ S₁ ≪≫ whiskerLeftIso a₂ (whiskerLeftIso c₀ θ)) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso pr.symm (c₀ ≫ d₀) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso u (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerLeftIso (u ≫ v) R₃).symm =
      xcLS1_tz_fr C
        (squarePaste
          (xcLS1_tz_e7_P c (a₁ ≫ A) ≪≫
            whiskerLeftIso Φ ((α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _ ≪≫ pr) A ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso p ε ≪≫ ρ_ _))
          (xcLS1_tz_fr C'
            (squarePaste (xcLS1_tz_fr tf T₆ (Iso.refl c₂)) (xcLS1_tz_fr ef E₆ (Iso.refl d₂)))
            σ.symm))
        (Iso.refl (p ≫ q)) := by
  rw [hT₆, hE₆, xcLS1_tz_fr_fr, xcLS1_tz_fr_fr, htf, hef]
  simp only [Iso.refl_trans]
  rw [xcLS1_tz_sP_fr, xcLS1_tz_fr_fr, hσ]
  simp only [xcLS1_tz_wr_refl, Iso.refl_trans, Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]
  rw [hM, xcLS1_tz_e7_sP_P]
  simp only [xcLS1_tz_fr, Iso.refl_symm, xcLS1_tz_wl_refl, Iso.trans_refl, Iso.symm_symm_eq, Iso.trans_assoc]
  rw [xcLS1_tz_e7_P_nat', xcLS1_tz_e7_P_nat']
  congr 1
  rw [← whiskerLeftIso_trans', ← whiskerLeftIso_trans']
  congr 1
  rw [hR]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, whiskerLeftIso_symm_eq, whiskerRightIso_symm_eq, Iso.trans_assoc]
  rw [← whiskerLeftIso_trans' A (S₁.symm ≪≫ ρ_ _) sf0, xcLS1_tz_e7_mateP η ε hT pr C' θ ((S₁.symm ≪≫ ρ_ _) ≪≫ sf0)]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
  bicategory
end Col6
end E7Generic

/-! ### The concrete conjugations by the unit constraints `ιZ`, `ιT`, the frames of column 6, and column 6 itself -/

section Conj
variable {Z T : Obj B} {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {eZ : Z.eval ⟶ Z.eval} {eT : T.eval ⟶ T.eval}
  (ιZ : eZ ≅ 𝟙 Z.eval) (ιT : eT ≅ 𝟙 T.eval)

/-- `(F ⊗ eZ) ⊗ eT ≅ (F ⊗ U_Z) ⊗ U_T`. -/
abbrev xcLS1_tz_e7_κ₁ : (F ⊗ₘ eZ) ⊗ₘ eT ≅ (F ⊗ₘ 𝟙 Z.eval) ⊗ₘ 𝟙 T.eval :=
  (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F) ιZ)) ιT)
/-- `F ⊗ (eZ ⊗ eT) ≅ F ⊗ (U_Z ⊗ U_T)`. -/
abbrev xcLS1_tz_e7_κ₂ : F ⊗ₘ (eZ ⊗ₘ eT) ≅ F ⊗ₘ (𝟙 Z.eval ⊗ₘ 𝟙 T.eval) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl F) ((tensorFun B).map₂Iso (Iso.prod ιZ ιT)))
/-- `ℓ_Z ⊗ eT ≅ ℓ₀ ⊗ U_T` (`ℓ₀ = (U_I ⊗ U_Z) ⊙ L_Z`). -/
abbrev xcLS1_tz_e7_κ₃ : xcLS1_tz_ℓ Z eZ ⊗ₘ eT ≅ xcLS1_tw_ℓ Z.eval ⊗ₘ 𝟙 T.eval :=
  (tensorFun B).map₂Iso (Iso.prod
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) ιZ)) (lunit Z.eval)) ιT)
/-- `(U_I ⊗ (eZ ⊗ eT)) ⊙ L ≅ (U_I ⊗ (U_Z ⊗ U_T)) ⊙ L`. -/
abbrev xcLS1_tz_e7_κ₄ :
    (𝟙 (unitObj B) ⊗ₘ (eZ ⊗ₘ eT)) ≫ lunit (Z.eval ⊗ T.eval) ≅ (𝟙 (unitObj B) ⊗ₘ (𝟙 Z.eval ⊗ₘ 𝟙 T.eval)) ≫ lunit (Z.eval ⊗ T.eval) :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) ((tensorFun B).map₂Iso (Iso.prod ιZ ιT))))
    (lunit (Z.eval ⊗ T.eval))

/-- `𝕋`'s a-letter square at the idle cells is the one at the units, framed by the unit constraints. -/
theorem xcLS1_tz_e7_T₆conj :
    assocNat F eZ eT = xcLS1_tz_fr (xcLS1_tz_e7_κ₁ F ιZ ιT) (assocNat F (𝟙 Z.eval) (𝟙 T.eval)) (xcLS1_tz_e7_κ₂ F ιZ ιT) := by
  have h := assocNat_natural (𝟙 F) ιZ.hom ιT.hom
  ext
  simp only [xcLS1_tz_fr, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [reassoc_of% h, ← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp]
  have e : ((𝟙 F ×ₘ (tensorFun B).map₂ (ιZ.hom ×ₘ ιT.hom)) ≫ (𝟙 F ×ₘ (tensorFun B).map₂ (ιZ.inv ×ₘ ιT.inv))) =
      𝟙 (F ×ₘ (eZ ⊗ₘ eT)) := by
    refine Prod.ext (by simp) ?_
    show (tensorFun B).map₂ (ιZ.hom ×ₘ ιT.hom) ≫ (tensorFun B).map₂ (ιZ.inv ×ₘ ιT.inv) = 𝟙 (eZ ⊗ₘ eT)
    rw [← PrelaxFunctor.map₂_comp, show (ιZ.hom ×ₘ ιT.hom) ≫ (ιZ.inv ×ₘ ιT.inv) = 𝟙 (eZ ×ₘ eT) from Prod.ext (by simp) (by simp),
      PrelaxFunctor.map₂_id]
  rw [e, PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]

/-- `𝔼`'s a-letter square at the idle cells is `ShapeZ8.xcLS1_tz_E₆₀` framed by the unit constraints. -/
theorem xcLS1_tz_e7_E₆conj :
    xcLS1_tz_E₆e eZ eT = xcLS1_tz_fr (xcLS1_tz_e7_κ₃ ιZ ιT) (xcLS1_tz_E₆₀ Z.eval T.eval) (xcLS1_tz_e7_κ₄ ιZ ιT) := by
  have hA := assocNat_natural (𝟙 (𝟙 (unitObj B))) ιZ.hom ιT.hom
  have hE := xcLS1_tz_eraseTensR_nat ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ιZ.hom :
      (𝟙 (unitObj B) ×ₘ eZ : (unitObj B, Z.eval) ⟶ (unitObj B, Z.eval)) ⟶ 𝟙 (unitObj B) ×ₘ 𝟙 Z.eval)) (lunit Z.eval) ιT.hom
  have e : ((𝟙 (𝟙 (unitObj B)) ×ₘ (tensorFun B).map₂ (ιZ.hom ×ₘ ιT.hom)) ≫
      (𝟙 (𝟙 (unitObj B)) ×ₘ (tensorFun B).map₂ (ιZ.inv ×ₘ ιT.inv))) = 𝟙 (𝟙 (unitObj B) ×ₘ (eZ ⊗ₘ eT)) := by
    refine Prod.ext (by simp) ?_
    show (tensorFun B).map₂ (ιZ.hom ×ₘ ιT.hom) ≫ (tensorFun B).map₂ (ιZ.inv ×ₘ ιT.inv) = 𝟙 (eZ ⊗ₘ eT)
    rw [← PrelaxFunctor.map₂_comp, show (ιZ.hom ×ₘ ιT.hom) ≫ (ιZ.inv ×ₘ ιT.inv) = 𝟙 (eZ ×ₘ eT) from Prod.ext (by simp) (by simp),
      PrelaxFunctor.map₂_id]
  ext
  simp only [xcLS1_tz_E₆e, xcLS1_tz_E₆₀, xcLS1_tz_fr, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, whiskerRightIso_inv,
    Category.assoc]
  rw [rightUnitor_naturality_assoc, reassoc_of% hE, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, hA, comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp,
    ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, e, PrelaxFunctor.map₂_id, id_whiskerRight, whiskerLeft_id, Category.comp_id]

/-- The sink form at the idle cells is the one at the units behind the unit constraints (`ShapeZ5.xcLS1_tz_SinkBr_conj`). -/
theorem xcLS1_tz_e7_σconj :
    xcLS1_tSinkBr F (eZ ⊗ₘ eT) (xcLS1_tιTens ιZ ιT) =
      whiskerLeftIso _ (xcLS1_tz_e7_κ₄ ιZ ιT) ≪≫ whiskerRightIso (xcLS1_tz_e7_κ₂ F ιZ ιT) _ ≪≫ xcLS1_tw_sf0 Z.eval T.eval F := by
  rw [show xcLS1_tιTens ιZ ιT = (tensorFun B).map₂Iso (Iso.prod ιZ ιT) ≪≫ (tensorFun B).mapId (Z.eval, T.eval) from rfl,
    xcLS1_tz_SinkBr_conj, ← Iso.trans_assoc, xcLS1_tz_wr_wl_swap, Iso.trans_assoc]
  rfl

/-- The `𝕋`-frame of the junction against `κ₁`: the unit constraints cancel. -/
theorem xcLS1_tz_e7_tf :
    xcLS1_tz_tf₆ F ιZ ιT ≪≫ xcLS1_tz_e7_κ₁ F ιZ ιT = Iso.refl _ := by
  ext
  show ((tensorFun B).map₂ ((xcLS1_tz_κZ F ιZ).inv ×ₘ 𝟙 (𝟙 T.eval)) ≫ (tensorFun B).map₂ (𝟙 (F ⊗ₘ eZ) ×ₘ ιT.inv)) ≫
      (tensorFun B).map₂ ((xcLS1_tz_κZ F ιZ).hom ×ₘ ιT.hom) = 𝟙 ((F ⊗ₘ 𝟙 Z.eval) ⊗ₘ 𝟙 T.eval)
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp,
    show (((xcLS1_tz_κZ F ιZ).inv ×ₘ 𝟙 (𝟙 T.eval)) ≫ (𝟙 (F ⊗ₘ eZ) ×ₘ ιT.inv)) ≫ ((xcLS1_tz_κZ F ιZ).hom ×ₘ ιT.hom) =
      𝟙 ((F ⊗ₘ 𝟙 Z.eval) ×ₘ 𝟙 T.eval) from Prod.ext (by
        show ((xcLS1_tz_κZ F ιZ).inv ≫ 𝟙 (F ⊗ₘ eZ)) ≫ (xcLS1_tz_κZ F ιZ).hom = 𝟙 (F ⊗ₘ 𝟙 Z.eval)
        rw [Category.comp_id, Iso.inv_hom_id]) (by simp),
    PrelaxFunctor.map₂_id]

/-- The `𝔼`-frame of the junction against `κ₃`: the conversion `ℓ₀ ≅ L_Z` on the strand, backwards. -/
theorem xcLS1_tz_e7_ef :
    xcLS1_tz_ef₆ ιZ ιT ≪≫ xcLS1_tz_e7_κ₃ ιZ ιT = (trIso (xcLS1_tw_ℓIso Z.eval) T.eval).symm := by
  ext
  show ((tensorFun B).map₂ ((xcLS1_tz_ℓIso Z ιZ).inv ×ₘ 𝟙 (𝟙 T.eval)) ≫ (tensorFun B).map₂ (𝟙 (xcLS1_tz_ℓ Z eZ) ×ₘ ιT.inv)) ≫
      (tensorFun B).map₂ ((((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) ιZ)).hom ▷ lunit Z.eval) ×ₘ ιT.hom) =
      (tensorFun B).map₂ (a := (unitObj B ⊗ Z.eval, T.eval)) (b := (Z.eval, T.eval)) ((xcLS1_tw_ℓIso Z.eval).inv ×ₘ 𝟙 (𝟙 T.eval))
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  refine Prod.ext ?_ ?_
  · show ((xcLS1_tz_ℓIso Z ιZ).inv ≫ 𝟙 (xcLS1_tz_ℓ Z eZ)) ≫ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) ιZ)).hom ▷ lunit Z.eval =
        (xcLS1_tw_ℓIso Z.eval).inv
    simp only [xcLS1_tz_ℓIso, xcLS1_tw_ℓIso, Iso.trans_inv, whiskerRightIso_inv, Category.comp_id, Category.assoc, comp_whiskerRight,
      inv_hom_whiskerRight]
  · show (𝟙 (𝟙 T.eval) ≫ ιT.inv) ≫ ιT.hom = 𝟙 (𝟙 T.eval)
    simp

/-- The tensorator `tensorRightComp₃` is the junction frames `hC'₆`, `hC₆` backwards. -/
theorem xcLS1_tz_e7_R₃ :
    tensorRightComp₃ (assocInv y₁ y₂ Z.eval) (F ⊗ₘ 𝟙 Z.eval) (lunit Z.eval) T.eval =
      whiskerLeftIso _ (xcLS1_tz_hC'₆ F (T := T)).symm ≪≫ (xcLS1_tz_hC₆ F (T := T)).symm := by
  rw [tensorRightComp₃, ← Iso.symm_symm_eq (tensorRightComp (F ⊗ₘ 𝟙 Z.eval) (lunit Z.eval) T.eval),
    ← Iso.symm_symm_eq (tensorRightComp (assocInv y₁ y₂ Z.eval) ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) T.eval),
    ← homComp_hole_rest, ← homComp_hole_rest]

/-- **Column 6 of the last end**: `sinkRegroup F Z T`, inverted, under `Φ ◁ −` behind the unit `Φ ⊙ Φ•`, with the bottom `𝟙`, is `COL₆a`
(`ShapeW1.xcLS1_tw_sinkRegroup_eq`, `xcLS1_tw_core_eq` backwards, then the generic column lemma with `ShapeZ8.xcLS1_tz_mate₀`, the right
triangle of `a ⊣ a•` and the conjugations by the unit constraints). -/
theorem xcLS1_tz_e7_col₆ :
    ρ_ (sinkAtF F Z.eval ⊗ₘ 𝟙 T.eval) ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (sinkNestCounitF y₁ y₂ Z.eval T.eval).symm _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (sinkNestF y₁ y₂ Z.eval T.eval) (sinkRegroup F Z.eval T.eval).symm =
      xcLS1_tz_COL₆a F ιZ ιT := by
  rw [xcLS1_tw_sinkRegroup_eq, ← xcLS1_tw_core_eq]
  have h := xcLS1_tz_e7_col₆_generic (xcLS1_tz_hC₆ F (T := T)) (sinkNestCounitF y₁ y₂ Z.eval T.eval).symm
    (assocUnit (y₁ ⊗ y₂) Z.eval T.eval) (assocCounit (y₁ ⊗ y₂) Z.eval T.eval) (assoc_right_triangle _ _ _)
    (pentRev y₁ y₂ Z.eval T.eval) (xcLS1_tz_hC'₆ F (T := T)) (trIso (xcLS1_tw_ℓIso Z.eval) T.eval)
    (tensorRightComp₃ (assocInv y₁ y₂ Z.eval) (F ⊗ₘ 𝟙 Z.eval) (lunit Z.eval) T.eval) (xcLS1_tz_e7_R₃ F)
    (xcLS1_tw_sf0 Z.eval T.eval F) (xcLS1_tz_S₁ F Z.eval T.eval) (assocNat F (𝟙 Z.eval) (𝟙 T.eval)) (xcLS1_tz_E₆₀ Z.eval T.eval)
    (xcLS1_tz_mate₀ F Z.eval T.eval) (xcLS1_tz_e7_κ₁ F ιZ ιT) (xcLS1_tz_e7_κ₂ F ιZ ιT) (xcLS1_tz_e7_κ₃ ιZ ιT) (xcLS1_tz_e7_κ₄ ιZ ιT)
    (assocNat F eZ eT) (xcLS1_tz_e7_T₆conj F ιZ ιT) (xcLS1_tz_E₆e eZ eT) (xcLS1_tz_e7_E₆conj ιZ ιT)
    (xcLS1_tSinkBr F (eZ ⊗ₘ eT) (xcLS1_tιTens ιZ ιT)) (xcLS1_tz_e7_σconj F ιZ ιT)
    (xcLS1_tz_tf₆ F ιZ ιT) (xcLS1_tz_e7_tf F ιZ ιT) (xcLS1_tz_ef₆ ιZ ιT) (xcLS1_tz_e7_ef ιZ ιT)
  simpa only [xcLS1_tz_e7_P, Iso.trans_assoc] using h
end Conj

end E7Helpers

section E7
variable {Z T Zn' : Obj B} (E' : Z.eval ⊗ T.eval ⟶ Zn'.eval) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)
  {eZ : Z.eval ⟶ Z.eval} {eT : T.eval ⟶ T.eval} {en' : Zn'.eval ⟶ Zn'.eval}
  (ιZ : eZ ≅ 𝟙 Z.eval) (ιT : eT ≅ 𝟙 T.eval) (ιn' : en' ≅ 𝟙 Zn'.eval)

/-- **The last end of the Z brick in three-row form**: the inner cell of `sinkAcrossZ7F` is the pasting of column 6 (the a-letter) and
column 7 (the hole-free letter `E'`) along the letters, the left unitor of `E'` in front and G4's regrouping of `Φ ⊙ (U ⊗ (U ⊗ E'))` behind. -/
theorem xcLS1_tz_Z7inner_eq :
    xcLS1_tz_Z7inner E' F =
      whiskerLeftIso (sinkAtF F Z.eval ⊗ₘ 𝟙 T.eval) (λ_ E').symm ≪≫
        compNat (xcLS1_tz_COL₆a F ιZ ιT) (xcLS1_tz_COL₇ E' F ιZ ιT ιn') ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (assoc y₁ (y₂ ⊗ Z.eval) T.eval)
          (tensorLeftComp y₁ (assoc y₂ Z.eval T.eval) (𝟙 y₂ ⊗ₘ E'))) (sinkAtF F Zn'.eval) := by
  refine (xcLS1_tz_e7_assemble' (sinkNestCounitF y₁ y₂ Z.eval T.eval).symm (sinkRegroup F Z.eval T.eval).symm
    (sinkBottomPast F E').symm _).trans ?_
  rw [xcLS1_tz_col₇ E' F ιZ ιT ιn', xcLS1_tz_e7_col₆ F ιZ ιT]

end E7

end

end TwoDualizableData

end Cattrace
