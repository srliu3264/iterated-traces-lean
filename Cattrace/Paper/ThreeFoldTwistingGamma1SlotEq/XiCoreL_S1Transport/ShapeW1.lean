import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Shapes_stmt
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxAcrossCross

/-! # `XiCoreL_S1Transport.ShapeW1`: the W shape (piece A), part 1 — the block template, the middle, the first end's core

G1 worker (W taker), 2026-10-27. Prefix `xcLS1_tw_`. No `sorry`. Proves pieces of `Shapes_stmt.xcLS1_t_W_sq` (the W-bundle sink brick
`sinkAcrossWg F Z₁ Z₂ W T` against the transport-and-erase square of the W template).

* The block template `xcLS1_tw_m` (the bundle as the hole) and its transport along `sinkAtF F W = a• ⊙ ((F ⊗ U_W) ⊙ L_W)`: the brick's three
  middle squares with the `a•`-square of `sinkAcrossB1g` are `Word.transport (sinkAtF F W)` of the template (`rfl`), split by
  `Word.transport_comp` into the `a•`-transport (bookkeeping), the `(F ⊗ U_W)`-transport (= 𝕋's block squares, `rfl` through `Word.subst`)
  and the `L_W`-transport (= 𝔼's block squares up to `(U_I ⊗ U_W) ⊙ L_W ≅ L_W`, `Word.transport_natural`).
* The first end: the 2-unitor erase square of `a•(u,W,T)` (𝔼's `E₁`) is `leftTwoUnitorAssocInv` backwards up to the idle unit constraints
  (`assocInvNat_id_id_id`, the tensorator at an identity), and `sinkRegroup F W T` is `a•_{y₁,y₂,W T} ◁ (sink form ≫ squarePaste T₁ E₁ ≫ ℓ ≅ L_W)`
  followed by the pentagon `pentRev` and the tensorator `tensorRightComp₃`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

/-! ### The block template and the middle of the brick -/

/-- A strand as an Option-B atom. -/
abbrev xcLS1_tw_z (Z : B) : Obj (Option B) := Obj.atom (some Z)

/-- The hole (the pair). -/
abbrev xcLS1_tw_u : Obj (Option B) := Obj.atom (none : Option B)

/-- The block `(u ⊗ W)`. -/
abbrev xcLS1_tw_σ (W : B) : Obj (Option B) := xcLS1_tw_u.tensor (xcLS1_tw_z W)

section Words
variable (Z₁ Z₂ T : B)

/-- The block template, the bundle as the hole `h`: `a•(Z₁,Z₂,(h T)) ; a•((Z₁Z₂),h,T) ; b((Z₁Z₂),h) ▷ T ; a(h,(Z₁Z₂),T)`. -/
abbrev xcLS1_tw_m :=
  Word.comp (Word.comp (Word.comp (Word.assocInv (xcLS1_tw_z Z₁) (xcLS1_tw_z Z₂) (xcLS1_tw_u.tensor (xcLS1_tw_z T)))
    (Word.assocInv ((xcLS1_tw_z Z₁).tensor (xcLS1_tw_z Z₂)) xcLS1_tw_u (xcLS1_tw_z T)))
    (Word.whiskerR (Word.braid ((xcLS1_tw_z Z₁).tensor (xcLS1_tw_z Z₂)) xcLS1_tw_u) (xcLS1_tw_z T)))
    (Word.assoc xcLS1_tw_u ((xcLS1_tw_z Z₁).tensor (xcLS1_tw_z Z₂)) (xcLS1_tw_z T))

/-- The source of the block template, `Z₁ ⊗ (Z₂ ⊗ (h ⊗ T))`. -/
abbrev xcLS1_tw_ms : Obj (Option B) := (xcLS1_tw_z Z₁).tensor ((xcLS1_tw_z Z₂).tensor (xcLS1_tw_u.tensor (xcLS1_tw_z T)))

/-- The target of the block template, `h ⊗ ((Z₁ ⊗ Z₂) ⊗ T)`. -/
abbrev xcLS1_tw_mt : Obj (Option B) := xcLS1_tw_u.tensor (((xcLS1_tw_z Z₁).tensor (xcLS1_tw_z Z₂)).tensor (xcLS1_tw_z T))

variable (W : B)

theorem xcLS1_tw_mσ_proper : ((xcLS1_tw_m Z₁ Z₂ T).subst (xcLS1_tw_σ W)).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_tw_mσ_holes : ((xcLS1_tw_m Z₁ Z₂ T).subst (xcLS1_tw_σ W)).src.holes ≤ 1 := Obj.holes_le_one _ rfl

end Words

section Middle
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W T : B)

/-- The block's unit removal `ℓ = (U_I ⊗ U_W) ⊙ L_W`. -/
abbrev xcLS1_tw_ℓ : unitObj B ⊗ W ⟶ W := (𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W

/-- `ℓ ≅ L_W` (the unit constraint of `⊗` and the left unitor of `B`). -/
abbrev xcLS1_tw_ℓIso : xcLS1_tw_ℓ W ≅ lunit W :=
  whiskerRightIso ((tensorFun B).mapId (unitObj B, W)) (lunit W) ≪≫ λ_ (lunit W)

/-- The middle three squares of the brick and the `a•`-square of its first end cell are the transport of the block template
along the sink `sinkAtF F W`. -/
theorem xcLS1_tw_mid_eq_transport :
    compNat (compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (sinkAtF F W ⊗ₘ 𝟙 T))
        (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (sinkAtF F W) (𝟙 T)))
      (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (sinkAtF F W)) (𝟙 T))) (assocNat (sinkAtF F W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T)) =
    Word.transport (sinkAtF F W) (xcLS1_tw_m Z₁ Z₂ T) := rfl

/-- The transport of the block template along `F ⊗ U_W` is the hole-word's transport of the block letters (𝕋's `T₂ … T₅`). -/
theorem xcLS1_tw_transport_block :
    Word.transport (F ⊗ₘ 𝟙 W) (xcLS1_tw_m Z₁ Z₂ T) =
      compNat (compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T)) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W) (𝟙 T)))
        (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W)) (𝟙 T))) (assocNat (F ⊗ₘ 𝟙 W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T)) := rfl

/-- The transport of the block template along `ℓ` is the hole-word's unit removal of the block letters (𝔼's `E₂ … E₅`). -/
theorem xcLS1_tw_transport_ℓ :
    Word.transport (xcLS1_tw_ℓ W) (xcLS1_tw_m Z₁ Z₂ T) =
      compNat (compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (xcLS1_tw_ℓ W ⊗ₘ 𝟙 T)) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (xcLS1_tw_ℓ W) (𝟙 T)))
        (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (xcLS1_tw_ℓ W)) (𝟙 T))) (assocNat (xcLS1_tw_ℓ W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T)) := rfl

/-- The transport along `L_W` is the transport along `ℓ` conjugated by `ℓ ≅ L_W` on the strands (`Word.transport_natural`). -/
theorem xcLS1_tw_transport_lunit :
    Word.transport (lunit W) (xcLS1_tw_m Z₁ Z₂ T) =
      whiskerRightIso (Obj.homMapIso (xcLS1_tw_ℓIso W) (xcLS1_tw_ms Z₁ Z₂ T)).symm _ ≪≫
        Word.transport (xcLS1_tw_ℓ W) (xcLS1_tw_m Z₁ Z₂ T) ≪≫
        whiskerLeftIso _ (Obj.homMapIso (xcLS1_tw_ℓIso W) (xcLS1_tw_mt Z₁ Z₂ T)) := by
  have h : (Obj.homMapIso (xcLS1_tw_ℓIso W) (xcLS1_tw_ms Z₁ Z₂ T)).hom ▷ _ ≫ (Word.transport (lunit W) (xcLS1_tw_m Z₁ Z₂ T)).hom =
      (Word.transport (xcLS1_tw_ℓ W) (xcLS1_tw_m Z₁ Z₂ T)).hom ≫ _ ◁ (Obj.homMapIso (xcLS1_tw_ℓIso W) (xcLS1_tw_mt Z₁ Z₂ T)).hom :=
    Word.transport_natural (xcLS1_tw_ℓIso W).hom (xcLS1_tw_m Z₁ Z₂ T)
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← cancel_epi ((Obj.homMapIso (xcLS1_tw_ℓIso W) (xcLS1_tw_ms Z₁ Z₂ T)).hom ▷ (Word.fill W (xcLS1_tw_m Z₁ Z₂ T)).eval), h,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- **The middle of the brick**: the transport along the sink `a• ⊙ ((F ⊗ U_W) ⊙ L_W)` is the pasting of the `a•`-transport, the transport
along `F ⊗ U_W` and the transport along `L_W`, through the composition constraints `Obj.homComp` (`Word.transport_comp` twice). -/
theorem xcLS1_tw_mid :
    Word.transport (sinkAtF F W) (xcLS1_tw_m Z₁ Z₂ T) =
      whiskerRightIso (Obj.homComp (assocInv y₁ y₂ W) ((F ⊗ₘ 𝟙 W) ≫ lunit W) (xcLS1_tw_ms Z₁ Z₂ T)) _ ≪≫
        squarePaste (Word.transport (assocInv y₁ y₂ W) (xcLS1_tw_m Z₁ Z₂ T))
          (whiskerRightIso (Obj.homComp (F ⊗ₘ 𝟙 W) (lunit W) (xcLS1_tw_ms Z₁ Z₂ T)) _ ≪≫
            squarePaste (Word.transport (F ⊗ₘ 𝟙 W) (xcLS1_tw_m Z₁ Z₂ T)) (Word.transport (lunit W) (xcLS1_tw_m Z₁ Z₂ T)) ≪≫
            whiskerLeftIso _ (Obj.homComp (F ⊗ₘ 𝟙 W) (lunit W) (xcLS1_tw_mt Z₁ Z₂ T)).symm) ≪≫
        whiskerLeftIso _ (Obj.homComp (assocInv y₁ y₂ W) ((F ⊗ₘ 𝟙 W) ≫ lunit W) (xcLS1_tw_mt Z₁ Z₂ T)).symm := by
  show Word.transport (assocInv y₁ y₂ W ≫ ((F ⊗ₘ 𝟙 W) ≫ lunit W)) (xcLS1_tw_m Z₁ Z₂ T) = _
  rw [Word.transport_comp, Word.transport_comp]

end Middle

/-! ### The first end: the 2-unitor erase square and `sinkRegroup` -/

section FirstEnd
variable (W T : B)

/-- The idle unit `U_I ⊗ (U_W ⊗ U_T) ≅ U_{I ⊗ (W ⊗ T)}`. -/
def xcLS1_tw_c₁ : 𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T) ≅ 𝟙 (unitObj B ⊗ (W ⊗ T)) :=
  tlWhisk (unitObj B) ((tensorFun B).mapId (W, T)) ≪≫ (tensorFun B).mapId (unitObj B, W ⊗ T)

/-- The idle unit `(U_I ⊗ U_W) ⊗ U_T ≅ U_{(I ⊗ W) ⊗ T}`. -/
def xcLS1_tw_c₂ : (𝟙 (unitObj B) ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T ≅ 𝟙 ((unitObj B ⊗ W) ⊗ T) :=
  tensorIdLeft (unitObj B) W (𝟙 T) ≪≫ (tensorFun B).mapId (unitObj B ⊗ W, T)

theorem xcLS1_tw_trIso_symm {X Y : B} {f g : X ⟶ Y} (h : f ≅ g) (Q : B) : (trIso h Q).symm = trIso h.symm Q := by
  ext; simp [trIso]

/-- The idle `(U_I ⊗ U_W) ⊗ U_T` created in front of `L_W ⊗ U_T` and merged by the tensorator is the conversion `ℓ ≅ L_W` on the strands. -/
theorem xcLS1_tw_c₂_eraseTensR :
    (xcLS1_tw_c₂ W T).inv ▷ (lunit W ⊗ₘ 𝟙 T) ≫ (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) (𝟙 T)).inv =
      (λ_ (lunit W ⊗ₘ 𝟙 T)).hom ≫ (trIso (xcLS1_tw_ℓIso W).symm T).hom := by
  simp only [xcLS1_tw_c₂, tensorIdLeft, Word.eraseTensR, trIso, xcLS1_tw_ℓIso, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerRightIso_inv, Category.assoc, comp_whiskerRight]
  rw [Pseudofunctor.whiskerRight_mapId_inv_assoc]
  have e : (tensorFun B).mapComp (𝟙 ((unitObj B ⊗ W, T) : B × B)) (lunit W ×ₘ 𝟙 T) =
      (tensorFun B).mapComp (𝟙 (unitObj B ⊗ W) ×ₘ 𝟙 T) (lunit W ×ₘ 𝟙 T) := rfl
  have hn : ((tensorFun B).mapComp (𝟙 (unitObj B ⊗ W) ×ₘ 𝟙 T) (lunit W ×ₘ 𝟙 T)).hom ≫
      (tensorFun B).map₂ (((tensorFun B).mapId (unitObj B, W)).inv ×ₘ 𝟙 (𝟙 T)) ▷ (lunit W ⊗ₘ 𝟙 T) ≫
      ((tensorFun B).mapComp ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ×ₘ 𝟙 T) (lunit W ×ₘ 𝟙 T)).inv =
      (tensorFun B).map₂ ((((tensorFun B).mapId (unitObj B, W)).inv ×ₘ 𝟙 (𝟙 T)) ▷ (lunit W ×ₘ 𝟙 T)) := by
    rw [Pseudofunctor.map₂_whisker_right]
  rw [e, reassoc_of% hn, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 2
  refine Prod.ext ?_ ?_
  · simp
  · show (λ_ (𝟙 T)).inv ≫ 𝟙 (𝟙 T) ▷ 𝟙 T ≫ (ρ_ (𝟙 T)).hom = 𝟙 (𝟙 T)
    rw [id_whiskerRight, Category.id_comp, ← unitors_equal, Iso.inv_hom_id]

/-- The erase square of `a•(u,W,T)` at the idle `U_T` (𝔼's `E₁` core, `Word.assocInvENat true false false`). -/
abbrev xcLS1_tw_E₁core :=
  ρ_ ((𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T)) ≫ lunit (W ⊗ T)) ≪≫ whiskerLeftIso _ (Word.eraseTriL W T) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocInvNat (𝟙 (unitObj B)) (𝟙 W) (𝟙 T)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) (𝟙 T)).symm

/-- The conversion `(ε₀ ⊙ U) ≅ L_{W⊗T}` of the unit-filled sink side. -/
def xcLS1_tw_κ : ((𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T)) ≫ lunit (W ⊗ T)) ≫ 𝟙 (W ⊗ T) ≅ lunit (W ⊗ T) :=
  ρ_ _ ≪≫ whiskerRightIso (xcLS1_tw_c₁ W T) _ ≪≫ λ_ _

/-- **The 2-unitor erase square is `leftTwoUnitorAssocInv` backwards**, up to the idle unit constraints in front and `ℓ ≅ L_W` behind. -/
theorem xcLS1_tw_E₁core_eq :
    xcLS1_tw_E₁core W T =
      xcLS1_tw_κ W T ≪≫ (leftTwoUnitorAssocInv W T).symm ≪≫ whiskerLeftIso _ (trIso (xcLS1_tw_ℓIso W).symm T) := by
  have hA := xcLS1_tw_c₂_eraseTensR W T
  have hK : (𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T)) ◁ (Word.eraseTriL W T).hom ≫ (α_ _ _ _).inv ≫
      ((xcLS1_tw_c₁ W T).hom ▷ assocInv (unitObj B) W T) ▷ (lunit W ⊗ₘ 𝟙 T) ≫
        (λ_ (assocInv (unitObj B) W T)).hom ▷ (lunit W ⊗ₘ 𝟙 T) =
      (xcLS1_tw_c₁ W T).hom ▷ lunit (W ⊗ T) ≫ (λ_ (lunit (W ⊗ T))).hom ≫ (Word.eraseTriL W T).hom := by
    rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
    simp only [leftUnitor_whiskerRight, Iso.inv_hom_id_assoc]
    rw [leftUnitor_naturality]
  ext
  simp only [xcLS1_tw_E₁core, xcLS1_tw_κ, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [assocInvNat_id_id_id, unitSwapIso_hom,
    show tlWhisk (unitObj B) ((tensorFun B).mapId (W, T)) ≪≫ (tensorFun B).mapId (unitObj B, W ⊗ T) = xcLS1_tw_c₁ W T from rfl,
    show tensorIdLeft (unitObj B) W (𝟙 T) ≪≫ (tensorFun B).mapId (unitObj B ⊗ W, T) = xcLS1_tw_c₂ W T from rfl]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% hK]
  have hT : (ρ_ (assocInv (unitObj B) W T)).inv ▷ (lunit W ⊗ₘ 𝟙 T) ≫
      (assocInv (unitObj B) W T ◁ (xcLS1_tw_c₂ W T).inv) ▷ (lunit W ⊗ₘ 𝟙 T) ≫ (α_ _ _ _).hom ≫
      assocInv (unitObj B) W T ◁ (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) (𝟙 T)).inv =
      assocInv (unitObj B) W T ◁ (trIso (xcLS1_tw_ℓIso W).symm T).hom := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, hA, triangle_assoc_comp_right_inv_assoc, ← whiskerLeft_comp,
      Iso.inv_hom_id_assoc]
  rw [hT]
  have hE : (Word.eraseTriL W T).hom = (leftTwoUnitorAssocInv W T).inv := by
    rw [← Iso.symm_hom]; congr 1; ext; simp [Word.eraseTriL, leftTwoUnitorAssocInv]
  rw [hE]

variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)

/-- The sink form at station 0 under no strands, `(F ⊗ (U_W ⊗ U_T)) ⊙ ((U_I ⊗ (U_W ⊗ U_T)) ⊙ L) ≅ (F ⊗ U_{W⊗T}) ⊙ L`. -/
def xcLS1_tw_sf0 := xcLS1_tSinkBr F (𝟙 W ⊗ₘ 𝟙 T) ((tensorFun B).mapId (W, T))

/-- The front conversion collapses to `tensorIdRight⁻¹ ▷ L` (three whisker exchanges, the unit constraints cancel). -/
theorem xcLS1_tw_front :
    (xcLS1_tw_sf0 W T F).inv ≫ (ρ_ _).inv ≫ (α_ _ _ _).hom ≫ (F ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T)) ◁ (xcLS1_tw_κ W T).hom =
      (tensorIdRight F W T).inv ▷ lunit (W ⊗ T) := by
  simp only [xcLS1_tw_sf0, xcLS1_tSinkBr, xcLS1_tw_κ, xcLS1_tw_c₁, tensorIdRight, tlWhisk, Iso.trans_hom, Iso.trans_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  slice_lhs 6 7 => rw [← rightUnitor_comp]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- The core of `sinkRegroup F W T` as G4 writes it: `L_{W⊗T}` opened by `leftTwoUnitorAssocInv`, the unit `U_{W⊗T} ≅ U_W ⊗ U_T`, and the
naturality square of `a•` at `(F, U_W, U_T)`. -/
abbrev xcLS1_tw_core :
    (F ⊗ₘ 𝟙 (W ⊗ T)) ≫ lunit (W ⊗ T) ≅ assocInv (y₁ ⊗ y₂) W T ≫ (((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) ≫ (lunit W ⊗ₘ 𝟙 T)) :=
  whiskerLeftIso _ (leftTwoUnitorAssocInv W T).symm ≪≫ whiskerRightIso (tensorIdRight F W T).symm _ ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocInvNat F (𝟙 W) (𝟙 T)) _ ≪≫ α_ _ _ _

/-- **The core of `sinkRegroup` is the transport-and-erase square of `a•(u,W,T)`** between the sink form and `ℓ ≅ L_W`. -/
theorem xcLS1_tw_core_eq :
    (xcLS1_tw_sf0 W T F).symm ≪≫ (ρ_ _).symm ≪≫ squarePaste (assocInvNat F (𝟙 W) (𝟙 T)) (xcLS1_tw_E₁core W T) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (trIso (xcLS1_tw_ℓIso W) T)) =
      xcLS1_tw_core W T F := by
  rw [xcLS1_tw_E₁core_eq, ← xcLS1_tw_trIso_symm, ← Iso.trans_assoc (xcLS1_tw_κ W T) (leftTwoUnitorAssocInv W T).symm,
    squarePaste_whiskerLeft_second]
  ext
  simp only [squarePaste_hom, xcLS1_tw_core, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  rw [reassoc_of% (xcLS1_tw_front W T F), ← whisker_exchange_assoc, xcLS1_t_wlwl_inv_hom, Category.comp_id]

/-- **`sinkRegroup F W T`** is its core under `a•_{y₁,y₂,W T}`, followed by the pentagon `pentRev` and the tensorator `tensorRightComp₃`. -/
theorem xcLS1_tw_sinkRegroup_eq :
    sinkRegroup F W T =
      whiskerLeftIso (assocInv y₁ y₂ (W ⊗ T)) (xcLS1_tw_core W T F) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (pentRev y₁ y₂ W T).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerLeftIso _ (tensorRightComp₃ (assocInv y₁ y₂ W) (F ⊗ₘ 𝟙 W) (lunit W) T) := by
  ext
  simp only [sinkRegroup, bicategoricalIsoComp, xcLS1_tw_core, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
    Iso.refl_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id, id_whiskerRight, whiskerLeft_id]

end FirstEnd

end

end TwoDualizableData

end Cattrace
