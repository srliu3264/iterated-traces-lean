import Cattrace.Bicategory.Monoidal.SlotGenericCells
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words

/-!
# Slot-generic cells for a single-strand box: the bricks of the slot family `σ_Z` of `γ₂` as natural isos

DAG node `lem_slot_family_gamma2_natural` (G4): the slot of `gamma2Slot d M N P Z` (`Cattrace.Paper.ThreeFoldTwistingGamma2Slot`)
is a BOX `Z : A ⟶ A` on one strand (`Z ⊗ₘ 𝟙 R` under the strands above it, `𝟙 W ⊗ₘ Z` in `C5`), not the two-strand block
`a• ⊙ (Z ⊗ U_R) ⊙ a` of the pentagon (`slotBlockF`). This module adds to the toolkit of
`Cattrace.Bicategory.Monoidal.SlotGenericCells` (`NAT_INTERFACE.md`) the natural isos of the bricks that touch the box in the
generated steps of `gamma2Slot`, each generic in the functor `G` of the slot that occupies the box's place (so that the same
constructor serves `G = 𝟭 _`, a nested `𝟭 ⋙ tensorRF …`, or the pentagon's `slotBlockF`), with the component at `Z` the
brick by definition (`NatIso.ofComponents`):

* `blockInterchangeNatL G g` — `blockInterchange (G Z) g` (the box past an event above it; stages (1') step 2, (2') steps 7, 10);
* `blockInterchangeNatR f G` — `blockInterchange f (G Z)` (an event below past the box; stage (2') step 9);
* `sinkBottomPastNat F G` — `sinkBottomPast F (G Z)` (a bottom sink past the box; stage (2') step 8), with the raw lemma
  `sinkBottomPast_natural_right` (the mirror of `srcBottomPast_natural_right`);
* `runitNatBoxNat G` — `runitNat (G Z)`, and `runitSinkBoxNat G F` — the whole composite brick `α_ ≪≫ (𝟙 ⊗ F) ◁ (runitNat Z)⁻¹ ≪≫
  α_⁻¹ ≪≫ blockInterchange Z F ▷ R ≪≫ α_` of the top box past the top pair `(𝟙 a ⊗ₘ F) ≫ R_a` (stage (2') step 7): one natural
  iso, since its first `α_` splits a constant factor and `constF (u ≫ v)` is not definitionally `compPairF (constF u) (constF v)`;
  `runitInvSrcBoxNat G F` — its source mirror `α_⁻¹ ≪≫ runitInvNaturality Z ▷ _ ≪≫ α_ ≪≫ R• ◁ (blockInterchange Z F)⁻¹ ≪≫ α_⁻¹`,
  the box past `R• ≫ (𝟙 ⊗ F)` (the right family `σ'_Z`, stage (2') step 1);
* `tensorRIsoNat G e` — `(tensorFun B).map₂Iso (Iso.prod (Iso.refl (G Z)) e)` (the unit constraints beside the box when it
  crosses; stage (3') steps 6, 7), and `tlWhiskNat W h` — `tlWhisk W (h.app Z)` for a natural iso `h`;
* `Word.transport_natural` — the transport of the box through a crossing word (`Word.transport Z w`, the bookkeeping cells
  `gamma2SlotJAux2`, `gamma2SlotJAux3`) is natural in the box: by induction on the word, each letter's cell being natural
  in the 1-cell on the hole (the unitors, `StrongTrans.naturality_naturality` for `a`, `a•`, `braidNat_natural` for `b`,
  the naturality of `mapComp` and `map₂` of `⊗` for the whiskerings). `Obj.homMap α s` is the 2-cell `α` placed on the hole of
  the tensor word `s`, identities on the other strands (`Obj.hom f s` on 2-cells).

Conventions as in `SlotGenericCells`: `B` a bicategory, `{X Y : B}` the slot type implicit; the trees of the words are
`constF`, `compPairF`, `tensorLF`, `tensorRF`, `𝟭` (`NAT_INTERFACE.md` §1: a box `Z ⊗ₘ 𝟙 R` is `𝟭 _ ⋙ tensorRF (𝟙 R) _ _`, a
bare top box `𝟙 W ⊗ₘ Z` is `𝟭 _ ⋙ tensorLF (𝟙 W) _ _`).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section BoxBricks
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {X Y : B}

/-- `blockInterchange (G Z) g`, natural in the box `G Z : a ⟶ a'` (the first argument): from
`(𝟙 a ⊗ₘ g) ≫ (G Z ⊗ₘ 𝟙 b')` to `(G Z ⊗ₘ 𝟙 b) ≫ (𝟙 a' ⊗ₘ g)` (`blockInterchange_natural_left`). -/
def blockInterchangeNatL {a a' : B} (G : (X ⟶ Y) ⥤ (a ⟶ a')) {b b' : B} (g : b ⟶ b') :
    compPairF (constF X Y (𝟙 a ⊗ₘ g)) (G ⋙ tensorRF (𝟙 b') a a') ≅
      compPairF (G ⋙ tensorRF (𝟙 b) a a') (constF X Y (𝟙 a' ⊗ₘ g)) :=
  NatIso.ofComponents (fun Z => blockInterchange (G.obj Z) g) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map, id_whiskerRight, whiskerLeft_id,
      Category.id_comp, Category.comp_id]
    exact blockInterchange_natural_left (G.map π) g)

/-- `blockInterchange f (G Z)`, natural in the box `G Z : b ⟶ b'` (the second argument): from
`(𝟙 a ⊗ₘ G Z) ≫ (f ⊗ₘ 𝟙 b')` to `(f ⊗ₘ 𝟙 b) ≫ (𝟙 a' ⊗ₘ G Z)` (`blockInterchange_natural_right`). -/
def blockInterchangeNatR {a a' : B} (f : a ⟶ a') {b b' : B} (G : (X ⟶ Y) ⥤ (b ⟶ b')) :
    compPairF (G ⋙ tensorLF (𝟙 a) b b') (constF X Y (f ⊗ₘ 𝟙 b')) ≅
      compPairF (constF X Y (f ⊗ₘ 𝟙 b)) (G ⋙ tensorLF (𝟙 a') b b') :=
  NatIso.ofComponents (fun Z => blockInterchange f (G.obj Z)) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map, id_whiskerRight, whiskerLeft_id,
      Category.id_comp, Category.comp_id]
    exact blockInterchange_natural_right f (G.map π))

/-- `runitNat (G Z)`, natural in the box `G Z : a ⟶ a'`: from `(G Z ⊗ₘ 𝟙 I) ≫ R_{a'}` to `R_a ≫ G Z`
(`runitNat_natural`). -/
def runitNatBoxNat {a a' : B} (G : (X ⟶ Y) ⥤ (a ⟶ a')) :
    compPairF (G ⋙ tensorRF (𝟙 (unitObj B)) a a') (constF X Y (runit a')) ≅
      compPairF (constF X Y (runit a)) G :=
  NatIso.ofComponents (fun Z => runitNat (G.obj Z)) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map, id_whiskerRight, whiskerLeft_id,
      Category.id_comp, Category.comp_id]
    exact runitNat_natural (G.map π))

/-- The box past the pair `(𝟙 a ⊗ₘ F) ≫ R_a` of a sink `F : W ⟶ I` and the right unitor — the composite brick
`α_ ≪≫ (𝟙 a ⊗ₘ F) ◁ (runitNat Z)⁻¹ ≪≫ α_⁻¹ ≪≫ blockInterchange Z F ▷ R ≪≫ α_` of a generated step — natural in the box
`G Z : a ⟶ a'`: from `((𝟙 a ⊗ₘ F) ≫ R_a) ≫ G Z` to `(G Z ⊗ₘ 𝟙 W) ≫ ((𝟙 a' ⊗ₘ F) ≫ R_{a'})`. One natural iso for the whole
composite, with the generated composite as its component: its first `α_` splits the constant factor `(𝟙 a ⊗ₘ F) ≫ R_a`, and
`constF` of a composite is not definitionally the pair of `constF`s, so the pieces cannot be mirrored one by one. -/
def runitSinkBoxNat {a a' : B} (G : (X ⟶ Y) ⥤ (a ⟶ a')) {W : B} (F : W ⟶ unitObj B) :
    compPairF (constF X Y ((𝟙 a ⊗ₘ F) ≫ runit a)) G ≅
      compPairF (G ⋙ tensorRF (𝟙 W) a a') (constF X Y ((𝟙 a' ⊗ₘ F) ≫ runit a')) :=
  NatIso.ofComponents (fun Z => α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 a ⊗ₘ F) (runitNat (G.obj Z)).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (blockInterchange (G.obj Z) F) (runit a') ≪≫ α_ _ _ _) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map, id_whiskerRight, whiskerLeft_id,
      Category.id_comp, Category.comp_id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, runitNat_inv_natural, whiskerLeft_comp_assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, blockInterchange_natural_left,
      comp_whiskerRight_assoc, associator_naturality_left])

/-- The box past the pair `R• ≫ (𝟙 a ⊗ₘ F)` of the right unitor's inverse and a source `F : I ⟶ W` — the composite brick
`α_⁻¹ ≪≫ runitInvNaturality Z ▷ _ ≪≫ α_ ≪≫ R• ◁ (blockInterchange Z F)⁻¹ ≪≫ α_⁻¹` of a generated step, the source mirror of
`runitSinkBoxNat` (the right slot family's stage (2') step 1) — natural in the box `G Z : a ⟶ a'`: from
`G Z ≫ (R•_{a'} ≫ (𝟙 a' ⊗ₘ F))` to `(R•_a ≫ (𝟙 a ⊗ₘ F)) ≫ (G Z ⊗ₘ 𝟙 W)`. -/
def runitInvSrcBoxNat {a a' : B} (G : (X ⟶ Y) ⥤ (a ⟶ a')) {W : B} (F : unitObj B ⟶ W) :
    compPairF G (constF X Y (runitInv a' ≫ (𝟙 a' ⊗ₘ F))) ≅
      compPairF (constF X Y (runitInv a ≫ (𝟙 a ⊗ₘ F))) (G ⋙ tensorRF (𝟙 W) a a') :=
  NatIso.ofComponents (fun Z => (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality (G.obj Z)) (𝟙 a' ⊗ₘ F) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (runitInv a) (blockInterchange (G.obj Z) F).symm ≪≫ (α_ _ _ _).symm) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map, id_whiskerRight, whiskerLeft_id,
      Category.id_comp, Category.comp_id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, runitInvNaturality_natural,
      comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      blockInterchange_inv_natural_left, whiskerLeft_comp_assoc, associator_inv_naturality_right])

/-- `tensorIdLeft X Y s` is natural in `s` (private: the gamma1 module states the same lemma under this name). -/
private theorem tensorIdLeft_natural (X' Y' : B) {Z W : B} {s s' : Z ⟶ W} (η : s ⟶ s') :
    (tensorFun B).map₂ (𝟙 (𝟙 X' ⊗ₘ 𝟙 Y') ×ₘ η) ≫ (tensorIdLeft X' Y' s').hom =
      (tensorIdLeft X' Y' s).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X' ⊗ Y')) ×ₘ η) := by
  simp only [tensorIdLeft, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- The naturality of `a•`'s pseudonaturality cell in its third 1-cell. -/
theorem assocInvNat_natural₃ {X' X'' Y' Y'' Z Z' : B} (f : X' ⟶ X'') (g : Y' ⟶ Y'') {h h' : Z ⟶ Z'} (ψ : h ⟶ h') :
    (tensorFun B).map₂ (𝟙 f ×ₘ (tensorFun B).map₂ (𝟙 g ×ₘ ψ)) ▷ assocInv X'' Y'' Z' ≫ (assocInvNat f g h').hom =
      (assocInvNat f g h).hom ≫ assocInv X' Y' Z ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 g) ×ₘ ψ) :=
  (assocEquiv B).inv.naturality_naturality (a := (X', Y', Z)) (b := (X'', Y'', Z'))
    (f := f ×ₘ (g ×ₘ h)) (g := f ×ₘ (g ×ₘ h')) (𝟙 f ×ₘ (𝟙 g ×ₘ ψ))

/-- `sinkBottomPast F E` is natural in the passed event `E : R ⟶ R'` (the mirror of `srcBottomPast_natural_right`):
`(𝟙 ⊗ (𝟙 ⊗ π)) ▷ sink' ≫ (sinkBottomPast F E').hom = (sinkBottomPast F E).hom ≫ sink ◁ π`. -/
theorem sinkBottomPast_natural_right {R R' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E E' : R ⟶ R'} (π : E ⟶ E') :
    (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 y₂) ×ₘ π)) ▷
        (assocInv y₁ y₂ R' ≫ (F ⊗ₘ 𝟙 R') ≫ lunit R') ≫ (sinkBottomPast F E').hom =
      (sinkBottomPast F E).hom ≫ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ◁ π := by
  simp only [sinkBottomPast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Category.id_comp, Category.comp_id, Category.assoc, id_whiskerRight, comp_whiskerRight]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, assocInvNat_natural₃, map₂_mkHom_id_id,
    comp_whiskerRight_assoc]
  have h1 : assocInv y₁ y₂ R ◁ (tensorFun B).map₂ (𝟙 (𝟙 y₁ ⊗ₘ 𝟙 y₂) ×ₘ π) ≫
        assocInv y₁ y₂ R ◁ (tensorIdLeft y₁ y₂ E').hom =
      assocInv y₁ y₂ R ◁ (tensorIdLeft y₁ y₂ E).hom ≫
        assocInv y₁ y₂ R ◁ (tensorFun B).map₂ (𝟙 (𝟙 (y₁ ⊗ y₂)) ×ₘ π) := by
    rw [← whiskerLeft_comp, tensorIdLeft_natural, whiskerLeft_comp]
  rw [← comp_whiskerRight_assoc (assocInv y₁ y₂ R ◁ (tensorFun B).map₂ (𝟙 (𝟙 y₁ ⊗ₘ 𝟙 y₂) ×ₘ π))
    (assocInv y₁ y₂ R ◁ (tensorIdLeft y₁ y₂ E').hom), h1, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc]
  conv_rhs => rw [← associator_inv_naturality_right]
  simp only [← whiskerLeft_comp_assoc]
  congr 5
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, blockInterchange_natural_right,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, DualPair.lunitNat_natural,
    whiskerLeft_comp_assoc, associator_inv_naturality_right]

/-- `sinkBottomPast F (G Z)`, natural in the box `G Z : R ⟶ R'` passed by the sink: from
`(𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G Z)) ≫ (a• ≫ (F ⊗ₘ 𝟙 R') ≫ L_{R'})` to `(a• ≫ (F ⊗ₘ 𝟙 R) ≫ L_R) ≫ G Z`. -/
def sinkBottomPastNat {R R' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (G : (X ⟶ Y) ⥤ (R ⟶ R')) :
    compPairF ((G ⋙ tensorLF (𝟙 y₂) R R') ⋙ tensorLF (𝟙 y₁) _ _)
        (constF X Y (assocInv y₁ y₂ R' ≫ (F ⊗ₘ 𝟙 R') ≫ lunit R')) ≅
      compPairF (constF X Y (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) G :=
  NatIso.ofComponents (fun Z => sinkBottomPast F (G.obj Z)) (by
    intro Z Z' π
    simpa only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map,
      tensorLF_obj, tensorLF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      using sinkBottomPast_natural_right F (G.map π))

/-- `⊗` applied to `(Iso.refl (G Z), e)` for a constant iso `e : u ≅ u'` of the right factor, natural in `Z`:
`G ⋙ tensorRF u ≅ G ⋙ tensorRF u'`. -/
def tensorRIsoNat {a b : B} (G : (X ⟶ Y) ⥤ (a ⟶ b)) {W W' : B} {u u' : W ⟶ W'} (e : u ≅ u') :
    G ⋙ tensorRF u a b ≅ G ⋙ tensorRF u' a b :=
  NatIso.ofComponents (fun Z => (tensorFun B).map₂Iso (Iso.prod (Iso.refl (G.obj Z)) e)) (by
    intro Z Z' π
    simp only [Functor.comp_obj, Functor.comp_map, tensorRF_obj, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp))

/-- `tlWhisk W (h.app Z)` for a natural iso `h : F ≅ F'` of the slot functors: `F ⋙ tensorLF (𝟙 W) ≅ F' ⋙ tensorLF (𝟙 W)`
(`isoWhiskerRight`); its component at `Z` is `tlWhisk W (h.app Z)` by definition. -/
def tlWhiskNat (W : B) {a b : B} {F F' : (X ⟶ Y) ⥤ (a ⟶ b)} (h : F ≅ F') :
    F ⋙ tensorLF (𝟙 W) a b ≅ F' ⋙ tensorLF (𝟙 W) a b :=
  NatIso.ofComponents (fun Z => tlWhisk W (h.app Z)) (by
    intro Z Z' π
    simp only [Functor.comp_obj, Functor.comp_map, tensorLF_obj, tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom, Iso.app_hom]
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (h.hom.naturality π))

theorem tlWhiskNat_app (W : B) {a b : B} {F F' : (X ⟶ Y) ⥤ (a ⟶ b)} (h : F ≅ F') (Z : X ⟶ Y) :
    (tlWhiskNat W h).app Z = tlWhisk W (h.app Z) := rfl

end BoxBricks

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section TransportNatural
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- `map₂ η ▷ map h` passes `mapComp⁻¹` (the axiom `map₂_whisker_right` solved for the inverse). -/
@[reassoc]
theorem map₂_whiskerRight_mapComp_inv {C : Type*} [Bicategory C] {D : Type*} [Bicategory D] (F : C ⥤ᵖ D)
    {a b c : C} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    F.map₂ η ▷ F.map h ≫ (F.mapComp g h).inv = (F.mapComp f h).inv ≫ F.map₂ (η ▷ h) := by
  rw [F.map₂_whisker_right, Iso.inv_hom_id_assoc]

/-- `mapComp` passes `map f ◁ map₂ η` (the axiom `map₂_whisker_left` solved for `mapComp`). -/
@[reassoc]
theorem mapComp_hom_whiskerLeft {C : Type*} [Bicategory C] {D : Type*} [Bicategory D] (F : C ⥤ᵖ D)
    {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    (F.mapComp f g).hom ≫ F.map f ◁ F.map₂ η = F.map₂ (f ◁ η) ≫ (F.mapComp f h).hom := by
  rw [F.map₂_whisker_left, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The 2-cell `α : f ⟶ f'` placed on the hole of the tensor word `s`, identities on the other strands:
`Obj.hom f s ⟶ Obj.hom f' s` (`Obj.hom` on 2-cells). -/
def Obj.homMap {X X' : B} {f f' : X ⟶ X'} (α : f ⟶ f') : ∀ s : Obj (Option B), s.hom f ⟶ s.hom f'
  | .atom none => α
  | .atom (some Y) => 𝟙 (𝟙 Y)
  | .tensor s t => (tensorFun B).map₂ (Obj.homMap α s ×ₘ Obj.homMap α t)

/-- **The transport of a 1-cell through a coherence word is natural in the 1-cell**: for `α : f ⟶ f'` and a word `w : s ⟶ t`
with a hole, `(α on the hole) ▷ w(X') ≫ (transport f' w) = (transport f w) ≫ w(X) ◁ (α on the hole)`. By induction on `w`:
the identity letter is the naturality of the unitors; `a`, `a•`, `b` are `StrongTrans.naturality_naturality` of the associator
equivalence and `braidNat_natural`; a composite is the two inductive hypotheses with the naturality of the associators of `B`
and the interchange law; a whiskering is the naturality of `mapComp` and the functoriality of `map₂` of `⊗`. -/
theorem Word.transport_natural {X X' : B} {f f' : X ⟶ X'} (α : f ⟶ f') :
    ∀ {s t : Obj (Option B)} (w : Word s t),
      Obj.homMap α s ▷ (w.fill X').eval ≫ (Word.transport f' w).hom =
        (Word.transport f w).hom ≫ (w.fill X).eval ◁ Obj.homMap α t
  | _, _, .id s => by
      simp only [Word.transport, Word.fill, Word.eval, Iso.trans_hom, Iso.symm_hom]
      rw [rightUnitor_naturality_assoc, leftUnitor_inv_naturality]
      simp only [Category.assoc]
  | _, _, .assoc s t r =>
      (assocEquiv B).hom.naturality_naturality (a := ((s.fill X).eval, (t.fill X).eval, (r.fill X).eval))
        (b := ((s.fill X').eval, (t.fill X').eval, (r.fill X').eval))
        (f := s.hom f ×ₘ (t.hom f ×ₘ r.hom f)) (g := s.hom f' ×ₘ (t.hom f' ×ₘ r.hom f'))
        (Obj.homMap α s ×ₘ (Obj.homMap α t ×ₘ Obj.homMap α r))
  | _, _, .assocInv s t r =>
      (assocEquiv B).inv.naturality_naturality (a := ((s.fill X).eval, (t.fill X).eval, (r.fill X).eval))
        (b := ((s.fill X').eval, (t.fill X').eval, (r.fill X').eval))
        (f := s.hom f ×ₘ (t.hom f ×ₘ r.hom f)) (g := s.hom f' ×ₘ (t.hom f' ×ₘ r.hom f'))
        (Obj.homMap α s ×ₘ (Obj.homMap α t ×ₘ Obj.homMap α r))
  | _, _, .braid s t => braidNat_natural (Obj.homMap α s) (Obj.homMap α t)
  | _, _, .comp g h => by
      simp only [Word.transport, Word.fill, Word.eval, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom, Category.assoc]
      rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, Word.transport_natural α g,
        comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
        Word.transport_natural α h, whiskerLeft_comp_assoc, associator_inv_naturality_right]
  | _, _, .whiskerL p g => by
      rename_i s t
      simp only [Word.transport, Word.fill, Word.eval, Obj.homMap]
      erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]
      simp only [Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
      erw [map₂_whiskerRight_mapComp_inv_assoc, ← PrelaxFunctor.map₂_comp_assoc, Category.assoc, Category.assoc,
        mapComp_hom_whiskerLeft, ← PrelaxFunctor.map₂_comp_assoc]
      congr 2
      refine congrArg _ (Prod.ext ?_ ?_)
      · show (Obj.homMap α p ▷ 𝟙 (p.fill X').eval) ≫ (ρ_ (p.hom f') ≪≫ (λ_ (p.hom f')).symm).hom =
          (ρ_ (p.hom f) ≪≫ (λ_ (p.hom f)).symm).hom ≫ 𝟙 (p.fill X).eval ◁ Obj.homMap α p
        simp only [Iso.trans_hom, Iso.symm_hom]
        bicategory
      · show (Obj.homMap α s ▷ (g.fill X').eval) ≫ (Word.transport f' g).hom =
          (Word.transport f g).hom ≫ (g.fill X).eval ◁ Obj.homMap α t
        exact Word.transport_natural α g
  | _, _, .whiskerR g q => by
      rename_i s t
      simp only [Word.transport, Word.fill, Word.eval, Obj.homMap]
      erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]
      simp only [Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
      erw [map₂_whiskerRight_mapComp_inv_assoc, ← PrelaxFunctor.map₂_comp_assoc, Category.assoc, Category.assoc,
        mapComp_hom_whiskerLeft, ← PrelaxFunctor.map₂_comp_assoc]
      congr 2
      refine congrArg _ (Prod.ext ?_ ?_)
      · show (Obj.homMap α s ▷ (g.fill X').eval) ≫ (Word.transport f' g).hom =
          (Word.transport f g).hom ≫ (g.fill X).eval ◁ Obj.homMap α t
        exact Word.transport_natural α g
      · show (Obj.homMap α q ▷ 𝟙 (q.fill X').eval) ≫ (ρ_ (q.hom f') ≪≫ (λ_ (q.hom f')).symm).hom =
          (ρ_ (q.hom f) ≪≫ (λ_ (q.hom f)).symm).hom ≫ 𝟙 (q.fill X).eval ◁ Obj.homMap α q
        simp only [Iso.trans_hom, Iso.symm_hom]
        bicategory

/-- Closes the naturality goal of `NatIso.ofComponents (fun Z => Aux d Z)` for a hoisted bookkeeping cell
`Aux d Z := Word.transport Z w` of a slot program (the box carried through a crossing), from the hypothesis
`h := Word.transport_natural π w`: the 2-cell on the hole (`Obj.homMap`) is unfolded, the objects of the tensor words reduced,
the identity components `⊗(𝟙, 𝟙)` erased (`map₂_mkHom_id_id`), the trees' maps unfolded, and the two sides compared up to
the definitional unfolding of `Aux` and of the words (`convert … <;> rfl`). Usage, with `w` the word of `Aux`:
`intro Z Z' π; have h := Word.transport_natural π w; slot_transport_nat h`. -/
macro "slot_transport_nat" h:ident : tactic => `(tactic| (
  simp only [Cattrace.BraidedMonoidalBicategory.Obj.homMap] at $h:ident
  dsimp only [Cattrace.BraidedMonoidalBicategory.Obj.hom, Cattrace.BraidedMonoidalBicategory.Obj.fill,
    Cattrace.BraidedMonoidalBicategory.Obj.eval, Cattrace.BraidedMonoidalBicategory.Word.fill,
    Cattrace.BraidedMonoidalBicategory.Word.eval] at $h:ident
  repeat erw [Cattrace.MonoidalBicategory.map₂_mkHom_id_id] at $h:ident
  simp only [Cattrace.MonoidalBicategory.compPairF_obj, Cattrace.MonoidalBicategory.compPairF_map,
    Cattrace.MonoidalBicategory.constF_obj, Cattrace.MonoidalBicategory.constF_map, CategoryTheory.Functor.comp_obj,
    CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_obj, CategoryTheory.Functor.id_map,
    CategoryTheory.Bicategory.id_whiskerRight, CategoryTheory.Bicategory.whiskerLeft_id, CategoryTheory.Category.id_comp,
    CategoryTheory.Category.comp_id]
  convert $h:ident using 2 <;> rfl))

end TransportNatural

end Cattrace.BraidedMonoidalBicategory
