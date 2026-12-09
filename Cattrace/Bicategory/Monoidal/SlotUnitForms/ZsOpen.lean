import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcAcross

/-! # The zsopen core of the side-B slot steps, I: bricks, shapes, the unnesting identity

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (imports the parts `FuseCore`, `BrickNatSink`, `SrcAcross`).
Side-B stage squares of kind "zsopen" (G4's `g1eBStg24B`, …): the slot block of the opened bare slot `Zs = T*_A ⊗ U_{A*}`
passes the crossing `⟦(A A*) ▷ z⟧` exactly as its two canonical events `E*_8`, `C*_7` pass it (a450e's bricks `srcAcrossZ`,
`sinkAcrossZ`). This part has

* the generic pseudofunctor lemmas `Pseudofunctor.map₂_unit_comp`, `Pseudofunctor.map₂_unit_counit_cancel` (a
  pseudofunctor cancels a composite unit `(s ⊙ t) ⊙ (t' ⊙ s')` against its counit), `Pseudofunctor.map₂_paste₂₂`,
  `Pseudofunctor.map₂_fuse_pass_split`, and their instances for `U_W ⊗ −` in the vocabulary of the generated cells
  (`tensorLeft_unit_counit_cancel`, `tensorLeft_paste₂₂`, `tensorLeft_fuse_pass_split`);
* the generic Z-bundle source brick `srcAcrossZ1F`, `srcAcrossZ7F`, `srcAcrossZF` (a450e's `srcAcrossZ` with the source as a
  parameter: `g1eBSrcZAcross1 d M N P = srcAcrossZF d.evDual A d.dual A (d.dual ⊗ (d.dual ⊗ A))` by `rfl`) and the cores
  `sinkAcrossZ7Core`, `srcAcrossZ7Core` of the last letters of both bricks under `U_W ⊗ −`;
* the shapes of the re-nesting units: `srcNestCounit_hom_eq`, `sinkNestCounitF_inv_eq`, `whiskerLeftEquivUnit_nest_hom`,
  `assocNat_hom_eq` (the pseudonaturality cell of `a` as the mate of that of `a•`), `sinkBottomPast_inv_inv_unit` (the sink
  carried past `E` and back is the unit);
* the naturality of the slide in the slot block: `whiskerNatRight_isModif`, `corePass_natural`, `slotOverT_natural`;
* for `d : TwoDualizableData A`: **the unnesting identity at the rest `T`** `zsOpen_unnest_base`, `zsOpen_unnest_under` (the
  last letters of the two bricks are the fuse of the two contents, the insertion `a ⊙ a•` and `slotEventsUnnest T`, under
  `U_z ⊗ −`).

The re-nesting identity is `ZsOpenRenest`, the core `zsOpen_core` is `ZsOpenCore`. -/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

noncomputable section

section Generic

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- A pseudofunctor on the composite unit `U ≅ (s ⊙ t) ⊙ (t' ⊙ s')` built from `η₂ : U ≅ s ⊙ s'` and `η₁ : U ≅ t ⊙ t'`:
`F η` followed by the composition constraint is `F η₂`, the constraint at `(s, s')`, the lifted `η₁` under `F s`
(with its unit and composition constraints), the inverse constraints at `(t', s')` and `(s, t)` (the pseudofunctor laws). -/
theorem Pseudofunctor.map₂_unit_comp {Y Z V : C} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η₂ : 𝟙 Y ≅ s ≫ s') {t : Z ⟶ V} {t' : V ⟶ Z}
    (η₁ : 𝟙 Z ≅ t ≫ t') :
    F.map₂ (η₂.hom ≫ s ◁ ((λ_ s').inv ≫ η₁.hom ▷ s' ≫ (α_ t t' s').hom) ≫ (α_ s t (t' ≫ s')).inv) ≫
        (F.mapComp (s ≫ t) (t' ≫ s')).hom =
      F.map₂ η₂.hom ≫ (F.mapComp s s').hom ≫
        F.map s ◁ ((λ_ (F.map s')).inv ≫ ((F.mapId Z).inv ≫ F.map₂ η₁.hom ≫ (F.mapComp t t').hom) ▷ F.map s' ≫
          (α_ _ _ _).hom ≫ F.map t ◁ (F.mapComp t' s').inv) ≫
        (α_ _ _ _).inv ≫ (F.mapComp s t).inv ▷ F.map (t' ≫ s') := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator_inv, Pseudofunctor.map₂_left_unitor_inv,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, whiskerLeft_comp, comp_whiskerRight,
    whiskerLeft_inv_hom_assoc]

/-- **A pseudofunctor cancels a composite unit against its counit**: for `η₂ : U ≅ s ⊙ s'`, `η₁ : U ≅ t ⊙ t'` and the
counit `ε : (s ⊙ t) ⊙ (t' ⊙ s') ≅ U` inverse to the composite unit, the lifted units under `F f` (each with its unit and
composition constraints), the inverse constraints regrouping `F f ⊙ F s ⊙ F t` and `F t' ⊙ F s'`, and `F` of the
associator, `f ◁ ε` and the right unitor compose to the right unitor of `F f` (`map₂_unit_comp`, the laws
`map₂_whisker_left`, `map₂_associator`, `map₂_right_unitor`). -/
theorem Pseudofunctor.map₂_unit_counit_cancel {X Y Z V : C} (f : X ⟶ Y) {s : Y ⟶ Z} {s' : Z ⟶ Y} (η₂ : 𝟙 Y ≅ s ≫ s')
    {t : Z ⟶ V} {t' : V ⟶ Z} (η₁ : 𝟙 Z ≅ t ≫ t') (ε : (s ≫ t) ≫ (t' ≫ s') ≅ 𝟙 Y)
    (hε : ε.hom = (α_ s t (t' ≫ s')).hom ≫ s ◁ ((α_ t t' s').inv ≫ η₁.inv ▷ s' ≫ (λ_ s').hom) ≫ η₂.inv) :
    F.map f ◁ ((F.mapId Y).inv ≫ F.map₂ η₂.hom ≫ (F.mapComp s s').hom) ≫ (α_ _ _ _).inv ≫
      (F.map f ≫ F.map s) ◁ ((λ_ (F.map s')).inv ≫ ((F.mapId Z).inv ≫ F.map₂ η₁.hom ≫ (F.mapComp t t').hom) ▷ F.map s' ≫
        (α_ _ _ _).hom ≫ F.map t ◁ (F.mapComp t' s').inv) ≫
      (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ F.map f ◁ (F.mapComp s t).inv ≫ (F.mapComp f (s ≫ t)).inv) ▷ F.map (t' ≫ s') ≫
      (F.mapComp (f ≫ s ≫ t) (t' ≫ s')).inv ≫ F.map₂ (α_ f (s ≫ t) (t' ≫ s')).hom ≫ F.map₂ (f ◁ ε.hom) ≫
      F.map₂ (ρ_ f).hom =
    (ρ_ (F.map f)).hom := by
  have hμ : (η₂.hom ≫ s ◁ ((λ_ s').inv ≫ η₁.hom ▷ s' ≫ (α_ t t' s').hom) ≫ (α_ s t (t' ≫ s')).inv) ≫ ε.hom = 𝟙 _ := by
    rw [hε]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc,
      hom_inv_whiskerRight_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]
  have L := Pseudofunctor.map₂_unit_comp F η₂ η₁
  rw [F.map₂_whisker_left, F.map₂_associator, F.map₂_right_unitor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, comp_whiskerRight]
  calc _ = F.map f ◁ ((F.mapId Y).inv ≫ (F.map₂ η₂.hom ≫ (F.mapComp s s').hom ≫
          F.map s ◁ ((λ_ (F.map s')).inv ≫ ((F.mapId Z).inv ≫ F.map₂ η₁.hom ≫ (F.mapComp t t').hom) ▷ F.map s' ≫
            (α_ _ _ _).hom ≫ F.map t ◁ (F.mapComp t' s').inv) ≫ (α_ _ _ _).inv ≫ (F.mapComp s t).inv ▷ F.map (t' ≫ s')) ≫
          (F.mapComp (s ≫ t) (t' ≫ s')).inv ≫ F.map₂ ε.hom ≫ (F.mapId Y).hom) ≫ (ρ_ (F.map f)).hom := by
        bicategory
    _ = F.map f ◁ ((F.mapId Y).inv ≫
          (F.map₂ (η₂.hom ≫ s ◁ ((λ_ s').inv ≫ η₁.hom ▷ s' ≫ (α_ t t' s').hom) ≫ (α_ s t (t' ≫ s')).inv) ≫
            (F.mapComp (s ≫ t) (t' ≫ s')).hom) ≫
          (F.mapComp (s ≫ t) (t' ≫ s')).inv ≫ F.map₂ ε.hom ≫ (F.mapId Y).hom) ≫ (ρ_ (F.map f)).hom := by
        rw [L]
    _ = F.map f ◁ ((F.mapId Y).inv ≫
          F.map₂ ((η₂.hom ≫ s ◁ ((λ_ s').inv ≫ η₁.hom ▷ s' ≫ (α_ t t' s').hom) ≫ (α_ s t (t' ≫ s')).inv) ≫ ε.hom) ≫
          (F.mapId Y).hom) ≫ (ρ_ (F.map f)).hom := by
        simp only [F.map₂_comp, Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by
        rw [hμ, F.map₂_id, Category.id_comp, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- A pseudofunctor on two pasted squares: `F a ◁ (F-lift of n) ⊗≫ (F-lift of m) ▷ F c'`, each lift conjugated by the
composition constraints, is the lift of the pasting `a ◁ n ⊗≫ m ▷ c'`, conjugated by the three-fold constraints
(`map₂_whisker_left/right`, `map₂_associator`). -/
theorem Pseudofunctor.map₂_paste₂₂ {P Q R S Q' R' : C} {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ S} {b' : Q ⟶ R'} {c' : R' ⟶ S}
    {a' : P ⟶ Q'} {b'' : Q' ⟶ R'} (n : b ≫ c ⟶ b' ≫ c') (m : a ≫ b' ⟶ a' ≫ b'') :
    F.map a ◁ ((F.mapComp b c).inv ≫ F.map₂ n ≫ (F.mapComp b' c').hom) ≫ (α_ _ _ _).inv ≫
        ((F.mapComp a b').inv ≫ F.map₂ m ≫ (F.mapComp a' b'').hom) ▷ F.map c' ≫ (α_ _ _ _).hom =
      F.map a ◁ (F.mapComp b c).inv ≫ (F.mapComp a (b ≫ c)).inv ≫
        F.map₂ (a ◁ n ≫ (α_ a b' c').inv ≫ m ▷ c' ≫ (α_ a' b'' c').hom) ≫
        (F.mapComp a' (b'' ≫ c')).hom ≫ F.map a' ◁ (F.mapComp b'' c').hom := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_comp, comp_whiskerRight, whiskerLeft_inv_hom, Category.comp_id]

/-- A pseudofunctor on the shape "fuse the first two of three letters (`θ₁`), pass the fused letter by `θ₂`, split the
result (`θ₃`)": the lift with the constraints at each step is the lift of the base composite, conjugated by the three-fold
constraints. -/
theorem Pseudofunctor.map₂_fuse_pass_split {P Q R S U V : C} {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ S} {d : P ⟶ R}
    {c₀ : P ⟶ U} {e : U ⟶ S} {g : U ⟶ V} {h : V ⟶ S} (θ₁ : a ≫ b ⟶ d) (θ₂ : d ≫ c ⟶ c₀ ≫ e) (θ₃ : e ⟶ g ≫ h) :
    (F.mapComp a b).inv ▷ F.map c ≫ F.map₂ θ₁ ▷ F.map c ≫ (F.mapComp d c).inv ≫ F.map₂ θ₂ ≫ (F.mapComp c₀ e).hom ≫
        F.map c₀ ◁ F.map₂ θ₃ ≫ F.map c₀ ◁ (F.mapComp g h).hom =
      (α_ _ _ _).hom ≫ F.map a ◁ (F.mapComp b c).inv ≫ (F.mapComp a (b ≫ c)).inv ≫
        F.map₂ ((α_ a b c).inv ≫ θ₁ ▷ c ≫ θ₂ ≫ c₀ ◁ θ₃) ≫
        (F.mapComp c₀ (g ≫ h)).hom ≫ F.map c₀ ◁ (F.mapComp g h).hom := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    whiskerLeft_inv_hom_assoc]

end Generic

section SrcZ

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- Letter 1 of the Z-bundle source brick (the generic `srcAcrossZ1`): the source `S` after `Z₁` on the rest `Zr ⊗ (W ⊗ T)`
across the nesting letters `U_{Z₁} ⊗ Φ•` and `a•_{Z₁,Z_p,W⊗T}`: `srcRegroupInv` under `U_{Z₁} ⊗ −`, the naturality of `a•`
at `(U, srcAt, U)`, the unit constraint. -/
def srcAcrossZ1F {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W T : B) :
    (𝟙 Z₁ ⊗ₘ srcAt S (Zr ⊗ (W ⊗ T))) ≫
        ((𝟙 Z₁ ⊗ₘ srcNestInv z₁ z₂ Zr (W ⊗ T)) ≫ assocInv Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) (W ⊗ T)) ≅
      assocInv Z₁ Zr (W ⊗ T) ≫ ((𝟙 Z₁ ⊗ₘ srcAt S Zr) ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T)) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tlComp₂₁ Z₁ (srcRegroupInv S Zr (W ⊗ T)).symm) (assocInv Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) (W ⊗ T)) ≪≫
    assocInvNat (𝟙 Z₁) (srcAt S Zr) (𝟙 (W ⊗ T)) ≪≫
    whiskerLeftIso (assocInv Z₁ Zr (W ⊗ T)) (tensorIdRight (𝟙 Z₁ ⊗ₘ srcAt S Zr) W T).symm

/-- The last letter of the Z-bundle source brick (the generic `srcAcrossZ7`): the source after the crossing, under `U_W`,
across `U_W ⊗ (a_{Z₁,Z_p,T} ⊙ (U_{Z₁} ⊗ Φ))`: the naturality of `a` at `(U, srcAt, U)`, `srcRegroup`. -/
def srcAcrossZ7F {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W T : B) :
    (𝟙 W ⊗ₘ ((𝟙 Z₁ ⊗ₘ srcAt S Zr) ⊗ₘ 𝟙 T)) ≫
        (𝟙 W ⊗ₘ (assoc Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) T ≫ (𝟙 Z₁ ⊗ₘ srcNest z₁ z₂ Zr T))) ≅
      (𝟙 W ⊗ₘ assoc Z₁ Zr T) ≫ (𝟙 W ⊗ₘ (𝟙 Z₁ ⊗ₘ srcAt S (Zr ⊗ T))) :=
  tlComp₂₂ W
    ((α_ _ _ _).symm ≪≫
      whiskerRightIso (assocNat (𝟙 Z₁) (srcAt S Zr) (𝟙 T)) (𝟙 Z₁ ⊗ₘ srcNest z₁ z₂ Zr T) ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso (assoc Z₁ Zr T) (tlComp₂₁ Z₁ (srcRegroup S Zr T).symm))

/-- **The Z-bundle source brick** (the generic form of a450e's `srcAcrossZ`, `srcAcrossZ d Z₁ Zr W T = srcAcrossZF d.evDual
Z₁ Zr W T` by `rfl`): the source `S` inserted after `Z₁` in the bundle `Z₁ ⊗ Zr` carried back across the crossing
`⟦(Z₁ Zr) ▷ W⟧`, rest `T`. -/
def srcAcrossZF {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W T : B) :
    (((assocInv Z₁ Zr (W ⊗ T) ≫ assocInv (Z₁ ⊗ Zr) W T) ≫ (braid (Z₁ ⊗ Zr) W ⊗ₘ 𝟙 T)) ≫
        (assoc W (Z₁ ⊗ Zr) T ≫ (𝟙 W ⊗ₘ assoc Z₁ Zr T))) ≫
      (𝟙 W ⊗ₘ (𝟙 Z₁ ⊗ₘ srcAt S (Zr ⊗ T))) ≅
    (𝟙 Z₁ ⊗ₘ srcAt S (Zr ⊗ (W ⊗ T))) ≫
      (((((𝟙 Z₁ ⊗ₘ srcNestInv z₁ z₂ Zr (W ⊗ T)) ≫ assocInv Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) (W ⊗ T)) ≫
            assocInv (Z₁ ⊗ (z₁ ⊗ (z₂ ⊗ Zr))) W T) ≫
          (braid (Z₁ ⊗ (z₁ ⊗ (z₂ ⊗ Zr))) W ⊗ₘ 𝟙 T)) ≫
        (assoc W (Z₁ ⊗ (z₁ ⊗ (z₂ ⊗ Zr))) T ≫
          (𝟙 W ⊗ₘ (assoc Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) T ≫ (𝟙 Z₁ ⊗ₘ srcNest z₁ z₂ Zr T))))) :=
  srcAcrossCore (srcAcrossZ1F S Z₁ Zr W T) (srcAcrossZ7F S Z₁ Zr W T)

end SrcZ

section Z7Core

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The content of the last letter of the Z-bundle sink brick under `U_W ⊗ −` (`sinkAcrossZ7F F Z W T E' = tlComp₂₂ W
(sinkAcrossZ7Core F Z T E')`): `Φ ⊙ Φ•` inserted by `sinkNestCounitF`, the sink regrouped onto its full rest and carried
past `E'`, the re-nesting merged by the tensorator. -/
def sinkAcrossZ7Core {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z T : B) {Zn' : B} (E' : Z ⊗ T ⟶ Zn') :
    (sinkAtF F Z ⊗ₘ 𝟙 T) ≫ E' ≅
      (assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ Z T ≫ (𝟙 y₂ ⊗ₘ E')))) ≫ sinkAtF F Zn' :=
  (λ_ _).symm ≪≫
    whiskerRightIso (sinkNestCounitF y₁ y₂ Z T).symm _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (sinkNestF y₁ y₂ Z T)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkRegroup F Z T).symm E' ≪≫ (sinkBottomPast F E').symm) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (assoc y₁ (y₂ ⊗ Z) T)
        (tensorLeftComp y₁ (assoc y₂ Z T) (𝟙 y₂ ⊗ₘ E'))) (sinkAtF F Zn')

theorem sinkAcrossZ7F_eq_tlComp₂₂ {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z W T : B) {Zn' : B} (E' : Z ⊗ T ⟶ Zn') :
    sinkAcrossZ7F F Z W T E' = tlComp₂₂ W (sinkAcrossZ7Core F Z T E') := rfl

/-- The content of the last letter of the Z-bundle source brick under `U_W ⊗ −` (`srcAcrossZ7F S Z₁ Zr W T = tlComp₂₂ W
(srcAcrossZ7Core S Z₁ Zr T)`): the naturality of `a` at `(U, srcAt, U)`, `srcRegroup` under `U_{Z₁} ⊗ −`. -/
def srcAcrossZ7Core {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr T : B) :
    ((𝟙 Z₁ ⊗ₘ srcAt S Zr) ⊗ₘ 𝟙 T) ≫ (assoc Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) T ≫ (𝟙 Z₁ ⊗ₘ srcNest z₁ z₂ Zr T)) ≅
      assoc Z₁ Zr T ≫ (𝟙 Z₁ ⊗ₘ srcAt S (Zr ⊗ T)) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocNat (𝟙 Z₁) (srcAt S Zr) (𝟙 T)) (𝟙 Z₁ ⊗ₘ srcNest z₁ z₂ Zr T) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (assoc Z₁ Zr T) (tlComp₂₁ Z₁ (srcRegroup S Zr T).symm)

theorem srcAcrossZ7F_eq_tlComp₂₂ {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W T : B) :
    srcAcrossZ7F S Z₁ Zr W T = tlComp₂₂ W (srcAcrossZ7Core S Z₁ Zr T) := rfl

end Z7Core

section TensorLeftCancel

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `tensorLeft_unit_counit_cancel`: the instance of `Pseudofunctor.map₂_unit_counit_cancel` for `U_W ⊗ −`, in the letters
of the generated cells (`whiskerLeftEquivUnit`, `tensorLeftComp`, `tensorLeftComp₃`). -/
theorem tensorLeft_unit_counit_cancel (W : B) {X Y Z V : B} (f : X ⟶ Y) {s : Y ⟶ Z} {s' : Z ⟶ Y} (η₂ : 𝟙 Y ≅ s ≫ s')
    {t : Z ⟶ V} {t' : V ⟶ Z} (η₁ : 𝟙 Z ≅ t ≫ t') (ε : (s ≫ t) ≫ (t' ≫ s') ≅ 𝟙 Y)
    (hε : ε.hom = (α_ s t (t' ≫ s')).hom ≫ s ◁ ((α_ t t' s').inv ≫ η₁.inv ▷ s' ≫ (λ_ s').hom) ≫ η₂.inv) :
    (𝟙 W ⊗ₘ f) ◁ (whiskerLeftEquivUnit W η₂).hom ≫ (α_ _ _ _).inv ≫
      ((𝟙 W ⊗ₘ f) ≫ (𝟙 W ⊗ₘ s)) ◁ ((λ_ (𝟙 W ⊗ₘ s')).inv ≫ (whiskerLeftEquivUnit W η₁).hom ▷ (𝟙 W ⊗ₘ s') ≫
        (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ t) ◁ (tensorLeftComp W t' s').hom) ≫
      (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ (tensorLeftComp₃ W f s t).hom) ▷ (𝟙 W ⊗ₘ (t' ≫ s')) ≫
      (tensorLeftComp W (f ≫ s ≫ t) (t' ≫ s')).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f (s ≫ t) (t' ≫ s')).hom) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (f ◁ ε.hom)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).hom) =
    (ρ_ (𝟙 W ⊗ₘ f)).hom := by
  have h := Pseudofunctor.map₂_unit_counit_cancel (tensorLeft W) f η₂ η₁ ε hε
  simp only [tensorLeft_map, tensorLeft_map₂, tensorLeft_mapComp_eq, tensorLeft_mapId, Iso.symm_hom, Iso.symm_inv] at h
  rw [whiskerLeftEquivUnit_hom_eq, whiskerLeftEquivUnit_hom_eq]
  simp only [tensorLeft_map, tensorLeft_map₂, tensorLeft_mapComp_eq, tensorLeft_mapId, Iso.symm_hom,
    tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom]
  exact h

/-- The counit `Φ ⊙ Φ• ≅ U` of the re-nesting in the shape of `tensorLeft_unit_counit_cancel`: the whiskered unit of
`a_{z₂,r,Y}` inverted under `a_{z₁,z₂⊗r,Y}`, then the unit of `a_{z₁,z₂⊗r,Y}` inverted. -/
theorem srcNestCounit_hom_eq (z₁ z₂ r Y : B) :
    (srcNestCounit z₁ z₂ r Y).hom =
      (α_ _ _ _).hom ≫ assoc z₁ (z₂ ⊗ r) Y ◁ ((α_ _ _ _).inv ≫
        (whiskerLeftEquivUnit z₁ (assocUnit z₂ r Y)).inv ▷ assocInv z₁ (z₂ ⊗ r) Y ≫ (λ_ _).hom) ≫
      (assocUnit z₁ (z₂ ⊗ r) Y).inv := by
  simp only [srcNestCounit, whiskerLeftEquivUnit, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tlWhisk, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

end TensorLeftCancel

section TensorLeftShapes

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `Pseudofunctor.map₂_paste₂₂` for `U_W ⊗ −` in the letters of the generated cells. -/
theorem tensorLeft_paste₂₂ (W : B) {P Q R S Q' R' : B} {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ S} {b' : Q ⟶ R'} {c' : R' ⟶ S}
    {a' : P ⟶ Q'} {b'' : Q' ⟶ R'} (n : b ≫ c ⟶ b' ≫ c') (m : a ≫ b' ⟶ a' ≫ b'') :
    (𝟙 W ⊗ₘ a) ◁ ((tensorLeftComp W b c).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ n) ≫ (tensorLeftComp W b' c').inv) ≫
        (α_ _ _ _).inv ≫
        ((tensorLeftComp W a b').hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ m) ≫ (tensorLeftComp W a' b'').inv) ▷ (𝟙 W ⊗ₘ c') ≫
        (α_ _ _ _).hom =
      (𝟙 W ⊗ₘ a) ◁ (tensorLeftComp W b c).hom ≫ (tensorLeftComp W a (b ≫ c)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (a ◁ n ≫ (α_ a b' c').inv ≫ m ▷ c' ≫ (α_ a' b'' c').hom)) ≫
        (tensorLeftComp W a' (b'' ≫ c')).inv ≫ (𝟙 W ⊗ₘ a') ◁ (tensorLeftComp W b'' c').inv := by
  have h := Pseudofunctor.map₂_paste₂₂ (tensorLeft W) n m
  simp only [tensorLeft_map, tensorLeft_map₂, tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at h
  exact h

end TensorLeftShapes

section TensorLeftShapes

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- `Pseudofunctor.map₂_fuse_pass_split` for `U_W ⊗ −` in the letters of the generated cells. -/
theorem tensorLeft_fuse_pass_split (W : B) {P Q R S U V : B} {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ S} {d : P ⟶ R}
    {c₀ : P ⟶ U} {e : U ⟶ S} {g : U ⟶ V} {h : V ⟶ S} (θ₁ : a ≫ b ⟶ d) (θ₂ : d ≫ c ⟶ c₀ ≫ e) (θ₃ : e ⟶ g ≫ h) :
    (tensorLeftComp W a b).hom ▷ (𝟙 W ⊗ₘ c) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ₁) ▷ (𝟙 W ⊗ₘ c) ≫
        (tensorLeftComp W d c).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ₂) ≫ (tensorLeftComp W c₀ e).inv ≫
        (𝟙 W ⊗ₘ c₀) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ₃) ≫ (𝟙 W ⊗ₘ c₀) ◁ (tensorLeftComp W g h).inv =
      (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ a) ◁ (tensorLeftComp W b c).hom ≫ (tensorLeftComp W a (b ≫ c)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((α_ a b c).inv ≫ θ₁ ▷ c ≫ θ₂ ≫ c₀ ◁ θ₃)) ≫
        (tensorLeftComp W c₀ (g ≫ h)).inv ≫ (𝟙 W ⊗ₘ c₀) ◁ (tensorLeftComp W g h).inv := by
  have h := Pseudofunctor.map₂_fuse_pass_split (tensorLeft W) θ₁ θ₂ θ₃
  simp only [tensorLeft_map, tensorLeft_map₂, tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at h
  exact h

/-- The counit `Φ ⊙ Φ• ≅ U` of the sink re-nesting, inverted, in the letters of the unnesting: the unit of
`a_{y₁,y₂⊗r,Y}`, the whiskered unit of `a_{y₂,r,Y}` under it. -/
theorem sinkNestCounitF_inv_eq (y₁ y₂ r Y : B) :
    (sinkNestCounitF y₁ y₂ r Y).inv =
      (assocUnit y₁ (y₂ ⊗ r) Y).hom ≫ assoc y₁ (y₂ ⊗ r) Y ◁ ((λ_ _).inv ≫
        (whiskerLeftEquivUnit y₁ (assocUnit y₂ r Y)).hom ▷ assocInv y₁ (y₂ ⊗ r) Y ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv := by
  simp only [sinkNestCounitF, whiskerLeftEquivUnit, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, tlWhisk,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

/-- The pseudonaturality cell of `a` as the mate of that of `a•` (`assocNat_inv_eq` inverted): insert `a ⊙ a•` by the
unit at the source, apply `(a•)_{(f,g,h)}⁻¹`, remove `a• ⊙ a` by the counit at the target. -/
theorem assocNat_hom_eq {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocNat f g h).hom =
      𝟙 _ ⊗≫ (assocUnit X Y Z).hom ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ⊗≫
        assoc X Y Z ◁ ((assocInvNat f g h).inv ▷ assoc X' Y' Z') ⊗≫
        assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').hom) ⊗≫ 𝟙 _ := by
  rw [← cancel_epi (assocNat f g h).inv, Iso.inv_hom_id, assocNat_inv_eq]
  symm
  calc _ = 𝟙 _ ⊗≫ assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv) ⊗≫
          assoc X Y Z ◁ ((assocInvNat f g h).hom ▷ assoc X' Y' Z') ⊗≫
          ((assocUnit X Y Z).inv ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ≫
            (assocUnit X Y Z).hom ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z')) ⊗≫
          assoc X Y Z ◁ ((assocInvNat f g h).inv ▷ assoc X' Y' Z') ⊗≫
          assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv) ⊗≫
          assoc X Y Z ◁ ((assocInvNat f g h).hom ▷ assoc X' Y' Z' ≫ (assocInvNat f g h).inv ▷ assoc X' Y' Z') ⊗≫
          assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').hom) ⊗≫ 𝟙 _ := by
        rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv ≫
          (f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').hom) ⊗≫ 𝟙 _ := by
        rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = _ := by
        rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id]
        bicategory

end TensorLeftShapes

section S1

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The nested whiskered unit `whiskerLeftEquivUnit y₁ (whiskerLeftEquivUnit y₂ η)` in the letters of `sinkBottomPast_id`
and `sinkBottomPast_comp`: the inverse unit constraints, `U ⊗ (U ⊗ η)`, the inverse tensorators. -/
theorem whiskerLeftEquivUnit_nest_hom (y₁ y₂ : B) {R R' : B} {E : R ⟶ R'} {E' : R' ⟶ R} (η : 𝟙 R ≅ E ≫ E') :
    (whiskerLeftEquivUnit y₁ (whiskerLeftEquivUnit y₂ η)).hom =
      (tlWhisk y₁ ((tensorFun B).mapId (y₂, R)) ≪≫ (tensorFun B).mapId (y₁, y₂ ⊗ R)).inv ≫
        (tlWhisk y₁ (tlWhisk y₂ η)).hom ≫ (tlComp₂₁ y₁ (tensorLeftComp y₂ E E')).inv := by
  simp only [whiskerLeftEquivUnit, tlWhisk, tlComp₂₁, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rw [map₂_id_prod_comp, map₂_id_prod_comp]
  simp only [Category.assoc]

/-- **The sink carried past an event and back is the unit**: for `η : U ≅ E ⊙ E'`, the inverse carries past `E` then past
`E'` compose to `η⁻¹` on the rest and the nested whiskered unit `U ⊗ (U ⊗ η)` on the pair (`sinkBottomPast_comp`,
`sinkBottomPast_natural_right` at `η⁻¹`, `sinkBottomPast_id`). -/
theorem sinkBottomPast_inv_inv_unit {R R' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E : R ⟶ R'} {E' : R' ⟶ R}
    (η : 𝟙 R ≅ E ≫ E') :
    (sinkBottomPast F E).inv ▷ E' ≫ (α_ _ _ _).hom ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (sinkBottomPast F E').inv =
      (α_ _ _ _).hom ≫ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ◁ η.inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (whiskerLeftEquivUnit y₁ (whiskerLeftEquivUnit y₂ η)).hom ▷ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≫
        (α_ _ _ _).hom := by
  have h₃ : (squarePaste (sinkBottomPast F E) (sinkBottomPast F E')).inv =
      (sinkBottomPast F (E ≫ E')).inv ≫
        (tlComp₂₁ y₁ (tensorLeftComp y₂ E E')).inv ▷ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) := by
    rw [sinkBottomPast_comp]
    simp only [Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc, ← comp_whiskerRight,
      Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  have h₂ := sinkBottomPast_natural_right F η.inv
  rw [sinkBottomPast_id] at h₂
  have e : (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 y₂) ×ₘ η.inv)) =
      (tlWhisk y₁ (tlWhisk y₂ η)).inv := by
    simp only [tlWhisk, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  rw [e] at h₂
  have h₄ : (sinkBottomPast F (E ≫ E')).inv =
      (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ◁ η.inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        ((tlWhisk y₁ ((tensorFun B).mapId (y₂, R)) ≪≫ (tensorFun B).mapId (y₁, y₂ ⊗ R)).inv ≫
          (tlWhisk y₁ (tlWhisk y₂ η)).hom) ▷ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) := by
    rw [← cancel_epi (sinkBottomPast F (E ≫ E')).hom, Iso.hom_inv_id, ← Category.assoc, ← h₂]
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, comp_whiskerRight,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight]
  have h₅ : (sinkBottomPast F E).inv ▷ E' ≫ (α_ _ _ _).hom ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ◁ (sinkBottomPast F E').inv =
      (α_ _ _ _).hom ≫ (squarePaste (sinkBottomPast F E) (sinkBottomPast F E')).inv ≫ (α_ _ _ _).hom := by
    simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h₅, h₃, h₄, whiskerLeftEquivUnit_nest_hom]
  simp only [Category.assoc, comp_whiskerRight]

end S1

section Natural

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- `− ⊗ k` carries a modification (`IsModif.map₂` of `⊗` at the identity square of `k`; the right twin of
`tlWhisk_isModif`). -/
theorem whiskerNatRight_isModif {Y Y' Z Z' : B} {x : Y ⟶ Y'} {s s' : Y' ⟶ Z'} {t t' : Y ⟶ Z} {y : Z ⟶ Z'}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ') {D D' : B}
    (k : D ⟶ D') :
    IsModif (whiskerNatRight n k) (whiskerNatRight n' k)
      ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 D'))) ((tensorFun B).map₂ (θ' ×ₘ 𝟙 (𝟙 D))) := by
  rw [whiskerNatRight_eq_postNat, whiskerNatRight_eq_postNat]
  exact IsModif.map₂ (tensorFun B) (h.prod (IsModif.id (ρ_ k ≪≫ (λ_ k).symm)))

/-- **`corePass` is natural in its content**: along `η : W ⟶ W'` the passes of `W` and `W'` through the crossing form a
modification with `U_z ⊗ (η ⊗ U_T)` and `η ⊗ U_{z⊗T}` as the 2-cells (G2 for `a•`, `b`, `a`, pasted). -/
theorem corePass_natural {X X' : B} {W W' : X ⟶ X'} (η : W ⟶ W') (z T : B) :
    IsModif (corePass W z T) (corePass W' z T)
      ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 T))))
      ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 (z ⊗ T)))) := by
  -- (S1n) `a•`: G2 at `η ×ₘ (𝟙 ×ₘ 𝟙)`, the unit constraint `tensorIdRight` on the lower side
  have h₁ : IsModif (assocInvPass W z T) (assocInvPass W' z T)
      ((tensorFun B).map₂ ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 z)) ×ₘ 𝟙 (𝟙 T)))
      ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 (z ⊗ T)))) := by
    have h := (Pseudofunctor.StrongTrans.naturality_naturality_isModif (assocEquiv B).inv
      (η ×ₘ (𝟙 (𝟙 z) ×ₘ 𝟙 (𝟙 T)) : (W ×ₘ (𝟙 z ×ₘ 𝟙 T)) ⟶ (W' ×ₘ (𝟙 z ×ₘ 𝟙 T)))).conjLower
      (tensorIdRight W z T) (tensorIdRight W' z T)
    rw [assocSource_map₂, assocTarget_map₂] at h
    have e : (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ 𝟙 (𝟙 T)) = 𝟙 (𝟙 z ⊗ₘ 𝟙 T) := (tensorFun B).map₂_id (𝟙 z ×ₘ 𝟙 T)
    have h' : IsModif (assocInvPass W z T) (assocInvPass W' z T)
        ((tensorFun B).map₂ ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 z)) ×ₘ 𝟙 (𝟙 T)))
        ((tensorIdRight W z T).inv ≫ (tensorFun B).map₂ (η ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ 𝟙 (𝟙 T))) ≫
          (tensorIdRight W' z T).hom) := h
    rw [e, tensorIdRight_natural, Iso.inv_hom_id_assoc] at h'
    exact h'
  -- (S2n) `b`: `braidNat_natural_inv`, whiskered by `U_T`
  have h₂ : IsModif (braidNat W (𝟙 z)).symm (braidNat W' (𝟙 z)).symm
      ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ η)) ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 z))) := by
    unfold IsModif
    simp only [Iso.symm_hom]
    exact braidNat_natural_inv η (𝟙 (𝟙 z))
  have h₂' := whiskerNatRight_isModif h₂ (𝟙 T)
  -- (S3n) `a`: G2 at `𝟙 ×ₘ (η ×ₘ 𝟙)`
  have h₃ := Pseudofunctor.StrongTrans.naturality_naturality_isModif (assocEquiv B).hom
    (𝟙 (𝟙 z) ×ₘ (η ×ₘ 𝟙 (𝟙 T)) : (𝟙 z ×ₘ (W ×ₘ 𝟙 T)) ⟶ (𝟙 z ×ₘ (W' ×ₘ 𝟙 T)))
  rw [assocSource_map₂, assocTarget_map₂] at h₃
  have h₃' : IsModif (assocPass W z T) (assocPass W' z T)
      ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 T))))
      ((tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ η) ×ₘ 𝟙 (𝟙 T))) := h₃
  exact IsModif.squarePaste h₁ (IsModif.squarePaste h₂' h₃')

end Natural

section Slides

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option maxHeartbeats 1000000 in
/-- **`slotOverT` is natural in the slot content**: the slot of `Z'` passing the crossing after the rewriting `e : Z ≅ Z'` of
the content is the slot of `Z` passing, then the rewriting under `U_z ⊗ −`. -/
theorem slotOverT_natural {y₁ y₂ : B} {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (e : Z ≅ Z') (z T : B) :
    whiskerRightIso (slotIso e (z ⊗ T)) (crossOverT y₁ y₂ z T) ≪≫ slotOverT Z' z T =
      slotOverT Z z T ≪≫ whiskerLeftIso (crossOverT y₁ y₂ z T) (tlWhisk z (slotIso e T)) := by
  have hn := corePass_natural e.hom z T
  unfold IsModif at hn
  have hn' : (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 (z ⊗ T))) ▷ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ≫ (corePass Z' z T).inv = (corePass Z z T).inv ≫ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 T))) := by
    rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]
  have hu : (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 T)) ▷ assoc y₁ y₂ T ≫ (λ_ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫
        (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom =
      ((λ_ ((Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫
        (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom) ≫ assoc y₁ y₂ T ◁ (assocInv y₁ y₂ T ◁ ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 T)) ▷ assoc y₁ y₂ T)) := by
    calc _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 T)) ▷ assoc y₁ y₂ T) ≫ (assocUnit y₁ y₂ T).hom ▷ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ⊗≫ 𝟙 _ := by
            bicategory
      _ = 𝟙 _ ⊗≫ ((assocUnit y₁ y₂ T).hom ▷ ((Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (assoc y₁ y₂ T ≫ assocInv y₁ y₂ T) ◁ ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 T)) ▷ assoc y₁ y₂ T)) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
      _ = _ := by
            bicategory
  have hr : (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (assoc y₁ y₂ T ◁ (assocInv y₁ y₂ T ◁ ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 T)) ▷ assoc y₁ y₂ T)))) ≫ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv =
      (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (assocInv y₁ y₂ T ◁ ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 T)) ▷ assoc y₁ y₂ T))) := by
    rw [Iso.comp_inv_eq, Category.assoc, DualPair.tensorLeftComp_natural_right, Iso.inv_hom_id_assoc]
  ext
  rw [slotOverT_eq_core, slotOverT_eq_core]
  simp only [slotIso, tlWhisk, tlComp₂₂, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.assoc, whiskerLeft_comp]
  calc _ = 𝟙 _ ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 (z ⊗ T))) ▷ ((assoc y₁ y₂ (z ⊗ T) ≫ assocInv y₁ y₂ (z ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T))) ≫ (Z' ⊗ₘ 𝟙 (z ⊗ T)) ◁ ((assocUnit y₁ y₂ (z ⊗ T)).inv ▷ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T)))) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((corePass Z' z T).inv ▷ (𝟙 z ⊗ₘ assoc y₁ y₂ T)) ⊗≫
          (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (Z' ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom)) ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((Z ⊗ₘ 𝟙 (z ⊗ T)) ◁ ((assocUnit y₁ y₂ (z ⊗ T)).inv ▷ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T))) ≫ (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 (z ⊗ T))) ▷ (𝟙 _ ≫ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T)))) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((corePass Z' z T).inv ▷ (𝟙 z ⊗ₘ assoc y₁ y₂ T)) ⊗≫
          (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (Z' ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom)) ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T))) ◁ ((assocUnit y₁ y₂ (z ⊗ T)).inv ▷ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T))) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ (((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 (z ⊗ T))) ▷ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ≫ (corePass Z' z T).inv) ▷ (𝟙 z ⊗ₘ assoc y₁ y₂ T)) ⊗≫
          (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (Z' ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom)) ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T))) ◁ ((assocUnit y₁ y₂ (z ⊗ T)).inv ▷ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T))) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ (((corePass Z z T).inv ≫ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 T)))) ▷ (𝟙 z ⊗ₘ assoc y₁ y₂ T)) ⊗≫
          (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (Z' ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom)) ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ⊗≫ 𝟙 _ := by
        rw [hn']
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T))) ◁ ((assocUnit y₁ y₂ (z ⊗ T)).inv ▷ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T))) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((corePass Z z T).inv ▷ (𝟙 z ⊗ₘ assoc y₁ y₂ T)) ⊗≫
          (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 T))) ▷ (𝟙 z ⊗ₘ assoc y₁ y₂ T) ≫ (tensorLeftComp z (Z' ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom) ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom)) ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T))) ◁ ((assocUnit y₁ y₂ (z ⊗ T)).inv ▷ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T))) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((corePass Z z T).inv ▷ (𝟙 z ⊗ₘ assoc y₁ y₂ T)) ⊗≫
          (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorLeftComp z (Z ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 T)) ▷ assoc y₁ y₂ T))) ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom)) ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ⊗≫ 𝟙 _ := by
        rw [DualPair.tensorLeftComp_natural_left]
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T))) ◁ ((assocUnit y₁ y₂ (z ⊗ T)).inv ▷ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T))) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((corePass Z z T).inv ▷ (𝟙 z ⊗ₘ assoc y₁ y₂ T)) ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (Z ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom ⊗≫
          (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 T)) ▷ assoc y₁ y₂ T)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom))) ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T))) ◁ ((assocUnit y₁ y₂ (z ⊗ T)).inv ▷ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T))) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((corePass Z z T).inv ▷ (𝟙 z ⊗ₘ assoc y₁ y₂ T)) ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (Z ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom ⊗≫
          (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (assoc y₁ y₂ T ◁ (assocInv y₁ y₂ T ◁ ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 T)) ▷ assoc y₁ y₂ T))))) ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ⊗≫ 𝟙 _ := by
        rw [← map₂_id_prod_comp, hu, map₂_id_prod_comp]
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T))) ◁ ((assocUnit y₁ y₂ (z ⊗ T)).inv ▷ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T))) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((corePass Z z T).inv ▷ (𝟙 z ⊗ₘ assoc y₁ y₂ T)) ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (Z ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom)) ⊗≫
          (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (assoc y₁ y₂ T ◁ (assocInv y₁ y₂ T ◁ ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 T)) ▷ assoc y₁ y₂ T)))) ≫ (tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (Z' ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T))) ◁ ((assocUnit y₁ y₂ (z ⊗ T)).inv ▷ (assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T))) ⊗≫ assocInv y₁ y₂ (z ⊗ T) ◁ ((corePass Z z T).inv ▷ (𝟙 z ⊗ₘ assoc y₁ y₂ T)) ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorLeftComp z (Z ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).hom ⊗≫ (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (assocUnit y₁ y₂ T).hom ▷ ((Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ (α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) ((Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).hom)) ⊗≫
          (((assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T) ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T)) ≫ assoc z (y₁ ⊗ y₂) T) ◁ ((tensorLeftComp z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)).inv ≫ (𝟙 z ⊗ₘ assoc y₁ y₂ T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (assocInv y₁ y₂ T ◁ ((tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 T)) ▷ assoc y₁ y₂ T)))) ⊗≫ 𝟙 _ := by
        rw [hr]
    _ = _ := by
        bicategory

end Slides


namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

section UnnestT


set_option maxHeartbeats 1000000 in
/-- **The unnesting identity at the rest `T`** (the content of `zsOpen_unnest_under` before `U_z ⊗ −`): the last letters of
the two bricks are the fuse of the two contents, the insertion `a ⊙ a•` and the unnesting `slotEventsUnnest` at `T`. The
sink letter is the sink half of the unnesting with the re-nesting merged (`sinkNestCounitF_inv_eq`, the tensorator), the
source letter is the source half conjugated by the unit of `a` (`assocNat_hom_eq`); the fuse cancels after an
interchange with the unit, the tensorator passes the two `a•`-letters by one more. -/
theorem zsOpen_unnest_base (d : TwoDualizableData A) (T : B) :
    𝟙 ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T) ⊗≫
        ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ◁ (sinkAcrossZ7Core d.coevDual (A ⊗ d.dual) T (assoc A d.dual T)).hom ⊗≫
        (srcAcrossZ7Core d.evDual A d.dual T).hom ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        𝟙 (assoc A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) =
      𝟙 ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T) ⊗≫
        (tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).hom ▷ assoc A d.dual T ⊗≫
        ((λ_ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).inv ≫ (assocUnit A d.dual T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ≫ (α_ (assoc A d.dual T) (assocInv A d.dual T) ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).hom) ⊗≫
        assoc A d.dual T ◁ (d.slotEventsUnnest T).hom ⊗≫
        𝟙 (assoc A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) := by
  have hR : 𝟙 ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T) ⊗≫
        (tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).hom ▷ assoc A d.dual T ⊗≫
        ((λ_ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).inv ≫ (assocUnit A d.dual T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ≫ (α_ (assoc A d.dual T) (assocInv A d.dual T) ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).hom) ⊗≫
        assoc A d.dual T ◁ (d.slotEventsUnnest T).hom ⊗≫
        𝟙 (assoc A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) =
      𝟙 ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T) ⊗≫
        (assocUnit A d.dual T).hom ▷ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)) ⊗≫
        (assoc A d.dual T ≫ assocInv A d.dual T) ◁ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ d.dual)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ d.dual) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ d.dual) T).inv ▷ assoc A d.dual T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ (sinkBottomPast d.coevDual (assoc A d.dual T)).inv ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ◁ (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) T) (𝟙 d.dual ⊗ₘ assoc A d.dual T)).hom) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))))) ⊗≫
        ((assoc A d.dual T) ◁ ((assocInvNat (𝟙 A) (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 T)).inv ▷ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))))) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        ((assoc A d.dual T) ◁ ((𝟙 A ⊗ₘ ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T)) ◁ ((assocCounit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))))) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorLeftComp A ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T))).hom) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual d.dual T).inv)) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        𝟙 (assoc A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) := by
    simp only [slotEventsUnnest, slotSinkEventUnnestL, slotSrcEventUnnestL, tensorLeftComp₃, tlWhisk,
      bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    calc _ = 𝟙 ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T) ⊗≫
        ((tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).hom ▷ assoc A d.dual T ⊗≫ ((assocUnit A d.dual T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ≫ (assoc A d.dual T ≫ assocInv A d.dual T) ◁ ((tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).inv ▷ assoc A d.dual T))) ⊗≫
        (assoc A d.dual T ≫ assocInv A d.dual T) ◁ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ d.dual)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ d.dual) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ d.dual) T).inv ▷ assoc A d.dual T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ (sinkBottomPast d.coevDual (assoc A d.dual T)).inv ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))))) ⊗≫
        (assoc A d.dual T) ◁ ((((assocInvNat (𝟙 A) (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 T)).inv ▷ assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T)) ◁ (assocCounit A (d.dual ⊗ (A ⊗ d.dual)) T).hom) ▷ ((𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T))) ≫ ((𝟙 A ⊗ₘ ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T)) ≫ 𝟙 (A ⊗ ((d.dual ⊗ (A ⊗ d.dual)) ⊗ T))) ◁ (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) T) (𝟙 d.dual ⊗ₘ assoc A d.dual T)).hom) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorLeftComp A ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T))).hom) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual d.dual T).inv)) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        𝟙 (assoc A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) := by
          bicategory
      _ = 𝟙 ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T) ⊗≫
        ((tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).hom ▷ assoc A d.dual T ⊗≫ ((assocUnit A d.dual T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ≫ (assoc A d.dual T ≫ assocInv A d.dual T) ◁ ((tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).inv ▷ assoc A d.dual T))) ⊗≫
        (assoc A d.dual T ≫ assocInv A d.dual T) ◁ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ d.dual)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ d.dual) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ d.dual) T).inv ▷ assoc A d.dual T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ (sinkBottomPast d.coevDual (assoc A d.dual T)).inv ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))))) ⊗≫
        (assoc A d.dual T) ◁ ((((assocInv A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) T) (𝟙 d.dual ⊗ₘ assoc A d.dual T)).hom ≫ ((assocInvNat (𝟙 A) (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 T)).inv ▷ assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T)) ◁ (assocCounit A (d.dual ⊗ (A ⊗ d.dual)) T).hom) ▷ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorLeftComp A ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T))).hom) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual d.dual T).inv)) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        𝟙 (assoc A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) := by
          rw [← whisker_exchange ((assocInvNat (𝟙 A) (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 T)).inv ▷ assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T)) ◁ (assocCounit A (d.dual ⊗ (A ⊗ d.dual)) T).hom) (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) T) (𝟙 d.dual ⊗ₘ assoc A d.dual T)).hom]
      _ = 𝟙 ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T) ⊗≫
        ((tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).hom ▷ assoc A d.dual T ⊗≫ (𝟙 ((A ⊗ d.dual) ⊗ T) ◁ ((tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).inv ▷ assoc A d.dual T) ≫ (assocUnit A d.dual T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T))) ⊗≫
        (assoc A d.dual T ≫ assocInv A d.dual T) ◁ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ d.dual)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ d.dual) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ d.dual) T).inv ▷ assoc A d.dual T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ (sinkBottomPast d.coevDual (assoc A d.dual T)).inv ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))))) ⊗≫
        (assoc A d.dual T) ◁ ((((assocInv A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) T) (𝟙 d.dual ⊗ₘ assoc A d.dual T)).hom ≫ ((assocInvNat (𝟙 A) (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 T)).inv ▷ assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T)) ◁ (assocCounit A (d.dual ⊗ (A ⊗ d.dual)) T).hom) ▷ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorLeftComp A ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T))).hom) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual d.dual T).inv)) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        𝟙 (assoc A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) := by
          rw [← whisker_exchange (assocUnit A d.dual T).hom ((tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).inv ▷ assoc A d.dual T)]
      _ = 𝟙 ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T) ⊗≫
        ((((tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).hom ▷ assoc A d.dual T ≫ (tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).inv ▷ assoc A d.dual T) ≫ (λ_ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T)).inv) ⊗≫ (assocUnit A d.dual T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T)) ⊗≫
        (assoc A d.dual T ≫ assocInv A d.dual T) ◁ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ d.dual)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ d.dual) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ d.dual) T).inv ▷ assoc A d.dual T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ (sinkBottomPast d.coevDual (assoc A d.dual T)).inv ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))))) ⊗≫
        (assoc A d.dual T) ◁ ((((assocInv A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) T) (𝟙 d.dual ⊗ₘ assoc A d.dual T)).hom ≫ ((assocInvNat (𝟙 A) (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 T)).inv ▷ assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T)) ◁ (assocCounit A (d.dual ⊗ (A ⊗ d.dual)) T).hom) ▷ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorLeftComp A ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T))).hom) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual d.dual T).inv)) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        𝟙 (assoc A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) := by
          bicategory
      _ = 𝟙 ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T) ⊗≫
        (assocUnit A d.dual T).hom ▷ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)) ⊗≫
        (assoc A d.dual T ≫ assocInv A d.dual T) ◁ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ d.dual)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ d.dual) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ d.dual) T).inv ▷ assoc A d.dual T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ (sinkBottomPast d.coevDual (assoc A d.dual T)).inv ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))))) ⊗≫
        (assoc A d.dual T) ◁ ((((assocInv A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) T) (𝟙 d.dual ⊗ₘ assoc A d.dual T)).hom ≫ ((assocInvNat (𝟙 A) (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 T)).inv ▷ assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T)) ◁ (assocCounit A (d.dual ⊗ (A ⊗ d.dual)) T).hom) ▷ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorLeftComp A ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T))).hom) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual d.dual T).inv)) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        𝟙 (assoc A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) := by
          rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
          bicategory
      _ = _ := by
          bicategory
  rw [hR]
  simp only [sinkAcrossZ7Core, srcAcrossZ7Core, tlComp₂₁, tlWhisk, srcAt, srcNest, sinkNestF, sinkNestInvF, sinkAtF,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [sinkNestCounitF_inv_eq, assocNat_hom_eq]
  calc _ = 𝟙 ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T) ⊗≫
        (𝟙 ((A ⊗ d.dual) ⊗ T) ◁ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ d.dual)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ d.dual) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ d.dual) T).inv ▷ assoc A d.dual T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ (sinkBottomPast d.coevDual (assoc A d.dual T)).inv ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ◁ (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) T) (𝟙 d.dual ⊗ₘ assoc A d.dual T)).hom) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))))) ≫ (assocUnit A d.dual T).hom ▷ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))))) ⊗≫
        ((assoc A d.dual T) ◁ ((assocInvNat (𝟙 A) (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 T)).inv ▷ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))))) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        ((assoc A d.dual T) ◁ ((𝟙 A ⊗ₘ ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T)) ◁ ((assocCounit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))))) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorLeftComp A ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T))).hom) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual d.dual T).inv)) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        𝟙 (assoc A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) := by
        bicategory
    _ = 𝟙 ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T) ⊗≫
        ((assocUnit A d.dual T).hom ▷ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)) ≫ (assoc A d.dual T ≫ assocInv A d.dual T) ◁ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ d.dual)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ d.dual) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ d.dual) T).inv ▷ assoc A d.dual T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ (sinkBottomPast d.coevDual (assoc A d.dual T)).inv ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ◁ (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) T) (𝟙 d.dual ⊗ₘ assoc A d.dual T)).hom) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))))) ⊗≫
        ((assoc A d.dual T) ◁ ((assocInvNat (𝟙 A) (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 T)).inv ▷ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))))) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        ((assoc A d.dual T) ◁ ((𝟙 A ⊗ₘ ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T)) ◁ ((assocCounit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))))) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorLeftComp A ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T))).hom) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        ((assoc A d.dual T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual d.dual T).inv)) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        𝟙 (assoc A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) := by
        rw [whisker_exchange (assocUnit A d.dual T).hom (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ d.dual)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ d.dual) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ d.dual) T).inv ▷ assoc A d.dual T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T)) ◁ (sinkBottomPast d.coevDual (assoc A d.dual T)).inv ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ◁ (tensorLeftComp A (assoc d.dual (A ⊗ d.dual) T) (𝟙 d.dual ⊗ₘ assoc A d.dual T)).hom) ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))))]
    _ = _ := by
        bicategory

set_option maxHeartbeats 1000000 in
/-- **The unnesting identity at the rest `T` under `U_z ⊗ −`**: the last letters of the two bricks (`sinkAcrossZ7F`,
`srcAcrossZ7F`) are the fuse of the two contents under `U_z ⊗ −`, the insertion `a ⊙ a•` of the slot block
(`slotOverT`'s unit cell), the regrouping and the unnesting `slotEventsUnnest` at `T`. -/
theorem zsOpen_unnest_under (d : TwoDualizableData A) (z T : B) :
    𝟙 ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ assoc A d.dual T)) ⊗≫ (𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ◁ (sinkAcrossZ7F d.coevDual (A ⊗ d.dual) z T (assoc A d.dual T)).hom ⊗≫
        (srcAcrossZ7F d.evDual A d.dual z T).hom ▷ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))) ⊗≫ 𝟙 ((𝟙 z ⊗ₘ assoc A d.dual T) ≫ (𝟙 z ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T)))) ≫ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) =
      𝟙 ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ assoc A d.dual T)) ⊗≫ (tensorLeftComp z ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)).hom ▷ (𝟙 z ⊗ₘ assoc A d.dual T) ⊗≫
        (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).hom) ▷ (𝟙 z ⊗ₘ assoc A d.dual T) ⊗≫
        (tensorLeftComp z (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) (assoc A d.dual T)).hom ⊗≫
        (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).inv ≫
          (assocUnit A d.dual T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ≫
          (α_ (assoc A d.dual T) (assocInv A d.dual T) ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).hom)) ⊗≫
        (tensorLeftComp z (assoc A d.dual T) (assocInv A d.dual T ≫ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).inv ⊗≫
        (𝟙 z ⊗ₘ assoc A d.dual T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (d.slotEventsUnnest T).hom) ⊗≫
        (𝟙 z ⊗ₘ assoc A d.dual T) ◁ (tensorLeftComp z (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))).inv ⊗≫ 𝟙 ((𝟙 z ⊗ₘ assoc A d.dual T) ≫ (𝟙 z ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T)))) ≫ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) := by
  rw [sinkAcrossZ7F_eq_tlComp₂₂, srcAcrossZ7F_eq_tlComp₂₂]
  have hX : (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ◁ (sinkAcrossZ7Core d.coevDual (A ⊗ d.dual) T (assoc A d.dual T)).hom ≫ (α_ _ _ _).inv ≫ (srcAcrossZ7Core d.evDual A d.dual T).hom ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ≫ (α_ _ _ _).hom) = ((α_ _ _ _).inv ≫ (tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).hom ▷ assoc A d.dual T ≫ ((λ_ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).inv ≫ (assocUnit A d.dual T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ≫ (α_ (assoc A d.dual T) (assocInv A d.dual T) ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).hom) ≫ assoc A d.dual T ◁ (d.slotEventsUnnest T).hom) := by
    have h := zsOpen_unnest_base d T
    calc _ = (α_ _ _ _).inv ≫ (𝟙 ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T) ⊗≫
        ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ◁ (sinkAcrossZ7Core d.coevDual (A ⊗ d.dual) T (assoc A d.dual T)).hom ⊗≫
        (srcAcrossZ7Core d.evDual A d.dual T).hom ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ⊗≫
        𝟙 (assoc A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))))) := by
          bicategory
      _ = (α_ _ _ _).inv ≫ (𝟙 ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ assoc A d.dual T) ⊗≫
        (tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).hom ▷ assoc A d.dual T ⊗≫
        ((λ_ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).inv ≫ (assocUnit A d.dual T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ≫ (α_ (assoc A d.dual T) (assocInv A d.dual T) ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).hom) ⊗≫
        assoc A d.dual T ◁ (d.slotEventsUnnest T).hom ⊗≫
        𝟙 (assoc A d.dual T ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))))) := by
          rw [h]
      _ = _ := by
          bicategory
  simp only [tlComp₂₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    sinkAtF, srcAt, srcNest]
  calc _ = 𝟙 ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ assoc A d.dual T)) ⊗≫
        ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ◁ ((tensorLeftComp z (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) (assoc A d.dual T)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (sinkAcrossZ7Core d.coevDual (A ⊗ d.dual) T (assoc A d.dual T)).hom) ≫ (tensorLeftComp z ((assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T))))) ((assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))).inv) ≫ (α_ _ _ _).inv ≫ ((tensorLeftComp z (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ((assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) T ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (srcAcrossZ7Core d.evDual A d.dual T).hom) ≫ (tensorLeftComp z (assoc A d.dual T) ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))))).inv) ▷ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))) ≫ (α_ _ _ _).hom) ⊗≫
        𝟙 ((𝟙 z ⊗ₘ assoc A d.dual T) ≫ (𝟙 z ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T)))) ≫ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) := by
        bicategory
    _ = 𝟙 ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ assoc A d.dual T)) ⊗≫
        ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ◁ (tensorLeftComp z (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) (assoc A d.dual T)).hom ≫ (tensorLeftComp z (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ((((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T) ◁ (sinkAcrossZ7Core d.coevDual (A ⊗ d.dual) T (assoc A d.dual T)).hom ≫ (α_ _ _ _).inv ≫ (srcAcrossZ7Core d.evDual A d.dual T).hom ▷ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))) ≫ (α_ _ _ _).hom)) ≫ (tensorLeftComp z (assoc A d.dual T) (((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))))).inv ≫ (𝟙 z ⊗ₘ assoc A d.dual T) ◁ (tensorLeftComp z ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T)))) ((assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))).inv) ⊗≫
        𝟙 ((𝟙 z ⊗ₘ assoc A d.dual T) ≫ (𝟙 z ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T)))) ≫ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) := by
        rw [tensorLeft_paste₂₂]
    _ = 𝟙 ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ assoc A d.dual T)) ⊗≫
        ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ◁ (tensorLeftComp z (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) (assoc A d.dual T)).hom ≫ (tensorLeftComp z (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ((((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((α_ _ _ _).inv ≫ (tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).hom ▷ assoc A d.dual T ≫ ((λ_ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).inv ≫ (assocUnit A d.dual T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ≫ (α_ (assoc A d.dual T) (assocInv A d.dual T) ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).hom) ≫ assoc A d.dual T ◁ (d.slotEventsUnnest T).hom)) ≫ (tensorLeftComp z (assoc A d.dual T) (((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))))).inv ≫ (𝟙 z ⊗ₘ assoc A d.dual T) ◁ (tensorLeftComp z ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T)))) ((assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))).inv) ⊗≫
        𝟙 ((𝟙 z ⊗ₘ assoc A d.dual T) ≫ (𝟙 z ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T)))) ≫ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) := by
        rw [hX]
    _ = 𝟙 ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ assoc A d.dual T)) ⊗≫
        ((α_ _ _ _).hom ≫ (𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ◁ (tensorLeftComp z (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) (assoc A d.dual T)).hom ≫ (tensorLeftComp z (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ((((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((α_ _ _ _).inv ≫ (tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).hom ▷ assoc A d.dual T ≫ ((λ_ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).inv ≫ (assocUnit A d.dual T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ≫ (α_ (assoc A d.dual T) (assocInv A d.dual T) ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).hom) ≫ assoc A d.dual T ◁ (d.slotEventsUnnest T).hom)) ≫ (tensorLeftComp z (assoc A d.dual T) (((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T)))))).inv ≫ (𝟙 z ⊗ₘ assoc A d.dual T) ◁ (tensorLeftComp z ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T)))) ((assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))).inv) ⊗≫
        𝟙 ((𝟙 z ⊗ₘ assoc A d.dual T) ≫ (𝟙 z ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T)))) ≫ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) := by
        bicategory
    _ = 𝟙 ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ assoc A d.dual T)) ⊗≫
        ((tensorLeftComp z (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 T)) (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 T))).hom ▷ (𝟙 z ⊗ₘ assoc A d.dual T) ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (tensorRightComp (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) T).hom) ▷ (𝟙 z ⊗ₘ assoc A d.dual T) ≫ (tensorLeftComp z ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T)) (assoc A d.dual T)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).inv ≫ (assocUnit A d.dual T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T) ≫ (α_ (assoc A d.dual T) (assocInv A d.dual T) ((((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T)).hom)) ≫ (tensorLeftComp z (assoc A d.dual T) ((assocInv A d.dual T ≫ (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ⊗ₘ 𝟙 T) ≫ assoc A d.dual T))).inv ≫ (𝟙 z ⊗ₘ assoc A d.dual T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (d.slotEventsUnnest T).hom) ≫ (𝟙 z ⊗ₘ assoc A d.dual T) ◁ (tensorLeftComp z ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T)))) ((assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))).inv) ⊗≫
        𝟙 ((𝟙 z ⊗ₘ assoc A d.dual T) ≫ (𝟙 z ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ assoc d.dual A (d.dual ⊗ T)))) ≫ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ T))) ≫ lunit (A ⊗ (d.dual ⊗ T))))) := by
        rw [← tensorLeft_fuse_pass_split]
    _ = _ := by
        bicategory

end UnnestT

end TwoDualizableData

end

end Cattrace
