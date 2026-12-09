import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlideTailNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.OpenBlock
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest

/-!
# The W-bundle sink brick is natural in its strand (part `SlotUnitForms.SinkBrickStrandNat`)

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G2, 2026-10-26, for the side-B walk block `g1eBSq28Blk469`:
`swap:C7,P`, `box_across_cross:s3,P`, `sinkB:s3,C7` against the reverse order). The W-bundle sink brick
`sinkAcrossWg F Z₁ Z₂ W T` (BrickSlideNat; G4's `g1eBSinkWAcross*`) carries the sink `F` on the pair `y₁ y₂` in front of the
strand `W` across the generated crossing `⟦Z₁ Z₂ ▷ (y₁ y₂ W)⟧ ⊗ U_T`. Here it is shown natural in **its strand `W` and its
tail `T` together**, along `g : W ⟶ W'` and `e : T ⟶ T'`: its two instances satisfy the modification axiom from the
transport of `(g, e)` through the seven letters of the bundle crossing pasted with the carry of `g ⊗ (U ⊗ (U ⊗ e))` past the
sink, to the carry of `g ⊗ e` past the sink under `U_{Z₁} ⊗ (U_{Z₂} ⊗ −)` pasted with the transport through the five letters of
the plain crossing: the `Word.transport`-shaped pastings of G4's walk (letterwise identities on the pair `Z₁ Z₂`, the strand
event `g`, the tail event `e`; `Word.transport` unfolds to exactly these `compNat`s). G3's `sinkAcrossZ_isModif_strand`
(BrickNatSink) is the template: letter by letter with `IsModif.compNatPaste`.

* `assocInvNat_interchange₃`, `assocNat_interchange₃`, `braidNat_interchange₃`: the letters `a•`, `a`, `b ⊗ U_T` at a triple
  of squares (`IsModif.interchange` of `a•`, `a`, `b`);
* `pairNat Z₁ Z₂`, `pairNat_mapId_isModif`: the square of the letterwise identity `U_{Z₁} ⊗ U_{Z₂}` along itself, and the
  unit constraint `U_{Z₁} ⊗ U_{Z₂} ≅ U_{Z₁ ⊗ Z₂}` as a modification from it to the identity square;
* `srcNestCounit_isModif₂`: the counit of the re-nesting `Φ` is a modification in the middle strand and the rest at once;
* `sinkAcrossB1g_isModif_strand`, `sinkAcrossB7g_isModif_strand`: the two end cells of the brick;
* `sinkAcrossWg_isModif_strand`: **the brick is natural in strand and tail**.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section Letters

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **The letter `a•` at a triple of squares**: for squares `p`, `q`, `s` of the three slots along events, `a•_{(R',W',T')}`
and `a•_{(R,W,T)}` satisfy the modification axiom from the pasting of `⊗(p, ⊗(q, s))` with `a•_{(b₁,b₂,b₃)}` to the pasting of
`a•_{(a₁,a₂,a₃)}` with `⊗(⊗(p, q), s)` (`IsModif.interchange` of `a•` at `(p, (q, s))`). -/
theorem assocInvNat_interchange₃ {Y Y' Z Z' X X' V V' Q Q' O O' : B} {a₁ : Y ⟶ Y'} {R' : Y' ⟶ Z'} {R : Y ⟶ Z}
    {b₁ : Z ⟶ Z'} (p : a₁ ≫ R' ≅ R ≫ b₁) {a₂ : X ⟶ X'} {W' : X' ⟶ V'} {W : X ⟶ V} {b₂ : V ⟶ V'}
    (q : a₂ ≫ W' ≅ W ≫ b₂) {a₃ : Q ⟶ Q'} {T' : Q' ⟶ O'} {T : Q ⟶ O} {b₃ : O ⟶ O'} (s : a₃ ≫ T' ≅ T ≫ b₃) :
    IsModif (compNat (postNat (tensorFun B) (Iso.prod p (postNat (tensorFun B) (Iso.prod q s)))) (assocInvNat b₁ b₂ b₃))
      (compNat (assocInvNat a₁ a₂ a₃) (postNat (tensorFun B) (Iso.prod (postNat (tensorFun B) (Iso.prod p q)) s)))
      (assocInvNat R' W' T').hom (assocInvNat R W T).hom := by
  have h := IsModif.interchange (assocEquiv B).inv
    (Iso.prod p (Iso.prod q s) : (a₁ ×ₘ (a₂ ×ₘ a₃)) ≫ (R' ×ₘ (W' ×ₘ T')) ≅ (R ×ₘ (W ×ₘ T)) ≫ (b₁ ×ₘ (b₂ ×ₘ b₃)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  exact h

/-- **The letter `a` at a triple of squares** (`IsModif.interchange` of `a` at `(p, (q, s))`). -/
theorem assocNat_interchange₃ {Y Y' Z Z' X X' V V' Q Q' O O' : B} {a₁ : Y ⟶ Y'} {R' : Y' ⟶ Z'} {R : Y ⟶ Z}
    {b₁ : Z ⟶ Z'} (p : a₁ ≫ R' ≅ R ≫ b₁) {a₂ : X ⟶ X'} {W' : X' ⟶ V'} {W : X ⟶ V} {b₂ : V ⟶ V'}
    (q : a₂ ≫ W' ≅ W ≫ b₂) {a₃ : Q ⟶ Q'} {T' : Q' ⟶ O'} {T : Q ⟶ O} {b₃ : O ⟶ O'} (s : a₃ ≫ T' ≅ T ≫ b₃) :
    IsModif (compNat (postNat (tensorFun B) (Iso.prod (postNat (tensorFun B) (Iso.prod p q)) s)) (assocNat b₁ b₂ b₃))
      (compNat (assocNat a₁ a₂ a₃) (postNat (tensorFun B) (Iso.prod p (postNat (tensorFun B) (Iso.prod q s)))))
      (assocNat R' W' T').hom (assocNat R W T).hom := by
  have h := IsModif.interchange (assocEquiv B).hom
    (Iso.prod p (Iso.prod q s) : (a₁ ×ₘ (a₂ ×ₘ a₃)) ≫ (R' ×ₘ (W' ×ₘ T')) ≅ (R ×ₘ (W ×ₘ T)) ≫ (b₁ ×ₘ (b₂ ×ₘ b₃)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  exact h

/-- The square of the letterwise identity `U_{Z₁} ⊗ U_{Z₂}` of a pair along itself (`⊗` at `(idNat U_{Z₁}, idNat U_{Z₂})`): the
square the generated transports carry on an idle pair. -/
abbrev pairNat (Z₁ Z₂ : B) : (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ≫ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ≅ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ≫ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) :=
  postNat (tensorFun B) (Iso.prod (idNat (𝟙 Z₁)) (idNat (𝟙 Z₂)))

/-- The unit constraint `⊗(U_{Z₁}, U_{Z₂}) ≅ U_{Z₁⊗Z₂}` is a modification from `pairNat Z₁ Z₂` to `idNat (U_{Z₁} ⊗ U_{Z₂})`
(`IsModif.mapId`). -/
theorem pairNat_mapId_isModif (Z₁ Z₂ : B) :
    IsModif (pairNat Z₁ Z₂) (idNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)) ((tensorFun B).mapId (Z₁, Z₂)).hom ((tensorFun B).mapId (Z₁, Z₂)).hom := by
  have h := IsModif.mapId (tensorFun B) (𝟙 Z₁ ×ₘ 𝟙 Z₂)
  rw [idNat_prod] at h
  exact h

/-- **The counit of the re-nesting `Φ` is a modification in the middle strand and the rest at once**: along `g : r ⟶ r'`
and `e : Y ⟶ Y'`, from the pasting of the four associator squares of `Φ ⊙ Φ•` to `idNat ((U ⊗ (U ⊗ g)) ⊗ e)` (the units of
the two associator equivalences `assocUnit_isModif`, the tensorator, the unit constraint; `srcNestCounit_isModif` (Hex) is
the case `g = U_r`, G3's `sinkNestCounitF_isModif_strand` the case `e = U_Y`). -/
theorem srcNestCounit_isModif₂ (z₁ z₂ : B) {r r' : B} (g : r ⟶ r') {Y Y' : B} (e : Y ⟶ Y') :
    IsModif
      (compNat (compNat (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ g) e) (whiskerNatLeft (𝟙 z₁) (assocNat (𝟙 z₂) g e)))
        (compNat (whiskerNatLeft (𝟙 z₁) (assocInvNat (𝟙 z₂) g e)) (assocInvNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ g) e)))
      (idNat ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ g)) ⊗ₘ e))
      (srcNestCounit z₁ z₂ r' Y').hom (srcNestCounit z₁ z₂ r Y).hom := by
  have hU₂ : IsModif (compNat (assocNat (𝟙 z₂) g e) (assocInvNat (𝟙 z₂) g e)) (idNat ((𝟙 z₂ ⊗ₘ g) ⊗ₘ e))
      (assocUnit z₂ r' Y').inv (assocUnit z₂ r Y).inv :=
    IsModif.symm (θ := assocUnit z₂ r' Y') (θ' := assocUnit z₂ r Y) (assocUnit_isModif (𝟙 z₂) g e)
  have hI : IsModif (whiskerNatLeft (𝟙 z₁) (idNat ((𝟙 z₂ ⊗ₘ g) ⊗ₘ e))) (idNat (𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ g) ⊗ₘ e)))
      ((tensorFun B).mapId (z₁, (z₂ ⊗ r') ⊗ Y')).hom ((tensorFun B).mapId (z₁, (z₂ ⊗ r) ⊗ Y)).hom := by
    have h := IsModif.mapId (tensorFun B) (𝟙 z₁ ×ₘ ((𝟙 z₂ ⊗ₘ g) ⊗ₘ e))
    rw [idNat_prod] at h
    rw [whiskerNatLeft_eq_postNat]
    exact h
  have hU₁ : IsModif (compNat (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ g) e) (assocInvNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ g) e))
      (idNat ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ g)) ⊗ₘ e)) (assocUnit z₁ (z₂ ⊗ r') Y').inv (assocUnit z₁ (z₂ ⊗ r) Y).inv :=
    IsModif.symm (θ := assocUnit z₁ (z₂ ⊗ r') Y') (θ' := assocUnit z₁ (z₂ ⊗ r) Y)
      (assocUnit_isModif (𝟙 z₁) (𝟙 z₂ ⊗ₘ g) e)
  unfold srcNestCounit
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_
    (IsModif.bicategoricalIsoComp
      (IsModif.whiskerLeft (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ g) e)
        ((((tensorLeftComp_isModif z₁ (assocNat (𝟙 z₂) g e) (assocInvNat (𝟙 z₂) g e)).comp
          ((tlWhisk_isModif z₁ hU₂).comp hI)).whiskerRight (assocInvNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ g) e)).comp
          (IsModif.leftUnitor _))) ?_
      hU₁)
  all_goals
    unfold IsModif
    simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

end Letters

section EndCells

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **Letter 1 of the W-bundle sink brick is natural in strand and tail**: along `g : W ⟶ W'`, `e : T ⟶ T'`, the instances of
`sinkAcrossB1g` satisfy the axiom from the transport of `(U ⊗ (U ⊗ sink_{W⊗T})) ⊙ a•` (the sink's carry under
`U_{Z₁} ⊗ (U_{Z₂} ⊗ −)`, then `a•_{(U,U,g⊗e)}`) to the transport of its letters (`U ⊗ (U ⊗ Φ•)`, `a•_{(U,U,(U⊗(U⊗g))⊗e)}`,
then `(U_{Z₁} ⊗ U_{Z₂}) ⊗ (sink's carry ⊗ e)` on the pair square `pairNat`). Factor by factor: `sinkRegroup_isModif_strand`
under the two whiskers (`IsModif.tlComp₁₂`), the associator, the letter `a•` at `(idNat U, idNat U, carry ⊗ e)`
(`assocInvNat_interchange₃`), the associator back. -/
theorem sinkAcrossB1g_isModif_strand {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ : B) {W W' : B} (g : W ⟶ W')
    {T T' : B} (e : T ⟶ T') :
    IsModif
      (compNat (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (sinkBottomPast F (g ⊗ₘ e))))
        (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (g ⊗ₘ e)))
      (compNat
        (compNat (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂)
            (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) g e)) (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) e))))
          (assocInvNat (𝟙 Z₁) (𝟙 Z₂) ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) ⊗ₘ e)))
        (postNat (tensorFun B) (Iso.prod (pairNat Z₁ Z₂) (whiskerNatRight (sinkBottomPast F g) e))))
      (sinkAcrossB1g F Z₁ Z₂ W' T').hom (sinkAcrossB1g F Z₁ Z₂ W T).hom := by
  have hReg := IsModif.tlComp₁₂ Z₁ (IsModif.tlComp₁₂ Z₂ (sinkRegroup_isModif_strand F g e))
  simp only [tlComp₂₂_eq_whiskerNatLeft] at hReg
  have hA := assocInvNat_interchange₃ (idNat (𝟙 Z₁)) (idNat (𝟙 Z₂)) (whiskerNatRight (sinkBottomPast F g) e)
  unfold sinkAcrossB1g
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact (hReg.whiskerRight (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (g ⊗ₘ e))).comp
    ((IsModif.associator _ _ _).comp
    ((IsModif.whiskerLeft _ hA).comp (IsModif.associator_inv _ _ _)))

end EndCells

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

open BraidedMonoidalBicategory

/-- **The last letter of the W-bundle sink brick is natural in strand and tail**: along `g`, `e`, the instances of
`sinkAcrossB7g` satisfy the axiom from the transport of `(sink_W ⊗ (UU ⊗ U_T)) ⊙ (U_W ⊗ a)` (the sink's carry on the pair
square `pairNat` and `idNat e`, then `g ⊗ a_{(U,U,e)}`) to the transport of `Φ ⊙ sink_{W⊗(Z₁⊗(Z₂⊗T))}` (the two `a` letters
of `Φ`, `U ⊗ (U ⊗ (g ⊗ a_{(U,U,e)}))`, then the sink's carry past `g ⊗ (U ⊗ (U ⊗ e))`). Factor by factor: the unit constraint
(`pairNat_mapId_isModif`, `IsModif.mapId`), the left unitor, the counit of the re-nesting (`srcNestCounit_isModif₂`),
`sinkRegroup_isModif_strand` at `(g, (U ⊗ U) ⊗ e)`, `sinkBottomPast_isModif_square`, the tensorator
(`tensorLeftComp_isModif`). -/
theorem sinkAcrossB7g_isModif_strand {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ : B) {W W' : B} (g : W ⟶ W')
    {T T' : B} (e : T ⟶ T') :
    IsModif
      (compNat (postNat (tensorFun B) (Iso.prod (sinkBottomPast F g)
          (postNat (tensorFun B) (Iso.prod (pairNat Z₁ Z₂) (idNat e)))))
        (whiskerNatLeft g (assocNat (𝟙 Z₁) (𝟙 Z₂) e)))
      (compNat
        (compNat (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e))
          (whiskerNatLeft (𝟙 y₁) (compNat (assocNat (𝟙 y₂) g ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e))
            (whiskerNatLeft (𝟙 y₂) (whiskerNatLeft g (assocNat (𝟙 Z₁) (𝟙 Z₂) e))))))
        (sinkBottomPast F (g ⊗ₘ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ e)))))
      (sinkAcrossB7g F Z₁ Z₂ W' T').hom (sinkAcrossB7g F Z₁ Z₂ W T).hom := by
  -- the unit constraint `(U_{Z₁} ⊗ U_{Z₂}) ⊗ U_T ≅ U_{(Z₁⊗Z₂)⊗T}` on the pair square and the tail event
  have hU : IsModif (postNat (tensorFun B) (Iso.prod (pairNat Z₁ Z₂) (idNat e))) (idNat ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e))
      (tensorIdLeft Z₁ Z₂ (𝟙 T') ≪≫ (tensorFun B).mapId (Z₁ ⊗ Z₂, T')).hom
      (tensorIdLeft Z₁ Z₂ (𝟙 T) ≪≫ (tensorFun B).mapId (Z₁ ⊗ Z₂, T)).hom := by
    have h₂ := IsModif.mapId (tensorFun B) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ×ₘ e)
    rw [idNat_prod] at h₂
    exact (IsModif.map₂ (tensorFun B) ((pairNat_mapId_isModif Z₁ Z₂).prod (IsModif.id (idNat e)))).comp h₂
  have hF1 := (IsModif.map₂ (tensorFun B) ((IsModif.id (sinkBottomPast F g)).prod hU)).whiskerRight
    (whiskerNatLeft g (assocNat (𝟙 Z₁) (𝟙 Z₂) e))
  have hCounit := IsModif.symm (θ := srcNestCounit y₁ y₂ W' ((Z₁ ⊗ Z₂) ⊗ T')) (θ' := srcNestCounit y₁ y₂ W ((Z₁ ⊗ Z₂) ⊗ T))
    (srcNestCounit_isModif₂ y₁ y₂ g ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e))
  have hiv := (IsModif.associator_inv
      (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) g ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e)))
        (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e)))
      (whiskerNatRight (sinkBottomPast F g) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e)) (whiskerNatLeft g (assocNat (𝟙 Z₁) (𝟙 Z₂) e))).comp
    (((IsModif.symm (θ := sinkRegroup F W' ((Z₁ ⊗ Z₂) ⊗ T')) (θ' := sinkRegroup F W ((Z₁ ⊗ Z₂) ⊗ T))
      (sinkRegroup_isModif_strand F g ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e))).whiskerRight
        (whiskerNatLeft g (assocNat (𝟙 Z₁) (𝟙 Z₂) e))).comp
      (sinkBottomPast_isModif_square F (whiskerNatLeft g (assocNat (𝟙 Z₁) (𝟙 Z₂) e))))
  have hvi := (IsModif.associator (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e))
      (whiskerNatLeft (𝟙 y₁) (assocNat (𝟙 y₂) g ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e)))
      (whiskerNatLeft (𝟙 y₁) (whiskerNatLeft (𝟙 y₂) (whiskerNatLeft g (assocNat (𝟙 Z₁) (𝟙 Z₂) e))))).comp
    ((tensorLeftComp_isModif y₁ (assocNat (𝟙 y₂) g ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e))
      (whiskerNatLeft (𝟙 y₂) (whiskerNatLeft g (assocNat (𝟙 Z₁) (𝟙 Z₂) e)))).whiskerLeft
      (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e)))
  unfold sinkAcrossB7g
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  exact hF1.comp ((IsModif.leftUnitor_inv _).comp ((hCounit.whiskerRight _).comp ((IsModif.associator _ _ _).comp
    ((IsModif.whiskerLeft _ hiv).comp ((IsModif.associator_inv _ _ _).comp
      (hvi.whiskerRight (sinkBottomPast F (g ⊗ₘ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ e))))))))))


/-- **The letter `b ⊗ U_T` at a triple of squares**: for squares `p`, `q` of the braided slots and the tail event `e`,
`b_{(R',W')} ⊗ U_{T'}` and `b_{(R,W)} ⊗ U_T` satisfy the modification axiom from the pasting of `⊗(⊗(p, q), idNat e)` with
`b_{(b₁,b₂)} ⊗ e` to the pasting of `b_{(a₁,a₂)} ⊗ e` with `⊗(⊗(q, p), idNat e)` (`braidNat_interchange` at `(p, q)`, carried
through `⊗` in the tail factor by `IsModif.prod`, `compNat_prod` and the composition constraints of `⊗`). -/
theorem braidNat_interchange₃ {Y Y' Z Z' X X' V V' : B} {a₁ : Y ⟶ Y'} {R' : Y' ⟶ Z'} {R : Y ⟶ Z} {b₁ : Z ⟶ Z'}
    (p : a₁ ≫ R' ≅ R ≫ b₁) {a₂ : X ⟶ X'} {W' : X' ⟶ V'} {W : X ⟶ V} {b₂ : V ⟶ V'} (q : a₂ ≫ W' ≅ W ≫ b₂)
    {T T' : B} (e : T ⟶ T') :
    IsModif
      (compNat (postNat (tensorFun B) (Iso.prod (postNat (tensorFun B) (Iso.prod p q)) (idNat e)))
        (whiskerNatRight (braidNat b₁ b₂) e))
      (compNat (whiskerNatRight (braidNat a₁ a₂) e)
        (postNat (tensorFun B) (Iso.prod (postNat (tensorFun B) (Iso.prod q p)) (idNat e))))
      (whiskerNatRight (braidNat R' W') (𝟙 T')).hom (whiskerNatRight (braidNat R W) (𝟙 T)).hom := by
  have hb := braidNat_interchange p q
  have ht : IsModif (compNat (idNat e) (idNat e)) (compNat (idNat e) (idNat e))
      (ρ_ (𝟙 T') ≪≫ (λ_ (𝟙 T')).symm).hom (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm).hom := by
    unfold IsModif
    simp only [compNat_hom, idNat_hom, Iso.trans_hom, Iso.symm_hom]
    bicategory
  have hp := IsModif.prod hb ht
  rw [← compNat_prod, ← compNat_prod] at hp
  have h₁ := IsModif.symm (θ := (tensorFun B).mapComp ((R' ⊗ₘ W') ×ₘ 𝟙 T') (braid Z' V' ×ₘ 𝟙 T'))
    (θ' := (tensorFun B).mapComp ((R ⊗ₘ W) ×ₘ 𝟙 T) (braid Z V ×ₘ 𝟙 T))
    (IsModif.mapComp (tensorFun B)
      (Iso.prod (postNat (tensorFun B) (Iso.prod p q)) (idNat e) :
        ((a₁ ⊗ₘ a₂) ×ₘ e) ≫ ((R' ⊗ₘ W') ×ₘ 𝟙 T') ≅ ((R ⊗ₘ W) ×ₘ 𝟙 T) ≫ ((b₁ ⊗ₘ b₂) ×ₘ e))
      (Iso.prod (braidNat b₁ b₂) (idNat e) :
        ((b₁ ⊗ₘ b₂) ×ₘ e) ≫ (braid Z' V' ×ₘ 𝟙 T') ≅ (braid Z V ×ₘ 𝟙 T) ≫ ((b₂ ⊗ₘ b₁) ×ₘ e)))
  have h₂ := IsModif.map₂ (tensorFun B) hp
  have h₃ := IsModif.mapComp (tensorFun B)
    (Iso.prod (braidNat a₁ a₂) (idNat e) :
      ((a₁ ⊗ₘ a₂) ×ₘ e) ≫ (braid Y' X' ×ₘ 𝟙 T') ≅ (braid Y X ×ₘ 𝟙 T) ≫ ((a₂ ⊗ₘ a₁) ×ₘ e))
    (Iso.prod (postNat (tensorFun B) (Iso.prod q p)) (idNat e) :
      ((a₂ ⊗ₘ a₁) ×ₘ e) ≫ ((W' ⊗ₘ R') ×ₘ 𝟙 T') ≅ ((W ⊗ₘ R) ×ₘ 𝟙 T) ≫ ((b₂ ⊗ₘ b₁) ×ₘ e))
  exact h₁.comp (h₂.comp h₃)

/-- **The W-bundle sink brick is a modification in its strand and its tail.** Along `g : W ⟶ W'` and `e : T ⟶ T'`, the
instances of `sinkAcrossWg F Z₁ Z₂` satisfy the modification axiom from the transport of the crossing-first word (the
transports of the seven letters of `bundleCrossW Z₁ Z₂ y₁ y₂ W T`, pasted as the word is bracketed, then the sink's carry past
`g ⊗ (U ⊗ (U ⊗ e))`) to the transport of the sink-first word (the sink's carry past `g ⊗ e` under `U_{Z₁} ⊗ (U_{Z₂} ⊗ −)`, then
the transports of the five letters of the plain crossing) — the `Word.transport`-shaped pastings G4's walk generates, the
pair `Z₁ Z₂` idle. Letter by letter (`IsModif.compNatPaste`): `sinkAcrossB1g_isModif_strand`, the letters `a•`, `b ⊗ U`, `a`
at the pair square, the sink's carry and the tail (`assocInvNat_interchange₃`, `braidNat_interchange₃`,
`assocNat_interchange₃`), `sinkAcrossB7g_isModif_strand`. -/
theorem sinkAcrossWg_isModif_strand {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ : B) {W W' : B} (g : W ⟶ W')
    {T T' : B} (e : T ⟶ T') :
    IsModif
      (compNat
        (compNat (compNat (compNat
            (compNat (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂)
                (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) g e)) (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) e))))
              (assocInvNat (𝟙 Z₁) (𝟙 Z₂) ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) ⊗ₘ e)))
            (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) e))
          (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g))) e))
          (compNat (assocNat (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) e)
            (compNat (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e))
              (whiskerNatLeft (𝟙 y₁) (compNat (assocNat (𝟙 y₂) g ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e))
                (whiskerNatLeft (𝟙 y₂) (whiskerNatLeft g (assocNat (𝟙 Z₁) (𝟙 Z₂) e))))))))
        (sinkBottomPast F (g ⊗ₘ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ e)))))
      (compNat (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (sinkBottomPast F (g ⊗ₘ e))))
        (compNat (compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (g ⊗ₘ e)) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) g e))
            (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) g) e))
          (compNat (assocNat g (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) e) (whiskerNatLeft g (assocNat (𝟙 Z₁) (𝟙 Z₂) e)))))
      (sinkAcrossWg F Z₁ Z₂ W' T').hom (sinkAcrossWg F Z₁ Z₂ W T).hom := by
  have h := IsModif.compNatPaste
    (IsModif.compNatPaste
      (IsModif.compNatPaste (sinkAcrossB1g_isModif_strand F Z₁ Z₂ g e)
        (assocInvNat_interchange₃ (pairNat Z₁ Z₂) (sinkBottomPast F g) (idNat e)))
      (braidNat_interchange₃ (pairNat Z₁ Z₂) (sinkBottomPast F g) e))
    (IsModif.compNatPaste (assocNat_interchange₃ (sinkBottomPast F g) (pairNat Z₁ Z₂) (idNat e))
      (sinkAcrossB7g_isModif_strand F Z₁ Z₂ g e))
  unfold sinkAcrossWg
  simp only [Iso.symm_hom]
  exact IsModif.symm
    (θ := compNat (compNat (compNat (sinkAcrossB1g F Z₁ Z₂ W' T') (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (sinkAtF F W') (𝟙 T')))
        (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (sinkAtF F W')) (𝟙 T')))
      (compNat (assocNat (sinkAtF F W') (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T')) (sinkAcrossB7g F Z₁ Z₂ W' T')))
    (θ' := compNat (compNat (compNat (sinkAcrossB1g F Z₁ Z₂ W T) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (sinkAtF F W) (𝟙 T)))
        (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (sinkAtF F W)) (𝟙 T)))
      (compNat (assocNat (sinkAtF F W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T)) (sinkAcrossB7g F Z₁ Z₂ W T))) h

end Braided

end MonoidalBicategory

end Cattrace
