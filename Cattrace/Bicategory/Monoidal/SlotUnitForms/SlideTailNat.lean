import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen

/-!
# The sink slide is natural in its tail (part `SlotUnitForms.SlideTailNat`)

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G2, 2026-10-26, for the side-B walk blocks of G4's
`gamma1_slot_eq_bridges` in which a sink slides over a strand while an event `e : T ⟶ T'` acts on the tail, e.g.
`g1eBSq24Blk228`, `slide:C2,overT` against `swap:C2,Ed`). The library's slides `unitCross`, `corePassSplit`,
`sinkSlideUpBlockT`, `sinkSlideUpT`, `slideOverT` (FuseCore, NecklaceSinkMoves) are natural in the *content* (ZsOpen,
SlideNatural); here they are shown natural in the *tail* `T`: along `e`, the two instances of each slide satisfy the
modification axiom (`IsModif`) between the square of `e` across the closed word and the pasting of its squares across
the letters of the open word.

* `IsModif.squarePaste_tail`, `compNat_prod`: generic pasting tools (a modification of `squarePaste`s from modifications of
  the two squares; `compNat` of pairs is the pair of `compNat`s);
* `tensorIdRight_isModif_sq`, `assocInvNat_isModif_tail`, `assocNat_isModif_tail`, `braidPass_isModif_tail`: the letters
  `a•`, `b ⊗ U_T`, `a` and the unit constraint, for a content `W` whose own square along the event is any
  `q : u ≫ W ≅ W ≫ u'` (`IsModif.interchange` of `a`, `a•`, `b`);
* `crossOverTNat u z e`: the transport of `e` through the crossing `a• ⊙ (b ⊗ U_T) ⊙ a` (letterwise identities, as the
  generated bridges write it);
* `unitCross_isModif_tail`, `corePassSplit_isModif_tail`, `sinkSlideUpBlockT_isModif_tail`: the pieces of the block slide;
* `sinkBottomPast_eq_letter`: the carry `sinkBottomPast F G` with the sink's box square `sinkBoxSq F` letterwise;
* `slideOverT_isModif_tail`: **the slide over `Z` is natural in the tail**, in the exact shape of the generated side-B
  bridges (`sinkBottomPast F (U_Z ⊗ e)` to the five-letter transport of `e` pasted with `U_Z ⊗ sinkBottomPast F e`).
-/

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic

open MonoidalBicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Modifications paste vertically**: for the pasting `squarePaste σ τ : (a ≫ b) ≫ w'' ≅ w ≫ (a' ≫ b')` of two squares and
the transports `na`, `nb`, `nw`, `nw'`, `nw''`, `na'`, `nb'` of its seven 1-cells along an event, if `σ` and `τ` are
modifications between the pastings of the transports of their sides, so is `squarePaste σ τ` (the associators and
whiskerings of `IsModif`; the twin of `IsModif.compNatPaste` for `squarePaste`). -/
theorem IsModif.squarePaste_tail {X X' X'' Y Y' Y'' X₂ X₂' X₂'' Y₂ Y₂' Y₂'' : C}
    {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''}
    {a₂ : X₂ ⟶ X₂'} {b₂ : X₂' ⟶ X₂''} {a₂' : Y₂ ⟶ Y₂'} {b₂' : Y₂' ⟶ Y₂''} {w₂ : X₂ ⟶ Y₂} {w₂' : X₂' ⟶ Y₂'}
    {w₂'' : X₂'' ⟶ Y₂''} {σ : a ≫ w' ≅ w ≫ a'} {τ : b ≫ w'' ≅ w' ≫ b'} {σ₂ : a₂ ≫ w₂' ≅ w₂ ≫ a₂'}
    {τ₂ : b₂ ≫ w₂'' ≅ w₂' ≫ b₂'} {e : X ⟶ X₂} {eX' : X' ⟶ X₂'} {eX'' : X'' ⟶ X₂''} {eY : Y ⟶ Y₂} {eY' : Y' ⟶ Y₂'}
    {eY'' : Y'' ⟶ Y₂''} {na : e ≫ a₂ ≅ a ≫ eX'} {nb : eX' ≫ b₂ ≅ b ≫ eX''} {nw : e ≫ w₂ ≅ w ≫ eY}
    {nw' : eX' ≫ w₂' ≅ w' ≫ eY'} {nw'' : eX'' ≫ w₂'' ≅ w'' ≫ eY''} {na' : eY ≫ a₂' ≅ a' ≫ eY'}
    {nb' : eY' ≫ b₂' ≅ b' ≫ eY''}
    (hσ : IsModif (compNat na nw') (compNat nw na') σ₂.hom σ.hom)
    (hτ : IsModif (compNat nb nw'') (compNat nw' nb') τ₂.hom τ.hom) :
    IsModif (compNat (compNat na nb) nw'') (compNat nw (compNat na' nb'))
      (MonoidalBicategory.squarePaste σ₂ τ₂).hom (MonoidalBicategory.squarePaste σ τ).hom :=
  (IsModif.associator na nb nw'').comp ((hτ.whiskerLeft na).comp ((IsModif.associator_inv na nw' nb').comp
    ((hσ.whiskerRight nb').comp (IsModif.associator nw na' nb'))))

/-- `compNat` of two pairs of squares is the pair of the `compNat`s. -/
theorem compNat_prod {D : Type u₂} [Bicategory.{w₂, v₂} D] {P Q R S T U : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S}
    {t₁ : P ⟶ T} {y₁ : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y)
    {P₂ Q₂ R₂ S₂ T₂ U₂ : D} {x₂ : P₂ ⟶ Q₂} {s₁₂ : Q₂ ⟶ R₂} {s₂₂ : R₂ ⟶ S₂} {t₁₂ : P₂ ⟶ T₂} {y₁₂ : T₂ ⟶ R₂}
    {t₂₂ : T₂ ⟶ U₂} {y₂ : U₂ ⟶ S₂} (m₁ : x₂ ≫ s₁₂ ≅ t₁₂ ≫ y₁₂) (m₂ : y₁₂ ≫ s₂₂ ≅ t₂₂ ≫ y₂) :
    compNat (x := x ×ₘ x₂) (s₁ := s₁ ×ₘ s₁₂) (s₂ := s₂ ×ₘ s₂₂) (t₁ := t₁ ×ₘ t₁₂) (y₁ := y₁ ×ₘ y₁₂)
        (t₂ := t₂ ×ₘ t₂₂) (y := y ×ₘ y₂) (Iso.prod n₁ m₁) (Iso.prod n₂ m₂) =
      Iso.prod (compNat n₁ n₂) (compNat m₁ m₂) :=
  Iso.ext rfl

end Generic

namespace MonoidalBicategory

section Letters

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The square of the split box `W ⊗ (U_Z ⊗ U_T)` along the event `u ⊗ (U_Z ⊗ e)`, for a content `W : X ⟶ X'` whose own
square along the event is `q : u ≫ W ≅ W ≫ u'` (`⊗` applied to `(q, U_Z ⊗ idNat e)`). -/
abbrev splitBoxNat {X X' : B} {W : X ⟶ X'} {u : X ⟶ X} {u' : X' ⟶ X'} (q : u ≫ W ≅ W ≫ u') (Z : B) {T T' : B}
    (e : T ⟶ T') :
    (u ⊗ₘ (𝟙 Z ⊗ₘ e)) ≫ (W ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T')) ≅ (W ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ≫ (u' ⊗ₘ (𝟙 Z ⊗ₘ e)) :=
  postNat (tensorFun B) (Iso.prod q (whiskerNatLeft (𝟙 Z) (idNat e)))

/-- `tensorIdRight_isModif` for a content `S` whose square along the event is any `q : u ≫ S ≅ S ≫ u'`: the unit
constraint `S ⊗ (U_Y ⊗ U_R) ≅ S ⊗ U_{Y⊗R}` is a modification from the split box's square to `whiskerNatRight q (U_Y ⊗ G)`
(`IsModif.map₂` of `⊗` at `(q, mapId)`). -/
theorem tensorIdRight_isModif_sq {Z W : B} {S : Z ⟶ W} {u : Z ⟶ Z} {u' : W ⟶ W} (q : u ≫ S ≅ S ≫ u') (Y : B)
    {R R' : B} (G : R ⟶ R') :
    IsModif (splitBoxNat q Y G) (whiskerNatRight q (𝟙 Y ⊗ₘ G)) (tensorIdRight S Y R').hom
      (tensorIdRight S Y R).hom := by
  have h := IsModif.map₂ (tensorFun B) ((IsModif.id q).prod (IsModif.mapId (tensorFun B) (𝟙 Y ×ₘ G)))
  rw [idNat_prod] at h
  exact h

/-- **The letter `a•_{W,z,T}` is natural in the tail**: for a content `W : X ⟶ X'` with square `q : u ≫ W ≅ W ≫ u'` along
the event and the event `e : T ⟶ T'` on the tail, `a•_{(W,U_z,U_T')}` and `a•_{(W,U_z,U_T)}` satisfy the modification
axiom from the pasting of the split box's square with `a•_{(u',U_z,e)}` to the pasting of `a•_{(u,U_z,e)}` with the
square of `(W ⊗ U_z) ⊗ U_T` (`IsModif.interchange` of `a•` at `(q, (idNat U_z, idNat e))`). -/
theorem assocInvNat_isModif_tail {X X' : B} {W : X ⟶ X'} {u : X ⟶ X} {u' : X' ⟶ X'} (q : u ≫ W ≅ W ≫ u') (z : B)
    {T T' : B} (e : T ⟶ T') :
    IsModif (compNat (splitBoxNat q z e) (assocInvNat u' (𝟙 z) e))
      (compNat (assocInvNat u (𝟙 z) e) (whiskerNatRight (whiskerNatRight q (𝟙 z)) e))
      (assocInvNat W (𝟙 z) (𝟙 T')).hom (assocInvNat W (𝟙 z) (𝟙 T)).hom := by
  have h := IsModif.interchange (assocEquiv B).inv
    (Iso.prod q (Iso.prod (idNat (𝟙 z)) (idNat e)) :
      (u ×ₘ (𝟙 z ×ₘ e)) ≫ (W ×ₘ (𝟙 z ×ₘ 𝟙 T')) ≅ (W ×ₘ (𝟙 z ×ₘ 𝟙 T)) ≫ (u' ×ₘ (𝟙 z ×ₘ e)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  exact h

/-- **The letter `a_{z,W,T}` is natural in the tail** (`IsModif.interchange` of `a` at `(idNat U_z, (q, idNat e))`). -/
theorem assocNat_isModif_tail {X X' : B} {W : X ⟶ X'} {u : X ⟶ X} {u' : X' ⟶ X'} (q : u ≫ W ≅ W ≫ u') (z : B)
    {T T' : B} (e : T ⟶ T') :
    IsModif (compNat (whiskerNatRight (whiskerNatLeft (𝟙 z) q) e) (assocNat (𝟙 z) u' e))
      (compNat (assocNat (𝟙 z) u e) (whiskerNatLeft (𝟙 z) (whiskerNatRight q e)))
      (assocNat (𝟙 z) W (𝟙 T')).hom (assocNat (𝟙 z) W (𝟙 T)).hom := by
  have h := IsModif.interchange (assocEquiv B).hom
    (Iso.prod (idNat (𝟙 z)) (Iso.prod q (idNat e)) :
      (𝟙 z ×ₘ (u ×ₘ e)) ≫ (𝟙 z ×ₘ (W ×ₘ 𝟙 T')) ≅ (𝟙 z ×ₘ (W ×ₘ 𝟙 T)) ≫ (𝟙 z ×ₘ (u' ×ₘ e)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  exact h

end Letters

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

open BraidedMonoidalBicategory

/-- The modification axiom of `braidUnitUIso X : b_{I,X} ⊙ R_X ≅ L_X` at `f`, from
`compNat (braidNat (𝟙 I) f) (runitNat f)` to `lunitNat f` (`braidUnitU_naturality` read as `IsModif`). -/
theorem braidUnitUIso_isModif {X X' : B} (f : X ⟶ X') :
    IsModif (compNat (braidNat (𝟙 (unitObj B)) f) (runitNat f)) (lunitNat f)
      (braidUnitUIso X').hom (braidUnitUIso X).hom :=
  braidUnitU_naturality f

/-- The transport of an event `e : T ⟶ T'` on the tail through the crossing `a•_{X,z,T} ⊙ (b_{X,z} ⊗ U_T) ⊙ a_{z,X,T}`,
the letter `X` carrying `u : X ⟶ X` (letterwise identities, as the generated bridges write their `Word.transport`s). -/
abbrev crossOverTNat {X : B} (u : X ⟶ X) (z : B) {T T' : B} (e : T ⟶ T') :
    (u ⊗ₘ (𝟙 z ⊗ₘ e)) ≫ (assocInv X z T' ≫ (braid X z ⊗ₘ 𝟙 T') ≫ assoc z X T') ≅
      (assocInv X z T ≫ (braid X z ⊗ₘ 𝟙 T) ≫ assoc z X T) ≫ (𝟙 z ⊗ₘ (u ⊗ₘ e)) :=
  compNat (assocInvNat u (𝟙 z) e) (compNat (whiskerNatRight (braidNat u (𝟙 z)) e) (assocNat (𝟙 z) u e))

/-- **The letter `b_{X,z} ⊗ U_T` is natural in the tail**: `braidPass W z T'` and `braidPass W z T` satisfy the modification
axiom from the pasting of `(b_{(u,U_z)} ⊗ e)` with the square of `(U_z ⊗ W) ⊗ U_T` to the pasting of the square of
`(W ⊗ U_z) ⊗ U_T` with `(b_{(u',U_z)} ⊗ e)` (`braidNat_interchange` at `(q, idNat U_z)`, carried through `⊗` in the
tail factor by `IsModif.postNatSq`). -/
theorem braidPass_isModif_tail {X X' : B} {W : X ⟶ X'} {u : X ⟶ X} {u' : X' ⟶ X'} (q : u ≫ W ≅ W ≫ u') (z : B)
    {T T' : B} (e : T ⟶ T') :
    IsModif (compNat (whiskerNatRight (braidNat u (𝟙 z)) e) (whiskerNatRight (whiskerNatLeft (𝟙 z) q) e))
      (compNat (whiskerNatRight (whiskerNatRight q (𝟙 z)) e) (whiskerNatRight (braidNat u' (𝟙 z)) e))
      (braidPass W z T').hom (braidPass W z T).hom := by
  have hb : IsModif (compNat (braidNat u (𝟙 z)) (whiskerNatLeft (𝟙 z) q))
      (compNat (whiskerNatRight q (𝟙 z)) (braidNat u' (𝟙 z))) (braidNat W (𝟙 z)).inv (braidNat W (𝟙 z)).inv :=
    IsModif.symm (θ := braidNat W (𝟙 z)) (θ' := braidNat W (𝟙 z)) (braidNat_interchange q (idNat (𝟙 z)))
  have ht : IsModif (compNat (idNat e) (idNat e)) (compNat (idNat e) (idNat e))
      (ρ_ (𝟙 T') ≪≫ (λ_ (𝟙 T')).symm).hom (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm).hom := by
    unfold IsModif
    simp only [compNat_hom, idNat_hom, Iso.trans_hom, Iso.symm_hom]
    bicategory
  have hp := IsModif.prod hb ht
  rw [← compNat_prod, ← compNat_prod] at hp
  have h₁ := IsModif.symm (θ := (tensorFun B).mapComp (braid X z ×ₘ 𝟙 T') ((𝟙 z ⊗ₘ W) ×ₘ 𝟙 T'))
    (θ' := (tensorFun B).mapComp (braid X z ×ₘ 𝟙 T) ((𝟙 z ⊗ₘ W) ×ₘ 𝟙 T))
    (IsModif.mapComp (tensorFun B)
      (Iso.prod (braidNat u (𝟙 z)) (idNat e) :
        ((u ⊗ₘ 𝟙 z) ×ₘ e) ≫ (braid X z ×ₘ 𝟙 T') ≅ (braid X z ×ₘ 𝟙 T) ≫ ((𝟙 z ⊗ₘ u) ×ₘ e))
      (Iso.prod (whiskerNatLeft (𝟙 z) q) (idNat e) :
        ((𝟙 z ⊗ₘ u) ×ₘ e) ≫ ((𝟙 z ⊗ₘ W) ×ₘ 𝟙 T') ≅ ((𝟙 z ⊗ₘ W) ×ₘ 𝟙 T) ≫ ((𝟙 z ⊗ₘ u') ×ₘ e)))
  have h₂ := IsModif.map₂ (tensorFun B) hp
  have h₃ := IsModif.mapComp (tensorFun B)
    (Iso.prod (whiskerNatRight q (𝟙 z)) (idNat e) :
      ((u ⊗ₘ 𝟙 z) ×ₘ e) ≫ ((W ⊗ₘ 𝟙 z) ×ₘ 𝟙 T') ≅ ((W ⊗ₘ 𝟙 z) ×ₘ 𝟙 T) ≫ ((u' ⊗ₘ 𝟙 z) ×ₘ e))
    (Iso.prod (braidNat u' (𝟙 z)) (idNat e) :
      ((u' ⊗ₘ 𝟙 z) ×ₘ e) ≫ (braid X' z ×ₘ 𝟙 T') ≅ (braid X' z ×ₘ 𝟙 T) ≫ ((𝟙 z ⊗ₘ u') ×ₘ e))
  unfold braidPass
  exact h₁.comp (h₂.comp h₃)

end Braided

end MonoidalBicategory

section Slides

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **`unitCross` is natural in the tail**: along `e : T ⟶ T'`, the unit-strand crossings `unitCross z T'` and
`unitCross z T` satisfy the modification axiom from the naturality of `L` at `U_z ⊗ e` to the transport of `e` through
the crossing word followed by the naturality of `L` under `U_z ⊗ −`. Factor by factor: `λ_` (`leftUnitor_inv`), the counit
of `a` (`assocCounit_isModif`), the 2-unitor `leftTwoUnitor` (`leftTwoUnitor_isModif`), the unit `u_z` of the braiding
(`braidUnitUIso_isModif`, `whiskerNatRight_isModif`), the tensorator (`tensorRightComp_whiskerNatRight_isModif`), the
2-unitor `middleTwoUnitor` (`middleTwoUnitor_isModif`); the structural cells of `≪⊗≫` by coherence. -/
theorem unitCross_isModif_tail (z : B) {T T' : B} (e : T ⟶ T') :
    IsModif (lunitNat (𝟙 z ⊗ₘ e))
      (compNat (crossOverTNat (𝟙 (unitObj B)) z e) (whiskerNatLeft (𝟙 z) (lunitNat e)))
      (unitCross z T').hom (unitCross z T).hom := by
  -- the inner strand: `L_z ⊗ U_T` rewritten through `b_{I,z} ⊙ R_z` into `a ⊙ (U_z ⊗ L_T)`
  have hP : IsModif (compNat (assocNat (𝟙 (unitObj B)) (𝟙 z) e) (lunitNat (𝟙 z ⊗ₘ e)))
      (compNat (whiskerNatRight (braidNat (𝟙 (unitObj B)) (𝟙 z)) e)
        (compNat (assocNat (𝟙 z) (𝟙 (unitObj B)) e) (whiskerNatLeft (𝟙 z) (lunitNat e))))
      ((leftTwoUnitor z T').symm ≪≫ trWhisk (braidUnitUIso z).symm T' ≪≫
        (tensorRightComp (braid (unitObj B) z) (runit z) T').symm ≪≫
        whiskerLeftIso (braid (unitObj B) z ⊗ₘ 𝟙 T') (middleTwoUnitor z T')).hom
      ((leftTwoUnitor z T).symm ≪≫ trWhisk (braidUnitUIso z).symm T ≪≫
        (tensorRightComp (braid (unitObj B) z) (runit z) T).symm ≪≫
        whiskerLeftIso (braid (unitObj B) z ⊗ₘ 𝟙 T) (middleTwoUnitor z T)).hom := by
    have i1 : IsModif (leftTwoUnitorTgtNat (𝟙 z) e) (leftTwoUnitorSrcNat (𝟙 z) e)
        (leftTwoUnitor z T').inv (leftTwoUnitor z T).inv := (leftTwoUnitor_isModif (𝟙 z) e).symm
    have i2 := whiskerNatRight_isModif (IsModif.symm (θ := braidUnitUIso z) (θ' := braidUnitUIso z)
      (braidUnitUIso_isModif (𝟙 z))) e
    have i3 := (tensorRightComp_whiskerNatRight_isModif (braidNat (𝟙 (unitObj B)) (𝟙 z)) (runitNat (𝟙 z)) e).symm
    have i4 := IsModif.whiskerLeft (whiskerNatRight (braidNat (𝟙 (unitObj B)) (𝟙 z)) e)
      (middleTwoUnitor_isModif (𝟙 z) e)
    exact i1.comp (i2.comp (i3.comp i4))
  unfold unitCross
  refine IsModif.trans (IsModif.leftUnitor_inv _) ?_
  refine IsModif.bicategoricalIsoComp
    (IsModif.whiskerRight (IsModif.symm (θ := assocCounit (unitObj B) z T') (θ' := assocCounit (unitObj B) z T)
      (assocCounit_isModif (𝟙 (unitObj B)) (𝟙 z) e)) (lunitNat (𝟙 z ⊗ₘ e))) ?_
    (IsModif.bicategoricalIsoComp (IsModif.whiskerLeft (assocInvNat (𝟙 (unitObj B)) (𝟙 z) e) hP) ?_
      (IsModif.id _))
  all_goals
    unfold IsModif
    simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

/-- **`corePassSplit` is natural in the tail**: for a content `W : X ⟶ X'` with square `q : u ≫ W ≅ W ≫ u'` along the event
and the event `e` on the tail, the passes `corePassSplit W z T'` and `corePassSplit W z T` satisfy the modification axiom
from the transport of `e` through the crossing at `X` pasted with `U_z ⊗ (W ⊗ e)`'s square to the split box's square
pasted with the transport through the crossing at `X'` (the three letters' cubes `assocInvNat_isModif_tail`,
`braidPass_isModif_tail`, `assocNat_isModif_tail`, pasted by `IsModif.squarePaste_tail`). -/
theorem corePassSplit_isModif_tail {X X' : B} {W : X ⟶ X'} {u : X ⟶ X} {u' : X' ⟶ X'} (q : u ≫ W ≅ W ≫ u') (z : B)
    {T T' : B} (e : T ⟶ T') :
    IsModif (compNat (crossOverTNat u z e) (whiskerNatLeft (𝟙 z) (whiskerNatRight q e)))
      (compNat (splitBoxNat q z e) (crossOverTNat u' z e))
      (corePassSplit W z T').hom (corePassSplit W z T).hom := by
  unfold corePassSplit
  exact IsModif.squarePaste_tail
    (IsModif.symm (θ := assocInvNat W (𝟙 z) (𝟙 T')) (θ' := assocInvNat W (𝟙 z) (𝟙 T))
      (assocInvNat_isModif_tail q z e))
    (IsModif.squarePaste_tail (braidPass_isModif_tail q z e)
      (IsModif.symm (θ := assocNat (𝟙 z) W (𝟙 T')) (θ' := assocNat (𝟙 z) W (𝟙 T)) (assocNat_isModif_tail q z e)))

/-- **The block slide is natural in the tail**: for a sink `F : Y ⟶ I` whose square along the event is `q : u ≫ F ≅ F ≫ U_I`
and the event `e` on the tail, `sinkSlideUpBlockT F Z T'` and `sinkSlideUpBlockT F Z T` satisfy the modification axiom
from the carry of `U_Z ⊗ e` past the sink (the box's square pasted with the naturality of `L`) to the transport of `e`
through the crossing pasted with the carry of `e` past the sink under `U_Z ⊗ −`. Factor by factor, in the core form
`sinkSlideUpBlockT_eq_core`: the unit constraint (`tensorIdRight_isModif_sq`), the unit strand's crossing
(`unitCross_isModif_tail`), the content's passes (`corePassSplit_isModif_tail`), the tensorator
(`tensorLeftComp_isModif`), and two associators. -/
theorem sinkSlideUpBlockT_isModif_tail {Y : B} (F : Y ⟶ unitObj B) {u : Y ⟶ Y} (q : u ≫ F ≅ F ≫ 𝟙 (unitObj B))
    (Z : B) {T T' : B} (e : T ⟶ T') :
    IsModif (compNat (whiskerNatRight q (𝟙 Z ⊗ₘ e)) (lunitNat (𝟙 Z ⊗ₘ e)))
      (compNat (crossOverTNat u Z e) (whiskerNatLeft (𝟙 Z) (compNat (whiskerNatRight q e) (lunitNat e))))
      (sinkSlideUpBlockT F Z T').hom (sinkSlideUpBlockT F Z T).hom := by
  rw [sinkSlideUpBlockT_eq_core F Z T', sinkSlideUpBlockT_eq_core F Z T]
  have s1 := IsModif.whiskerRight (IsModif.symm (θ := tensorIdRight F Z T') (θ' := tensorIdRight F Z T)
    (tensorIdRight_isModif_sq q Z e)) (lunitNat (𝟙 Z ⊗ₘ e))
  have s2 := IsModif.whiskerLeft (splitBoxNat q Z e) (unitCross_isModif_tail Z e)
  have s3 := IsModif.associator_inv (splitBoxNat q Z e) (crossOverTNat (𝟙 (unitObj B)) Z e)
    (whiskerNatLeft (𝟙 Z) (lunitNat e))
  have s4 := IsModif.whiskerRight (IsModif.symm (θ := corePassSplit F Z T') (θ' := corePassSplit F Z T)
    (corePassSplit_isModif_tail q Z e)) (whiskerNatLeft (𝟙 Z) (lunitNat e))
  have s5 := IsModif.associator (crossOverTNat u Z e) (whiskerNatLeft (𝟙 Z) (whiskerNatRight q e))
    (whiskerNatLeft (𝟙 Z) (lunitNat e))
  have s6 := IsModif.whiskerLeft (crossOverTNat u Z e) (tensorLeftComp_isModif Z (whiskerNatRight q e) (lunitNat e))
  exact s1.comp (s2.comp (s3.comp (s4.comp (s5.comp s6))))

/-- The square of the sink `F : y₁ ⊗ y₂ ⟶ I` along the letterwise identity `U_{y₁} ⊗ U_{y₂}` of its block:
`(U_{y₁} ⊗ U_{y₂}) ⊙ F ≅ F ⊙ U_I` (the unit constraint of `⊗`, then `l_F ; r_F⁻¹`). -/
abbrev sinkBoxSq {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) : (𝟙 y₁ ⊗ₘ 𝟙 y₂) ≫ F ≅ F ≫ 𝟙 (unitObj B) :=
  whiskerRightIso ((tensorFun B).mapId (y₁, y₂)) F ≪≫ λ_ F ≪≫ (ρ_ F).symm

/-- `sinkBottomPast F G` with the letterwise identity of the block: the pasting of `a•_{(U,U,G)}` with the sink's box square
`whiskerNatRight (sinkBoxSq F) G` and the naturality of `L` (the unit constraint `tensorIdLeft` of `κ⁻` absorbed into the
box square; `sinkBottomPast_eq_compNat`). -/
theorem sinkBottomPast_eq_letter {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R R' : B} (G : R ⟶ R') :
    sinkBottomPast F G =
      compNat (assocInvNat (𝟙 y₁) (𝟙 y₂) G) (compNat (whiskerNatRight (sinkBoxSq F) G) (lunitNat G)) := by
  rw [sinkBottomPast_eq_compNat]
  unfold slotKappaInv
  rw [compNat_conj_middle, compNat_whiskerRight]
  congr 2
  rw [whiskerNatRight_eq_postNat, blockInterchange_eq_postNat]
  unfold tensorIdLeft
  rw [postNat_whiskerRight]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom]
    simp

/-- **The slide over `Z` is natural in the tail**, in the shape of the generated side-B bridges: along `e : T ⟶ T'`, the
slides `slideOverT F Z T'` and `slideOverT F Z T` satisfy the modification axiom from the carry `sinkBottomPast F (U_Z ⊗ e)`
of the event past the closed sink to the transport of `e` through the five letters of the crossing word
`a•_{y₁,y₂,Z⊗T} ⊙ a•_{y₁⊗y₂,Z,T} ⊙ (b ⊗ U_T) ⊙ a_{Z,y₁⊗y₂,T} ⊙ (U_Z ⊗ a_{y₁,y₂,T})` (letterwise identities) pasted with the
carry `U_Z ⊗ sinkBottomPast F e` past the open sink. By `sinkSlideUpT_eq_block` and `sinkSlideUpBlockT_isModif_tail` at
the box square `sinkBoxSq F`, the unit of `a` (`assocUnit_isModif`) under `U_Z ⊗ −` (`tlWhisk_isModif`,
`tensorLeftComp_inv_isModif`), `sinkBottomPast_eq_letter` at both ends, and coherence for the structural cells. -/
theorem slideOverT_isModif_tail {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z : B) {T T' : B} (e : T ⟶ T') :
    IsModif (sinkBottomPast F (𝟙 Z ⊗ₘ e))
      (compNat
        (compNat
          (compNat (compNat (assocInvNat (𝟙 y₁) (𝟙 y₂) (𝟙 Z ⊗ₘ e)) (assocInvNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) (𝟙 Z) e))
            (whiskerNatRight (braidNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) (𝟙 Z)) e))
          (compNat (assocNat (𝟙 Z) (𝟙 y₁ ⊗ₘ 𝟙 y₂) e) (whiskerNatLeft (𝟙 Z) (assocNat (𝟙 y₁) (𝟙 y₂) e))))
        (whiskerNatLeft (𝟙 Z) (sinkBottomPast F e)))
      (slideOverT F Z T').hom (slideOverT F Z T).hom := by
  rw [sinkBottomPast_eq_letter F (𝟙 Z ⊗ₘ e), sinkBottomPast_eq_letter F e]
  unfold slideOverT
  rw [sinkSlideUpT_eq_block F Z T', sinkSlideUpT_eq_block F Z T]
  have hS := (IsModif.whiskerLeft (assocInvNat (𝟙 y₁) (𝟙 y₂) (𝟙 Z ⊗ₘ e))
      (sinkSlideUpBlockT_isModif_tail F (sinkBoxSq F) Z e)).comp
    (IsModif.associator_inv (assocInvNat (𝟙 y₁) (𝟙 y₂) (𝟙 Z ⊗ₘ e)) (crossOverTNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) Z e)
      (whiskerNatLeft (𝟙 Z) (compNat (whiskerNatRight (sinkBoxSq F) e) (lunitNat e))))
  have hT := (IsModif.leftUnitor_inv (compNat (whiskerNatRight (sinkBoxSq F) e) (lunitNat e))).comp
    ((IsModif.whiskerRight (assocUnit_isModif (𝟙 y₁) (𝟙 y₂) e)
      (compNat (whiskerNatRight (sinkBoxSq F) e) (lunitNat e))).comp
      (IsModif.associator (assocNat (𝟙 y₁) (𝟙 y₂) e) (assocInvNat (𝟙 y₁) (𝟙 y₂) e)
        (compNat (whiskerNatRight (sinkBoxSq F) e) (lunitNat e))))
  have hL := (tlWhisk_isModif Z hT).comp (tensorLeftComp_inv_isModif Z (assocNat (𝟙 y₁) (𝟙 y₂) e)
    (compNat (assocInvNat (𝟙 y₁) (𝟙 y₂) e) (compNat (whiskerNatRight (sinkBoxSq F) e) (lunitNat e))))
  refine IsModif.bicategoricalIsoComp hS ?_
    (IsModif.bicategoricalIsoComp
      (IsModif.whiskerLeft (compNat (assocInvNat (𝟙 y₁) (𝟙 y₂) (𝟙 Z ⊗ₘ e)) (crossOverTNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) Z e)) hL) ?_
      (IsModif.id _))
  all_goals
    unfold IsModif
    simp only [crossOverTNat, compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory

end Slides

end Cattrace
