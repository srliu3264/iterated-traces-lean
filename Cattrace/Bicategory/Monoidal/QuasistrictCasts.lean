import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK5bS2bR_UnitPsi
import Cattrace.Bicategory.EquivalenceCancelSection

/-!
# The quasistrict cast calculus, part 2: `υ_I`, the naturality of `b^•` at identities, `S^•`

DAG node `lem_quasistrict_cast_calculus` (a part, `lean.parts`; the tool module is `Cattrace.Bicategory.Monoidal.Quasistrict`,
`coord/changes/quasistrict.md` §6.3). The three cells deferred there to G1's second wave, each in the three-lemma pattern
(the 1-cell equation as a named theorem, `isCast_<cell>`, the closed `hom`/`inv` rewrite rules, which join the scoped simp set
`Cattrace.Quasistrict`):

* `unitorsAgree : L_I ⟶ R_I` (`Cattrace.Bicategory.Monoidal.UnitorsAgree`). A 2-cell between two cast 1-cells is not a cast by
  itself (G4's D4): `υ_I` is a cast because its *definition* is one, cell by cell — the left cancellation along `R_{I⊗I}` of
  `R_{L_I}⁻¹ ; ((λ_{I,I} ; (a ◁ θ₁⁻¹) ; μ_{I,I}⁻¹) ▷ R_I) ; R_{R_I}`, `θ₁` the right cancellation along `L_I` of `L_{L_I}`: the
  unit cells `L_f`, `R_f`, `λ`, `μ`, `η^L`, `ε^R` are casts (GM2, tool module), and the two cancellations of
  `Cattrace.Bicategory.EquivalenceCancel` are seven-factor composites of unitors, associators, whiskerings and the unit/counit.
  That computation is G4's `MonoidalBicategory.isCast_leftCancel`, `isCast_rightCancel`, `isCast_unitorsAgreeStep₁/₂/₃`,
  `isCast_unitorsAgreeIso` in `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK5bS2bR_UnitPsi` (landed 2026-10-30 21:19Z,
  imported here); this module adds `isCast_unitorsAgree`, `isCast_unitorsAgreeInv` and the rewrite rules `unitorsAgree_eqToHom`,
  `unitorsAgreeInv_eqToHom`, whose 1-cell equation `L_I = R_I` is Gray.lean's `lunit_eqToHom`, `runit_eqToHom` (both `eqToHom` of
  `I ⊗ I = I`; the named form is G4's `lunit_unit_eq_runit_unit` in `Paper.ShadowThreeBlockOpeningUpper.Dictionary`).
* `braidInvNat (𝟙 X) g`, `braidInvNat f (𝟙 Y)`, the naturality cells of the adjoint inverse `b^•` at an identity. (QS.2) makes
  `b_{(U,g)}`, `b_{(f,U)}` casts; nothing in the fields links `b^•`'s naturality to `b`'s except the adjunction: the unit
  `η^b : 1 ⇛ b ⊙ b^•` is a *modification*, and its naturality at `(f, g)` (Mathlib's `Modification.naturality`, with the
  naturality of `b ⊙ b^•` the pasting of `b_{(f,g)}` and `(b^•)_{(f,g)}`) isolates `b_{X,Y} ◁ (b^•)_{(f,g)}` as a composite of
  casts once `η^b` and `b_{(f,g)}` are; cancelling the whiskering along the cast counit `ε^b_{X,Y}`
  (`Bicategory.leftCancel_whiskerLeft`) gives the cell. This is the general `AdjEquiv.isCast_inv_naturality` below; for `b` it
  uses `braidNat_id_fst/snd` (QS.2), `braidUnit_hom`, `braidCounit_hom` (the σ block) and `strict` (GM1). The 1-cell equations
  `braidInv_natural_id_fst/snd` are `braid_natural_id_snd/fst` after `braidInv_eq_braid` (σ block).
* `hexSRev`, the full reversal `S^•` of the hexagon modification `S`: `fullMate` of the cast `S` (QS.1) with cast adjunction
  data (`assocUnit`, `assocCounit`, GM2; `braidUnit`, `braidCounit`, σ block) through the tool module's closure lemmas, the twin
  of `isCast_hexRRev`. Its 1-cell equation is `hexR_src_eq_tgt Z X Y` after `braidInv_eq_braid`.

Also here, closure lemmas the three proofs are made of and that later waves can use: `IsCast.of_comp_left`, `IsCast.of_comp_right`
(a factor of a cast composite whose other factor is a cast), `IsCast.of_eq` (transport along an equality of 2-cells),
`isCast_leftCancel_strict`, `isCast_rightCancel_strict`, `isCast_rightCancelIso` (the cancellations of
`Cattrace.Bicategory.EquivalenceCancel` over any strict bicategory — G4's `MonoidalBicategory.isCast_leftCancel`/`isCast_rightCancel`
are their instances for a monoidal bicategory, G3's `xqs_isCast_leftCancelIso` the `Iso` form), and `Pseudofunctor.AdjEquiv.isCast_inv_naturality`. No `sorry`.

## Conventions

As in `Cattrace.Bicategory.Monoidal.Quasistrict`: composition diagrammatic, `X ⊗ Y`, `f ⊗ₘ g`, `b_{X,Y} = braid X Y`,
`b^•_{X,Y} = braidInv X Y : Y ⊗ X ⟶ X ⊗ Y`. Nothing here is an instance or a global simp lemma: the rewrite rules are
`scoped simp` in `Cattrace.Quasistrict`, the instances `Bicategory.Strict B`, `IsGrayMonoid B` are local to the proofs.
-/

universe w₂ v₂ u₂ w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace

/-! ### Closure: factors of a cast composite, the cancellations of `EquivalenceCancel` -/

section Closure

variable {B : Type u} [Bicategory.{w, v} B]

/-- A factor of a cast composite is a cast when the other factor is: `y = (eqToHom p)⁻¹ ≫ (x ≫ y)`. -/
theorem IsCast.of_comp_left {X Y : B} {f g k : X ⟶ Y} {x : f ⟶ g} {y : g ⟶ k} (hx : IsCast x) (hxy : IsCast (x ≫ y)) :
    IsCast y := by
  obtain ⟨p, rfl⟩ := hx; subst p; simpa using hxy

theorem IsCast.of_comp_right {X Y : B} {f g k : X ⟶ Y} {x : f ⟶ g} {y : g ⟶ k} (hy : IsCast y) (hxy : IsCast (x ≫ y)) :
    IsCast x := by
  obtain ⟨p, rfl⟩ := hy; subst p; simpa using hxy

/-- Transport of `IsCast` along an equality of 2-cells (a term-level `rw`, which unifies the 1-cells up to definitional
unfolding where `rw` would compare them syntactically). -/
theorem IsCast.of_eq {X Y : B} {f g : X ⟶ Y} {θ θ' : f ⟶ g} (h : θ = θ') (h' : IsCast θ') : IsCast θ := by
  subst h; exact h'

variable [Bicategory.Strict B]

/-- The left cancellation of a cast along an equivalence with a cast counit is a cast (the seven factors of
`Bicategory.leftCancel`: unitors, `ε`, associators, `e' ◁ θ`), over any strict bicategory. G4's
`MonoidalBicategory.isCast_leftCancel` (`SlotUnitForms.XiCoreK5bS2bR_UnitPsi`) is the same computation for a monoidal bicategory `B`
(strict through the scoped instance); this form is needed in `Pseudofunctor.AdjEquiv.isCast_inv_naturality`, where the strict
bicategory is arbitrary. -/
theorem isCast_leftCancel_strict {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} {ε : e' ≫ e ≅ 𝟙 Y} {g h : Y ⟶ W} {θ : e ≫ g ⟶ e ≫ h}
    (hε : IsCastIso ε) (hθ : IsCast θ) : IsCast (Bicategory.leftCancel ε θ) :=
  (IsCastIso.leftUnitor g).inv.comp ((hε.inv.whiskerRight g).comp ((IsCastIso.associator e' e g).comp
    ((IsCast.whiskerLeft e' hθ).comp ((IsCastIso.associator e' e h).inv.comp ((hε.whiskerRight h).comp
      (IsCastIso.leftUnitor h))))))

/-- The right cancellation of a cast along an equivalence with a cast unit is a cast, over any strict bicategory (G4's
`MonoidalBicategory.isCast_rightCancel` is the monoidal instance; the `Iso` form of the left cancellation is G3's
`xqs_isCast_leftCancelIso` in `Cattrace.Bicategory.Monoidal.QuasistrictCastsG3`). -/
theorem isCast_rightCancel_strict {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} {η : 𝟙 X ≅ e ≫ e'} {g h : W ⟶ X} {θ : g ≫ e ⟶ h ≫ e}
    (hη : IsCastIso η) (hθ : IsCast θ) : IsCast (Bicategory.rightCancel η θ) :=
  (IsCastIso.rightUnitor g).inv.comp ((IsCast.whiskerLeft g hη).comp ((IsCastIso.associator g e e').inv.comp
    ((hθ.whiskerRight e').comp ((IsCastIso.associator h e e').comp ((IsCast.whiskerLeft h hη.inv).comp
      (IsCastIso.rightUnitor h))))))

theorem isCast_rightCancelIso {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} {η : 𝟙 X ≅ e ≫ e'} {g h : W ⟶ X} {θ : g ≫ e ≅ h ≫ e}
    (hη : IsCastIso η) (hθ : IsCastIso θ) : IsCastIso (Bicategory.rightCancelIso η θ) :=
  isCast_rightCancel_strict hη hθ

end Closure

/-! ### The naturality cells of the adjoint inverse of a pseudonatural adjoint equivalence -/

namespace Pseudofunctor.AdjEquiv

variable {J : Type u₂} [Bicategory.{w₂, v₂} J] {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
  {F G : CategoryTheory.Pseudofunctor J C}

/-- **The naturality cell of the adjoint inverse is a cast when the equivalence's is**, provided the unit components at both
ends and the counit component at the source are casts: the unit `η : 1 ⇛ σ ⊙ σ^•` is a modification, so
`F u ◁ η_b ≫ (σ ⊙ σ^•)_u = (1)_u ≫ η_a ▷ F u` (Mathlib's `Modification.naturality`), where `(σ ⊙ σ^•)_u` is the pasting
`α⁻¹ ≫ σ_u ▷ σ^•_b ≫ α ≫ σ_a ◁ (σ^•)_u ≫ α⁻¹`; every other factor being a cast, so is `σ_a ◁ (σ^•)_u`, and the whiskering is
cancelled along the counit `ε_a` (`Bicategory.leftCancel_whiskerLeft`; the cancellation is a cast by `isCast_leftCancel_strict`). -/
theorem isCast_inv_naturality (e : AdjEquiv F G) {a b : J} (u : a ⟶ b) (hηa : IsCastIso (e.unitApp a))
    (hηb : IsCastIso (e.unitApp b)) (hεa : IsCastIso (e.counitApp a)) (h : IsCastIso (e.hom.naturality u)) :
    IsCastIso (e.inv.naturality u) := by
  have hmod := e.unit.hom.as.naturality u
  simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
    Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom] at hmod
  have hR : IsCast (((ρ_ (F.map u)).hom ≫ (λ_ (F.map u)).inv) ≫ e.unit.hom.as.app a ▷ F.map u) :=
    ((IsCastIso.rightUnitor _).comp (IsCastIso.leftUnitor _).inv).comp (hηa.whiskerRight _)
  have hL := IsCast.of_eq hmod hR
  have hwl : IsCast (e.hom.app a ◁ (e.inv.naturality u).hom) :=
    IsCast.of_comp_right (IsCastIso.associator _ _ _).inv
      (IsCast.of_comp_left (IsCastIso.associator _ _ _)
        (IsCast.of_comp_left (h.whiskerRight _)
          (IsCast.of_comp_left (IsCastIso.associator _ _ _).inv
            (IsCast.of_comp_left (hηb.whiskerLeftIso (F.map u)) hL))))
  show IsCast (e.inv.naturality u).hom
  rw [← Bicategory.leftCancel_whiskerLeft (e.counitApp a) (e.inv.naturality u).hom]
  exact isCast_leftCancel_strict hεa hwl

end Pseudofunctor.AdjEquiv

/-! ### `υ_I : L_I ⟶ R_I` is a cast (`Cattrace.Bicategory.Monoidal.UnitorsAgree`, G4's `XiCoreK5bS2bR_UnitPsi`; GM1-GM2 only) -/

section Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

namespace MonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `υ_I : L_I ⟶ R_I` is a cast: G4's `isCast_unitorsAgreeIso` (`SlotUnitForms.XiCoreK5bS2bR_UnitPsi`), the left cancellation of the cast
`θ₃` along `R_{I⊗I}` with the cast counit `ε^R_{I⊗I}`. -/
theorem isCast_unitorsAgree : IsCast (unitorsAgree (B := B)) := isCast_unitorsAgreeIso
theorem isCast_unitorsAgreeInv : IsCast (unitorsAgreeInv (B := B)) := isCast_unitorsAgreeIso.inv

theorem unitorsAgree_eqToHom : unitorsAgree (B := B) = eqToHom (by rw [lunit_eqToHom, runit_eqToHom]) :=
  isCast_unitorsAgree.eq_of _
theorem unitorsAgreeInv_eqToHom : unitorsAgreeInv (B := B) = eqToHom (by rw [lunit_eqToHom, runit_eqToHom]) :=
  isCast_unitorsAgreeInv.eq_of _

end MonoidalBicategory

end Monoidal

/-! ### `(b^•)_{(f,g)}`: σ-free forms, with the cast unit/counit components as hypotheses (no σ-block field) -/

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict

namespace BraidedMonoidalBicategory

/-- `(b^•)_{(f,g)}` is a cast when `b_{(f,g)}` is and the adjunction data of `b` at `(X, Y)`, `(X', Y')` is
(`AdjEquiv.isCast_inv_naturality` for `braidEquiv`). Uses no σ-block field; the hypotheses are the σ block's
`isCast_braidUnit`, `isCast_braidCounit`, or at the unit object the Hex fields' `isCast_braidUnit_unit_*`, `isCast_braidCounit_unit_*`. -/
theorem isCast_braidInvNat_of {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') (hη : IsCastIso (braidUnit X Y))
    (hη' : IsCastIso (braidUnit X' Y')) (hε : IsCastIso (braidCounit X Y)) (h : IsCastIso (braidNat f g)) :
    IsCastIso (braidInvNat f g) :=
  (braidEquiv B).isCast_inv_naturality (f ×ₘ g) hη hη' hε h

/-- `(b^•)_{(U_X,g)}` is a cast given cast adjunction data at `(X, Y)`, `(X, Y')` ((QS.2) for `b_{(U_X,g)}`; no σ-block field). -/
theorem isCast_braidInvNat_id_fst_of {X Y Y' : B} (g : Y ⟶ Y') (hη : IsCastIso (braidUnit X Y))
    (hη' : IsCastIso (braidUnit X Y')) (hε : IsCastIso (braidCounit X Y)) : IsCastIso (braidInvNat (𝟙 X) g) :=
  isCast_braidInvNat_of (𝟙 X) g hη hη' hε (isCast_braidNat_id_fst g)

/-- `(b^•)_{(f,U_Y)}` is a cast given cast adjunction data at `(X, Y)`, `(X', Y)` ((QS.2) for `b_{(f,U_Y)}`; no σ-block field). -/
theorem isCast_braidInvNat_id_snd_of {X X' Y : B} (f : X ⟶ X') (hη : IsCastIso (braidUnit X Y))
    (hη' : IsCastIso (braidUnit X' Y)) (hε : IsCastIso (braidCounit X Y)) : IsCastIso (braidInvNat f (𝟙 Y)) :=
  isCast_braidInvNat_of f (𝟙 Y) hη hη' hε (isCast_braidNat_id_snd f)

end BraidedMonoidalBicategory

end Braided

/-! ### The σ block: `(b^•)_{(U,g)}`, `(b^•)_{(f,U)}` and `S^•` are casts. Every lemma of this section uses the σ-block
fields of `Cattrace.SyllepticMonoidalBicategoryStruct` named in its docstring; dropped with the block ("ν weak" variant), in
which case the hypothesis forms above remain. -/

section SigmaBlock

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace SyllepticMonoidalBicategory

/-- The 1-cell equation of `(b^•)_{(U_X,g)}`: `(g ⊗ U_X) ⊙ b^•_{X,Y'} = b^•_{X,Y} ⊙ (U_X ⊗ g)`, i.e. `braid_natural_id_snd g`
((QS.2)) once `b^• = b^{sw}` (σ-block field `braidInv_eq_braid`). -/
theorem braidInv_natural_id_fst {X Y Y' : B} (g : Y ⟶ Y') :
    (g ⊗ₘ 𝟙 X) ≫ braidInv X Y' = braidInv X Y ≫ (𝟙 X ⊗ₘ g) := by
  rw [braidInv_eq_braid, braidInv_eq_braid]; exact braid_natural_id_snd g

/-- The 1-cell equation of `(b^•)_{(f,U_Y)}`: `braid_natural_id_fst f` ((QS.2)) once `b^• = b^{sw}` (σ-block field
`braidInv_eq_braid`). -/
theorem braidInv_natural_id_snd {X X' Y : B} (f : X ⟶ X') :
    (𝟙 Y ⊗ₘ f) ≫ braidInv X' Y = braidInv X Y ≫ (f ⊗ₘ 𝟙 Y) := by
  rw [braidInv_eq_braid, braidInv_eq_braid]; exact braid_natural_id_fst f

/-- `(b^•)_{(U_X,g)}` is a cast: (QS.2) and the σ-block fields `braidUnit_hom`, `braidCounit_hom` (through `isCast_braidUnit`,
`isCast_braidCounit`). -/
theorem isCast_braidInvNat_id_fst {X Y Y' : B} (g : Y ⟶ Y') : IsCastIso (braidInvNat (𝟙 X) g) :=
  isCast_braidInvNat_id_fst_of g (isCast_braidUnit X Y) (isCast_braidUnit X Y') (isCast_braidCounit X Y)
theorem braidInvNat_id_fst_hom_eqToHom {X Y Y' : B} (g : Y ⟶ Y') :
    (braidInvNat (𝟙 X) g).hom = eqToHom (braidInv_natural_id_fst g) := (isCast_braidInvNat_id_fst g).eq_of _
theorem braidInvNat_id_fst_inv_eqToHom {X Y Y' : B} (g : Y ⟶ Y') :
    (braidInvNat (𝟙 X) g).inv = eqToHom (braidInv_natural_id_fst g).symm := (isCast_braidInvNat_id_fst g).inv.eq_of _

/-- `(b^•)_{(f,U_Y)}` is a cast: (QS.2) and the σ-block fields `braidUnit_hom`, `braidCounit_hom`. -/
theorem isCast_braidInvNat_id_snd {X X' Y : B} (f : X ⟶ X') : IsCastIso (braidInvNat f (𝟙 Y)) :=
  isCast_braidInvNat_id_snd_of f (isCast_braidUnit X Y) (isCast_braidUnit X' Y) (isCast_braidCounit X Y)
theorem braidInvNat_id_snd_hom_eqToHom {X X' Y : B} (f : X ⟶ X') :
    (braidInvNat f (𝟙 Y)).hom = eqToHom (braidInv_natural_id_snd f) := (isCast_braidInvNat_id_snd f).eq_of _
theorem braidInvNat_id_snd_inv_eqToHom {X X' Y : B} (f : X ⟶ X') :
    (braidInvNat f (𝟙 Y)).inv = eqToHom (braidInv_natural_id_snd f).symm := (isCast_braidInvNat_id_snd f).inv.eq_of _

/-- The 1-cell equation of `S^•_{X,Y,Z}`: `a_{Z,X,Y} ⊙ b^•_{X⊗Y,Z} ⊙ a_{X,Y,Z} = (b^•_{X,Z} ⊗ Y) ⊙ a_{X,Z,Y} ⊙ (X ⊗ b^•_{Y,Z})`, which is
`hexR_src_eq_tgt Z X Y` ((QS.1)) once `b^• = b^{sw}` (σ-block field `braidInv_eq_braid`). -/
theorem hexSRev_src_eq_tgt (X Y Z : B) :
    assoc Z X Y ≫ braidInv (X ⊗ Y) Z ≫ assoc X Y Z = (braidInv X Z ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braidInv Y Z) := by
  rw [braidInv_eq_braid, braidInv_eq_braid, braidInv_eq_braid]; exact hexR_src_eq_tgt Z X Y

/-- **`S^• = hexSRev` is a cast**: the full mate of the cast `S` ((QS.1)) with cast adjunction data — `assocUnit`, `assocCounit`
(GM2) and `braidUnit`, `braidCounit` (σ-block fields `braidUnit_hom`, `braidCounit_hom`) — through `isCast_fullMate`,
`isCast_compUnit₂`, `isCast_compCounit₂`, `isCast_whiskerLeftEquivUnit`, `isCast_whiskerRightEquivUnit`; the twin of `isCast_hexRRev`. -/
theorem isCast_hexSRev (X Y Z : B) : IsCastIso (hexSRev X Y Z) :=
  (IsCastIso.associator _ _ _).symm.trans ((isCast_fullMate
    (isCast_compCounit₂ (isCast_assocUnit _ _ _).symm
      (isCast_compCounit₂ (isCast_braidCounit _ _) (isCast_assocUnit _ _ _).symm))
    (isCast_compUnit₂ (isCast_whiskerLeftEquivUnit _ (isCast_braidUnit _ _))
      (isCast_compUnit₂ (isCast_assocCounit _ _ _).symm (isCast_whiskerRightEquivUnit (isCast_braidUnit _ _) _)))
    (isCast_hexS X Y Z)).trans (IsCastIso.associator _ _ _))
theorem hexSRev_hom_eqToHom (X Y Z : B) : (hexSRev X Y Z).hom = eqToHom (hexSRev_src_eq_tgt X Y Z) :=
  (isCast_hexSRev X Y Z).eq_of _
theorem hexSRev_inv_eqToHom (X Y Z : B) : (hexSRev X Y Z).inv = eqToHom (hexSRev_src_eq_tgt X Y Z).symm :=
  (isCast_hexSRev X Y Z).inv.eq_of _

end SyllepticMonoidalBicategory

end SigmaBlock

/-! ### The rewrite rules join the scoped simp set `Cattrace.Quasistrict` (2-cell rules only, as in the tool module) -/

namespace Quasistrict

attribute [scoped simp] MonoidalBicategory.unitorsAgree_eqToHom MonoidalBicategory.unitorsAgreeInv_eqToHom
  SyllepticMonoidalBicategory.braidInvNat_id_fst_hom_eqToHom SyllepticMonoidalBicategory.braidInvNat_id_fst_inv_eqToHom
  SyllepticMonoidalBicategory.braidInvNat_id_snd_hom_eqToHom SyllepticMonoidalBicategory.braidInvNat_id_snd_inv_eqToHom
  SyllepticMonoidalBicategory.hexSRev_hom_eqToHom SyllepticMonoidalBicategory.hexSRev_inv_eqToHom

end Quasistrict

end Cattrace
