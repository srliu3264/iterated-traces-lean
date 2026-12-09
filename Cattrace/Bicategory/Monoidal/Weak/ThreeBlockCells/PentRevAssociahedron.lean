import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairMirrorNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShiftAssoc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevAssocPeelLeft2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevAssocPeelRight2

/-!
# UPPER MIRROR STUB — the associahedron in `pentRev` letters (brick B10 for the k2b° chain; statement FROZEN, proof by G4)

`pentRev_associahedron X Y Z W V` is the token mirror (CANONICAL_FORMS §5 / UPPER_NOTES §1: tensor factors reversed, `assoc X Y Z ↦ assocInv Z Y X`,
`pentagonator X Y Z W ↦ pentRev W Z Y X`, `assocNat ↦ assocInvNat` (args reversed), `tensorLeftIso₃₂ X e ↦ tensorRightIso₃₂ e° X`,
`tensorIdRight s X Y ↦ tensorIdLeft Y X s`) of the class axiom `MonoidalBicategoryWeak.associahedron X Y Z W V` (Weak/Basic l.92): the
associahedron of the reversed monoidal bicategory. Statement written by G4 hand B7 (scratch 791f3f18), checked token-identical to G2 hand et's
transcription of the axiom text, frozen by et 2026-11-15 07:0xZ at the md5 reported to the G2 lead; compiles against the library in 1.6 s.
It is the ONE hypothesis the upper k2b chain needs beyond the text mirrors: the lower EvalLinkAssocK2bBotB (`coreNormal_to_X`, l.148) rewrites with
`← MonoidalBicategoryWeak.associahedron dR.dual R dP.dual P (dS.dual ⊗ S)`, whose mirror is `← pentRev_associahedron …` (the mirrored goal is a
`pentRev`-word, not an `assoc`-word, so the class axiom at reversed letters does not apply). PentagonInvPairAssociahedronMirror's lemma 3 (the
associahedron in pIP-mirror letters) is NOT needed by the chain and was dropped from that stub. Proof: the demate route in the docstring below
(G4 hand B7's plan; estimate 10–20 h, a helper module of its own, ≤ 60 s per module).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The associahedron in `pentRev` letters** (upper mirror of the class axiom `MonoidalBicategoryWeak.associahedron`; statement FROZEN 2026-11-15 (G2/et), proof by G4 (text protocol)). The token mirror
(su's `mirror.py`, dictionary CANONICAL_FORMS §5: `assoc X Y Z ↦ assocInv Z Y X`, `pentagonator X Y Z W ↦ pentRev W Z Y X`,
`assocNat ↦ assocInvNat` (args reversed), `tensorLeftIso₃₂ X e ↦ tensorRightIso₃₂ e' X`, `tensorIdRight s X Y ↦ tensorIdLeft Y X s`, tensor factors
reversed, `⊙`-level untouched) of the class axiom `MonoidalBicategoryWeak.associahedron X Y Z W V` (Weak/Basic.lean l.92): the associahedron
of the REVERSED monoidal bicategory (`⊗` reversed, associator `a•`, pentagonator `pentRev`). It is the one hypothesis the upper mirror
`pentagonInvPair_associahedron_mirror` (PentagonInvPairAssociahedronMirror, lemma 3) needs: with it, the lower proof mirrors verbatim
(`rw [hF, hK] at h; simp only [tensorRightIso₃₂, tensorLeftIso₃₂, …, pentagonator_eq_pentagonInvPair_mirror] at h; exact h` — checked by B7 on
2026-11-15, draft/PentagonInvPairAssociahedronMirrorDraft.lean, green). The class has no such field; `pentRev` is the `fullMate` of the
pentagonator (Weak/Basic l.215), so this is a THEOREM: the full mate of the whole axiom.

**Proof (natural language, the demate route; estimate 10–20 h, ≈1000 lines in a helper module of its own, ≤ 60 s per module).**
Write the stub's letters `(X,Y,Z,W,V)` as `(E,D,C,B,A)`; both sides are 2-cells `S° ⟶ T°` between `a•`-words, `S° = (S')•`, `T° = T•`, where
`S, S', T` are the `a`-words of the class axiom at `(A,B,C,D,E)` (`S'` = `S` with letters 3,4 exchanged by the first naturality face `f1`).
For `θ° : F• ⟶ G•` and `θ' : G ⟶ F` between a word and its adjoint inverse, with composite units `ηF : 𝟙 ≅ F ≫ F•`, `ηG` (nested
`compUnit₂` of the letters' `assocUnit`/`whiskerLeftEquivUnit`/`whiskerRightEquivUnit`), say `Dm(θ°, θ')` when
`G ◁ θ° ≫ ηG⁻¹ = θ' ▷ F• ≫ ηF⁻¹` ("θ° is the full mate of θ'⁻¹", EE's `fullMate_whiskerLeft_demate`).
(1) Generic (plain bicategory): `Dm` composes contravariantly (`Dm(θ°₁,θ'₁) → Dm(θ°₂,θ'₂) → Dm(θ°₁ ≫ θ°₂, θ'₂ ≫ θ'₁)`: one `whisker_exchange`);
`Dm` determines `θ°` (`whiskerLeft_injective_of_counit` with the counit of `G`); `Dm` passes to whiskered faces `R• ◁ θ° ▷ L•` / `L ◁ θ' ▷ R` with
`compUnit₂`-nested units (two exchanges); `compUnit₂` regroups along `α` (coherence) and `Dm` transports along such regroupings (three exchanges).
(2) Blocks: `Dm(pentRev, π⁻¹)` from `pentRev = α⁻¹ ≪≫ fullMate ε₃ η₂ π` and `fullMate_whiskerLeft_demate` with the left triangle of `pentSrc`
(`compUnit₂_left_triangle`, `whiskerLeftEquiv_left_triangle`, `whiskerRightEquiv_left_triangle`, DC's `tri_nest` pattern);
`Dm(tensorRightIso₃₂ (pentRev) E, (tensorRightIso₃₂ π E)⁻¹)` and `Dm(tensorLeftIso₃₂ A (pentRev), (tensorLeftIso₃₂ A π)⁻¹)` through the
pseudofunctors `tensorRight E`/`tensorLeft A` (`map₂Iso_varTgtFirst_symm`'s pattern, UnitLayer) and the tensorators `tensorRightComp₃`/`tensorRightComp`;
the three `a`-naturality faces: `Dm(assocInvNat (𝟙 A) (a•_{BCD}) (𝟙 E), (assocNat (𝟙 A) (a_{BCD}) (𝟙 E))⁻¹)` (middle slot),
`Dm(assocInvNatLast A B (a•_{CDE}), k16Gen⁻¹…)`, `Dm(k6Gen (a•_{ABC}) D E, (assocNatFirst (a_{ABC}) D E)⁻¹)` (first slot) — each the vertical mate
along `a ⊣ a•` (EE's `assocInvNat_symm_eq_vmate`, private twin) composed with the horizontal mate along the moving letter (`a_{…} ⊣ a•_{…}`, B5's
`assocNat_assocInv_first_demate` for the first slot; the middle slot is new).
(3) Chain: peeling the faces of LHS° = `f1° ≫ f2° ≫ f3° ≫ f4° ≫ f5°` from the right by (1)–(2) gives `T ◁ LHS° ≫ ηT⁻¹ = (g4⁻¹ ≫ g3⁻¹ ≫ g2⁻¹ ≫ g1⁻¹ ≫ f1) ▷ S'• ≫ ηS'⁻¹`
(the mirrored faces `f2°…f5°` are the full mates of the axiom's RIGHT faces `g1…g4`, `f1°` that of `f1⁻¹`), and RHS° = `g1° ≫ g2° ≫ g3° ≫ g4°` gives
`T ◁ RHS° ≫ ηT⁻¹ = (f5⁻¹ ≫ f4⁻¹ ≫ f3⁻¹ ≫ f2⁻¹) ▷ S'• ≫ ηS'⁻¹` (`g1°…g4°` are the full mates of the LEFT faces `f2…f5`); the class axiom
`f1 ≫ … ≫ f5 = g1 ≫ … ≫ g4` makes the two right sides equal, and `T ◁ −` is injective (counit of `T`). `⊗≫` glue by `bicategory`. ∎ -/
theorem pentRev_associahedron (X Y Z W V : B) :
    𝟙 ((𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ≫ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assocInv V ((W ⊗ Z) ⊗ Y) X ≫ (assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
      (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ◁ ((assocInvNat (𝟙 V) (assocInv W Z Y) (𝟙 X)).hom ▷ ((assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
      (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ◁ assocInv V (W ⊗ (Z ⊗ Y)) X ◁ (tensorRightIso₃₂ (pentRev V W Z Y) X).hom ⊗≫
      (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ ((pentRev V W (Z ⊗ Y) X).hom ▷ (assocInv (V ⊗ W) Z Y ⊗ₘ 𝟙 X)) ⊗≫
      ((assocInvNat (𝟙 V) (𝟙 W) (assocInv Z Y X)).hom ≫ assocInv V W (Z ⊗ (Y ⊗ X)) ◁ (tensorIdLeft V W (assocInv Z Y X)).hom) ▷ (assocInv (V ⊗ W) (Z ⊗ Y) X ≫ (assocInv (V ⊗ W) Z Y ⊗ₘ 𝟙 X)) ⊗≫
      assocInv V W (Z ⊗ (Y ⊗ X)) ◁ (pentRev (V ⊗ W) Z Y X).hom =
    𝟙 ((𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ≫ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assocInv V ((W ⊗ Z) ⊗ Y) X ≫ (assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
      (tensorLeftIso₃₂ V (pentRev W Z Y X)).hom ▷ (assocInv V ((W ⊗ Z) ⊗ Y) X ≫ (assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
      (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁ ((pentRev V (W ⊗ Z) Y X).hom ▷ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
      (𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁ assocInv V (W ⊗ Z) (Y ⊗ X) ◁ ((assocInvNat (assocInv V W Z) (𝟙 Y) (𝟙 X)).inv ≫ (tensorIdRight (assocInv V W Z) Y X).hom ▷ assocInv ((V ⊗ W) ⊗ Z) Y X) ⊗≫
      (pentRev V W Z (Y ⊗ X)).hom ▷ assocInv ((V ⊗ W) ⊗ Z) Y X ⊗≫
      𝟙 (assocInv V W (Z ⊗ (Y ⊗ X)) ≫ assocInv (V ⊗ W) Z (Y ⊗ X) ≫ assocInv ((V ⊗ W) ⊗ Z) Y X) := by
  apply demate_injective (compUnit₂ (compUnit₂ (assocUnit ((V ⊗ W) ⊗ Z) Y X) (assocUnit (V ⊗ W) Z (Y ⊗ X))) (assocUnit V W (Z ⊗ (Y ⊗ X)))) (compCounit₂ (compCounit₂ (assocCounit ((V ⊗ W) ⊗ Z) Y X) (assocCounit (V ⊗ W) Z (Y ⊗ X))) (assocCounit V W (Z ⊗ (Y ⊗ X))))
  calc _ = 𝟙 ((((assoc ((V ⊗ W) ⊗ Z) Y X ≫ assoc (V ⊗ W) Z (Y ⊗ X)) ≫ assoc V W (Z ⊗ (Y ⊗ X)))) ≫ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ≫ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assocInv V ((W ⊗ Z) ⊗ Y) X ≫ (assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫ (((assoc ((V ⊗ W) ⊗ Z) Y X ≫ assoc (V ⊗ W) Z (Y ⊗ X)) ≫ assoc V W (Z ⊗ (Y ⊗ X)))) ◁ (((𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ◁ ((assocInvNat (𝟙 V) (assocInv W Z Y) (𝟙 X)).hom ▷ ((assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)))) ⊗≫ ((𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ◁ assocInv V (W ⊗ (Z ⊗ Y)) X ◁ (tensorRightIso₃₂ (pentRev V W Z Y) X).hom) ⊗≫ ((𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ◁ ((pentRev V W (Z ⊗ Y) X).hom ▷ (assocInv (V ⊗ W) Z Y ⊗ₘ 𝟙 X))) ⊗≫ (((assocInvNat (𝟙 V) (𝟙 W) (assocInv Z Y X)).hom ≫ assocInv V W (Z ⊗ (Y ⊗ X)) ◁ (tensorIdLeft V W (assocInv Z Y X)).hom) ▷ (assocInv (V ⊗ W) (Z ⊗ Y) X ≫ (assocInv (V ⊗ W) Z Y ⊗ₘ 𝟙 X))) ⊗≫ (assocInv V W (Z ⊗ (Y ⊗ X)) ◁ (pentRev (V ⊗ W) Z Y X).hom)) ⊗≫ (compUnit₂ (compUnit₂ (assocUnit ((V ⊗ W) ⊗ Z) Y X) (assocUnit (V ⊗ W) Z (Y ⊗ X))) (assocUnit V W (Z ⊗ (Y ⊗ X)))).inv := by bicategory
    _ = 𝟙 ((((assoc ((V ⊗ W) ⊗ Z) Y X ≫ assoc (V ⊗ W) Z (Y ⊗ X)) ≫ assoc V W (Z ⊗ (Y ⊗ X)))) ≫ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ≫ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assocInv V ((W ⊗ Z) ⊗ Y) X ≫ (assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫ (𝟙 (assoc ((V ⊗ W) ⊗ Z) Y X ≫ assoc (V ⊗ W) Z (Y ⊗ X) ≫ assoc V W (Z ⊗ (Y ⊗ X))) ⊗≫ (pentagonator (V ⊗ W) Z Y X).inv ▷ assoc V W (Z ⊗ (Y ⊗ X)) ⊗≫ (assoc (V ⊗ W) Z Y ⊗ₘ 𝟙 X) ◁ assoc (V ⊗ W) (Z ⊗ Y) X ◁ ((tensorIdLeft V W (assoc Z Y X)).inv ▷ assoc V W (Z ⊗ (Y ⊗ X)) ≫ (assocNat (𝟙 V) (𝟙 W) (assoc Z Y X)).hom) ⊗≫ (assoc (V ⊗ W) Z Y ⊗ₘ 𝟙 X) ◁ ((pentagonator V W (Z ⊗ Y) X).inv ▷ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X))) ⊗≫ (tensorRightIso₃₂ (pentagonator V W Z Y) X).inv ▷ (assoc V (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 V ⊗ₘ assoc W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X))) ⊗≫ ((assoc V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ◁ (assoc V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ◁ ((assocNat (𝟙 V) (assoc W Z Y) (𝟙 X)).hom ▷ ((𝟙 V ⊗ₘ assoc W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X)))) ⊗≫ 𝟙 (((assoc V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ assoc V ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 V ⊗ₘ (assoc W Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X)))) ▷ ((𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ≫ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assocInv V ((W ⊗ Z) ⊗ Y) X ≫ (assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫ (compUnit₂ (compUnit₂ (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit V W Z) Y) X) (compUnit₂ (whiskerRightEquivUnit (assocUnit V (W ⊗ Z) Y) X) (compUnit₂ (assocUnit V ((W ⊗ Z) ⊗ Y) X) (whiskerLeftEquivUnit V (whiskerRightEquivUnit (assocUnit W Z Y) X))))) (whiskerLeftEquivUnit V (assocUnit W (Z ⊗ Y) X))) (whiskerLeftEquivUnit V (whiskerLeftEquivUnit W (assocUnit Z Y X)))).inv := by rw [pentRevAssoc_peelL_1]
    _ = 𝟙 ((((assoc ((V ⊗ W) ⊗ Z) Y X ≫ assoc (V ⊗ W) Z (Y ⊗ X)) ≫ assoc V W (Z ⊗ (Y ⊗ X)))) ≫ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ≫ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assocInv V ((W ⊗ Z) ⊗ Y) X ≫ (assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫ (𝟙 (assoc ((V ⊗ W) ⊗ Z) Y X ≫ assoc (V ⊗ W) Z (Y ⊗ X) ≫ assoc V W (Z ⊗ (Y ⊗ X))) ⊗≫ assoc ((V ⊗ W) ⊗ Z) Y X ◁ (pentagonator V W Z (Y ⊗ X)).inv ⊗≫ (assoc ((V ⊗ W) ⊗ Z) Y X ◁ (tensorIdRight (assoc V W Z) Y X).inv ≫ (assocNat (assoc V W Z) (𝟙 Y) (𝟙 X)).inv) ▷ (assoc V (W ⊗ Z) (Y ⊗ X) ≫ (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X))) ⊗≫ ((assoc V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ◁ ((pentagonator V (W ⊗ Z) Y X).inv ▷ (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X))) ⊗≫ ((assoc V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ◁ (assoc V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ◁ assoc V ((W ⊗ Z) ⊗ Y) X ◁ (tensorLeftIso₃₂ V (pentagonator W Z Y X)).inv ⊗≫ 𝟙 (((assoc V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ assoc V ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 V ⊗ₘ (assoc W Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X)))) ▷ ((𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ≫ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assocInv V ((W ⊗ Z) ⊗ Y) X ≫ (assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫ (compUnit₂ (compUnit₂ (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit V W Z) Y) X) (compUnit₂ (whiskerRightEquivUnit (assocUnit V (W ⊗ Z) Y) X) (compUnit₂ (assocUnit V ((W ⊗ Z) ⊗ Y) X) (whiskerLeftEquivUnit V (whiskerRightEquivUnit (assocUnit W Z Y) X))))) (whiskerLeftEquivUnit V (assocUnit W (Z ⊗ Y) X))) (whiskerLeftEquivUnit V (whiskerLeftEquivUnit W (assocUnit Z Y X)))).inv := by rw [associahedron_inv_form V W Z Y X]
    _ = 𝟙 ((((assoc ((V ⊗ W) ⊗ Z) Y X ≫ assoc (V ⊗ W) Z (Y ⊗ X)) ≫ assoc V W (Z ⊗ (Y ⊗ X)))) ≫ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ≫ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assocInv V ((W ⊗ Z) ⊗ Y) X ≫ (assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫ (𝟙 (assoc ((V ⊗ W) ⊗ Z) Y X ≫ assoc (V ⊗ W) Z (Y ⊗ X) ≫ assoc V W (Z ⊗ (Y ⊗ X))) ⊗≫ assoc ((V ⊗ W) ⊗ Z) Y X ◁ (pentagonator V W Z (Y ⊗ X)).inv ⊗≫ (assoc ((V ⊗ W) ⊗ Z) Y X ◁ (tensorIdRight (assoc V W Z) Y X).inv ≫ (assocNat (assoc V W Z) (𝟙 Y) (𝟙 X)).inv) ▷ (assoc V (W ⊗ Z) (Y ⊗ X) ≫ (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X))) ⊗≫ ((assoc V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ◁ ((pentagonator V (W ⊗ Z) Y X).inv ▷ (𝟙 V ⊗ₘ assoc W Z (Y ⊗ X))) ⊗≫ ((assoc V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ◁ (assoc V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ◁ assoc V ((W ⊗ Z) ⊗ Y) X ◁ (tensorLeftIso₃₂ V (pentagonator W Z Y X)).inv ⊗≫ 𝟙 (((assoc V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assoc V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ assoc V ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 V ⊗ₘ (assoc W Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 V ⊗ₘ assoc W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assoc Z Y X)))) ▷ ((𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ≫ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assocInv V ((W ⊗ Z) ⊗ Y) X ≫ (assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫ (compUnit₂ (whiskerRightEquivUnit (whiskerRightEquivUnit (assocUnit V W Z) Y) X) (compUnit₂ (whiskerRightEquivUnit (assocUnit V (W ⊗ Z) Y) X) (compUnit₂ (assocUnit V ((W ⊗ Z) ⊗ Y) X) (compUnit₂ (whiskerLeftEquivUnit V (whiskerRightEquivUnit (assocUnit W Z Y) X)) (compUnit₂ (whiskerLeftEquivUnit V (assocUnit W (Z ⊗ Y) X)) (whiskerLeftEquivUnit V (whiskerLeftEquivUnit W (assocUnit Z Y X)))))))).inv := by
        rw [pentRevAssoc_regroup_S1]; bicategory
    _ = 𝟙 ((((assoc ((V ⊗ W) ⊗ Z) Y X ≫ assoc (V ⊗ W) Z (Y ⊗ X)) ≫ assoc V W (Z ⊗ (Y ⊗ X)))) ≫ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ assocInv Z Y X)) ≫ (𝟙 V ⊗ₘ assocInv W (Z ⊗ Y) X) ≫ (𝟙 V ⊗ₘ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≫ assocInv V ((W ⊗ Z) ⊗ Y) X ≫ (assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫ (((assoc ((V ⊗ W) ⊗ Z) Y X ≫ assoc (V ⊗ W) Z (Y ⊗ X)) ≫ assoc V W (Z ⊗ (Y ⊗ X)))) ◁ (((tensorLeftIso₃₂ V (pentRev W Z Y X)).hom ▷ (assocInv V ((W ⊗ Z) ⊗ Y) X ≫ (assocInv V (W ⊗ Z) Y ⊗ₘ 𝟙 X) ≫ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫ ((𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁ ((pentRev V (W ⊗ Z) Y X).hom ▷ ((assocInv V W Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫ ((𝟙 V ⊗ₘ assocInv W Z (Y ⊗ X)) ◁ assocInv V (W ⊗ Z) (Y ⊗ X) ◁ ((assocInvNat (assocInv V W Z) (𝟙 Y) (𝟙 X)).inv ≫ (tensorIdRight (assocInv V W Z) Y X).hom ▷ assocInv ((V ⊗ W) ⊗ Z) Y X)) ⊗≫ ((pentRev V W Z (Y ⊗ X)).hom ▷ assocInv ((V ⊗ W) ⊗ Z) Y X)) ⊗≫ (compUnit₂ (compUnit₂ (assocUnit ((V ⊗ W) ⊗ Z) Y X) (assocUnit (V ⊗ W) Z (Y ⊗ X))) (assocUnit V W (Z ⊗ (Y ⊗ X)))).inv := by rw [pentRevAssoc_peelR_1]
    _ = _ := by bicategory

end Cattrace.MonoidalBicategory
