import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCellsUpper

/-!
# The rebracketing cells (w5°) of `ω°^{bot}` (upper side, on the mirror functor)

DAG node `def_shadow_three_block_necklace_upper`, (w5°): the lower module
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket` read through the mirror dictionary of
`def_shadow_functor_either_side` (every tensor product reversed, `a ↔ a•` at reversed arguments, `L ↔ R`,
each pseudonaturality 2-cell replaced by that of its mirror), cell by cell. Opening the pair inside the block
of `Ψ°^{bot}_j` that the lower side calls the bottom block (here the LAST tensor factor) leads, through
`strandShiftFirstMirror`, to the shift `cyclicShiftMirror Y° R' S S'` with `Y° = P ⊗ (P' ⊗ R)` in the first slot,
while `P^{(3)mir}` is `cyclicShiftMirror R R' Y P'` with `Y = S ⊗ (S' ⊗ P)` in the second slot (the choice aligned
with `ω°^{top}`): as on the lower side, the mirror dictionary is applied to the whole configuration, `P^{(3)mir}`
included, so the asymmetry is preserved and the whole of (w5°) falls on `ω°^{bot}`. The two shifts differ by
associator words on six strands before and after the one braiding of `R'`, which the cells of this module identify,
each a fixed composite of the pentagonator in its mirrored forms, the units and counits of `a`, the naturality cells
of `a`, `a•` and the unit constraints.

Atoms (for `j = 1`), as on the lower side: `v = R'`, `r = R`, `q = P'`, `p = P`, `t = S'`, `s = S`; the mirrored
words have them in the order `s, t, p, q, r, v`; the mirror of the lower block `x = r ⊗ q` is `q ⊗ r`.

* `pentVar₁Mirror`, `pentVar₂Mirror`, `pentShiftLeft`: the mirrors of Stay's `π_1`, `π_2` (`pentVar₁`, `pentVar₂`)
  and of `pentShiftRight`, derived from `π• = pentRev` (the mirror of `π`) by the same variations;
  `middleTwoUnitorMirror`: `U_X ⊗ L_Y ≅ a•_{X,I,Y} ⊙ (R_X ⊗ U_Y)`, the mirror form of Stay's `μ` (from `μ` by (V2)).
* `runitInvUnitSplit`: `R•_I ⊙ (U_I ⊗ R•_I) ≅ R•_I ⊙ (R•_I ⊗ U_I) ⊙ a_{I,I,I}` (Stay's `ρ_{I,I}` for `R•` and the
  naturality of `R•` at `R•_I`); `runitUnitMerge`: `(U_I ⊗ R_I) ⊙ R_I ≅ a•_{I,I,I} ⊙ (R_I ⊗ U_I) ⊙ R_I` (`υ_I` and
  the mirrored `μ_{I,I}`): the unit ends of the word. Mirrors of `lunitInvUnitSplit`, `lunitUnitMerge`.
* `rebracketPreMirror`: the associator words before the braiding (mirror of `rebracketPre`).
* `chiSimpMirror`, `cancelInnerMirror`, `rebracketPostAMirror`, `rebracketPostBMirror`: the associator words after
  the braiding (mirrors of `chiSimp`, `cancelInner`, `rebracketPostA`, `rebracketPostB`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-! ### Mirrored pentagon variants -/

/-- The mirror of `π_1`: `(U_X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W} ≅ a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ⊙ a_{X⊗Y,Z,W}`, from
`π• = pentRev` (the mirror of `π`) by (V2) along `U_X ⊗ a•_{Y,Z,W}` (counit from `whiskerLeftEquivUnit`) and (V3)
along `a•_{X⊗Y,Z,W}` (unit `assocCounit⁻¹`), as `pentVar₁` is from `π`. -/
def pentVar₁Mirror (X Y Z W : B) :
    (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≅
      assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W :=
  varSrcLast (assocCounit (X ⊗ Y) Z W).symm
    (α_ _ _ _ ≪≫
      varTgtFirst (whiskerLeftEquivUnit X (assocUnit Y Z W)).symm (pentRev X Y Z W).symm) ≪≫
    α_ _ _ _

/-- The mirror of `π_2`: `a•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ U_W) ≅ a_{X,Y,Z⊗W} ⊙ (U_X ⊗ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W}`, from
`π• = pentRev` by (V1) along `a•_{X,Y,Z⊗W}` (counit `assocUnit⁻¹`) and (V4) along `a•_{X,Y,Z} ⊗ U_W` (unit from
`whiskerRightEquivCounit`), as `pentVar₂` is from `π`. -/
def pentVar₂Mirror (X Y Z W : B) :
    assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≅
      assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W :=
  varTgtLast (whiskerRightEquivCounit (assocCounit X Y Z) W).symm
    (varSrcFirst (assocUnit X Y (Z ⊗ W)).symm (pentRev X Y Z W).symm ≪⊗≫
      Iso.refl ((assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) ≫
        (assocInv X Y Z ⊗ₘ 𝟙 W)))

/-- `(U_X ⊗ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W} ≅ a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ U_W)`: the mirrored pentagon with
its last edge inverted, from `pentVar₂Mirror` and the counit of `a` at `(X, Y, Z⊗W)`; mirror of `pentShiftRight`. -/
def pentShiftLeft (X Y Z W : B) :
    (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≅
      assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) :=
  (λ_ _).symm ≪≫ whiskerRightIso (assocCounit X Y (Z ⊗ W)).symm _ ≪⊗≫
    whiskerLeftIso (assocInv X Y (Z ⊗ W)) (pentVar₂Mirror X Y Z W).symm ≪⊗≫ Iso.refl _

/-- The mirror form of Stay's `μ`: `U_X ⊗ L_Y ≅ a•_{X,I,Y} ⊙ (R_X ⊗ U_Y)`, from `μ_{X,Y} : R_X ⊗ U_Y ≅ a_{X,I,Y} ⊙
(U_X ⊗ L_Y)` by (V2) along `a_{X,I,Y}` (counit `assocCounit`). -/
def middleTwoUnitorMirror (X Y : B) :
    𝟙 X ⊗ₘ lunit Y ≅ assocInv X (unitObj B) Y ≫ (runit X ⊗ₘ 𝟙 Y) :=
  (varTgtFirst (assocCounit X (unitObj B) Y) (middleTwoUnitor X Y)).symm

/-! ### The unit ends -/

/-- The naturality of `R•` at `R•_I`: `R•_I ⊙ R•_{I⊗I} ≅ R•_I ⊙ (R•_I ⊗ U_I)` (the upper module's (k5°) at `R•_I`);
mirror of `lunitInvNatLunitInv`. -/
def runitInvNatRunitInv :
    runitInv (unitObj B) ≫ runitInv (unitObj B ⊗ unitObj B) ≅
      runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :=
  (runitEquiv B).inv.naturality (runitInv (unitObj B))

/-- `R•_I ⊙ (U_I ⊗ R•_I) ≅ R•_I ⊙ (R•_I ⊗ U_I) ⊙ a_{I,I,I}`: Stay's `ρ_{I,I}` for `R•` (`runitInvTensor`) and the
naturality of `R•` at `R•_I`; mirror of `lunitInvUnitSplit`. -/
def runitInvUnitSplit :
    runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≅
      runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        assoc (unitObj B) (unitObj B) (unitObj B) :=
  whiskerLeftIso (runitInv (unitObj B)) (runitInvTensor (unitObj B) (unitObj B)) ≪⊗≫
    whiskerRightIso runitInvNatRunitInv (assoc (unitObj B) (unitObj B) (unitObj B)) ≪⊗≫
    Iso.refl _

/-- `(U_I ⊗ R_I) ⊙ R_I ≅ a•_{I,I,I} ⊙ (R_I ⊗ U_I) ⊙ R_I`: `υ_I⁻¹ : R_I ≅ L_I` (`unitorsAgreeIso.symm`) and the mirrored
`μ_{I,I}` (`middleTwoUnitorMirror`); mirror of `lunitUnitMerge`. -/
def runitUnitMerge :
    (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B) ≅
      assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
        runit (unitObj B) :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) unitorsAgreeIso.symm))
      (runit (unitObj B)) ≪≫
    whiskerRightIso (middleTwoUnitorMirror (unitObj B) (unitObj B)) (runit (unitObj B)) ≪⊗≫
    Iso.refl _

/-! ### Before the braiding -/

/-- Before the braiding: `a_{v⊗s,t⊗p,x} ⊙ (U_{v⊗s} ⊗ a_{t,p,x}) ⊙ a_{v,s,t⊗(p⊗x)} ≅ (a_{v,s,t⊗p} ⊗ U_x) ⊙ a_{v,s⊗(t⊗p),x} ⊙
(U_v ⊗ ρ°)`, `ρ° = a_{s,t⊗p,x} ⊙ (U_s ⊗ a_{t,p,x})`: the naturality of `a` at `(U_v, U_s, a_{t,p,x})`, then
`π_{v,s,t⊗p,x}` (`pentagonator`, the mirror of `pentRev`). The left side is the first factor of
`cyclicShiftMirror (t ⊗ (p ⊗ x)) v s …` reached from the route of `ω°^{bot}`, the right side the first two factors
of `P^{(3)mir}` followed by the rebracketing `ρ°` of the five strands under the braiding. Mirror of `rebracketPre`
(`x` stands for the mirrored block `q ⊗ r`). -/
def rebracketPreMirror (x p t s v : B) :
    assoc (v ⊗ s) (t ⊗ p) x ≫ (𝟙 (v ⊗ s) ⊗ₘ assoc t p x) ≫ assoc v s (t ⊗ (p ⊗ x)) ≅
      (assoc v s (t ⊗ p) ⊗ₘ 𝟙 x) ≫ assoc v (s ⊗ (t ⊗ p)) x ≫
        (𝟙 v ⊗ₘ (assoc s (t ⊗ p) x ≫ (𝟙 s ⊗ₘ assoc t p x))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (v ⊗ s) (t ⊗ p) x)
      (whiskerRightIso (tensorIdLeft v s (assoc t p x)).symm (assoc v s (t ⊗ (p ⊗ x))) ≪≫
        assocNat (𝟙 v) (𝟙 s) (assoc t p x)) ≪⊗≫
    whiskerRightIso (pentagonator v s (t ⊗ p) x).symm (𝟙 v ⊗ₘ (𝟙 s ⊗ₘ assoc t p x)) ≪⊗≫
    whiskerLeftIso (assoc v s (t ⊗ p) ⊗ₘ 𝟙 x)
      (whiskerLeftIso (assoc v (s ⊗ (t ⊗ p)) x)
        (tensorLeftComp v (assoc s (t ⊗ p) x) (𝟙 s ⊗ₘ assoc t p x))) ≪⊗≫
    Iso.refl _

/-! ### After the braiding -/

/-- After the braiding, the closing word of the opened block rewritten: for `φ° = a_{p,q⊗r,v} ⊙ (U_p ⊗ a_{q,r,v}) ⊙
a•_{p,q,r⊗v}` (the associators of `closeOpenMirror dR dP`), `a_{t,p⊗(q⊗r),v} ⊙ (U_t ⊗ φ°) ⊙ a•_{t,p⊗q,r⊗v} ≅
(a•_{t,p,q⊗r} ⊗ U_v) ⊙ a_{t⊗p,q⊗r,v} ⊙ (U_{t⊗p} ⊗ a_{q,r,v}) ⊙ a•_{t⊗p,q,r⊗v} ⊙ (a_{t,p,q} ⊗ U_{r⊗v})`: `pentShiftLeft`,
the naturality of `a•` at `(U_t, U_p, a_{q,r,v})`, the mirrored `π_1` (`pentVar₁Mirror`), the unit of `a` at
`(t, p ⊗ (q ⊗ r), v)`. Mirror of `chiSimp`. -/
def chiSimpMirror (v r q p t : B) :
    assoc t (p ⊗ (q ⊗ r)) v ≫
        (𝟙 t ⊗ₘ (assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v))) ≫
        assocInv t (p ⊗ q) (r ⊗ v) ≅
      (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫ assoc (t ⊗ p) (q ⊗ r) v ≫ (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
        assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc t (p ⊗ (q ⊗ r)) v)
      (whiskerRightIso
        (tensorLeftComp₃ t (assoc p (q ⊗ r) v) (𝟙 p ⊗ₘ assoc q r v) (assocInv p q (r ⊗ v))).symm
        (assocInv t (p ⊗ q) (r ⊗ v))) ≪⊗≫
    whiskerLeftIso (assoc t (p ⊗ (q ⊗ r)) v)
      (whiskerLeftIso (𝟙 t ⊗ₘ assoc p (q ⊗ r) v)
        (whiskerLeftIso (𝟙 t ⊗ₘ (𝟙 p ⊗ₘ assoc q r v)) (pentShiftLeft t p q (r ⊗ v)))) ≪⊗≫
    whiskerLeftIso (assoc t (p ⊗ (q ⊗ r)) v)
      (whiskerLeftIso (𝟙 t ⊗ₘ assoc p (q ⊗ r) v)
        (whiskerRightIso
          (assocInvNat (𝟙 t) (𝟙 p) (assoc q r v) ≪≫
            whiskerLeftIso (assocInv t p ((q ⊗ r) ⊗ v)) (tensorIdLeft t p (assoc q r v)))
          (assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))))) ≪⊗≫
    whiskerLeftIso (assoc t (p ⊗ (q ⊗ r)) v)
      (whiskerRightIso (pentVar₁Mirror t p (q ⊗ r) v)
        ((𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫ assocInv (t ⊗ p) q (r ⊗ v) ≫
          (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))) ≪⊗≫
    whiskerRightIso (assocUnit t (p ⊗ (q ⊗ r)) v).symm
      ((assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫ assoc (t ⊗ p) (q ⊗ r) v ≫ (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
        assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≪⊗≫
    Iso.refl _

/-- `(U_s ⊗ (a_{t,p,x} ⊗ U_v)) ⊙ (U_s ⊗ (a•_{t,p,x} ⊗ U_v)) ≅ U`: the unit of `a` under two whiskerings, with the
tensorators and unit constraints. Mirror of `cancelInner` (`x` the mirrored block `q ⊗ r`). -/
def cancelInnerMirror (v x p t s : B) :
    (𝟙 s ⊗ₘ (assoc t p x ⊗ₘ 𝟙 v)) ≫ (𝟙 s ⊗ₘ (assocInv t p x ⊗ₘ 𝟙 v)) ≅ 𝟙 (s ⊗ (((t ⊗ p) ⊗ x) ⊗ v)) :=
  tensorLeftComp s _ _ ≪≫
    (tensorFun B).map₂Iso
      (Iso.prod (Iso.refl (𝟙 s))
        (tensorRightComp (assoc t p x) (assocInv t p x) v ≪≫
          (tensorFun B).map₂Iso (Iso.prod (assocUnit t p x).symm (Iso.refl (𝟙 v))) ≪≫
          (tensorFun B).mapId ((t ⊗ p) ⊗ x, v))) ≪≫
    (tensorFun B).mapId (s, ((t ⊗ p) ⊗ x) ⊗ v)

/-- After the braiding, first part: the word of the route of `ω°^{bot}` from `((s ⊗ (t ⊗ p)) ⊗ x) ⊗ v` to
`(s ⊗ t) ⊗ ((p ⊗ q) ⊗ (r ⊗ v))` (with `x = q ⊗ r`, `ρ°` the rebracketing of the five strands, `φ°` the associators
of `closeOpenMirror`, and the final `a•_{s⊗t,p⊗q,r⊗v}` from `assocInvNat` at the evaluations) rewritten by the
naturality of `a•` at `(U_s, U_t, φ°)`, `π•` at `(s, t, p⊗q, r⊗v)` (`pentRev`, the mirror of the pentagonator), and
`chiSimpMirror` under `U_s ⊗ −`. Mirror of `rebracketPostA`. -/
def rebracketPostAMirror (v r q p t s : B) :
    ((assoc s (t ⊗ p) (q ⊗ r) ≫ (𝟙 s ⊗ₘ assoc t p (q ⊗ r))) ⊗ₘ 𝟙 v) ≫
        assoc s (t ⊗ (p ⊗ (q ⊗ r))) v ≫ (𝟙 s ⊗ₘ assoc t (p ⊗ (q ⊗ r)) v) ≫
        assocInv s t ((p ⊗ (q ⊗ r)) ⊗ v) ≫
        (𝟙 (s ⊗ t) ⊗ₘ (assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v))) ≫
        assocInv (s ⊗ t) (p ⊗ q) (r ⊗ v) ≅
      (assoc s (t ⊗ p) (q ⊗ r) ⊗ₘ 𝟙 v) ≫ ((𝟙 s ⊗ₘ assoc t p (q ⊗ r)) ⊗ₘ 𝟙 v) ≫
        assoc s (t ⊗ (p ⊗ (q ⊗ r))) v ≫ (𝟙 s ⊗ₘ (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v)) ≫
        (𝟙 s ⊗ₘ assoc (t ⊗ p) (q ⊗ r) v) ≫ (𝟙 s ⊗ₘ (𝟙 (t ⊗ p) ⊗ₘ assoc q r v)) ≫
        (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v)) ≫ (𝟙 s ⊗ₘ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
        assocInv s (t ⊗ (p ⊗ q)) (r ⊗ v) ≫ (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v)) :=
  whiskerRightIso (tensorRightComp (assoc s (t ⊗ p) (q ⊗ r)) (𝟙 s ⊗ₘ assoc t p (q ⊗ r)) v).symm
      (assoc s (t ⊗ (p ⊗ (q ⊗ r))) v ≫ (𝟙 s ⊗ₘ assoc t (p ⊗ (q ⊗ r)) v) ≫
        assocInv s t ((p ⊗ (q ⊗ r)) ⊗ v) ≫
        (𝟙 (s ⊗ t) ⊗ₘ (assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v))) ≫
        assocInv (s ⊗ t) (p ⊗ q) (r ⊗ v)) ≪⊗≫
    whiskerLeftIso (assoc s (t ⊗ p) (q ⊗ r) ⊗ₘ 𝟙 v)
      (whiskerLeftIso ((𝟙 s ⊗ₘ assoc t p (q ⊗ r)) ⊗ₘ 𝟙 v)
        (whiskerLeftIso (assoc s (t ⊗ (p ⊗ (q ⊗ r))) v)
          (whiskerLeftIso (𝟙 s ⊗ₘ assoc t (p ⊗ (q ⊗ r)) v)
            (whiskerRightIso
              (whiskerLeftIso (assocInv s t ((p ⊗ (q ⊗ r)) ⊗ v))
                  (tensorIdLeft s t
                    (assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v))).symm ≪≫
                (assocInvNat (𝟙 s) (𝟙 t)
                  (assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v))).symm)
              (assocInv (s ⊗ t) (p ⊗ q) (r ⊗ v)))))) ≪⊗≫
    whiskerLeftIso (assoc s (t ⊗ p) (q ⊗ r) ⊗ₘ 𝟙 v)
      (whiskerLeftIso ((𝟙 s ⊗ₘ assoc t p (q ⊗ r)) ⊗ₘ 𝟙 v)
        (whiskerLeftIso (assoc s (t ⊗ (p ⊗ (q ⊗ r))) v)
          (whiskerLeftIso (𝟙 s ⊗ₘ assoc t (p ⊗ (q ⊗ r)) v)
            (whiskerLeftIso
              (𝟙 s ⊗ₘ (𝟙 t ⊗ₘ (assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v))))
              (pentRev s t (p ⊗ q) (r ⊗ v)).symm)))) ≪⊗≫
    whiskerLeftIso (assoc s (t ⊗ p) (q ⊗ r) ⊗ₘ 𝟙 v)
      (whiskerLeftIso ((𝟙 s ⊗ₘ assoc t p (q ⊗ r)) ⊗ₘ 𝟙 v)
        (whiskerLeftIso (assoc s (t ⊗ (p ⊗ (q ⊗ r))) v)
          (whiskerRightIso
            (tensorLeftComp₃ s (assoc t (p ⊗ (q ⊗ r)) v)
                (𝟙 t ⊗ₘ (assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v)))
                (assocInv t (p ⊗ q) (r ⊗ v)) ≪≫
              (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 s)) (chiSimpMirror v r q p t)) ≪≫
              (tensorLeftComp s (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v)
                (assoc (t ⊗ p) (q ⊗ r) v ≫ (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                  assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).symm ≪≫
              whiskerLeftIso (𝟙 s ⊗ₘ (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v))
                ((tensorLeftComp s (assoc (t ⊗ p) (q ⊗ r) v)
                    ((𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫ assocInv (t ⊗ p) q (r ⊗ v) ≫
                      (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).symm ≪≫
                  whiskerLeftIso (𝟙 s ⊗ₘ assoc (t ⊗ p) (q ⊗ r) v)
                    (tensorLeftComp₃ s (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) (assocInv (t ⊗ p) q (r ⊗ v))
                      (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))).symm))
            (assocInv s (t ⊗ (p ⊗ q)) (r ⊗ v) ≫ (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v)))))) ≪⊗≫
    Iso.refl _

/-- After the braiding, second part: the intermediate word of `rebracketPostAMirror` identified with the tail of
`P^{(3)mir}` from `((s ⊗ (t ⊗ p)) ⊗ (q ⊗ r)) ⊗ v`: the naturality of `a` at `(U_s, a_{t,p,x}, U_v)`, the unit of `a`
(`cancelInnerMirror`), `π_{s,t⊗p,q⊗r,v}` (`pentagonator`, the mirror of `pentRev`), the naturality of `a` at
`(U, U, a_{q,r,v})`, the naturality of `a•` at `(U_s, a_{t,p,q}, U_{r⊗v})`, the mirrored `π_2` at `(s, t⊗p, q, r⊗v)`
(`pentVar₂Mirror`), and `tensorRightComp₃` assembling `rebr° = a_{s,t⊗p,q} ⊙ (U_s ⊗ a_{t,p,q}) ⊙ a•_{s,t,p⊗q}`.
Mirror of `rebracketPostB`. -/
def rebracketPostBMirror (v r q p t s : B) :
    (assoc s (t ⊗ p) (q ⊗ r) ⊗ₘ 𝟙 v) ≫ ((𝟙 s ⊗ₘ assoc t p (q ⊗ r)) ⊗ₘ 𝟙 v) ≫
        assoc s (t ⊗ (p ⊗ (q ⊗ r))) v ≫ (𝟙 s ⊗ₘ (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v)) ≫
        (𝟙 s ⊗ₘ assoc (t ⊗ p) (q ⊗ r) v) ≫ (𝟙 s ⊗ₘ (𝟙 (t ⊗ p) ⊗ₘ assoc q r v)) ≫
        (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v)) ≫ (𝟙 s ⊗ₘ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
        assocInv s (t ⊗ (p ⊗ q)) (r ⊗ v) ≫ (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v)) ≅
      assoc (s ⊗ (t ⊗ p)) (q ⊗ r) v ≫ (𝟙 (s ⊗ (t ⊗ p)) ⊗ₘ assoc q r v) ≫
        assocInv (s ⊗ (t ⊗ p)) q (r ⊗ v) ≫
        ((assoc s (t ⊗ p) q ≫ (𝟙 s ⊗ₘ assoc t p q) ≫ assocInv s t (p ⊗ q)) ⊗ₘ 𝟙 (r ⊗ v)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc s (t ⊗ p) (q ⊗ r) ⊗ₘ 𝟙 v)
      (whiskerRightIso (assocNat (𝟙 s) (assoc t p (q ⊗ r)) (𝟙 v))
        ((𝟙 s ⊗ₘ (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v)) ≫ (𝟙 s ⊗ₘ assoc (t ⊗ p) (q ⊗ r) v) ≫
          (𝟙 s ⊗ₘ (𝟙 (t ⊗ p) ⊗ₘ assoc q r v)) ≫ (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v)) ≫
          (𝟙 s ⊗ₘ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫ assocInv s (t ⊗ (p ⊗ q)) (r ⊗ v) ≫
          (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v)))) ≪⊗≫
    whiskerLeftIso (assoc s (t ⊗ p) (q ⊗ r) ⊗ₘ 𝟙 v)
      (whiskerLeftIso (assoc s ((t ⊗ p) ⊗ (q ⊗ r)) v)
        (whiskerRightIso (cancelInnerMirror v (q ⊗ r) p t s)
          ((𝟙 s ⊗ₘ assoc (t ⊗ p) (q ⊗ r) v) ≫ (𝟙 s ⊗ₘ (𝟙 (t ⊗ p) ⊗ₘ assoc q r v)) ≫
            (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v)) ≫ (𝟙 s ⊗ₘ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
            assocInv s (t ⊗ (p ⊗ q)) (r ⊗ v) ≫ (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v))))) ≪⊗≫
    whiskerRightIso (pentagonator s (t ⊗ p) (q ⊗ r) v)
      ((𝟙 s ⊗ₘ (𝟙 (t ⊗ p) ⊗ₘ assoc q r v)) ≫ (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v)) ≫
        (𝟙 s ⊗ₘ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫ assocInv s (t ⊗ (p ⊗ q)) (r ⊗ v) ≫
        (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v))) ≪⊗≫
    whiskerLeftIso (assoc (s ⊗ (t ⊗ p)) (q ⊗ r) v)
      (whiskerRightIso
        ((assocNat (𝟙 s) (𝟙 (t ⊗ p)) (assoc q r v)).symm ≪≫
          whiskerRightIso (tensorIdLeft s (t ⊗ p) (assoc q r v)) (assoc s (t ⊗ p) (q ⊗ (r ⊗ v))))
        ((𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v)) ≫ (𝟙 s ⊗ₘ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
          assocInv s (t ⊗ (p ⊗ q)) (r ⊗ v) ≫ (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v)))) ≪⊗≫
    whiskerLeftIso (assoc (s ⊗ (t ⊗ p)) (q ⊗ r) v)
      (whiskerLeftIso (𝟙 (s ⊗ (t ⊗ p)) ⊗ₘ assoc q r v)
        (whiskerLeftIso (assoc s (t ⊗ p) (q ⊗ (r ⊗ v)))
          (whiskerLeftIso (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v))
            (whiskerRightIso (assocInvNat (𝟙 s) (assoc t p q) (𝟙 (r ⊗ v)))
              (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v)))))) ≪⊗≫
    whiskerLeftIso (assoc (s ⊗ (t ⊗ p)) (q ⊗ r) v)
      (whiskerLeftIso (𝟙 (s ⊗ (t ⊗ p)) ⊗ₘ assoc q r v)
        (whiskerRightIso (pentVar₂Mirror s (t ⊗ p) q (r ⊗ v)).symm
          (((𝟙 s ⊗ₘ assoc t p q) ⊗ₘ 𝟙 (r ⊗ v)) ≫ (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v))))) ≪⊗≫
    whiskerLeftIso (assoc (s ⊗ (t ⊗ p)) (q ⊗ r) v)
      (whiskerLeftIso (𝟙 (s ⊗ (t ⊗ p)) ⊗ₘ assoc q r v)
        (whiskerLeftIso (assocInv (s ⊗ (t ⊗ p)) q (r ⊗ v))
          (tensorRightComp₃ (assoc s (t ⊗ p) q) (𝟙 s ⊗ₘ assoc t p q) (assocInv s t (p ⊗ q))
            (r ⊗ v)))) ≪⊗≫
    Iso.refl _

end MonoidalBicategory

end Cattrace
