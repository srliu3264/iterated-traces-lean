import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells

/-!
# The rebracketing cells (w5) of `ω^{bot}` (lower side)

DAG node `def_shadow_three_block_necklace_lower`, (w5): "the associators `a` and their pseudonaturality
2-cells assembling the two-block cyclic shift `P_{A_j,A_{j+1}}` (for `ω^{bot}_j`) and the rebracketings met in
(w2)-(w4) into `P^{(3)}_{[j]}` (a fixed choice; independence by the coherence of `def_monoidal_bicategory`)".
Opening the pair inside the *bottom* block of `Ψ^{bot}_j` leads, through `strandShiftFirst`, to the shift
`cyclicShift Y' R' S S'` with `Y' = (R ⊗ P') ⊗ P` in the first slot, while `P^{(3)}` is `cyclicShift R R' Y P'`
with `Y = (P ⊗ S') ⊗ S` in the second slot (the choice aligned with `ω^{top}`). The two differ by associator
words on six strands before and after the one braiding of `R'`, which the cells of this module identify, each
a fixed composite of the pentagonator (`pentagonator`, `pentRev`, `pentVar₁`, `pentVar₂`), the units and
counits of `a`, the naturality cells of `a`, `a•` and the unit constraints. The braiding itself is crossed
by `braidNat` in `ShadowThreeBlockOpening`.

Atoms (for `j = 1`): `v = R'`, `r = R`, `q = P'`, `p = P`, `t = S'`, `s = S`; `x = r ⊗ q`, `Y' = x ⊗ p`,
`Y = (p ⊗ t) ⊗ s`.

* `lunitInvUnitSplit`: `L•_I ⊙ (L•_I ⊗ U_I) ≅ L•_I ⊙ (U_I ⊗ L•_I) ⊙ a•_{I,I,I}` (Stay's `λ_{I,I}` and the
  naturality of `L•` at `L•_I`); `lunitUnitMerge`: `(L_I ⊗ U_I) ⊙ L_I ≅ a_{I,I,I} ⊙ (U_I ⊗ L_I) ⊙ L_I` (`υ_I` and
  Stay's `μ_{I,I}`): the unit ends of the word.
* `rebracketPre`: the associator words before the braiding, `pentRev` and one naturality cell.
* `chiSimp`, `cancelInner`, `rebracketPostA`, `rebracketPostB`: the associator words after the braiding.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The naturality of `L•` at `L•_I`: `L•_I ⊙ L•_{I⊗I} ≅ L•_I ⊙ (U_I ⊗ L•_I)` (the lower module's (k5) at `L•_I`). -/
def lunitInvNatLunitInv :
    lunitInv (unitObj B) ≫ lunitInv (unitObj B ⊗ unitObj B) ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) :=
  (lunitEquiv B).inv.naturality (lunitInv (unitObj B))

/-- `L•_I ⊙ (L•_I ⊗ U_I) ≅ L•_I ⊙ (U_I ⊗ L•_I) ⊙ a•_{I,I,I}`: Stay's `λ_{I,I}` for `L•` (`lunitInvTensor`) and the
naturality of `L•` at `L•_I`. -/
def lunitInvUnitSplit :
    lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
        assocInv (unitObj B) (unitObj B) (unitObj B) :=
  whiskerLeftIso (lunitInv (unitObj B)) (lunitInvTensor (unitObj B) (unitObj B)) ≪⊗≫
    whiskerRightIso lunitInvNatLunitInv (assocInv (unitObj B) (unitObj B) (unitObj B)) ≪⊗≫
    Iso.refl _

/-- `(L_I ⊗ U_I) ⊙ L_I ≅ a_{I,I,I} ⊙ (U_I ⊗ L_I) ⊙ L_I`: `υ_I : L_I ≅ R_I` (`unitorsAgreeIso`) and Stay's `μ_{I,I}`
(`middleTwoUnitor`). -/
def lunitUnitMerge :
    (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B) ≅
      assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫
        lunit (unitObj B) :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod unitorsAgreeIso (Iso.refl (𝟙 (unitObj B)))))
      (lunit (unitObj B)) ≪≫
    whiskerRightIso (middleTwoUnitor (unitObj B) (unitObj B)) (lunit (unitObj B)) ≪⊗≫
    Iso.refl _

/-- Before the braiding: `a•_{x,p⊗t,s⊗v} ⊙ (a•_{x,p,t} ⊗ U_{s⊗v}) ⊙ a•_{(x⊗p)⊗t,s,v} ≅ (U_x ⊗ a•_{p⊗t,s,v}) ⊙
a•_{x,(p⊗t)⊗s,v} ⊙ (ρ ⊗ U_v)`, `ρ = a•_{x,p⊗t,s} ⊙ (a•_{x,p,t} ⊗ U_s)`: the naturality of `a•` at
`(a•_{x,p,t}, U_s, U_v)`, then `π^•_{x,p⊗t,s,v}` (`pentRev`). The left side is the first factor of
`cyclicShift ((x ⊗ p) ⊗ t) v s ...` reached from the bottom route, the right side the first two factors of
`P^{(3)}` followed by the rebracketing `ρ` of the five strands under the braiding. -/
def rebracketPre (x p t s v : B) :
    assocInv x (p ⊗ t) (s ⊗ v) ≫ (assocInv x p t ⊗ₘ 𝟙 (s ⊗ v)) ≫ assocInv ((x ⊗ p) ⊗ t) s v ≅
      (𝟙 x ⊗ₘ assocInv (p ⊗ t) s v) ≫ assocInv x ((p ⊗ t) ⊗ s) v ≫
        ((assocInv x (p ⊗ t) s ≫ (assocInv x p t ⊗ₘ 𝟙 s)) ⊗ₘ 𝟙 v) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv x (p ⊗ t) (s ⊗ v))
      (whiskerRightIso (tensorIdRight (assocInv x p t) s v).symm (assocInv ((x ⊗ p) ⊗ t) s v) ≪≫
        assocInvNat (assocInv x p t) (𝟙 s) (𝟙 v)) ≪⊗≫
    whiskerRightIso (pentRev x (p ⊗ t) s v).symm ((assocInv x p t ⊗ₘ 𝟙 s) ⊗ₘ 𝟙 v) ≪⊗≫
    whiskerLeftIso (𝟙 x ⊗ₘ assocInv (p ⊗ t) s v)
      (whiskerLeftIso (assocInv x ((p ⊗ t) ⊗ s) v)
        (tensorRightComp (assocInv x (p ⊗ t) s) (assocInv x p t ⊗ₘ 𝟙 s) v)) ≪⊗≫
    Iso.refl _

/-- `(a_{X,Y,Z} ⊗ U_W) ⊙ a_{X,Y⊗Z,W} ≅ a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W} ⊙ (U_X ⊗ a•_{Y,Z,W})`: the pentagon with its last
edge inverted, from `π_2` (`pentVar₂`) and the unit of `a` at `(X⊗Y, Z, W)`. -/
def pentShiftRight (X Y Z W : B) :
    (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≅
      assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) :=
  (λ_ _).symm ≪≫ whiskerRightIso (assocUnit (X ⊗ Y) Z W) _ ≪⊗≫
    whiskerLeftIso (assoc (X ⊗ Y) Z W) (pentVar₂ X Y Z W).symm ≪⊗≫ Iso.refl _

/-- After the braiding, the closing word of the bottom block rewritten: for `x = r ⊗ q`, `Y' = x ⊗ p` and
`φ = a•_{v,x,p} ⊙ (a•_{v,r,q} ⊗ U_p) ⊙ a_{v⊗r,q,p}` (the associators of `closeOpen dR dP`),
`a•_{v,Y',t} ⊙ (φ ⊗ U_t) ⊙ a_{v⊗r,q⊗p,t} ≅ (U_v ⊗ a_{x,p,t}) ⊙ a•_{v,x,p⊗t} ⊙ (a•_{v,r,q} ⊗ U_{p⊗t}) ⊙ a_{v⊗r,q,p⊗t} ⊙
(U_{v⊗r} ⊗ a•_{q,p,t})`: `pentShiftRight`, the naturality of `a` at `(a•_{v,r,q}, U_p, U_t)`, `π_1` (`pentVar₁`),
the counit of `a` at `(v, Y', t)`. -/
def chiSimp (v r q p t : B) :
    assocInv v ((r ⊗ q) ⊗ p) t ≫
        ((assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p) ⊗ₘ 𝟙 t) ≫
        assoc (v ⊗ r) (q ⊗ p) t ≅
      (𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫ assocInv v (r ⊗ q) (p ⊗ t) ≫ (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
        assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv v ((r ⊗ q) ⊗ p) t)
      (whiskerRightIso
        (tensorRightComp₃ (assocInv v (r ⊗ q) p) (assocInv v r q ⊗ₘ 𝟙 p) (assoc (v ⊗ r) q p) t).symm
        (assoc (v ⊗ r) (q ⊗ p) t)) ≪⊗≫
    whiskerLeftIso (assocInv v ((r ⊗ q) ⊗ p) t)
      (whiskerLeftIso (assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t)
        (whiskerLeftIso ((assocInv v r q ⊗ₘ 𝟙 p) ⊗ₘ 𝟙 t) (pentShiftRight (v ⊗ r) q p t))) ≪⊗≫
    whiskerLeftIso (assocInv v ((r ⊗ q) ⊗ p) t)
      (whiskerLeftIso (assocInv v (r ⊗ q) p ⊗ₘ 𝟙 t)
        (whiskerRightIso
          (assocNat (assocInv v r q) (𝟙 p) (𝟙 t) ≪≫
            whiskerLeftIso (assoc (v ⊗ (r ⊗ q)) p t) (tensorIdRight (assocInv v r q) p t))
          (assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t)))) ≪⊗≫
    whiskerLeftIso (assocInv v ((r ⊗ q) ⊗ p) t)
      (whiskerRightIso (pentVar₁ v (r ⊗ q) p t)
        ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫
          (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t))) ≪⊗≫
    whiskerRightIso (assocCounit v ((r ⊗ q) ⊗ p) t)
      ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ≫ assocInv v (r ⊗ q) (p ⊗ t) ≫ (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
        assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t)) ≪⊗≫
    Iso.refl _

/-- `((U_v ⊗ a•_{x,p,t}) ⊗ U_s) ⊙ ((U_v ⊗ a_{x,p,t}) ⊗ U_s) ≅ U`: the counit of `a` under two whiskerings, with the
tensorators and unit constraints. -/
def cancelInner (v x p t s : B) :
    ((𝟙 v ⊗ₘ assocInv x p t) ⊗ₘ 𝟙 s) ≫ ((𝟙 v ⊗ₘ assoc x p t) ⊗ₘ 𝟙 s) ≅ 𝟙 ((v ⊗ (x ⊗ (p ⊗ t))) ⊗ s) :=
  tensorRightComp _ _ s ≪≫
    (tensorFun B).map₂Iso
      (Iso.prod
        (tensorLeftComp v (assocInv x p t) (assoc x p t) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 v)) (assocCounit x p t)) ≪≫
          (tensorFun B).mapId (v, x ⊗ (p ⊗ t)))
        (Iso.refl (𝟙 s))) ≪≫
    (tensorFun B).mapId (v ⊗ (x ⊗ (p ⊗ t)), s)

/-- After the braiding, first part: the word of the bottom route from `v ⊗ (x ⊗ ((p ⊗ t) ⊗ s))` to
`(v ⊗ r) ⊗ ((q ⊗ p) ⊗ (t ⊗ s))` (with `x = r ⊗ q`, `ρ` the rebracketing of the five strands, `φ` the associators
of `closeOpen`, and the final `a_{v⊗r,q⊗p,t⊗s}` from `assocNat` at the evaluations) rewritten by the naturality
of `a` at `(φ, U_t, U_s)`, the pentagonator at `(v⊗r, q⊗p, t, s)`, and `chiSimp` under `− ⊗ U_s`. -/
def rebracketPostA (v r q p t s : B) :
    (𝟙 v ⊗ₘ (assocInv (r ⊗ q) (p ⊗ t) s ≫ (assocInv (r ⊗ q) p t ⊗ₘ 𝟙 s))) ≫
        assocInv v (((r ⊗ q) ⊗ p) ⊗ t) s ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ≫
        assoc (v ⊗ ((r ⊗ q) ⊗ p)) t s ≫
        ((assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p) ⊗ₘ 𝟙 (t ⊗ s)) ≫
        assoc (v ⊗ r) (q ⊗ p) (t ⊗ s) ≅
      (𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s) ≫ (𝟙 v ⊗ₘ (assocInv (r ⊗ q) p t ⊗ₘ 𝟙 s)) ≫
        assocInv v (((r ⊗ q) ⊗ p) ⊗ t) s ≫ ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ⊗ₘ 𝟙 s) ≫
        (assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ⊗ₘ 𝟙 s) ≫
        (assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫
        assoc (v ⊗ r) ((q ⊗ p) ⊗ t) s ≫ (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s) :=
  whiskerRightIso (tensorLeftComp v (assocInv (r ⊗ q) (p ⊗ t) s) (assocInv (r ⊗ q) p t ⊗ₘ 𝟙 s)).symm
      (assocInv v (((r ⊗ q) ⊗ p) ⊗ t) s ≫ (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s) ≫
        assoc (v ⊗ ((r ⊗ q) ⊗ p)) t s ≫
        ((assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p) ⊗ₘ 𝟙 (t ⊗ s)) ≫
        assoc (v ⊗ r) (q ⊗ p) (t ⊗ s)) ≪⊗≫
    whiskerLeftIso (𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s)
      (whiskerLeftIso (𝟙 v ⊗ₘ (assocInv (r ⊗ q) p t ⊗ₘ 𝟙 s))
        (whiskerLeftIso (assocInv v (((r ⊗ q) ⊗ p) ⊗ t) s)
          (whiskerLeftIso (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s)
            (whiskerRightIso
              (whiskerLeftIso (assoc (v ⊗ ((r ⊗ q) ⊗ p)) t s)
                  (tensorIdRight (assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p)
                    t s).symm ≪≫
                (assocNat (assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p)
                  (𝟙 t) (𝟙 s)).symm)
              (assoc (v ⊗ r) (q ⊗ p) (t ⊗ s)))))) ≪⊗≫
    whiskerLeftIso (𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s)
      (whiskerLeftIso (𝟙 v ⊗ₘ (assocInv (r ⊗ q) p t ⊗ₘ 𝟙 s))
        (whiskerLeftIso (assocInv v (((r ⊗ q) ⊗ p) ⊗ t) s)
          (whiskerLeftIso (assocInv v ((r ⊗ q) ⊗ p) t ⊗ₘ 𝟙 s)
            (whiskerLeftIso
              (((assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p) ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 s)
              (pentagonator (v ⊗ r) (q ⊗ p) t s).symm)))) ≪⊗≫
    whiskerLeftIso (𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s)
      (whiskerLeftIso (𝟙 v ⊗ₘ (assocInv (r ⊗ q) p t ⊗ₘ 𝟙 s))
        (whiskerLeftIso (assocInv v (((r ⊗ q) ⊗ p) ⊗ t) s)
          (whiskerRightIso
            (tensorRightComp₃ (assocInv v ((r ⊗ q) ⊗ p) t)
                ((assocInv v (r ⊗ q) p ≫ (assocInv v r q ⊗ₘ 𝟙 p) ≫ assoc (v ⊗ r) q p) ⊗ₘ 𝟙 t)
                (assoc (v ⊗ r) (q ⊗ p) t) s ≪≫
              (tensorFun B).map₂Iso (Iso.prod (chiSimp v r q p t) (Iso.refl (𝟙 s))) ≪≫
              (tensorRightComp (𝟙 v ⊗ₘ assoc (r ⊗ q) p t)
                (assocInv v (r ⊗ q) (p ⊗ t) ≫ (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫
                  assoc (v ⊗ r) q (p ⊗ t) ≫ (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t)) s).symm ≪≫
              whiskerLeftIso ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ⊗ₘ 𝟙 s)
                ((tensorRightComp (assocInv v (r ⊗ q) (p ⊗ t))
                    ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ≫ assoc (v ⊗ r) q (p ⊗ t) ≫
                      (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t)) s).symm ≪≫
                  whiskerLeftIso (assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s)
                    (tensorRightComp₃ (assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) (assoc (v ⊗ r) q (p ⊗ t))
                      (𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) s).symm))
            (assoc (v ⊗ r) ((q ⊗ p) ⊗ t) s ≫ (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s))))) ≪⊗≫
    Iso.refl _

/-- After the braiding, second part: the intermediate word of `rebracketPostA` identified with the tail of
`P^{(3)}` from `v ⊗ ((r ⊗ q) ⊗ ((p ⊗ t) ⊗ s))`: the naturality of `a•` at `(U_v, a•_{x,p,t}, U_s)`, the counit of `a`
(`cancelInner`), `π^•_{v,x,p⊗t,s}` (`pentRev`), the naturality of `a•` at `(a•_{v,r,q}, U, U)`, the naturality of `a`
at `(U_{v⊗r}, a•_{q,p,t}, U_s)`, `π_2` at `(v⊗r, q, p⊗t, s)` (`pentVar₂`), and `tensorLeftComp₃` assembling
`rebr = a•_{q,p⊗t,s} ⊙ (a•_{q,p,t} ⊗ U_s) ⊙ a_{q⊗p,t,s}`. -/
def rebracketPostB (v r q p t s : B) :
    (𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s) ≫ (𝟙 v ⊗ₘ (assocInv (r ⊗ q) p t ⊗ₘ 𝟙 s)) ≫
        assocInv v (((r ⊗ q) ⊗ p) ⊗ t) s ≫ ((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ⊗ₘ 𝟙 s) ≫
        (assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ⊗ₘ 𝟙 s) ≫
        (assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫
        assoc (v ⊗ r) ((q ⊗ p) ⊗ t) s ≫ (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s) ≅
      assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s) ≫ (assocInv v r q ⊗ₘ 𝟙 ((p ⊗ t) ⊗ s)) ≫
        assoc (v ⊗ r) q ((p ⊗ t) ⊗ s) ≫
        (𝟙 (v ⊗ r) ⊗ₘ (assocInv q (p ⊗ t) s ≫ (assocInv q p t ⊗ₘ 𝟙 s) ≫ assoc (q ⊗ p) t s)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s)
      (whiskerRightIso (assocInvNat (𝟙 v) (assocInv (r ⊗ q) p t) (𝟙 s))
        (((𝟙 v ⊗ₘ assoc (r ⊗ q) p t) ⊗ₘ 𝟙 s) ≫ (assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s) ≫
          ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ⊗ₘ 𝟙 s) ≫ (assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s) ≫
          ((𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ assoc (v ⊗ r) ((q ⊗ p) ⊗ t) s ≫
          (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s))) ≪⊗≫
    whiskerLeftIso (𝟙 v ⊗ₘ assocInv (r ⊗ q) (p ⊗ t) s)
      (whiskerLeftIso (assocInv v ((r ⊗ q) ⊗ (p ⊗ t)) s)
        (whiskerRightIso (cancelInner v (r ⊗ q) p t s)
          ((assocInv v (r ⊗ q) (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ⊗ₘ 𝟙 s) ≫
            (assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫
            assoc (v ⊗ r) ((q ⊗ p) ⊗ t) s ≫ (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s)))) ≪⊗≫
    whiskerRightIso (pentRev v (r ⊗ q) (p ⊗ t) s)
      (((assocInv v r q ⊗ₘ 𝟙 (p ⊗ t)) ⊗ₘ 𝟙 s) ≫ (assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s) ≫
        ((𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫ assoc (v ⊗ r) ((q ⊗ p) ⊗ t) s ≫
        (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s)) ≪⊗≫
    whiskerLeftIso (assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s))
      (whiskerRightIso
        ((assocInvNat (assocInv v r q) (𝟙 (p ⊗ t)) (𝟙 s)).symm ≪≫
          whiskerRightIso (tensorIdRight (assocInv v r q) (p ⊗ t) s)
            (assocInv ((v ⊗ r) ⊗ q) (p ⊗ t) s))
        ((assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s) ≫ ((𝟙 (v ⊗ r) ⊗ₘ assocInv q p t) ⊗ₘ 𝟙 s) ≫
          assoc (v ⊗ r) ((q ⊗ p) ⊗ t) s ≫ (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s))) ≪⊗≫
    whiskerLeftIso (assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s))
      (whiskerLeftIso (assocInv v r q ⊗ₘ 𝟙 ((p ⊗ t) ⊗ s))
        (whiskerLeftIso (assocInv ((v ⊗ r) ⊗ q) (p ⊗ t) s)
          (whiskerLeftIso (assoc (v ⊗ r) q (p ⊗ t) ⊗ₘ 𝟙 s)
            (whiskerRightIso (assocNat (𝟙 (v ⊗ r)) (assocInv q p t) (𝟙 s))
              (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s))))) ≪⊗≫
    whiskerLeftIso (assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s))
      (whiskerLeftIso (assocInv v r q ⊗ₘ 𝟙 ((p ⊗ t) ⊗ s))
        (whiskerRightIso (pentVar₂ (v ⊗ r) q (p ⊗ t) s).symm
          ((𝟙 (v ⊗ r) ⊗ₘ (assocInv q p t ⊗ₘ 𝟙 s)) ≫ (𝟙 (v ⊗ r) ⊗ₘ assoc (q ⊗ p) t s)))) ≪⊗≫
    whiskerLeftIso (assocInv v (r ⊗ q) ((p ⊗ t) ⊗ s))
      (whiskerLeftIso (assocInv v r q ⊗ₘ 𝟙 ((p ⊗ t) ⊗ s))
        (whiskerLeftIso (assoc (v ⊗ r) q ((p ⊗ t) ⊗ s))
          (tensorLeftComp₃ (v ⊗ r) (assocInv q (p ⊗ t) s) (assocInv q p t ⊗ₘ 𝟙 s)
            (assoc (q ⊗ p) t s)))) ≪⊗≫
    Iso.refl _

end MonoidalBicategory

end Cattrace
