import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.HandStage

/-!
# The atom alphabet of the Ξ-squares, formal contexts, and the rule forms (XiNormalForm)

The generated braid-compatibility chains (the Ξ-squares of the pentagon residues, the straightening core's critical
pairs) are composites of a few **atoms** whiskered into word contexts, with bookkeeping between them. This part fixes the
alphabet, typed on words so that the `rebr`/`rebrConj` calculus of `MergeAssoc` applies:

* `hexSW X Y Z` (HS, the hexagon `S` on its two words), `hexSVar₁W X Y Z` (`S₁`, the variation used by the chains) with
  `hexSVar₁W_rebrConj`: `S₁` is `S` framed by `a_{X,Y,Z}`, `a_{Z,X,Y}` and bookkeeping — the twin of `hexRVar₁W_rebrConj`;
* `ybW X Y Z`, `ybW' X Y Z` (YB, the naturality of `b` at `(U_X, b_{Y,Z})` and at `(b_{X,Y}, U_Z)`);
* `icW u v` (IC, the interchange of two blocks on disjoint strands, inverse direction) and `icW' u v` on the words
  `icSrc u v`, `icTgt u v` (the direction of `blockInterchange`);
* `nuW X Y` (NU, the syllepsis), in the sylleptic section.

**Formal contexts.** `Ctx B m n a b` is a one-hole context around a hole of type `Word m n`: composition with words on
either side and tensoring with objects, exactly as the generated cells whisker their atoms (`whiskerLeftIso`,
`whiskerRightIso`, `tlIso`, `trIso`). `C.fill w` is the word with `w` in the hole, `C.act η` the whiskered cell, and
`C.pre`, `C.post`, `C.wrapW`, `C.wrap` flatten the context into a word context. The three theorems

* `Ctx.act_rebrConj`: a transported cell in a context is the transport of the whiskered cell,
* `Ctx.act_eq`: a whiskered cell is `rebrConj (C.fill ws) (C.fill wt) (ctxIso C.pre (C.wrap η) C.post)`,
* `Ctx.act_ctx_eq`: the same for an atom already in a word context (`ctxIso p η q`),

turn every generated cell `Ctx.act C atom` (a `rfl`) into its `rebrConj` normal form, so that a chain becomes a composite
of `rebrConj`s with the bookkeeping absorbed by `rebrConj_trans_rebr_assoc` / `rebr_trans_rebrConj_assoc`. The braid
equalities are stated through the generic lemmas (`Ctx.braids_fill`, `Ctx.braids_fill_ctx`) so that later rewriting sees
their types (the pitfall recorded in `MergeAssoc`).

**Rule forms (v2).** The straightening core's rule cells are the raw atoms `hexSVar₁`, `hexRVar₁`, `braidNat (𝟙 _) (braid _ _)`,
`braidNat (braid _ _) (𝟙 _)`, `blockInterchange`, `syllepsis` and their inverses, bare or under one of the four wrappers
`tlIso`, `trIso`, `whiskerLeftIso`, `whiskerRightIso`. Section `RuleForms` (and the sylleptic section for `hexRVar₁` and
`syllepsis`) states each as one `rebrConj` of the wrapped word-typed atom — `<atom>_rebrConj`, `<atom>_symm_rebrConj`,
`<atom>_<wrapper>_rebrConj`, `<atom>_symm_<wrapper>_rebrConj` — with the raw cell on the left, so that `rw` finds it in
generated code; the structural steps `α_`, `λ_`, `ρ_` on words and their inverses, bare or wrapped, are `rebr`
(`assoc_eq_rebr`, `assoc_symm_tlIso_eq_rebr`, …), with the braids equalities `braids_compAssoc`, `braids_idComp`,
`braids_compId`.

**Interchange laws (v3).** Section `InterchangeLaws`: `icW_comp_left_rebrConj`, `icW_natural_left`, `icW_natural_left_hom`,
`icW_natural_left_rebrConj`, `icW_id_left_eq_rebr`, `ctxIso_rebr`, with the words `icSrc₁`, `icTgt₁`, `icSrc₂`, `icTgt₂` and the
braids lemmas `braids_icW_id`, `braids_icSrc₁`, `braids_icTgt₁`, `braids_icTgt₂`, `braids_nat_src`, `braids_nat_tgt` — the
content of the critical pair `hsCP_icnu` and of its relatives.

**The bundle syllepsis (v4).** Sections `SyllepsisTensorWords`, `SyllepsisTensorCells`, `SyllepsisTensor`:
`syllepsis_tensor_rebrConj` writes `ν_{U⊗T,Z}` in a context as the four atoms `S₁(U,T,Z)`, `R₁(Z,U,T)`, `ν_{U,Z} ⊗ U_T`,
`U_U ⊗ ν_{T,Z}` in their contexts (Jump's `syllepsis_tensor_var₁`, with the bookkeeping of `syllepsisVar₁Split` as the
explicit cells `stCell₀`–`stCell₄` between the stations `stW₀`, `stS₁`, `stM₁`, …, `stWₙ`) — the content of the critical
pair `hsCP_nuBlock21`.

**Breen (v5).** Sections `BreenWords`–`BreenYB'`: `breen_rebrConj X Y Z pre post` is the Breen axiom in a context, its six
atoms `R₁(X,Y,Z)⁻¹`, `YB(X,Y,Z)⁻¹`, `R₁(X,Z,Y)` | `S'₁(Y,X,Z)⁻¹`, `YB'(X,Y,Z)`, `S''₁(X,Y,Z)` in their contexts between the
stations `brW0`, …, `brWn` (cells `brCell_*`); `hexSFirstW`, `hexSLastW` are `S'₁`, `S''₁` typed on words and
`hexSFirstW_eq_hexSVar₁W`, `hexSLastW_eq_hexSVar₁W` read them as `S₁` with the unit resp. counit of `a` as bookkeeping
(Jump's demates); `breen_yb_rebrConj` is the Yang–Baxter form `R₁(X,Z,Y) · S₁(X,Y,Z)⁻¹ · YB'⁻¹ · S₁(Y,X,Z) = YB · R₁(X,Y,Z)`
with free stations (the critical pair `hsCP_ybRS`), derived from the former by inversion in the `rebrConj` calculus
(`ctxIso_inv`, `rebrConj_inv`, `rebrConj_ctx_nest`, `ctxIso_rebrConj`), so that no triangle identity is handled by hand.

**The syllepsis through the braiding, and the exchange (v6).** `nu_braidNat_rebrConj X Y Z pre post` (+ `_assoc`): `YB'(X,Y,Z)⁻¹`,
`YB'(Y,X,Z)⁻¹`, `ν_{X,Y} ⊗ U_Z` is `U_Z ⊗ ν_{X,Y}` after `b_{X⊗Y,Z}` (the naturality of `b_{(−,U_Z)}` at `ν`, `braidNat_split`,
`braidNat_id_id_hom`; stations `nb*`, cells `nbCell_*`); `rebrConj_exchange pre η mid θ post`: two atoms on disjoint
segments commute (whisker exchange; stations `ex*`, cells `exCell_*`), stated for use right to left (the station on the
right is free); the cancellations with a continuation `rebrConj_trans_self_symm_assoc`, `rebrConj_trans_symm_self_assoc`,
`rebrConj_ctx_trans_self_symm_assoc`, `rebrConj_ctx_trans_symm_self_assoc`; and `ybnu_rebrConj X Y Z` (stations free): the
seven-atom chain of the critical pair `hsCP_ybnu` equals `U_Z ⊗ ν_{X,Y}` in its context, by these three alone.

**The hexR3 critical pair (v7).** `ctxIso_trans` (`ctxIso pre (η ≪≫ θ) post` splits); `hexR3_rebrConj X Y Z W pre post`:
the (1,3) shuffle axiom `shuffle_rebrConj` put into an outer context and re-associated as the pair reads it, `R₁(X,Y,Z⊗W) ·
(Y ⊗ R₁(X,Z,W)) = R₁(X,Y⊗Z,W) · (R₁(X,Y,Z) ⊗ W)` on the unframed `hexW`s (stations `braids_hr3_*`); the pair words `hr3pL1 …
hr3pR2`, the stations `hr3sL1 … hr3tR2`, and `hexR3_pair X Y Z W pre post` — the pair on the framed `hexRVar₁W`s, with free
stations and plain proof binders, derived by `hexRVar₁W_rebrConj`, `tlW_ctx_eq`/`trW_ctx_eq`, `rebrConj_ctx` alignment.

**Sorries.** None here; through `rebr`, the statements inherit the two Words coherence nodes `Cell.eval_unique` and
`threeFoldBraid_quasistrictBookkeeping`, as everything built on `rebrConj` does.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Atoms

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The words of the hexagon `S` at `(X, Y, Z)`: `a• ⊙ b_{X⊗Y,Z} ⊙ a•` and `(X ⊗ b_{Y,Z}) ⊙ a• ⊙ (b_{X,Z} ⊗ Y)`. -/
abbrev wHexSSrc (X Y Z : Obj B) : Word (X.tensor (Y.tensor Z)) ((Z.tensor X).tensor Y) :=
  (Word.assocInv X Y Z).comp ((Word.braid (X.tensor Y) Z).comp (Word.assocInv Z X Y))

abbrev wHexSTgt (X Y Z : Obj B) : Word (X.tensor (Y.tensor Z)) ((Z.tensor X).tensor Y) :=
  (Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp (Word.whiskerR (Word.braid X Z) Y))

/-- The hexagon `S`, typed on words (the atom HS). -/
abbrev hexSW (X Y Z : Obj B) : (wHexSSrc X Y Z).eval ≅ (wHexSTgt X Y Z).eval := hexS X.eval Y.eval Z.eval

/-- The target word of `S₁(X,Y,Z)`: `a ⊙ (X ⊗ b_{Y,Z}) ⊙ a• ⊙ (b_{X,Z} ⊗ Y) ⊙ a`. -/
abbrev wS₁Tgt (X Y Z : Obj B) : Word ((X.tensor Y).tensor Z) (Z.tensor (X.tensor Y)) :=
  (Word.assoc X Y Z).comp ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp
    ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y))))

/-- `S₁(X,Y,Z)`, typed on words. -/
abbrev hexSVar₁W (X Y Z : Obj B) : (Word.braid (X.tensor Y) Z).eval ≅ (wS₁Tgt X Y Z).eval := hexSVar₁ X.eval Y.eval Z.eval

/-- `S₁(X,Y,Z)` is the hexagon `S` under `a_{X,Y,Z}` and over `a_{Z,X,Y}`, framed by bookkeeping (the twin of
`hexRVar₁W_rebrConj`). -/
theorem hexSVar₁W_rebrConj (X Y Z : Obj B) :
    hexSVar₁W X Y Z =
      rebrConj (Word.braid (X.tensor Y) Z) (wS₁Tgt X Y Z) (ctxIso (Word.assoc X Y Z) (hexSW X Y Z) (Word.assoc Z X Y)) := by
  rw [rebrConj,
    rebr_eq_cell (Cell.trans (Cell.symm (Cell.compId (Word.braid (X.tensor Y) Z)))
      (Cell.trans (Cell.compL (Word.braid (X.tensor Y) Z) (Cell.symm (Cell.assocCounit Z X Y)))
      (Cell.trans (Cell.symm (Cell.compAssoc (Word.braid (X.tensor Y) Z) (Word.assocInv Z X Y) (Word.assoc Z X Y)))
      (Cell.trans (Cell.compR (Cell.symm (Cell.idComp _)) (Word.assoc Z X Y))
      (Cell.trans (Cell.compR (Cell.compR (Cell.assocUnit X Y Z) _) (Word.assoc Z X Y))
      (Cell.trans (Cell.compR (Cell.compAssoc (Word.assoc X Y Z) (Word.assocInv X Y Z) _) (Word.assoc Z X Y))
      (Cell.compAssoc (Word.assoc X Y Z) _ (Word.assoc Z X Y)))))))) rfl,
    rebr_eq_cell (Cell.trans (Cell.compL (Word.assoc X Y Z) (Cell.compAssoc (Word.whiskerL X (Word.braid Y Z)) _ (Word.assoc Z X Y)))
      (Cell.compL (Word.assoc X Y Z) (Cell.compL (Word.whiskerL X (Word.braid Y Z))
        (Cell.compAssoc (Word.assocInv X Z Y) (Word.whiskerR (Word.braid X Z) Y) (Word.assoc Z X Y))))) rfl]
  ext
  dsimp only [hexSVar₁W, hexSVar₁, hexSVarFirst, varSrcLast, varSrcFirst, bicategoricalIsoComp, Cell.eval, ctxIso, hexSW,
    Word.eval, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm, Iso.refl]
  bicategory

/-- Yang–Baxter as the naturality of `b` at `(U_X, b_{Y,Z})`, typed on words (the atom YB). -/
abbrev ybW (X Y Z : Obj B) :
    ((Word.whiskerL X (Word.braid Y Z)).comp (Word.braid X (Z.tensor Y))).eval ≅
      ((Word.braid X (Y.tensor Z)).comp (Word.whiskerR (Word.braid Y Z) X)).eval :=
  braidNat (𝟙 X.eval) (braid Y.eval Z.eval)

/-- Yang–Baxter as the naturality of `b` at `(b_{X,Y}, U_Z)`, typed on words (the atom YB'). -/
abbrev ybW' (X Y Z : Obj B) :
    ((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z)).eval ≅
      ((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y))).eval :=
  braidNat (braid X.eval Y.eval) (𝟙 Z.eval)

/-- The interchange of two braided blocks on disjoint strands, typed on words (the atom IC). -/
abbrev icW {s s' t t' : Obj B} (u : Word s s') (v : Word t t') :
    ((Word.whiskerR u t).comp (Word.whiskerL s' v)).eval ≅ ((Word.whiskerL s v).comp (Word.whiskerR u t')).eval :=
  (blockInterchange u.eval v.eval).symm

/-- A cell transported to its own words is itself. -/
theorem rebrConj_self {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) : rebrConj ws wt η (id rfl) (id rfl) = η := by
  simp only [rebrConj, rebr_refl, Iso.refl_trans, Iso.trans_refl]

/-- `rebrConj_trans_rebr` under a right-nested continuation (for the chain normal forms, by `erw`). -/
theorem rebrConj_trans_rebr_assoc {s t : Obj B} {a b w₁ w₂ : Word s t} (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids)
    (h₂ : w₂.braids = b.braids) (y : Word s t) (hy : b.braids = y.braids) {Z : s.eval ⟶ t.eval} (R : y.eval ≅ Z) :
    rebrConj a b η h₁ h₂ ≪≫ (rebr b y hy ≪≫ R) = rebrConj a y η h₁ (h₂.trans hy) ≪≫ R := by
  rw [← Iso.trans_assoc, rebrConj_trans_rebr]

/-- `rebr_trans_rebrConj` under a right-nested continuation. -/
theorem rebr_trans_rebrConj_assoc {s t : Obj B} {a b w₁ w₂ : Word s t} (x : Word s t) (hx : x.braids = a.braids)
    (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids) {Z : s.eval ⟶ t.eval} (R : b.eval ≅ Z) :
    rebr x a hx ≪≫ (rebrConj a b η h₁ h₂ ≪≫ R) = rebrConj x b η (hx.trans h₁) h₂ ≪≫ R := by
  rw [← Iso.trans_assoc, rebr_trans_rebrConj]

/-- The two words of the interchange of blocks `u`, `v` on disjoint strands. -/
abbrev icSrc {s s' t t' : Obj B} (u : Word s s') (v : Word t t') : Word (s.tensor t) (s'.tensor t') :=
  (Word.whiskerL s v).comp (Word.whiskerR u t')

abbrev icTgt {s s' t t' : Obj B} (u : Word s s') (v : Word t t') : Word (s.tensor t) (s'.tensor t') :=
  (Word.whiskerR u t).comp (Word.whiskerL s' v)

/-- The interchange of two blocks on disjoint strands, the direction of `blockInterchange`, typed on words. -/
abbrev icW' {s s' t t' : Obj B} (u : Word s s') (v : Word t t') : (icSrc u v).eval ≅ (icTgt u v).eval :=
  blockInterchange u.eval v.eval

/-- `S₁(X,Y,Z)⁻¹` as a transport (the twin of `hexRVar₁W_symm_rebrConj`). -/
theorem hexSVar₁W_symm_rebrConj (X Y Z : Obj B) :
    (hexSVar₁W X Y Z).symm =
      rebrConj (wS₁Tgt X Y Z) (Word.braid (X.tensor Y) Z) (ctxIso (Word.assoc X Y Z) (hexSW X Y Z).symm (Word.assoc Z X Y)) := by
  rw [hexSVar₁W_rebrConj, rebrConj_symm, ctxIso_symm]

end Atoms

section Ctx

variable {B : Type u}

/-- A formal context around a hole of type `Word m n`: left/right composition with words and tensoring with objects, as the
generated cells whisker their atoms (`whiskerLeftIso (Word.eval P)`, `whiskerRightIso _ (Word.eval P)`, `tlIso (Obj.eval O)`,
`trIso _ (Obj.eval O)`). -/
inductive Ctx (B : Type u) : Obj B → Obj B → Obj B → Obj B → Type u
  | hole {m n : Obj B} : Ctx B m n m n
  | compL {m n a a' b : Obj B} (P : Word a a') (C : Ctx B m n a' b) : Ctx B m n a b
  | compR {m n a b' b : Obj B} (C : Ctx B m n a b') (P : Word b' b) : Ctx B m n a b
  | tl {m n a b : Obj B} (O : Obj B) (C : Ctx B m n a b) : Ctx B m n (O.tensor a) (O.tensor b)
  | tr {m n a b : Obj B} (C : Ctx B m n a b) (O : Obj B) : Ctx B m n (a.tensor O) (b.tensor O)

namespace Ctx

variable {m n : Obj B}

/-- The word with `w` in the hole. -/
def fill : ∀ {a b : Obj B}, Ctx B m n a b → Word m n → Word a b
  | _, _, hole, w => w
  | _, _, compL P C, w => P.comp (C.fill w)
  | _, _, compR C P, w => (C.fill w).comp P
  | _, _, tl O C, w => Word.whiskerL O (C.fill w)
  | _, _, tr C O, w => Word.whiskerR (C.fill w) O

/-- The tensorings of the context applied to an object. -/
def tens : ∀ {a b : Obj B}, Ctx B m n a b → Obj B → Obj B
  | _, _, hole, x => x
  | _, _, compL _ C, x => C.tens x
  | _, _, compR C _, x => C.tens x
  | _, _, tl O C, x => O.tensor (C.tens x)
  | _, _, tr C O, x => (C.tens x).tensor O

/-- A word tensored by the context's tensorings. -/
def wrapW : ∀ {a b : Obj B} (C : Ctx B m n a b) {x y : Obj B}, Word x y → Word (C.tens x) (C.tens y)
  | _, _, hole, _, _, w => w
  | _, _, compL _ C, _, _, w => C.wrapW w
  | _, _, compR C _, _, _, w => C.wrapW w
  | _, _, tl O C, _, _, w => Word.whiskerL O (C.wrapW w)
  | _, _, tr C O, _, _, w => Word.whiskerR (C.wrapW w) O

/-- The word before the hole, flattened. -/
def pre : ∀ {a b : Obj B} (C : Ctx B m n a b), Word a (C.tens m)
  | _, _, hole => Word.id m
  | _, _, compL P C => P.comp C.pre
  | _, _, compR C _ => C.pre
  | _, _, tl O C => Word.whiskerL O C.pre
  | _, _, tr C O => Word.whiskerR C.pre O

/-- The word after the hole, flattened. -/
def post : ∀ {a b : Obj B} (C : Ctx B m n a b), Word (C.tens n) b
  | _, _, hole => Word.id n
  | _, _, compL _ C => C.post
  | _, _, compR C P => C.post.comp P
  | _, _, tl O C => Word.whiskerL O C.post
  | _, _, tr C O => Word.whiskerR C.post O

/-- The braids of a filled context depend only on the braids of the filling. -/
theorem braids_fill_congr {a b : Obj B} (C : Ctx B m n a b) {x y : Word m n} (h : x.braids = y.braids) :
    (C.fill x).braids = (C.fill y).braids := by
  induction C with
  | hole => exact h
  | compL P C ih => exact braids_compL P ih
  | compR C P ih => exact braids_compR ih P
  | tl O C ih => exact braids_whiskerL O ih
  | tr C O ih => exact braids_whiskerR ih O

theorem braids_fill {a b : Obj B} (C : Ctx B m n a b) (w : Word m n) :
    (C.fill w).braids = (C.pre.comp ((C.wrapW w).comp C.post)).braids := by
  induction C with
  | hole => simp only [fill, pre, post, wrapW, Word.braids, Word.braidsAux, List.nil_append, List.append_nil]; try rfl
  | compL P C ih =>
    simp only [fill, pre, post, wrapW, Word.braids, Word.braidsAux] at ih ⊢; rw [ih, List.append_assoc]; try rfl
  | compR C P ih =>
    simp only [fill, pre, post, wrapW, Word.braids, Word.braidsAux] at ih ⊢; rw [ih, List.append_assoc, List.append_assoc]; try rfl
  | tl O C ih =>
    simp only [fill, pre, post, wrapW, Word.braids, Word.braidsAux, List.nil_append] at ih ⊢
    rw [Word.braidsAux_shift (C.fill w), ih, List.map_append, List.map_append, ← Word.braidsAux_shift C.pre,
      ← Word.braidsAux_shift (C.wrapW w), ← Word.braidsAux_shift C.post]
  | tr C O ih => simp only [fill, pre, post, wrapW, Word.braids, Word.braidsAux] at ih ⊢; rw [ih]

theorem braids_fill_ctx {a b : Obj B} (C : Ctx B m n a b) {m₁ n₁ : Obj B} (p : Word m m₁) (w : Word m₁ n₁) (q : Word n₁ n) :
    (C.fill (p.comp (w.comp q))).braids =
      ((C.pre.comp (C.wrapW p)).comp ((C.wrapW w).comp ((C.wrapW q).comp C.post))).braids := by
  induction C with
  | hole => simp only [fill, pre, post, wrapW, Word.braids, Word.braidsAux, List.nil_append, List.append_nil]; try rfl
  | compL P C ih =>
    simp only [fill, pre, post, wrapW, Word.braids, Word.braidsAux] at ih ⊢; rw [ih]; simp only [List.append_assoc]; try rfl
  | compR C P ih =>
    simp only [fill, pre, post, wrapW, Word.braids, Word.braidsAux] at ih ⊢; rw [ih]; simp only [List.append_assoc]; try rfl
  | tl O C ih =>
    simp only [fill, pre, post, wrapW, Word.braids, Word.braidsAux, List.nil_append] at ih ⊢
    rw [Word.braidsAux_shift (C.fill _), ih, List.map_append, List.map_append, List.map_append, List.map_append,
      ← Word.braidsAux_shift C.pre, ← Word.braidsAux_shift (C.wrapW p), ← Word.braidsAux_shift (C.wrapW w),
      ← Word.braidsAux_shift (C.wrapW q), ← Word.braidsAux_shift C.post]
  | tr C O ih => simp only [fill, pre, post, wrapW, Word.braids, Word.braidsAux] at ih ⊢; rw [ih]

variable [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- A cell in the hole, whiskered by the context as the generated cells are. -/
def act : ∀ {a b : Obj B} (C : Ctx B m n a b) {ws wt : Word m n}, (ws.eval ≅ wt.eval) → ((C.fill ws).eval ≅ (C.fill wt).eval)
  | _, _, hole, _, _, η => η
  | _, _, compL P C, _, _, η => whiskerLeftIso P.eval (C.act η)
  | _, _, compR C P, _, _, η => whiskerRightIso (C.act η) P.eval
  | _, _, tl O C, _, _, η => tlIso O.eval (C.act η)
  | _, _, tr C O, _, _, η => trIso (C.act η) O.eval

/-- A cell tensored by the context's tensorings. -/
def wrap : ∀ {a b : Obj B} (C : Ctx B m n a b) {x y : Obj B} {vs vt : Word x y},
    (vs.eval ≅ vt.eval) → ((C.wrapW vs).eval ≅ (C.wrapW vt).eval)
  | _, _, hole, _, _, _, _, η => η
  | _, _, compL _ C, _, _, _, _, η => C.wrap η
  | _, _, compR C _, _, _, _, _, η => C.wrap η
  | _, _, tl O C, _, _, _, _, η => tlW O (C.wrap η)
  | _, _, tr C O, _, _, _, _, η => trW (C.wrap η) O

/-- A transported cell in a context is the transport of the whiskered cell. -/
theorem act_rebrConj {a b : Obj B} (C : Ctx B m n a b) {x y ws wt : Word m n} (θ : ws.eval ≅ wt.eval)
    (h₁ : x.braids = ws.braids) (h₂ : wt.braids = y.braids) :
    C.act (rebrConj x y θ h₁ h₂) =
      rebrConj (C.fill x) (C.fill y) (C.act θ) (C.braids_fill_congr h₁) (C.braids_fill_congr h₂) := by
  induction C with
  | hole => rfl
  | compL P C ih => simp only [act, fill]; rw [ih, rebrConj_whiskerLeft]
  | compR C P ih => simp only [act, fill]; rw [ih, rebrConj_whiskerRight]
  | tl O C ih => simp only [act, fill]; rw [ih, rebrConj_tlIso]
  | tr C O ih => simp only [act, fill]; rw [ih, rebrConj_trIso]

/-- **A whiskered cell is the transport of the cell in its flattened context.** -/
theorem act_eq {a b : Obj B} (C : Ctx B m n a b) {ws wt : Word m n} (η : ws.eval ≅ wt.eval) :
    C.act η = rebrConj (C.fill ws) (C.fill wt) (ctxIso C.pre (C.wrap η) C.post) (C.braids_fill ws) (C.braids_fill wt).symm := by
  induction C with
  | hole =>
    simp only [act, wrap, fill, pre, post]
    conv_lhs => rw [← rebrConj_self η]
    rw [rebrConj_bare_pad η (id rfl) (id rfl)]; try rfl
  | compL P C ih => simp only [act, wrap, fill, pre, post]; rw [ih, rebrConj_whiskerLeft, rebrConj_wl_ctx]; try rfl
  | compR C P ih => simp only [act, wrap, fill, pre, post]; rw [ih, rebrConj_whiskerRight, rebrConj_ctx_wr]; try rfl
  | tl O C ih => simp only [act, wrap, fill, pre, post]; rw [ih, rebrConj_tlIso, rebrConj_tlW_ctx]; try rfl
  | tr C O ih => simp only [act, wrap, fill, pre, post]; rw [ih, rebrConj_trIso, rebrConj_trW_ctx]; try rfl

/-- **A cell in a context, whiskered by a formal context, is the transport of the wrapped cell in the flattened
context.** The proofs of the braid equalities are the generic ones, so that further rewriting sees their types. -/
theorem act_ctx_eq {a b : Obj B} (C : Ctx B m n a b) {m₁ n₁ : Obj B} (p : Word m m₁) {vs vt : Word m₁ n₁}
    (η : vs.eval ≅ vt.eval) (q : Word n₁ n) :
    C.act (ctxIso p η q) =
      rebrConj (C.fill (p.comp (vs.comp q))) (C.fill (p.comp (vt.comp q)))
        (ctxIso (C.pre.comp (C.wrapW p)) (C.wrap η) ((C.wrapW q).comp C.post)) (C.braids_fill_ctx p vs q)
        (C.braids_fill_ctx p vt q).symm := by
  induction C with
  | hole =>
    simp only [act, wrap, fill, pre, post, wrapW]
    conv_lhs => rw [← rebrConj_self (ctxIso p η q)]
    rw [rebrConj_ctx' η ((Word.id m).comp p) (q.comp (Word.id n))]
    · rfl
    · simp only [Word.braids, Word.braidsAux, List.nil_append]
    · simp only [Word.braids, Word.braidsAux, List.append_nil]
  | compL P C ih =>
    simp only [act, wrap, fill, pre, post, wrapW]
    rw [ih, rebrConj_whiskerLeft, rebrConj_wl_ctx, rebrConj_ctx' _ ((P.comp C.pre).comp (C.wrapW p)) ((C.wrapW q).comp C.post)]
    · rfl
    · simp only [Word.braids, Word.braidsAux, List.append_assoc]
    · rfl
  | compR C P ih =>
    simp only [act, wrap, fill, pre, post, wrapW]
    rw [ih, rebrConj_whiskerRight, rebrConj_ctx_wr, rebrConj_ctx' _ (C.pre.comp (C.wrapW p)) ((C.wrapW q).comp (C.post.comp P))]
    · rfl
    · rfl
    · simp only [Word.braids, Word.braidsAux, List.append_assoc]
  | tl O C ih =>
    simp only [act, wrap, fill, pre, post, wrapW]
    rw [ih, rebrConj_tlIso, rebrConj_tlW_ctx,
      rebrConj_ctx' _ ((Word.whiskerL O C.pre).comp (Word.whiskerL O (C.wrapW p)))
        ((Word.whiskerL O (C.wrapW q)).comp (Word.whiskerL O C.post))]
    · rfl
    · simp only [Word.braids, Word.braidsAux, List.nil_append]
    · simp only [Word.braids, Word.braidsAux, List.nil_append]
  | tr C O ih =>
    simp only [act, wrap, fill, pre, post, wrapW]
    rw [ih, rebrConj_trIso, rebrConj_trW_ctx,
      rebrConj_ctx' _ ((Word.whiskerR C.pre O).comp (Word.whiskerR (C.wrapW p) O))
        ((Word.whiskerR (C.wrapW q) O).comp (Word.whiskerR C.post O))]
    · rfl
    · rfl
    · rfl

end Ctx

end Ctx

section Braids

variable {B : Type u}

/-- The braids of the structural steps. -/
theorem braids_compAssoc {a b c d : Obj B} (f : Word a b) (g : Word b c) (h : Word c d) :
    ((f.comp g).comp h).braids = (f.comp (g.comp h)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

theorem braids_idComp {a b : Obj B} (f : Word a b) : ((Word.id a).comp f).braids = f.braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append]

theorem braids_compId {a b : Obj B} (f : Word a b) : (f.comp (Word.id b)).braids = f.braids := by
  simp only [Word.braids, Word.braidsAux, List.append_nil]

end Braids

section RuleForms

/-! ### The engine's rule cells in `rebrConj` form

The straightening core's rule cells are the raw atoms (`hexSVar₁`, `hexRVar₁`, `braidNat (𝟙 _) (braid _ _)`,
`braidNat (braid _ _) (𝟙 _)`, `blockInterchange`, `syllepsis`) and their inverses, under one of the four wrappers `tlIso`,
`trIso`, `whiskerLeftIso`, `whiskerRightIso` (the engine's `tlIso`/`trIso` whiskerings are `tlW`/`trW`). Each lemma below
has the raw cell on the left, so that `rw` finds it in generated code, and one `rebrConj` of the wrapped atom on the right.
The structural steps (`α_`, `λ_`, `ρ_` on words and their inverses, under the same wrappers) are `rebr`. -/

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

theorem hexSVar₁_rebrConj (X Y Z : Obj B) :
    (hexSVar₁ X.eval Y.eval Z.eval) = rebrConj (Word.braid (X.tensor Y) Z) (wS₁Tgt X Y Z) (ctxIso (Word.assoc X Y Z) (hexSW X Y Z) (Word.assoc Z X Y)) :=
  hexSVar₁W_rebrConj X Y Z

theorem hexSVar₁_tlIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    tlIso O.eval (hexSVar₁ X.eval Y.eval Z.eval) = rebrConj (Word.whiskerL O (Word.braid (X.tensor Y) Z)) (Word.whiskerL O (wS₁Tgt X Y Z)) (tlW O (ctxIso (Word.assoc X Y Z) (hexSW X Y Z) (Word.assoc Z X Y))) := by
  show tlW O (hexSVar₁W X Y Z) = _
  rw [hexSVar₁W_rebrConj, rebrConj_tlW]

theorem hexSVar₁_trIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    trIso (hexSVar₁ X.eval Y.eval Z.eval) O.eval = rebrConj (Word.whiskerR (Word.braid (X.tensor Y) Z) O) (Word.whiskerR (wS₁Tgt X Y Z) O) (trW (ctxIso (Word.assoc X Y Z) (hexSW X Y Z) (Word.assoc Z X Y)) O) := by
  show trW (hexSVar₁W X Y Z) O = _
  rw [hexSVar₁W_rebrConj, rebrConj_trW]

theorem hexSVar₁_whiskerLeftIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word r ((X.tensor Y).tensor Z)) :
    whiskerLeftIso P.eval (hexSVar₁ X.eval Y.eval Z.eval) = rebrConj (P.comp (Word.braid (X.tensor Y) Z)) (P.comp (wS₁Tgt X Y Z)) (wlIso P (ctxIso (Word.assoc X Y Z) (hexSW X Y Z) (Word.assoc Z X Y))) := by
  show wlIso P (hexSVar₁W X Y Z) = _
  rw [hexSVar₁W_rebrConj, rebrConj_wlIso]

theorem hexSVar₁_whiskerRightIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word (Z.tensor (X.tensor Y)) r) :
    whiskerRightIso (hexSVar₁ X.eval Y.eval Z.eval) P.eval = rebrConj ((Word.braid (X.tensor Y) Z).comp P) ((wS₁Tgt X Y Z).comp P) (wrIso (ctxIso (Word.assoc X Y Z) (hexSW X Y Z) (Word.assoc Z X Y)) P) := by
  show wrIso (hexSVar₁W X Y Z) P = _
  rw [hexSVar₁W_rebrConj, rebrConj_wrIso]

theorem hexSVar₁_symm_rebrConj (X Y Z : Obj B) :
    (hexSVar₁ X.eval Y.eval Z.eval).symm = rebrConj (wS₁Tgt X Y Z) (Word.braid (X.tensor Y) Z) (ctxIso (Word.assoc X Y Z) (hexSW X Y Z).symm (Word.assoc Z X Y)) :=
  hexSVar₁W_symm_rebrConj X Y Z

theorem hexSVar₁_symm_tlIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    tlIso O.eval (hexSVar₁ X.eval Y.eval Z.eval).symm = rebrConj (Word.whiskerL O (wS₁Tgt X Y Z)) (Word.whiskerL O (Word.braid (X.tensor Y) Z)) (tlW O (ctxIso (Word.assoc X Y Z) (hexSW X Y Z).symm (Word.assoc Z X Y))) := by
  show tlW O (hexSVar₁W X Y Z).symm = _
  rw [hexSVar₁W_symm_rebrConj, rebrConj_tlW]

theorem hexSVar₁_symm_trIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    trIso (hexSVar₁ X.eval Y.eval Z.eval).symm O.eval = rebrConj (Word.whiskerR (wS₁Tgt X Y Z) O) (Word.whiskerR (Word.braid (X.tensor Y) Z) O) (trW (ctxIso (Word.assoc X Y Z) (hexSW X Y Z).symm (Word.assoc Z X Y)) O) := by
  show trW (hexSVar₁W X Y Z).symm O = _
  rw [hexSVar₁W_symm_rebrConj, rebrConj_trW]

theorem hexSVar₁_symm_whiskerLeftIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word r ((X.tensor Y).tensor Z)) :
    whiskerLeftIso P.eval (hexSVar₁ X.eval Y.eval Z.eval).symm = rebrConj (P.comp (wS₁Tgt X Y Z)) (P.comp (Word.braid (X.tensor Y) Z)) (wlIso P (ctxIso (Word.assoc X Y Z) (hexSW X Y Z).symm (Word.assoc Z X Y))) := by
  show wlIso P (hexSVar₁W X Y Z).symm = _
  rw [hexSVar₁W_symm_rebrConj, rebrConj_wlIso]

theorem hexSVar₁_symm_whiskerRightIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word (Z.tensor (X.tensor Y)) r) :
    whiskerRightIso (hexSVar₁ X.eval Y.eval Z.eval).symm P.eval = rebrConj ((wS₁Tgt X Y Z).comp P) ((Word.braid (X.tensor Y) Z).comp P) (wrIso (ctxIso (Word.assoc X Y Z) (hexSW X Y Z).symm (Word.assoc Z X Y)) P) := by
  show wrIso (hexSVar₁W X Y Z).symm P = _
  rw [hexSVar₁W_symm_rebrConj, rebrConj_wrIso]

theorem braidNat_id_braid_rebrConj (X Y Z : Obj B) :
    (braidNat (𝟙 X.eval) (braid Y.eval Z.eval)) = rebrConj ((Word.whiskerL X (Word.braid Y Z)).comp (Word.braid X (Z.tensor Y))) ((Word.braid X (Y.tensor Z)).comp (Word.whiskerR (Word.braid Y Z) X)) (ybW X Y Z) :=
  (rebrConj_self (ybW X Y Z)).symm

theorem braidNat_id_braid_tlIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    tlIso O.eval (braidNat (𝟙 X.eval) (braid Y.eval Z.eval)) = rebrConj (Word.whiskerL O ((Word.whiskerL X (Word.braid Y Z)).comp (Word.braid X (Z.tensor Y)))) (Word.whiskerL O ((Word.braid X (Y.tensor Z)).comp (Word.whiskerR (Word.braid Y Z) X))) (tlW O (ybW X Y Z)) := by
  show tlW O (ybW X Y Z) = _
  conv_lhs => rw [← rebrConj_self (ybW X Y Z)]
  rw [rebrConj_tlW]

theorem braidNat_id_braid_trIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    trIso (braidNat (𝟙 X.eval) (braid Y.eval Z.eval)) O.eval = rebrConj (Word.whiskerR ((Word.whiskerL X (Word.braid Y Z)).comp (Word.braid X (Z.tensor Y))) O) (Word.whiskerR ((Word.braid X (Y.tensor Z)).comp (Word.whiskerR (Word.braid Y Z) X)) O) (trW (ybW X Y Z) O) := by
  show trW (ybW X Y Z) O = _
  conv_lhs => rw [← rebrConj_self (ybW X Y Z)]
  rw [rebrConj_trW]

theorem braidNat_id_braid_whiskerLeftIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word r (X.tensor (Y.tensor Z))) :
    whiskerLeftIso P.eval (braidNat (𝟙 X.eval) (braid Y.eval Z.eval)) = rebrConj (P.comp ((Word.whiskerL X (Word.braid Y Z)).comp (Word.braid X (Z.tensor Y)))) (P.comp ((Word.braid X (Y.tensor Z)).comp (Word.whiskerR (Word.braid Y Z) X))) (wlIso P (ybW X Y Z)) := by
  show wlIso P (ybW X Y Z) = _
  conv_lhs => rw [← rebrConj_self (ybW X Y Z)]
  rw [rebrConj_wlIso]

theorem braidNat_id_braid_whiskerRightIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word ((Z.tensor Y).tensor X) r) :
    whiskerRightIso (braidNat (𝟙 X.eval) (braid Y.eval Z.eval)) P.eval = rebrConj (((Word.whiskerL X (Word.braid Y Z)).comp (Word.braid X (Z.tensor Y))).comp P) (((Word.braid X (Y.tensor Z)).comp (Word.whiskerR (Word.braid Y Z) X)).comp P) (wrIso (ybW X Y Z) P) := by
  show wrIso (ybW X Y Z) P = _
  conv_lhs => rw [← rebrConj_self (ybW X Y Z)]
  rw [rebrConj_wrIso]

theorem braidNat_id_braid_symm_rebrConj (X Y Z : Obj B) :
    (braidNat (𝟙 X.eval) (braid Y.eval Z.eval)).symm = rebrConj ((Word.braid X (Y.tensor Z)).comp (Word.whiskerR (Word.braid Y Z) X)) ((Word.whiskerL X (Word.braid Y Z)).comp (Word.braid X (Z.tensor Y))) (ybW X Y Z).symm :=
  (rebrConj_self (ybW X Y Z).symm).symm

theorem braidNat_id_braid_symm_tlIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    tlIso O.eval (braidNat (𝟙 X.eval) (braid Y.eval Z.eval)).symm = rebrConj (Word.whiskerL O ((Word.braid X (Y.tensor Z)).comp (Word.whiskerR (Word.braid Y Z) X))) (Word.whiskerL O ((Word.whiskerL X (Word.braid Y Z)).comp (Word.braid X (Z.tensor Y)))) (tlW O (ybW X Y Z).symm) := by
  show tlW O (ybW X Y Z).symm = _
  conv_lhs => rw [← rebrConj_self (ybW X Y Z).symm]
  rw [rebrConj_tlW]

theorem braidNat_id_braid_symm_trIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    trIso (braidNat (𝟙 X.eval) (braid Y.eval Z.eval)).symm O.eval = rebrConj (Word.whiskerR ((Word.braid X (Y.tensor Z)).comp (Word.whiskerR (Word.braid Y Z) X)) O) (Word.whiskerR ((Word.whiskerL X (Word.braid Y Z)).comp (Word.braid X (Z.tensor Y))) O) (trW (ybW X Y Z).symm O) := by
  show trW (ybW X Y Z).symm O = _
  conv_lhs => rw [← rebrConj_self (ybW X Y Z).symm]
  rw [rebrConj_trW]

theorem braidNat_id_braid_symm_whiskerLeftIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word r (X.tensor (Y.tensor Z))) :
    whiskerLeftIso P.eval (braidNat (𝟙 X.eval) (braid Y.eval Z.eval)).symm = rebrConj (P.comp ((Word.braid X (Y.tensor Z)).comp (Word.whiskerR (Word.braid Y Z) X))) (P.comp ((Word.whiskerL X (Word.braid Y Z)).comp (Word.braid X (Z.tensor Y)))) (wlIso P (ybW X Y Z).symm) := by
  show wlIso P (ybW X Y Z).symm = _
  conv_lhs => rw [← rebrConj_self (ybW X Y Z).symm]
  rw [rebrConj_wlIso]

theorem braidNat_id_braid_symm_whiskerRightIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word ((Z.tensor Y).tensor X) r) :
    whiskerRightIso (braidNat (𝟙 X.eval) (braid Y.eval Z.eval)).symm P.eval = rebrConj (((Word.braid X (Y.tensor Z)).comp (Word.whiskerR (Word.braid Y Z) X)).comp P) (((Word.whiskerL X (Word.braid Y Z)).comp (Word.braid X (Z.tensor Y))).comp P) (wrIso (ybW X Y Z).symm P) := by
  show wrIso (ybW X Y Z).symm P = _
  conv_lhs => rw [← rebrConj_self (ybW X Y Z).symm]
  rw [rebrConj_wrIso]

theorem braidNat_braid_id_rebrConj (X Y Z : Obj B) :
    (braidNat (braid X.eval Y.eval) (𝟙 Z.eval)) = rebrConj ((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z)) ((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y))) (ybW' X Y Z) :=
  (rebrConj_self (ybW' X Y Z)).symm

theorem braidNat_braid_id_tlIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    tlIso O.eval (braidNat (braid X.eval Y.eval) (𝟙 Z.eval)) = rebrConj (Word.whiskerL O ((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z))) (Word.whiskerL O ((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y)))) (tlW O (ybW' X Y Z)) := by
  show tlW O (ybW' X Y Z) = _
  conv_lhs => rw [← rebrConj_self (ybW' X Y Z)]
  rw [rebrConj_tlW]

theorem braidNat_braid_id_trIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    trIso (braidNat (braid X.eval Y.eval) (𝟙 Z.eval)) O.eval = rebrConj (Word.whiskerR ((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z)) O) (Word.whiskerR ((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y))) O) (trW (ybW' X Y Z) O) := by
  show trW (ybW' X Y Z) O = _
  conv_lhs => rw [← rebrConj_self (ybW' X Y Z)]
  rw [rebrConj_trW]

theorem braidNat_braid_id_whiskerLeftIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word r ((X.tensor Y).tensor Z)) :
    whiskerLeftIso P.eval (braidNat (braid X.eval Y.eval) (𝟙 Z.eval)) = rebrConj (P.comp ((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z))) (P.comp ((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y)))) (wlIso P (ybW' X Y Z)) := by
  show wlIso P (ybW' X Y Z) = _
  conv_lhs => rw [← rebrConj_self (ybW' X Y Z)]
  rw [rebrConj_wlIso]

theorem braidNat_braid_id_whiskerRightIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word (Z.tensor (Y.tensor X)) r) :
    whiskerRightIso (braidNat (braid X.eval Y.eval) (𝟙 Z.eval)) P.eval = rebrConj (((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z)).comp P) (((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y))).comp P) (wrIso (ybW' X Y Z) P) := by
  show wrIso (ybW' X Y Z) P = _
  conv_lhs => rw [← rebrConj_self (ybW' X Y Z)]
  rw [rebrConj_wrIso]

theorem braidNat_braid_id_symm_rebrConj (X Y Z : Obj B) :
    (braidNat (braid X.eval Y.eval) (𝟙 Z.eval)).symm = rebrConj ((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y))) ((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z)) (ybW' X Y Z).symm :=
  (rebrConj_self (ybW' X Y Z).symm).symm

theorem braidNat_braid_id_symm_tlIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    tlIso O.eval (braidNat (braid X.eval Y.eval) (𝟙 Z.eval)).symm = rebrConj (Word.whiskerL O ((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y)))) (Word.whiskerL O ((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z))) (tlW O (ybW' X Y Z).symm) := by
  show tlW O (ybW' X Y Z).symm = _
  conv_lhs => rw [← rebrConj_self (ybW' X Y Z).symm]
  rw [rebrConj_tlW]

theorem braidNat_braid_id_symm_trIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    trIso (braidNat (braid X.eval Y.eval) (𝟙 Z.eval)).symm O.eval = rebrConj (Word.whiskerR ((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y))) O) (Word.whiskerR ((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z)) O) (trW (ybW' X Y Z).symm O) := by
  show trW (ybW' X Y Z).symm O = _
  conv_lhs => rw [← rebrConj_self (ybW' X Y Z).symm]
  rw [rebrConj_trW]

theorem braidNat_braid_id_symm_whiskerLeftIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word r ((X.tensor Y).tensor Z)) :
    whiskerLeftIso P.eval (braidNat (braid X.eval Y.eval) (𝟙 Z.eval)).symm = rebrConj (P.comp ((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y)))) (P.comp ((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z))) (wlIso P (ybW' X Y Z).symm) := by
  show wlIso P (ybW' X Y Z).symm = _
  conv_lhs => rw [← rebrConj_self (ybW' X Y Z).symm]
  rw [rebrConj_wlIso]

theorem braidNat_braid_id_symm_whiskerRightIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word (Z.tensor (Y.tensor X)) r) :
    whiskerRightIso (braidNat (braid X.eval Y.eval) (𝟙 Z.eval)).symm P.eval = rebrConj (((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y))).comp P) (((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z)).comp P) (wrIso (ybW' X Y Z).symm P) := by
  show wrIso (ybW' X Y Z).symm P = _
  conv_lhs => rw [← rebrConj_self (ybW' X Y Z).symm]
  rw [rebrConj_wrIso]

theorem blockInterchange_rebrConj {s s' t t' : Obj B} (u : Word s s') (v : Word t t') :
    (blockInterchange u.eval v.eval) = rebrConj (icSrc u v) (icTgt u v) (icW' u v) :=
  (rebrConj_self (icW' u v)).symm

theorem blockInterchange_tlIso_rebrConj {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (O : Obj B) :
    tlIso O.eval (blockInterchange u.eval v.eval) = rebrConj (Word.whiskerL O (icSrc u v)) (Word.whiskerL O (icTgt u v)) (tlW O (icW' u v)) := by
  show tlW O (icW' u v) = _
  conv_lhs => rw [← rebrConj_self (icW' u v)]
  rw [rebrConj_tlW]

theorem blockInterchange_trIso_rebrConj {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (O : Obj B) :
    trIso (blockInterchange u.eval v.eval) O.eval = rebrConj (Word.whiskerR (icSrc u v) O) (Word.whiskerR (icTgt u v) O) (trW (icW' u v) O) := by
  show trW (icW' u v) O = _
  conv_lhs => rw [← rebrConj_self (icW' u v)]
  rw [rebrConj_trW]

theorem blockInterchange_whiskerLeftIso_rebrConj {s s' t t' : Obj B} (u : Word s s') (v : Word t t') {r : Obj B} (P : Word r (s.tensor t)) :
    whiskerLeftIso P.eval (blockInterchange u.eval v.eval) = rebrConj (P.comp (icSrc u v)) (P.comp (icTgt u v)) (wlIso P (icW' u v)) := by
  show wlIso P (icW' u v) = _
  conv_lhs => rw [← rebrConj_self (icW' u v)]
  rw [rebrConj_wlIso]

theorem blockInterchange_whiskerRightIso_rebrConj {s s' t t' : Obj B} (u : Word s s') (v : Word t t') {r : Obj B} (P : Word (s'.tensor t') r) :
    whiskerRightIso (blockInterchange u.eval v.eval) P.eval = rebrConj ((icSrc u v).comp P) ((icTgt u v).comp P) (wrIso (icW' u v) P) := by
  show wrIso (icW' u v) P = _
  conv_lhs => rw [← rebrConj_self (icW' u v)]
  rw [rebrConj_wrIso]

theorem blockInterchange_symm_rebrConj {s s' t t' : Obj B} (u : Word s s') (v : Word t t') :
    (blockInterchange u.eval v.eval).symm = rebrConj (icTgt u v) (icSrc u v) (icW u v) :=
  (rebrConj_self (icW u v)).symm

theorem blockInterchange_symm_tlIso_rebrConj {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (O : Obj B) :
    tlIso O.eval (blockInterchange u.eval v.eval).symm = rebrConj (Word.whiskerL O (icTgt u v)) (Word.whiskerL O (icSrc u v)) (tlW O (icW u v)) := by
  show tlW O (icW u v) = _
  conv_lhs => rw [← rebrConj_self (icW u v)]
  rw [rebrConj_tlW]

theorem blockInterchange_symm_trIso_rebrConj {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (O : Obj B) :
    trIso (blockInterchange u.eval v.eval).symm O.eval = rebrConj (Word.whiskerR (icTgt u v) O) (Word.whiskerR (icSrc u v) O) (trW (icW u v) O) := by
  show trW (icW u v) O = _
  conv_lhs => rw [← rebrConj_self (icW u v)]
  rw [rebrConj_trW]

theorem blockInterchange_symm_whiskerLeftIso_rebrConj {s s' t t' : Obj B} (u : Word s s') (v : Word t t') {r : Obj B} (P : Word r (s.tensor t)) :
    whiskerLeftIso P.eval (blockInterchange u.eval v.eval).symm = rebrConj (P.comp (icTgt u v)) (P.comp (icSrc u v)) (wlIso P (icW u v)) := by
  show wlIso P (icW u v) = _
  conv_lhs => rw [← rebrConj_self (icW u v)]
  rw [rebrConj_wlIso]

theorem blockInterchange_symm_whiskerRightIso_rebrConj {s s' t t' : Obj B} (u : Word s s') (v : Word t t') {r : Obj B} (P : Word (s'.tensor t') r) :
    whiskerRightIso (blockInterchange u.eval v.eval).symm P.eval = rebrConj ((icTgt u v).comp P) ((icSrc u v).comp P) (wrIso (icW u v) P) := by
  show wrIso (icW u v) P = _
  conv_lhs => rw [← rebrConj_self (icW u v)]
  rw [rebrConj_wrIso]

/-! #### Structural steps as bookkeeping -/

theorem assoc_eq_rebr {a b c d : Obj B} (f : Word a b) (g : Word b c) (h : Word c d) :
    (α_ f.eval g.eval h.eval) = rebr ((f.comp g).comp h) (f.comp (g.comp h)) (braids_compAssoc f g h) :=
  (rebr_eq_cell (Cell.compAssoc f g h) (braids_compAssoc f g h)).symm

theorem assoc_tlIso_eq_rebr {a b c d : Obj B} (f : Word a b) (g : Word b c) (h : Word c d) (O : Obj B) :
    tlIso O.eval (α_ f.eval g.eval h.eval) = rebr (Word.whiskerL O ((f.comp g).comp h)) (Word.whiskerL O (f.comp (g.comp h))) (braids_whiskerL O (braids_compAssoc f g h)) :=
  (rebr_eq_cell (Cell.whiskerL O (Cell.compAssoc f g h)) (braids_whiskerL O (braids_compAssoc f g h))).symm

theorem assoc_trIso_eq_rebr {a b c d : Obj B} (f : Word a b) (g : Word b c) (h : Word c d) (O : Obj B) :
    trIso (α_ f.eval g.eval h.eval) O.eval = rebr (Word.whiskerR ((f.comp g).comp h) O) (Word.whiskerR (f.comp (g.comp h)) O) (braids_whiskerR (braids_compAssoc f g h) O) :=
  (rebr_eq_cell (Cell.whiskerR (Cell.compAssoc f g h) O) (braids_whiskerR (braids_compAssoc f g h) O)).symm

theorem assoc_whiskerLeftIso_eq_rebr {a b c d : Obj B} (f : Word a b) (g : Word b c) (h : Word c d) {r : Obj B} (P : Word r a) :
    whiskerLeftIso P.eval (α_ f.eval g.eval h.eval) = rebr (P.comp ((f.comp g).comp h)) (P.comp (f.comp (g.comp h))) (braids_compL P (braids_compAssoc f g h)) :=
  (rebr_eq_cell (Cell.compL P (Cell.compAssoc f g h)) (braids_compL P (braids_compAssoc f g h))).symm

theorem assoc_whiskerRightIso_eq_rebr {a b c d : Obj B} (f : Word a b) (g : Word b c) (h : Word c d) {r : Obj B} (P : Word d r) :
    whiskerRightIso (α_ f.eval g.eval h.eval) P.eval = rebr (((f.comp g).comp h).comp P) ((f.comp (g.comp h)).comp P) (braids_compR (braids_compAssoc f g h) P) :=
  (rebr_eq_cell (Cell.compR (Cell.compAssoc f g h) P) (braids_compR (braids_compAssoc f g h) P)).symm

theorem assoc_symm_eq_rebr {a b c d : Obj B} (f : Word a b) (g : Word b c) (h : Word c d) :
    (α_ f.eval g.eval h.eval).symm = rebr (f.comp (g.comp h)) ((f.comp g).comp h) (braids_compAssoc f g h).symm :=
  (rebr_eq_cell (Cell.symm (Cell.compAssoc f g h)) (braids_compAssoc f g h).symm).symm

theorem assoc_symm_tlIso_eq_rebr {a b c d : Obj B} (f : Word a b) (g : Word b c) (h : Word c d) (O : Obj B) :
    tlIso O.eval (α_ f.eval g.eval h.eval).symm = rebr (Word.whiskerL O (f.comp (g.comp h))) (Word.whiskerL O ((f.comp g).comp h)) (braids_whiskerL O (braids_compAssoc f g h).symm) :=
  (rebr_eq_cell (Cell.whiskerL O (Cell.symm (Cell.compAssoc f g h))) (braids_whiskerL O (braids_compAssoc f g h).symm)).symm

theorem assoc_symm_trIso_eq_rebr {a b c d : Obj B} (f : Word a b) (g : Word b c) (h : Word c d) (O : Obj B) :
    trIso (α_ f.eval g.eval h.eval).symm O.eval = rebr (Word.whiskerR (f.comp (g.comp h)) O) (Word.whiskerR ((f.comp g).comp h) O) (braids_whiskerR (braids_compAssoc f g h).symm O) :=
  (rebr_eq_cell (Cell.whiskerR (Cell.symm (Cell.compAssoc f g h)) O) (braids_whiskerR (braids_compAssoc f g h).symm O)).symm

theorem assoc_symm_whiskerLeftIso_eq_rebr {a b c d : Obj B} (f : Word a b) (g : Word b c) (h : Word c d) {r : Obj B} (P : Word r a) :
    whiskerLeftIso P.eval (α_ f.eval g.eval h.eval).symm = rebr (P.comp (f.comp (g.comp h))) (P.comp ((f.comp g).comp h)) (braids_compL P (braids_compAssoc f g h).symm) :=
  (rebr_eq_cell (Cell.compL P (Cell.symm (Cell.compAssoc f g h))) (braids_compL P (braids_compAssoc f g h).symm)).symm

theorem assoc_symm_whiskerRightIso_eq_rebr {a b c d : Obj B} (f : Word a b) (g : Word b c) (h : Word c d) {r : Obj B} (P : Word d r) :
    whiskerRightIso (α_ f.eval g.eval h.eval).symm P.eval = rebr ((f.comp (g.comp h)).comp P) (((f.comp g).comp h).comp P) (braids_compR (braids_compAssoc f g h).symm P) :=
  (rebr_eq_cell (Cell.compR (Cell.symm (Cell.compAssoc f g h)) P) (braids_compR (braids_compAssoc f g h).symm P)).symm

theorem lunit_eq_rebr {a b : Obj B} (f : Word a b) :
    (λ_ f.eval) = rebr ((Word.id a).comp f) f (braids_idComp f) :=
  (rebr_eq_cell (Cell.idComp f) (braids_idComp f)).symm

theorem lunit_tlIso_eq_rebr {a b : Obj B} (f : Word a b) (O : Obj B) :
    tlIso O.eval (λ_ f.eval) = rebr (Word.whiskerL O ((Word.id a).comp f)) (Word.whiskerL O f) (braids_whiskerL O (braids_idComp f)) :=
  (rebr_eq_cell (Cell.whiskerL O (Cell.idComp f)) (braids_whiskerL O (braids_idComp f))).symm

theorem lunit_trIso_eq_rebr {a b : Obj B} (f : Word a b) (O : Obj B) :
    trIso (λ_ f.eval) O.eval = rebr (Word.whiskerR ((Word.id a).comp f) O) (Word.whiskerR f O) (braids_whiskerR (braids_idComp f) O) :=
  (rebr_eq_cell (Cell.whiskerR (Cell.idComp f) O) (braids_whiskerR (braids_idComp f) O)).symm

theorem lunit_whiskerLeftIso_eq_rebr {a b : Obj B} (f : Word a b) {r : Obj B} (P : Word r a) :
    whiskerLeftIso P.eval (λ_ f.eval) = rebr (P.comp ((Word.id a).comp f)) (P.comp f) (braids_compL P (braids_idComp f)) :=
  (rebr_eq_cell (Cell.compL P (Cell.idComp f)) (braids_compL P (braids_idComp f))).symm

theorem lunit_whiskerRightIso_eq_rebr {a b : Obj B} (f : Word a b) {r : Obj B} (P : Word b r) :
    whiskerRightIso (λ_ f.eval) P.eval = rebr (((Word.id a).comp f).comp P) (f.comp P) (braids_compR (braids_idComp f) P) :=
  (rebr_eq_cell (Cell.compR (Cell.idComp f) P) (braids_compR (braids_idComp f) P)).symm

theorem lunit_symm_eq_rebr {a b : Obj B} (f : Word a b) :
    (λ_ f.eval).symm = rebr f ((Word.id a).comp f) (braids_idComp f).symm :=
  (rebr_eq_cell (Cell.symm (Cell.idComp f)) (braids_idComp f).symm).symm

theorem lunit_symm_tlIso_eq_rebr {a b : Obj B} (f : Word a b) (O : Obj B) :
    tlIso O.eval (λ_ f.eval).symm = rebr (Word.whiskerL O f) (Word.whiskerL O ((Word.id a).comp f)) (braids_whiskerL O (braids_idComp f).symm) :=
  (rebr_eq_cell (Cell.whiskerL O (Cell.symm (Cell.idComp f))) (braids_whiskerL O (braids_idComp f).symm)).symm

theorem lunit_symm_trIso_eq_rebr {a b : Obj B} (f : Word a b) (O : Obj B) :
    trIso (λ_ f.eval).symm O.eval = rebr (Word.whiskerR f O) (Word.whiskerR ((Word.id a).comp f) O) (braids_whiskerR (braids_idComp f).symm O) :=
  (rebr_eq_cell (Cell.whiskerR (Cell.symm (Cell.idComp f)) O) (braids_whiskerR (braids_idComp f).symm O)).symm

theorem lunit_symm_whiskerLeftIso_eq_rebr {a b : Obj B} (f : Word a b) {r : Obj B} (P : Word r a) :
    whiskerLeftIso P.eval (λ_ f.eval).symm = rebr (P.comp f) (P.comp ((Word.id a).comp f)) (braids_compL P (braids_idComp f).symm) :=
  (rebr_eq_cell (Cell.compL P (Cell.symm (Cell.idComp f))) (braids_compL P (braids_idComp f).symm)).symm

theorem lunit_symm_whiskerRightIso_eq_rebr {a b : Obj B} (f : Word a b) {r : Obj B} (P : Word b r) :
    whiskerRightIso (λ_ f.eval).symm P.eval = rebr (f.comp P) (((Word.id a).comp f).comp P) (braids_compR (braids_idComp f).symm P) :=
  (rebr_eq_cell (Cell.compR (Cell.symm (Cell.idComp f)) P) (braids_compR (braids_idComp f).symm P)).symm

theorem runit_eq_rebr {a b : Obj B} (f : Word a b) :
    (ρ_ f.eval) = rebr (f.comp (Word.id b)) f (braids_compId f) :=
  (rebr_eq_cell (Cell.compId f) (braids_compId f)).symm

theorem runit_tlIso_eq_rebr {a b : Obj B} (f : Word a b) (O : Obj B) :
    tlIso O.eval (ρ_ f.eval) = rebr (Word.whiskerL O (f.comp (Word.id b))) (Word.whiskerL O f) (braids_whiskerL O (braids_compId f)) :=
  (rebr_eq_cell (Cell.whiskerL O (Cell.compId f)) (braids_whiskerL O (braids_compId f))).symm

theorem runit_trIso_eq_rebr {a b : Obj B} (f : Word a b) (O : Obj B) :
    trIso (ρ_ f.eval) O.eval = rebr (Word.whiskerR (f.comp (Word.id b)) O) (Word.whiskerR f O) (braids_whiskerR (braids_compId f) O) :=
  (rebr_eq_cell (Cell.whiskerR (Cell.compId f) O) (braids_whiskerR (braids_compId f) O)).symm

theorem runit_whiskerLeftIso_eq_rebr {a b : Obj B} (f : Word a b) {r : Obj B} (P : Word r a) :
    whiskerLeftIso P.eval (ρ_ f.eval) = rebr (P.comp (f.comp (Word.id b))) (P.comp f) (braids_compL P (braids_compId f)) :=
  (rebr_eq_cell (Cell.compL P (Cell.compId f)) (braids_compL P (braids_compId f))).symm

theorem runit_whiskerRightIso_eq_rebr {a b : Obj B} (f : Word a b) {r : Obj B} (P : Word b r) :
    whiskerRightIso (ρ_ f.eval) P.eval = rebr ((f.comp (Word.id b)).comp P) (f.comp P) (braids_compR (braids_compId f) P) :=
  (rebr_eq_cell (Cell.compR (Cell.compId f) P) (braids_compR (braids_compId f) P)).symm

theorem runit_symm_eq_rebr {a b : Obj B} (f : Word a b) :
    (ρ_ f.eval).symm = rebr f (f.comp (Word.id b)) (braids_compId f).symm :=
  (rebr_eq_cell (Cell.symm (Cell.compId f)) (braids_compId f).symm).symm

theorem runit_symm_tlIso_eq_rebr {a b : Obj B} (f : Word a b) (O : Obj B) :
    tlIso O.eval (ρ_ f.eval).symm = rebr (Word.whiskerL O f) (Word.whiskerL O (f.comp (Word.id b))) (braids_whiskerL O (braids_compId f).symm) :=
  (rebr_eq_cell (Cell.whiskerL O (Cell.symm (Cell.compId f))) (braids_whiskerL O (braids_compId f).symm)).symm

theorem runit_symm_trIso_eq_rebr {a b : Obj B} (f : Word a b) (O : Obj B) :
    trIso (ρ_ f.eval).symm O.eval = rebr (Word.whiskerR f O) (Word.whiskerR (f.comp (Word.id b)) O) (braids_whiskerR (braids_compId f).symm O) :=
  (rebr_eq_cell (Cell.whiskerR (Cell.symm (Cell.compId f)) O) (braids_whiskerR (braids_compId f).symm O)).symm

theorem runit_symm_whiskerLeftIso_eq_rebr {a b : Obj B} (f : Word a b) {r : Obj B} (P : Word r a) :
    whiskerLeftIso P.eval (ρ_ f.eval).symm = rebr (P.comp f) (P.comp (f.comp (Word.id b))) (braids_compL P (braids_compId f).symm) :=
  (rebr_eq_cell (Cell.compL P (Cell.symm (Cell.compId f))) (braids_compL P (braids_compId f).symm)).symm

theorem runit_symm_whiskerRightIso_eq_rebr {a b : Obj B} (f : Word a b) {r : Obj B} (P : Word b r) :
    whiskerRightIso (ρ_ f.eval).symm P.eval = rebr (f.comp P) ((f.comp (Word.id b)).comp P) (braids_compR (braids_compId f).symm P) :=
  (rebr_eq_cell (Cell.compR (Cell.symm (Cell.compId f)) P) (braids_compR (braids_compId f).symm P)).symm

end RuleForms

section InterchangeLaws

/-! ### The laws of the interchange atom in the transport vocabulary (v3)

For the critical pairs of the straightening core: the interchange of a composite block is the two interchanges in their
contexts (`icW_comp_left_rebrConj`, from `blockInterchange_comp_left`), a cell on the block passes the interchange
(`icW_natural_left`, `icW_natural_left_rebrConj`, from `blockInterchange_natural_left`), the interchange at the identity
block is bookkeeping (`icW_id_left_eq_rebr`, from `blockInterchange_id_left_eq`), and bookkeeping in a word context is
bookkeeping (`ctxIso_rebr`). The `_rebrConj` forms are stated for arbitrary outer words `A`, `M`, `C` with the braids
equalities as hypotheses, so that they apply to generated chains after `rebrConj_ctx`. The words and braids lemmas are
instance-free (`section InterchangeWords`). -/

section InterchangeWords

variable {B : Type u}

/-- The braids of the two words of the interchange at the identity block agree. -/
theorem braids_icW_id {s t t' : Obj B} (v : Word t t') : (icTgt (Word.id s) v).braids = (icSrc (Word.id s) v).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_nil, List.nil_append]


section
variable {a b s s' s'' t t' : Obj B} (pre : Word a (s.tensor t)) (u₁ : Word s s') (u₂ : Word s' s'') (v : Word t t')
  (post : Word (s''.tensor t') b)

/-- The words around the two pieces of the interchange at a composite block. -/
abbrev icSrc₁ : Word a b := (pre.comp (Word.whiskerR u₁ t)).comp ((icTgt u₂ v).comp post)
abbrev icTgt₁ : Word a b := (pre.comp (Word.whiskerR u₁ t)).comp ((icSrc u₂ v).comp post)
abbrev icSrc₂ : Word a b := pre.comp ((icTgt u₁ v).comp ((Word.whiskerR u₂ t').comp post))
abbrev icTgt₂ : Word a b := pre.comp ((icSrc u₁ v).comp ((Word.whiskerR u₂ t').comp post))

theorem braids_icSrc₁ : (pre.comp ((icTgt (u₁.comp u₂) v).comp post)).braids = (icSrc₁ pre u₁ u₂ v post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]
theorem braids_icTgt₁ : (icTgt₁ pre u₁ u₂ v post).braids = (icSrc₂ pre u₁ u₂ v post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]
theorem braids_icTgt₂ : (icTgt₂ pre u₁ u₂ v post).braids = (pre.comp ((icSrc (u₁.comp u₂) v).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

end

section
variable {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (v : Word t t') (post : Word (s'.tensor t') b)

theorem braids_nat_src (u : Word s s') :
    (pre.comp ((icTgt u v).comp post)).braids = (pre.comp ((Word.whiskerR u t).comp ((Word.whiskerL s' v).comp post))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]
theorem braids_nat_tgt (u : Word s s') :
    (pre.comp ((icSrc u v).comp post)).braids = ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u t').comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

end

end InterchangeWords

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **The unit law of the interchange**: the interchange at the identity block is bookkeeping (`blockInterchange_id_left_eq`,
the unit swap `(ι ▷ _) ; l ; r⁻¹ ; (_ ◁ ι⁻¹)` being the cells `whiskerRId`, `idComp`, `compId`). -/
theorem icW_id_left_eq_rebr {s t t' : Obj B} (v : Word t t') :
    icW (Word.id s) v = rebr (icTgt (Word.id s) v) (icSrc (Word.id s) v) (braids_icW_id v) := by
  rw [rebr_eq_cell (Cell.trans (Cell.compR (Cell.whiskerRId s t) (Word.whiskerL s v)) (Cell.trans (Cell.idComp (Word.whiskerL s v))
    (Cell.trans (Cell.symm (Cell.compId (Word.whiskerL s v))) (Cell.compL (Word.whiskerL s v) (Cell.symm (Cell.whiskerRId s t'))))))
    (braids_icW_id v)]
  show (blockInterchange (𝟙 s.eval) v.eval).symm = _
  rw [blockInterchange_id_left_eq, Iso.symm_symm_eq]
  ext
  simp only [unitSwapIso, tensorIdIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  rfl

/-- **The interchange is natural in its block** (`blockInterchange_natural_left`): a cell `η` on the block passes the interchange. -/
theorem icW_natural_left {s s' t t' : Obj B} {u u' : Word s s'} (η : u.eval ≅ u'.eval) (v : Word t t') :
    icW u v ≪≫ wlIso (Word.whiskerL s v) (trW η t') = wrIso (trW η t) (Word.whiskerL s' v) ≪≫ icW u' v := by
  ext
  show (blockInterchange u.eval v.eval).inv ≫ (𝟙 s.eval ⊗ₘ v.eval) ◁ (tensorFun B).map₂ (η.hom ×ₘ 𝟙 (𝟙 t'.eval)) =
    (tensorFun B).map₂ (η.hom ×ₘ 𝟙 (𝟙 t.eval)) ▷ (𝟙 s'.eval ⊗ₘ v.eval) ≫ (blockInterchange u'.eval v.eval).inv
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact blockInterchange_natural_left η.hom v.eval

/-- Bookkeeping in a word context is bookkeeping (`rebr` of the filled words). -/
theorem ctxIso_rebr {a m n b : Obj B} (pre : Word a m) {a' b' : Word m n} (h : a'.braids = b'.braids) (post : Word n b) :
    ctxIso pre (rebr a' b' h) post =
      rebr (pre.comp (a'.comp post)) (pre.comp (b'.comp post)) (braids_compL pre (braids_compR h post)) := by
  rw [rebr_eq_cell (Cell.compL pre (Cell.compR (threeFoldBraid_quasistrictBookkeeping a' b' h).some post))
    (braids_compL pre (braids_compR h post))]
  rfl

section CompLeft

variable {a b s s' s'' t t' : Obj B} (pre : Word a (s.tensor t)) (u₁ : Word s s') (u₂ : Word s' s'') (v : Word t t')
  (post : Word (s''.tensor t') b)

/-- **The interchange at a composite block is the two interchanges in their contexts** (`blockInterchange_comp_left`; the
tensorators `tensorRightComp` are `Cell.whiskerRComp`, hence bookkeeping). -/
theorem icW_comp_left_rebrConj {A M C : Word a b} (h₁ : A.braids = (pre.comp ((icTgt (u₁.comp u₂) v).comp post)).braids)
    (h₂ : (pre.comp ((icSrc (u₁.comp u₂) v).comp post)).braids = C.braids)
    (k₂ : (icTgt₁ pre u₁ u₂ v post).braids = M.braids) (k₃ : M.braids = (icSrc₂ pre u₁ u₂ v post).braids) :
    rebrConj A C (ctxIso pre (icW (u₁.comp u₂) v) post) h₁ h₂ =
      rebrConj A M (ctxIso (pre.comp (Word.whiskerR u₁ t)) (icW u₂ v) post) (h₁.trans (braids_icSrc₁ pre u₁ u₂ v post)) k₂ ≪≫
        rebrConj M C (ctxIso pre (icW u₁ v) ((Word.whiskerR u₂ t').comp post)) k₃ ((braids_icTgt₂ pre u₁ u₂ v post).trans h₂) := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc]
  rw [rebr_hom_trans_assoc, ← rebr_hom_trans_assoc A _ _ h₁ (braids_icSrc₁ pre u₁ u₂ v post),
    ← rebr_hom_trans _ _ _ (braids_icTgt₂ pre u₁ u₂ v post) h₂]
  rw [cancel_epi]
  erw [rebr_eq_cell (Cell.trans (Cell.compL pre (Cell.compR (Cell.compR (Cell.symm (Cell.whiskerRComp u₁ u₂ t)) (Word.whiskerL s'' v)) post))
      (Cell.trans (Cell.compL pre (Cell.compR (Cell.compAssoc (Word.whiskerR u₁ t) (Word.whiskerR u₂ t) (Word.whiskerL s'' v)) post))
      (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.whiskerR u₁ t) ((Word.whiskerR u₂ t).comp (Word.whiskerL s'' v)) post))
      (Cell.symm (Cell.compAssoc pre (Word.whiskerR u₁ t) (((Word.whiskerR u₂ t).comp (Word.whiskerL s'' v)).comp post)))))) _,
    rebr_eq_cell (Cell.trans (Cell.compAssoc pre (Word.whiskerR u₁ t) (((Word.whiskerL s' v).comp (Word.whiskerR u₂ t')).comp post))
      (Cell.trans (Cell.compL pre (Cell.compL (Word.whiskerR u₁ t) (Cell.compAssoc (Word.whiskerL s' v) (Word.whiskerR u₂ t') post)))
      (Cell.compL pre (Cell.symm (Cell.compAssoc (Word.whiskerR u₁ t) (Word.whiskerL s' v) ((Word.whiskerR u₂ t').comp post)))))) _,
    rebr_eq_cell (Cell.trans (Cell.compL pre (Cell.symm (Cell.compAssoc ((Word.whiskerL s v).comp (Word.whiskerR u₁ t')) (Word.whiskerR u₂ t') post)))
      (Cell.trans (Cell.compL pre (Cell.compR (Cell.compAssoc (Word.whiskerL s v) (Word.whiskerR u₁ t') (Word.whiskerR u₂ t')) post))
      (Cell.compL pre (Cell.compR (Cell.compL (Word.whiskerL s v) (Cell.whiskerRComp u₁ u₂ t')) post)))) _]
  simp only [Cell.eval, ctxIso, icW, Word.eval, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [blockInterchange_comp_left]
  dsimp only [compNat, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  bicategory

end CompLeft

section NaturalLeft

variable {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) {u u' : Word s s'} (η : u.eval ≅ u'.eval) (v : Word t t')
  (post : Word (s'.tensor t') b)

/-- The hom form of `icW_natural_left`, on the raw cells. -/
theorem icW_natural_left_hom :
    (blockInterchange u.eval v.eval).inv ≫ (𝟙 s.eval ⊗ₘ v.eval) ◁ (trIso η t'.eval).hom =
      (trIso η t.eval).hom ▷ (𝟙 s'.eval ⊗ₘ v.eval) ≫ (blockInterchange u'.eval v.eval).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact blockInterchange_natural_left η.hom v.eval

/-- **The interchange is natural in its block, in context**: a cell `η` on the block after the interchange is the cell
before it (`blockInterchange_natural_left`). -/
theorem icW_natural_left_rebrConj {A M M' C : Word a b} (h₁ : A.braids = (pre.comp ((icTgt u v).comp post)).braids)
    (h₂ : (pre.comp ((icSrc u v).comp post)).braids = M.braids)
    (h₃ : M.braids = ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u t').comp post)).braids)
    (h₄ : ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u' t').comp post)).braids = C.braids)
    (k₂ : (pre.comp ((Word.whiskerR u' t).comp ((Word.whiskerL s' v).comp post))).braids = M'.braids)
    (k₃ : M'.braids = (pre.comp ((icTgt u' v).comp post)).braids) :
    rebrConj A M (ctxIso pre (icW u v) post) h₁ h₂ ≪≫
        rebrConj M C (ctxIso (pre.comp (Word.whiskerL s v)) (trW η t') post) h₃ h₄ =
      rebrConj A M' (ctxIso pre (trW η t) ((Word.whiskerL s' v).comp post)) (h₁.trans (braids_nat_src pre v post u)) k₂ ≪≫
        rebrConj M' C (ctxIso pre (icW u' v) post) k₃ ((braids_nat_tgt pre v post u').trans h₄) := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc]
  rw [rebr_hom_trans_assoc, rebr_hom_trans_assoc, ← rebr_hom_trans_assoc A _ _ h₁ (braids_nat_src pre v post u),
    ← rebr_hom_trans _ _ _ (braids_nat_tgt pre v post u') h₄]
  rw [cancel_epi]
  erw [rebr_eq_cell (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.whiskerL s v) (Word.whiskerR u t') post))
      (Cell.symm (Cell.compAssoc pre (Word.whiskerL s v) ((Word.whiskerR u t').comp post)))) _,
    rebr_eq_cell (Cell.compL pre (Cell.compAssoc (Word.whiskerR u t) (Word.whiskerL s' v) post)) _,
    rebr_eq_cell (Cell.compL pre (Cell.symm (Cell.compAssoc (Word.whiskerR u' t) (Word.whiskerL s' v) post))) _,
    rebr_eq_cell (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.whiskerL s v) (Word.whiskerR u' t') post))
      (Cell.symm (Cell.compAssoc pre (Word.whiskerL s v) ((Word.whiskerR u' t').comp post)))) _]
  simp only [Cell.eval, ctxIso, icW, trW, Word.eval, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  dsimp only [Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  calc _ = pre.eval ◁ (((blockInterchange u.eval v.eval).inv ≫ (𝟙 s.eval ⊗ₘ v.eval) ◁ (trIso η t'.eval).hom) ▷ post.eval) ≫
          pre.eval ◁ (α_ (𝟙 s.eval ⊗ₘ v.eval) (u'.eval ⊗ₘ 𝟙 t'.eval) post.eval).hom ≫
          (α_ pre.eval (𝟙 s.eval ⊗ₘ v.eval) ((u'.eval ⊗ₘ 𝟙 t'.eval) ≫ post.eval)).inv ≫
          (rebr ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u' t').comp post)) C h₄).hom := by
        bicategory
    _ = _ := by
        rw [icW_natural_left_hom]
        bicategory

end NaturalLeft

end InterchangeLaws

section Sylleptic

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

/-- The syllepsis, typed on words (the atom NU). -/
abbrev nuW (X Y : Obj B) : ((Word.braid X Y).comp (Word.braid Y X)).eval ≅ (Word.id (X.tensor Y)).eval :=
  syllepsis X.eval Y.eval

theorem hexRVar₁_rebrConj (X Y Z : Obj B) :
    (hexRVar₁ X.eval Y.eval Z.eval) = rebrConj (Word.braid X (Y.tensor Z)) (wR₁Tgt X Y Z) (ctxIso (Word.assocInv X Y Z) (hexW X Y Z) (Word.assocInv Y Z X)) :=
  hexRVar₁W_rebrConj X Y Z

theorem hexRVar₁_tlIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    tlIso O.eval (hexRVar₁ X.eval Y.eval Z.eval) = rebrConj (Word.whiskerL O (Word.braid X (Y.tensor Z))) (Word.whiskerL O (wR₁Tgt X Y Z)) (tlW O (ctxIso (Word.assocInv X Y Z) (hexW X Y Z) (Word.assocInv Y Z X))) := by
  show tlW O (hexRVar₁W X Y Z) = _
  rw [hexRVar₁W_rebrConj, rebrConj_tlW]

theorem hexRVar₁_trIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    trIso (hexRVar₁ X.eval Y.eval Z.eval) O.eval = rebrConj (Word.whiskerR (Word.braid X (Y.tensor Z)) O) (Word.whiskerR (wR₁Tgt X Y Z) O) (trW (ctxIso (Word.assocInv X Y Z) (hexW X Y Z) (Word.assocInv Y Z X)) O) := by
  show trW (hexRVar₁W X Y Z) O = _
  rw [hexRVar₁W_rebrConj, rebrConj_trW]

theorem hexRVar₁_whiskerLeftIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word r (X.tensor (Y.tensor Z))) :
    whiskerLeftIso P.eval (hexRVar₁ X.eval Y.eval Z.eval) = rebrConj (P.comp (Word.braid X (Y.tensor Z))) (P.comp (wR₁Tgt X Y Z)) (wlIso P (ctxIso (Word.assocInv X Y Z) (hexW X Y Z) (Word.assocInv Y Z X))) := by
  show wlIso P (hexRVar₁W X Y Z) = _
  rw [hexRVar₁W_rebrConj, rebrConj_wlIso]

theorem hexRVar₁_whiskerRightIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word ((Y.tensor Z).tensor X) r) :
    whiskerRightIso (hexRVar₁ X.eval Y.eval Z.eval) P.eval = rebrConj ((Word.braid X (Y.tensor Z)).comp P) ((wR₁Tgt X Y Z).comp P) (wrIso (ctxIso (Word.assocInv X Y Z) (hexW X Y Z) (Word.assocInv Y Z X)) P) := by
  show wrIso (hexRVar₁W X Y Z) P = _
  rw [hexRVar₁W_rebrConj, rebrConj_wrIso]

theorem hexRVar₁_symm_rebrConj (X Y Z : Obj B) :
    (hexRVar₁ X.eval Y.eval Z.eval).symm = rebrConj (wR₁Tgt X Y Z) (Word.braid X (Y.tensor Z)) (ctxIso (Word.assocInv X Y Z) (hexW X Y Z).symm (Word.assocInv Y Z X)) :=
  hexRVar₁W_symm_rebrConj X Y Z

theorem hexRVar₁_symm_tlIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    tlIso O.eval (hexRVar₁ X.eval Y.eval Z.eval).symm = rebrConj (Word.whiskerL O (wR₁Tgt X Y Z)) (Word.whiskerL O (Word.braid X (Y.tensor Z))) (tlW O (ctxIso (Word.assocInv X Y Z) (hexW X Y Z).symm (Word.assocInv Y Z X))) := by
  show tlW O (hexRVar₁W X Y Z).symm = _
  rw [hexRVar₁W_symm_rebrConj, rebrConj_tlW]

theorem hexRVar₁_symm_trIso_rebrConj (X Y Z : Obj B) (O : Obj B) :
    trIso (hexRVar₁ X.eval Y.eval Z.eval).symm O.eval = rebrConj (Word.whiskerR (wR₁Tgt X Y Z) O) (Word.whiskerR (Word.braid X (Y.tensor Z)) O) (trW (ctxIso (Word.assocInv X Y Z) (hexW X Y Z).symm (Word.assocInv Y Z X)) O) := by
  show trW (hexRVar₁W X Y Z).symm O = _
  rw [hexRVar₁W_symm_rebrConj, rebrConj_trW]

theorem hexRVar₁_symm_whiskerLeftIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word r (X.tensor (Y.tensor Z))) :
    whiskerLeftIso P.eval (hexRVar₁ X.eval Y.eval Z.eval).symm = rebrConj (P.comp (wR₁Tgt X Y Z)) (P.comp (Word.braid X (Y.tensor Z))) (wlIso P (ctxIso (Word.assocInv X Y Z) (hexW X Y Z).symm (Word.assocInv Y Z X))) := by
  show wlIso P (hexRVar₁W X Y Z).symm = _
  rw [hexRVar₁W_symm_rebrConj, rebrConj_wlIso]

theorem hexRVar₁_symm_whiskerRightIso_rebrConj (X Y Z : Obj B) {r : Obj B} (P : Word ((Y.tensor Z).tensor X) r) :
    whiskerRightIso (hexRVar₁ X.eval Y.eval Z.eval).symm P.eval = rebrConj ((wR₁Tgt X Y Z).comp P) ((Word.braid X (Y.tensor Z)).comp P) (wrIso (ctxIso (Word.assocInv X Y Z) (hexW X Y Z).symm (Word.assocInv Y Z X)) P) := by
  show wrIso (hexRVar₁W X Y Z).symm P = _
  rw [hexRVar₁W_symm_rebrConj, rebrConj_wrIso]

theorem syllepsis_rebrConj (X Y : Obj B) :
    (syllepsis X.eval Y.eval) = rebrConj ((Word.braid X Y).comp (Word.braid Y X)) (Word.id (X.tensor Y)) (nuW X Y) :=
  (rebrConj_self (nuW X Y)).symm

theorem syllepsis_tlIso_rebrConj (X Y : Obj B) (O : Obj B) :
    tlIso O.eval (syllepsis X.eval Y.eval) = rebrConj (Word.whiskerL O ((Word.braid X Y).comp (Word.braid Y X))) (Word.whiskerL O (Word.id (X.tensor Y))) (tlW O (nuW X Y)) := by
  show tlW O (nuW X Y) = _
  conv_lhs => rw [← rebrConj_self (nuW X Y)]
  rw [rebrConj_tlW]

theorem syllepsis_trIso_rebrConj (X Y : Obj B) (O : Obj B) :
    trIso (syllepsis X.eval Y.eval) O.eval = rebrConj (Word.whiskerR ((Word.braid X Y).comp (Word.braid Y X)) O) (Word.whiskerR (Word.id (X.tensor Y)) O) (trW (nuW X Y) O) := by
  show trW (nuW X Y) O = _
  conv_lhs => rw [← rebrConj_self (nuW X Y)]
  rw [rebrConj_trW]

theorem syllepsis_whiskerLeftIso_rebrConj (X Y : Obj B) {r : Obj B} (P : Word r (X.tensor Y)) :
    whiskerLeftIso P.eval (syllepsis X.eval Y.eval) = rebrConj (P.comp ((Word.braid X Y).comp (Word.braid Y X))) (P.comp (Word.id (X.tensor Y))) (wlIso P (nuW X Y)) := by
  show wlIso P (nuW X Y) = _
  conv_lhs => rw [← rebrConj_self (nuW X Y)]
  rw [rebrConj_wlIso]

theorem syllepsis_whiskerRightIso_rebrConj (X Y : Obj B) {r : Obj B} (P : Word (X.tensor Y) r) :
    whiskerRightIso (syllepsis X.eval Y.eval) P.eval = rebrConj (((Word.braid X Y).comp (Word.braid Y X)).comp P) ((Word.id (X.tensor Y)).comp P) (wrIso (nuW X Y) P) := by
  show wrIso (nuW X Y) P = _
  conv_lhs => rw [← rebrConj_self (nuW X Y)]
  rw [rebrConj_wrIso]

theorem syllepsis_symm_rebrConj (X Y : Obj B) :
    (syllepsis X.eval Y.eval).symm = rebrConj (Word.id (X.tensor Y)) ((Word.braid X Y).comp (Word.braid Y X)) (nuW X Y).symm :=
  (rebrConj_self (nuW X Y).symm).symm

theorem syllepsis_symm_tlIso_rebrConj (X Y : Obj B) (O : Obj B) :
    tlIso O.eval (syllepsis X.eval Y.eval).symm = rebrConj (Word.whiskerL O (Word.id (X.tensor Y))) (Word.whiskerL O ((Word.braid X Y).comp (Word.braid Y X))) (tlW O (nuW X Y).symm) := by
  show tlW O (nuW X Y).symm = _
  conv_lhs => rw [← rebrConj_self (nuW X Y).symm]
  rw [rebrConj_tlW]

theorem syllepsis_symm_trIso_rebrConj (X Y : Obj B) (O : Obj B) :
    trIso (syllepsis X.eval Y.eval).symm O.eval = rebrConj (Word.whiskerR (Word.id (X.tensor Y)) O) (Word.whiskerR ((Word.braid X Y).comp (Word.braid Y X)) O) (trW (nuW X Y).symm O) := by
  show trW (nuW X Y).symm O = _
  conv_lhs => rw [← rebrConj_self (nuW X Y).symm]
  rw [rebrConj_trW]

theorem syllepsis_symm_whiskerLeftIso_rebrConj (X Y : Obj B) {r : Obj B} (P : Word r (X.tensor Y)) :
    whiskerLeftIso P.eval (syllepsis X.eval Y.eval).symm = rebrConj (P.comp (Word.id (X.tensor Y))) (P.comp ((Word.braid X Y).comp (Word.braid Y X))) (wlIso P (nuW X Y).symm) := by
  show wlIso P (nuW X Y).symm = _
  conv_lhs => rw [← rebrConj_self (nuW X Y).symm]
  rw [rebrConj_wlIso]

theorem syllepsis_symm_whiskerRightIso_rebrConj (X Y : Obj B) {r : Obj B} (P : Word (X.tensor Y) r) :
    whiskerRightIso (syllepsis X.eval Y.eval).symm P.eval = rebrConj ((Word.id (X.tensor Y)).comp P) (((Word.braid X Y).comp (Word.braid Y X)).comp P) (wrIso (nuW X Y).symm P) := by
  show wrIso (nuW X Y).symm P = _
  conv_lhs => rw [← rebrConj_self (nuW X Y).symm]
  rw [rebrConj_wrIso]

end Sylleptic

section SyllepsisTensorWords

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} {a b : Obj B} (U T Z : Obj B) (pre : Word a ((U.tensor T).tensor Z)) (post : Word ((U.tensor T).tensor Z) b)

/-- The words of the split of the bundle syllepsis `ν_{U⊗T,Z}` (Jump's `syllepsisVar₁Split`) in a context. -/
abbrev stW₀ : Word a b := pre.comp (((Word.braid (U.tensor T) Z).comp (Word.braid Z (U.tensor T))).comp post)
abbrev stS₁ : Word a b := pre.comp ((Word.braid (U.tensor T) Z).comp ((Word.braid Z (U.tensor T)).comp post))
abbrev stM₁ : Word a b := pre.comp ((wS₁Tgt U T Z).comp ((Word.braid Z (U.tensor T)).comp post))
abbrev stS₂ : Word a b := (pre.comp (wS₁Tgt U T Z)).comp ((Word.braid Z (U.tensor T)).comp post)
abbrev stM₂ : Word a b := (pre.comp (wS₁Tgt U T Z)).comp ((wR₁Tgt Z U T).comp post)
abbrev stS₃ : Word a b := (pre.comp ((Word.assoc U T Z).comp ((Word.whiskerL U (Word.braid T Z)).comp (Word.assocInv U Z T)))).comp ((Word.whiskerR ((Word.braid U Z).comp (Word.braid Z U)) T).comp (((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp (Word.assocInv U T Z))).comp post))
abbrev stM₃ : Word a b := (pre.comp ((Word.assoc U T Z).comp ((Word.whiskerL U (Word.braid T Z)).comp (Word.assocInv U Z T)))).comp ((Word.whiskerR (Word.id (U.tensor Z)) T).comp (((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp (Word.assocInv U T Z))).comp post))
abbrev stS₄ : Word a b := (pre.comp (Word.assoc U T Z)).comp ((Word.whiskerL U ((Word.braid T Z).comp (Word.braid Z T))).comp ((Word.assocInv U T Z).comp post))
abbrev stT₄ : Word a b := (pre.comp (Word.assoc U T Z)).comp ((Word.whiskerL U (Word.id (T.tensor Z))).comp ((Word.assocInv U T Z).comp post))
abbrev stWₙ : Word a b := pre.comp ((Word.id ((U.tensor T).tensor Z)).comp post)

theorem braids_stS₁ : (stW₀ U T Z pre post).braids = (stS₁ U T Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc]
theorem braids_stS₂ : (stM₁ U T Z pre post).braids = (stS₂ U T Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_stS₃ : (stM₂ U T Z pre post).braids = (stS₃ U T Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_stS₄ : (stM₃ U T Z pre post).braids = (stS₄ U T Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_stT₄ : (stT₄ U T Z pre post).braids = (stWₙ U T Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]

end SyllepsisTensorWords

section SyllepsisTensorCells

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} {a b : Obj B} (U T Z : Obj B) (pre : Word a ((U.tensor T).tensor Z)) (post : Word ((U.tensor T).tensor Z) b)

/-- The bookkeeping cells of the split, between its stations. -/
def stCell₀ : Cell (stW₀ U T Z pre post) (stS₁ U T Z pre post) :=
  Cell.compL pre (Cell.compAssoc (Word.braid (U.tensor T) Z) (Word.braid Z (U.tensor T)) post)
def stCell₁ : Cell (stM₁ U T Z pre post) (stS₂ U T Z pre post) :=
  (Cell.trans (Cell.compL pre (Cell.trans (Cell.compAssoc (Word.assoc U T Z) ((Word.whiskerL U (Word.braid T Z)).comp ((Word.assocInv U Z T).comp ((Word.whiskerR (Word.braid U Z) T).comp (Word.assoc Z U T)))) ((Word.braid Z (U.tensor T)).comp post)) (Cell.compL (Word.assoc U T Z) (Cell.trans (Cell.compAssoc (Word.whiskerL U (Word.braid T Z)) ((Word.assocInv U Z T).comp ((Word.whiskerR (Word.braid U Z) T).comp (Word.assoc Z U T))) ((Word.braid Z (U.tensor T)).comp post)) (Cell.compL (Word.whiskerL U (Word.braid T Z)) (Cell.trans (Cell.compAssoc (Word.assocInv U Z T) ((Word.whiskerR (Word.braid U Z) T).comp (Word.assoc Z U T)) ((Word.braid Z (U.tensor T)).comp post)) (Cell.compL (Word.assocInv U Z T) (Cell.compAssoc (Word.whiskerR (Word.braid U Z) T) (Word.assoc Z U T) ((Word.braid Z (U.tensor T)).comp post))))))))) (Cell.symm (Cell.trans (Cell.compAssoc pre ((Word.assoc U T Z).comp ((Word.whiskerL U (Word.braid T Z)).comp ((Word.assocInv U Z T).comp ((Word.whiskerR (Word.braid U Z) T).comp (Word.assoc Z U T))))) ((Word.braid Z (U.tensor T)).comp post)) (Cell.compL pre (Cell.trans (Cell.compAssoc (Word.assoc U T Z) ((Word.whiskerL U (Word.braid T Z)).comp ((Word.assocInv U Z T).comp ((Word.whiskerR (Word.braid U Z) T).comp (Word.assoc Z U T)))) ((Word.braid Z (U.tensor T)).comp post)) (Cell.compL (Word.assoc U T Z) (Cell.trans (Cell.compAssoc (Word.whiskerL U (Word.braid T Z)) ((Word.assocInv U Z T).comp ((Word.whiskerR (Word.braid U Z) T).comp (Word.assoc Z U T))) ((Word.braid Z (U.tensor T)).comp post)) (Cell.compL (Word.whiskerL U (Word.braid T Z)) (Cell.trans (Cell.compAssoc (Word.assocInv U Z T) ((Word.whiskerR (Word.braid U Z) T).comp (Word.assoc Z U T)) ((Word.braid Z (U.tensor T)).comp post)) (Cell.compL (Word.assocInv U Z T) (Cell.compAssoc (Word.whiskerR (Word.braid U Z) T) (Word.assoc Z U T) ((Word.braid Z (U.tensor T)).comp post))))))))))))
def stCell₂ : Cell (stM₂ U T Z pre post) (stS₃ U T Z pre post) :=
  (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.compL (pre.comp ((Word.assoc U T Z).comp ((Word.whiskerL U (Word.braid T Z)).comp ((Word.assocInv U Z T).comp ((Word.whiskerR (Word.braid U Z) T).comp (Word.assoc Z U T)))))) (Cell.trans (Cell.compAssoc (Word.assocInv Z U T) ((Word.whiskerR (Word.braid Z U) T).comp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp (Word.assocInv U T Z)))) post) (Cell.compL (Word.assocInv Z U T) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.braid Z U) T) ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp (Word.assocInv U T Z))) post) (Cell.compL (Word.whiskerR (Word.braid Z U) T) (Cell.trans (Cell.compAssoc (Word.assoc U Z T) ((Word.whiskerL U (Word.braid Z T)).comp (Word.assocInv U T Z)) post) (Cell.compL (Word.assoc U Z T) (Cell.compAssoc (Word.whiskerL U (Word.braid Z T)) (Word.assocInv U T Z) post)))))))) (Cell.trans (Cell.compAssoc pre ((Word.assoc U T Z).comp ((Word.whiskerL U (Word.braid T Z)).comp ((Word.assocInv U Z T).comp ((Word.whiskerR (Word.braid U Z) T).comp (Word.assoc Z U T))))) ((Word.assocInv Z U T).comp ((Word.whiskerR (Word.braid Z U) T).comp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post)))))) (Cell.compL pre (Cell.trans (Cell.compAssoc (Word.assoc U T Z) ((Word.whiskerL U (Word.braid T Z)).comp ((Word.assocInv U Z T).comp ((Word.whiskerR (Word.braid U Z) T).comp (Word.assoc Z U T)))) ((Word.assocInv Z U T).comp ((Word.whiskerR (Word.braid Z U) T).comp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post)))))) (Cell.compL (Word.assoc U T Z) (Cell.trans (Cell.compAssoc (Word.whiskerL U (Word.braid T Z)) ((Word.assocInv U Z T).comp ((Word.whiskerR (Word.braid U Z) T).comp (Word.assoc Z U T))) ((Word.assocInv Z U T).comp ((Word.whiskerR (Word.braid Z U) T).comp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post)))))) (Cell.compL (Word.whiskerL U (Word.braid T Z)) (Cell.trans (Cell.compAssoc (Word.assocInv U Z T) ((Word.whiskerR (Word.braid U Z) T).comp (Word.assoc Z U T)) ((Word.assocInv Z U T).comp ((Word.whiskerR (Word.braid Z U) T).comp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post)))))) (Cell.compL (Word.assocInv U Z T) (Cell.compAssoc (Word.whiskerR (Word.braid U Z) T) (Word.assoc Z U T) ((Word.assocInv Z U T).comp ((Word.whiskerR (Word.braid Z U) T).comp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post))))))))))))))) (Cell.compL pre (Cell.compL (Word.assoc U T Z) (Cell.compL (Word.whiskerL U (Word.braid T Z)) (Cell.compL (Word.assocInv U Z T) (Cell.compL (Word.whiskerR (Word.braid U Z) T) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assoc Z U T) (Word.assocInv Z U T) ((Word.whiskerR (Word.braid Z U) T).comp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post)))))) (Cell.trans (Cell.compR (Cell.symm (Cell.assocUnit Z U T)) ((Word.whiskerR (Word.braid Z U) T).comp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post))))) (Cell.idComp ((Word.whiskerR (Word.braid Z U) T).comp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post))))))))))))) (Cell.compL pre (Cell.compL (Word.assoc U T Z) (Cell.compL (Word.whiskerL U (Word.braid T Z)) (Cell.compL (Word.assocInv U Z T) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.braid U Z) T) (Word.whiskerR (Word.braid Z U) T) ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post))))) (Cell.compR (Cell.whiskerRComp (Word.braid U Z) (Word.braid Z U) T) ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post)))))))))) (Cell.symm (Cell.trans (Cell.compL (pre.comp ((Word.assoc U T Z).comp ((Word.whiskerL U (Word.braid T Z)).comp (Word.assocInv U Z T)))) (Cell.compL (Word.whiskerR ((Word.braid U Z).comp (Word.braid Z U)) T) (Cell.trans (Cell.compAssoc (Word.assoc U Z T) ((Word.whiskerL U (Word.braid Z T)).comp (Word.assocInv U T Z)) post) (Cell.compL (Word.assoc U Z T) (Cell.compAssoc (Word.whiskerL U (Word.braid Z T)) (Word.assocInv U T Z) post))))) (Cell.trans (Cell.compAssoc pre ((Word.assoc U T Z).comp ((Word.whiskerL U (Word.braid T Z)).comp (Word.assocInv U Z T))) ((Word.whiskerR ((Word.braid U Z).comp (Word.braid Z U)) T).comp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post))))) (Cell.compL pre (Cell.trans (Cell.compAssoc (Word.assoc U T Z) ((Word.whiskerL U (Word.braid T Z)).comp (Word.assocInv U Z T)) ((Word.whiskerR ((Word.braid U Z).comp (Word.braid Z U)) T).comp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post))))) (Cell.compL (Word.assoc U T Z) (Cell.compAssoc (Word.whiskerL U (Word.braid T Z)) (Word.assocInv U Z T) ((Word.whiskerR ((Word.braid U Z).comp (Word.braid Z U)) T).comp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post))))))))))))
def stCell₃ : Cell (stM₃ U T Z pre post) (stS₄ U T Z pre post) :=
  (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.compL (pre.comp ((Word.assoc U T Z).comp ((Word.whiskerL U (Word.braid T Z)).comp (Word.assocInv U Z T)))) (Cell.compL (Word.whiskerR (Word.id (U.tensor Z)) T) (Cell.trans (Cell.compAssoc (Word.assoc U Z T) ((Word.whiskerL U (Word.braid Z T)).comp (Word.assocInv U T Z)) post) (Cell.compL (Word.assoc U Z T) (Cell.compAssoc (Word.whiskerL U (Word.braid Z T)) (Word.assocInv U T Z) post))))) (Cell.trans (Cell.compAssoc pre ((Word.assoc U T Z).comp ((Word.whiskerL U (Word.braid T Z)).comp (Word.assocInv U Z T))) ((Word.whiskerR (Word.id (U.tensor Z)) T).comp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post))))) (Cell.compL pre (Cell.trans (Cell.compAssoc (Word.assoc U T Z) ((Word.whiskerL U (Word.braid T Z)).comp (Word.assocInv U Z T)) ((Word.whiskerR (Word.id (U.tensor Z)) T).comp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post))))) (Cell.compL (Word.assoc U T Z) (Cell.compAssoc (Word.whiskerL U (Word.braid T Z)) (Word.assocInv U Z T) ((Word.whiskerR (Word.id (U.tensor Z)) T).comp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post)))))))))) (Cell.compL pre (Cell.compL (Word.assoc U T Z) (Cell.compL (Word.whiskerL U (Word.braid T Z)) (Cell.compL (Word.assocInv U Z T) (Cell.trans (Cell.compR (Cell.whiskerRId (U.tensor Z) T) ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post)))) (Cell.idComp ((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post)))))))))) (Cell.compL pre (Cell.compL (Word.assoc U T Z) (Cell.compL (Word.whiskerL U (Word.braid T Z)) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assocInv U Z T) (Word.assoc U Z T) ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post)))) (Cell.trans (Cell.compR (Cell.assocCounit U Z T) ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post))) (Cell.idComp ((Word.whiskerL U (Word.braid Z T)).comp ((Word.assocInv U T Z).comp post))))))))) (Cell.compL pre (Cell.compL (Word.assoc U T Z) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL U (Word.braid T Z)) (Word.whiskerL U (Word.braid Z T)) ((Word.assocInv U T Z).comp post))) (Cell.compR (Cell.whiskerLComp U (Word.braid T Z) (Word.braid Z T)) ((Word.assocInv U T Z).comp post)))))) (Cell.symm (Cell.compAssoc pre (Word.assoc U T Z) ((Word.whiskerL U ((Word.braid T Z).comp (Word.braid Z T))).comp ((Word.assocInv U T Z).comp post)))))
def stCell₄ : Cell (stT₄ U T Z pre post) (stWₙ U T Z pre post) :=
  (Cell.trans (Cell.trans (Cell.trans (Cell.compAssoc pre (Word.assoc U T Z) ((Word.whiskerL U (Word.id (T.tensor Z))).comp ((Word.assocInv U T Z).comp post))) (Cell.compL pre (Cell.compL (Word.assoc U T Z) (Cell.trans (Cell.compR (Cell.whiskerLId U (T.tensor Z)) ((Word.assocInv U T Z).comp post)) (Cell.idComp ((Word.assocInv U T Z).comp post)))))) (Cell.compL pre (Cell.trans (Cell.symm (Cell.compAssoc (Word.assoc U T Z) (Word.assocInv U T Z) post)) (Cell.trans (Cell.compR (Cell.symm (Cell.assocUnit U T Z)) post) (Cell.idComp post))))) (Cell.symm (Cell.compL pre (Cell.idComp post))))

end SyllepsisTensorCells

section SyllepsisTensor

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B] {a b : Obj B} (U T Z : Obj B)
  (pre : Word a ((U.tensor T).tensor Z)) (post : Word ((U.tensor T).tensor Z) b)

/-- **The syllepsis of a bundle against a strand, in the transport vocabulary** (Jump's `syllepsis_tensor_var₁`, L1a):
`ν_{U⊗T,Z}` in a context is `S₁(U,T,Z)` on the first crossing, `R₁(Z,U,T)` on the second, then the single syllepses
`ν_{U,Z} ⊗ T` and `U ⊗ ν_{T,Z}`, all bookkeeping absorbed. -/
theorem syllepsis_tensor_rebrConj {A C : Word a b} (h₁ : A.braids = (stW₀ U T Z pre post).braids)
    (h₂ : (stWₙ U T Z pre post).braids = C.braids) :
    rebrConj A C (ctxIso pre (nuW (U.tensor T) Z) post) h₁ h₂ =
      rebrConj A (stM₁ U T Z pre post) (ctxIso pre (hexSVar₁W U T Z) ((Word.braid Z (U.tensor T)).comp post))
        (h₁.trans (braids_stS₁ U T Z pre post)) (id rfl) ≪≫
      rebrConj (stM₁ U T Z pre post) (stM₂ U T Z pre post) (ctxIso (pre.comp (wS₁Tgt U T Z)) (hexRVar₁W Z U T) post)
        (braids_stS₂ U T Z pre post) (id rfl) ≪≫
      rebrConj (stM₂ U T Z pre post) (stM₃ U T Z pre post) (ctxIso (pre.comp ((Word.assoc U T Z).comp ((Word.whiskerL U (Word.braid T Z)).comp (Word.assocInv U Z T)))) (trW (nuW U Z) T) (((Word.assoc U Z T).comp ((Word.whiskerL U (Word.braid Z T)).comp (Word.assocInv U T Z))).comp post))
        (braids_stS₃ U T Z pre post) (id rfl) ≪≫
      rebrConj (stM₃ U T Z pre post) C (ctxIso (pre.comp (Word.assoc U T Z)) (tlW U (nuW T Z)) ((Word.assocInv U T Z).comp post))
        (braids_stS₄ U T Z pre post) ((braids_stT₄ U T Z pre post).trans h₂) := by
  have hν : nuW (U.tensor T) Z = syllepsisVar₁Split U.eval T.eval Z.eval := syllepsis_tensor_var₁ U.eval T.eval Z.eval
  ext
  simp only [Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.comp_id, Category.assoc]
  rw [← rebr_hom_trans (stT₄ U T Z pre post) (stWₙ U T Z pre post) C (braids_stT₄ U T Z pre post) h₂]
  rw [← rebr_hom_trans_assoc A (stW₀ U T Z pre post) (stS₁ U T Z pre post) h₁ (braids_stS₁ U T Z pre post)]
  rw [cancel_epi]
  simp only [← Category.assoc]
  rw [cancel_mono]
  simp only [Category.assoc]
  erw [rebr_eq_cell (stCell₀ U T Z pre post) _, rebr_eq_cell (stCell₁ U T Z pre post) _, rebr_eq_cell (stCell₂ U T Z pre post) _,
    rebr_eq_cell (stCell₃ U T Z pre post) _, rebr_eq_cell (stCell₄ U T Z pre post) _]
  rw [hν]
  simp only [stCell₀, stCell₁, stCell₂, stCell₃, stCell₄, Cell.eval, ctxIso, trW, tlW, syllepsisVar₁Split,
    bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, whiskerRightEquivCounit, whiskerLeftEquivCounit]
  dsimp only [Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso, Word.eval, Obj.eval]
  bicategory

end SyllepsisTensor

section BreenWords

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} {a b : Obj B} (X Y Z : Obj B) (pre : Word a (X.tensor (Y.tensor Z))) (post : Word ((Z.tensor Y).tensor X) b)

/-- The words of the Breen axiom in a context: `Yw`, `Zw` (its two sides' source and target), the stations of its six atoms. -/
abbrev brW0 : Word a b := (pre.comp (((Word.assocInv X Y Z).comp ((Word.whiskerR (Word.braid X Y) Z).comp ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp ((Word.assocInv Y Z X).comp (Word.whiskerR (Word.braid Y Z) X)))))).comp post))
abbrev brS1 : Word a b := (pre.comp (((Word.assocInv X Y Z).comp ((Word.whiskerR (Word.braid X Y) Z).comp ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp (Word.assocInv Y Z X))))).comp ((Word.whiskerR (Word.braid Y Z) X).comp post)))
abbrev brM1 : Word a b := (pre.comp ((Word.braid X (Y.tensor Z)).comp ((Word.whiskerR (Word.braid Y Z) X).comp post)))
abbrev brS2 : Word a b := (pre.comp (((Word.braid X (Y.tensor Z)).comp (Word.whiskerR (Word.braid Y Z) X)).comp post))
abbrev brM2 : Word a b := (pre.comp (((Word.whiskerL X (Word.braid Y Z)).comp (Word.braid X (Z.tensor Y))).comp post))
abbrev brS3 : Word a b := ((pre.comp (Word.whiskerL X (Word.braid Y Z))).comp ((Word.braid X (Z.tensor Y)).comp post))
abbrev brT3 : Word a b := ((pre.comp (Word.whiskerL X (Word.braid Y Z))).comp (((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp ((Word.assoc Z X Y).comp ((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X))))).comp post))
abbrev brWn : Word a b := (pre.comp (((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp ((Word.assoc Z X Y).comp ((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X)))))).comp post))
abbrev brS1p : Word a b := ((pre.comp ((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z))).comp (((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp ((Word.assocInv Y Z X).comp (Word.whiskerR (Word.braid Y Z) X)))).comp post))
abbrev brN1 : Word a b := ((pre.comp ((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z))).comp (((Word.braid (Y.tensor X) Z).comp (Word.assocInv Z Y X)).comp post))
abbrev brS2p : Word a b := ((pre.comp (Word.assocInv X Y Z)).comp (((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z)).comp ((Word.assocInv Z Y X).comp post)))
abbrev brN2 : Word a b := ((pre.comp (Word.assocInv X Y Z)).comp (((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y))).comp ((Word.assocInv Z Y X).comp post)))
abbrev brS3p : Word a b := (pre.comp (((Word.assocInv X Y Z).comp (Word.braid (X.tensor Y) Z)).comp (((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X)).comp post)))
abbrev brT3p : Word a b := (pre.comp (((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y)))).comp (((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X)).comp post)))
theorem braids_brW0_S1 : (brW0 X Y Z pre post).braids = (brS1 X Y Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_brM1_S2 : (brM1 X Y Z pre post).braids = (brS2 X Y Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc]
theorem braids_brM2_S3 : (brM2 X Y Z pre post).braids = (brS3 X Y Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append]
theorem braids_brT3_Wn : (brT3 X Y Z pre post).braids = (brWn X Y Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_brW0_S1p : (brW0 X Y Z pre post).braids = (brS1p X Y Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append]
theorem braids_brN1_S2p : (brN1 X Y Z pre post).braids = (brS2p X Y Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_brN2_S3p : (brN2 X Y Z pre post).braids = (brS3p X Y Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_brT3p_Wn : (brT3p X Y Z pre post).braids = (brWn X Y Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]

end BreenWords

section BreenCells

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} {a b : Obj B} (X Y Z : Obj B) (pre : Word a (X.tensor (Y.tensor Z))) (post : Word ((Z.tensor Y).tensor X) b)

def brCell_W0_S1 : Cell (brW0 X Y Z pre post) (brS1 X Y Z pre post) :=
  (Cell.trans (Cell.compL pre (Cell.trans (Cell.compAssoc (Word.assocInv X Y Z) ((Word.whiskerR (Word.braid X Y) Z).comp ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp ((Word.assocInv Y Z X).comp (Word.whiskerR (Word.braid Y Z) X))))) post) (Cell.compL (Word.assocInv X Y Z) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.braid X Y) Z) ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp ((Word.assocInv Y Z X).comp (Word.whiskerR (Word.braid Y Z) X)))) post) (Cell.compL (Word.whiskerR (Word.braid X Y) Z) (Cell.trans (Cell.compAssoc (Word.assoc Y X Z) ((Word.whiskerL Y (Word.braid X Z)).comp ((Word.assocInv Y Z X).comp (Word.whiskerR (Word.braid Y Z) X))) post) (Cell.compL (Word.assoc Y X Z) (Cell.trans (Cell.compAssoc (Word.whiskerL Y (Word.braid X Z)) ((Word.assocInv Y Z X).comp (Word.whiskerR (Word.braid Y Z) X)) post) (Cell.compL (Word.whiskerL Y (Word.braid X Z)) (Cell.compAssoc (Word.assocInv Y Z X) (Word.whiskerR (Word.braid Y Z) X) post)))))))))) (Cell.symm (Cell.compL pre (Cell.trans (Cell.compAssoc (Word.assocInv X Y Z) ((Word.whiskerR (Word.braid X Y) Z).comp ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp (Word.assocInv Y Z X)))) ((Word.whiskerR (Word.braid Y Z) X).comp post)) (Cell.compL (Word.assocInv X Y Z) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.braid X Y) Z) ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp (Word.assocInv Y Z X))) ((Word.whiskerR (Word.braid Y Z) X).comp post)) (Cell.compL (Word.whiskerR (Word.braid X Y) Z) (Cell.trans (Cell.compAssoc (Word.assoc Y X Z) ((Word.whiskerL Y (Word.braid X Z)).comp (Word.assocInv Y Z X)) ((Word.whiskerR (Word.braid Y Z) X).comp post)) (Cell.compL (Word.assoc Y X Z) (Cell.compAssoc (Word.whiskerL Y (Word.braid X Z)) (Word.assocInv Y Z X) ((Word.whiskerR (Word.braid Y Z) X).comp post)))))))))))
def brCell_M1_S2 : Cell (brM1 X Y Z pre post) (brS2 X Y Z pre post) :=
  (Cell.symm (Cell.compL pre (Cell.compAssoc (Word.braid X (Y.tensor Z)) (Word.whiskerR (Word.braid Y Z) X) post)))
def brCell_M2_S3 : Cell (brM2 X Y Z pre post) (brS3 X Y Z pre post) :=
  (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.whiskerL X (Word.braid Y Z)) (Word.braid X (Z.tensor Y)) post)) (Cell.symm (Cell.compAssoc pre (Word.whiskerL X (Word.braid Y Z)) ((Word.braid X (Z.tensor Y)).comp post))))
def brCell_T3_Wn : Cell (brT3 X Y Z pre post) (brWn X Y Z pre post) :=
  (Cell.trans (Cell.trans (Cell.compL (pre.comp (Word.whiskerL X (Word.braid Y Z))) (Cell.trans (Cell.compAssoc (Word.assocInv X Z Y) ((Word.whiskerR (Word.braid X Z) Y).comp ((Word.assoc Z X Y).comp ((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X)))) post) (Cell.compL (Word.assocInv X Z Y) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.braid X Z) Y) ((Word.assoc Z X Y).comp ((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X))) post) (Cell.compL (Word.whiskerR (Word.braid X Z) Y) (Cell.trans (Cell.compAssoc (Word.assoc Z X Y) ((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X)) post) (Cell.compL (Word.assoc Z X Y) (Cell.compAssoc (Word.whiskerL Z (Word.braid X Y)) (Word.assocInv Z Y X) post)))))))) (Cell.compAssoc pre (Word.whiskerL X (Word.braid Y Z)) ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp ((Word.assoc Z X Y).comp ((Word.whiskerL Z (Word.braid X Y)).comp ((Word.assocInv Z Y X).comp post))))))) (Cell.symm (Cell.compL pre (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.braid Y Z)) ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp ((Word.assoc Z X Y).comp ((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X))))) post) (Cell.compL (Word.whiskerL X (Word.braid Y Z)) (Cell.trans (Cell.compAssoc (Word.assocInv X Z Y) ((Word.whiskerR (Word.braid X Z) Y).comp ((Word.assoc Z X Y).comp ((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X)))) post) (Cell.compL (Word.assocInv X Z Y) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.braid X Z) Y) ((Word.assoc Z X Y).comp ((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X))) post) (Cell.compL (Word.whiskerR (Word.braid X Z) Y) (Cell.trans (Cell.compAssoc (Word.assoc Z X Y) ((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X)) post) (Cell.compL (Word.assoc Z X Y) (Cell.compAssoc (Word.whiskerL Z (Word.braid X Y)) (Word.assocInv Z Y X) post))))))))))))
def brCell_W0_S1p : Cell (brW0 X Y Z pre post) (brS1p X Y Z pre post) :=
  (Cell.trans (Cell.compL pre (Cell.trans (Cell.compAssoc (Word.assocInv X Y Z) ((Word.whiskerR (Word.braid X Y) Z).comp ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp ((Word.assocInv Y Z X).comp (Word.whiskerR (Word.braid Y Z) X))))) post) (Cell.compL (Word.assocInv X Y Z) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.braid X Y) Z) ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp ((Word.assocInv Y Z X).comp (Word.whiskerR (Word.braid Y Z) X)))) post) (Cell.compL (Word.whiskerR (Word.braid X Y) Z) (Cell.trans (Cell.compAssoc (Word.assoc Y X Z) ((Word.whiskerL Y (Word.braid X Z)).comp ((Word.assocInv Y Z X).comp (Word.whiskerR (Word.braid Y Z) X))) post) (Cell.compL (Word.assoc Y X Z) (Cell.trans (Cell.compAssoc (Word.whiskerL Y (Word.braid X Z)) ((Word.assocInv Y Z X).comp (Word.whiskerR (Word.braid Y Z) X)) post) (Cell.compL (Word.whiskerL Y (Word.braid X Z)) (Cell.compAssoc (Word.assocInv Y Z X) (Word.whiskerR (Word.braid Y Z) X) post)))))))))) (Cell.symm (Cell.trans (Cell.compL (pre.comp ((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z))) (Cell.trans (Cell.compAssoc (Word.assoc Y X Z) ((Word.whiskerL Y (Word.braid X Z)).comp ((Word.assocInv Y Z X).comp (Word.whiskerR (Word.braid Y Z) X))) post) (Cell.compL (Word.assoc Y X Z) (Cell.trans (Cell.compAssoc (Word.whiskerL Y (Word.braid X Z)) ((Word.assocInv Y Z X).comp (Word.whiskerR (Word.braid Y Z) X)) post) (Cell.compL (Word.whiskerL Y (Word.braid X Z)) (Cell.compAssoc (Word.assocInv Y Z X) (Word.whiskerR (Word.braid Y Z) X) post)))))) (Cell.trans (Cell.compAssoc pre ((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z)) ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp ((Word.assocInv Y Z X).comp ((Word.whiskerR (Word.braid Y Z) X).comp post))))) (Cell.compL pre (Cell.compAssoc (Word.assocInv X Y Z) (Word.whiskerR (Word.braid X Y) Z) ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp ((Word.assocInv Y Z X).comp ((Word.whiskerR (Word.braid Y Z) X).comp post))))))))))
def brCell_N1_S2p : Cell (brN1 X Y Z pre post) (brS2p X Y Z pre post) :=
  (Cell.trans (Cell.trans (Cell.compL (pre.comp ((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z))) (Cell.compAssoc (Word.braid (Y.tensor X) Z) (Word.assocInv Z Y X) post)) (Cell.trans (Cell.compAssoc pre ((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z)) ((Word.braid (Y.tensor X) Z).comp ((Word.assocInv Z Y X).comp post))) (Cell.compL pre (Cell.compAssoc (Word.assocInv X Y Z) (Word.whiskerR (Word.braid X Y) Z) ((Word.braid (Y.tensor X) Z).comp ((Word.assocInv Z Y X).comp post)))))) (Cell.symm (Cell.trans (Cell.compL (pre.comp (Word.assocInv X Y Z)) (Cell.compAssoc (Word.whiskerR (Word.braid X Y) Z) (Word.braid (Y.tensor X) Z) ((Word.assocInv Z Y X).comp post))) (Cell.compAssoc pre (Word.assocInv X Y Z) ((Word.whiskerR (Word.braid X Y) Z).comp ((Word.braid (Y.tensor X) Z).comp ((Word.assocInv Z Y X).comp post)))))))
def brCell_N2_S3p : Cell (brN2 X Y Z pre post) (brS3p X Y Z pre post) :=
  (Cell.trans (Cell.trans (Cell.compL (pre.comp (Word.assocInv X Y Z)) (Cell.compAssoc (Word.braid (X.tensor Y) Z) (Word.whiskerL Z (Word.braid X Y)) ((Word.assocInv Z Y X).comp post))) (Cell.compAssoc pre (Word.assocInv X Y Z) ((Word.braid (X.tensor Y) Z).comp ((Word.whiskerL Z (Word.braid X Y)).comp ((Word.assocInv Z Y X).comp post))))) (Cell.symm (Cell.compL pre (Cell.trans (Cell.compL ((Word.assocInv X Y Z).comp (Word.braid (X.tensor Y) Z)) (Cell.compAssoc (Word.whiskerL Z (Word.braid X Y)) (Word.assocInv Z Y X) post)) (Cell.compAssoc (Word.assocInv X Y Z) (Word.braid (X.tensor Y) Z) ((Word.whiskerL Z (Word.braid X Y)).comp ((Word.assocInv Z Y X).comp post)))))))
def brCell_T3p_Wn : Cell (brT3p X Y Z pre post) (brWn X Y Z pre post) :=
  (Cell.trans (Cell.compL pre (Cell.trans (Cell.compL ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y)))) (Cell.compAssoc (Word.whiskerL Z (Word.braid X Y)) (Word.assocInv Z Y X) post)) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.braid Y Z)) ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y))) ((Word.whiskerL Z (Word.braid X Y)).comp ((Word.assocInv Z Y X).comp post))) (Cell.compL (Word.whiskerL X (Word.braid Y Z)) (Cell.trans (Cell.compAssoc (Word.assocInv X Z Y) ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y)) ((Word.whiskerL Z (Word.braid X Y)).comp ((Word.assocInv Z Y X).comp post))) (Cell.compL (Word.assocInv X Z Y) (Cell.compAssoc (Word.whiskerR (Word.braid X Z) Y) (Word.assoc Z X Y) ((Word.whiskerL Z (Word.braid X Y)).comp ((Word.assocInv Z Y X).comp post))))))))) (Cell.symm (Cell.compL pre (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.braid Y Z)) ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp ((Word.assoc Z X Y).comp ((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X))))) post) (Cell.compL (Word.whiskerL X (Word.braid Y Z)) (Cell.trans (Cell.compAssoc (Word.assocInv X Z Y) ((Word.whiskerR (Word.braid X Z) Y).comp ((Word.assoc Z X Y).comp ((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X)))) post) (Cell.compL (Word.assocInv X Z Y) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.braid X Z) Y) ((Word.assoc Z X Y).comp ((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X))) post) (Cell.compL (Word.whiskerR (Word.braid X Z) Y) (Cell.trans (Cell.compAssoc (Word.assoc Z X Y) ((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X)) post) (Cell.compL (Word.assoc Z X Y) (Cell.compAssoc (Word.whiskerL Z (Word.braid X Y)) (Word.assocInv Z Y X) post))))))))))))

end BreenCells

section BreenAtoms

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- `S'₁(X,Y,Z)` (`hexSVarFirst`), typed on words. -/
abbrev hexSFirstW (X Y Z : Obj B) :
    ((Word.braid (X.tensor Y) Z).comp (Word.assocInv Z X Y)).eval ≅
      ((Word.assoc X Y Z).comp ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp (Word.whiskerR (Word.braid X Z) Y)))).eval :=
  hexSVarFirst X.eval Y.eval Z.eval

/-- `S''₁(X,Y,Z)` (`hexSVarLast`), typed on words. -/
abbrev hexSLastW (X Y Z : Obj B) :
    ((Word.assocInv X Y Z).comp (Word.braid (X.tensor Y) Z)).eval ≅
      ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y)))).eval :=
  hexSVarLast X.eval Y.eval Z.eval

end BreenAtoms

section Breen

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B] {a b : Obj B} (X Y Z : Obj B)
  (pre : Word a (X.tensor (Y.tensor Z))) (post : Word ((Z.tensor Y).tensor X) b)

/-- **The Breen axiom in the transport vocabulary**: `R₁(X,Y,Z)⁻¹`, `YB(X,Y,Z)⁻¹`, `R₁(X,Z,Y)` equals `S'₁(Y,X,Z)⁻¹`,
`YB'(X,Y,Z)`, `S''₁(X,Y,Z)` in their contexts, from `Yw = a• ⊙ (b_{X,Y} ⊗ Z) ⊙ a ⊙ (Y ⊗ b_{X,Z}) ⊙ a• ⊙ (b_{Y,Z} ⊗ X)` to
`Zw = (X ⊗ b_{Y,Z}) ⊙ a• ⊙ (b_{X,Z} ⊗ Y) ⊙ a ⊙ (Z ⊗ b_{X,Y}) ⊙ a•`, in the context `pre ⊙ _ ⊙ post`. -/
theorem breen_rebrConj {A C : Word a b} (h₁ : A.braids = (brW0 X Y Z pre post).braids) (h₂ : (brWn X Y Z pre post).braids = C.braids) :
    rebrConj A (brM1 X Y Z pre post) (ctxIso pre (hexRVar₁W X Y Z).symm ((Word.whiskerR (Word.braid Y Z) X).comp post))
        (h₁.trans (braids_brW0_S1 X Y Z pre post)) (id rfl) ≪≫
      rebrConj (brM1 X Y Z pre post) (brM2 X Y Z pre post) (ctxIso pre (ybW X Y Z).symm post) (braids_brM1_S2 X Y Z pre post) (id rfl) ≪≫
      rebrConj (brM2 X Y Z pre post) C (ctxIso (pre.comp (Word.whiskerL X (Word.braid Y Z))) (hexRVar₁W X Z Y) post)
        (braids_brM2_S3 X Y Z pre post) ((braids_brT3_Wn X Y Z pre post).trans h₂) =
    rebrConj A (brN1 X Y Z pre post)
        (ctxIso (pre.comp ((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z))) (hexSFirstW Y X Z).symm post)
        (h₁.trans (braids_brW0_S1p X Y Z pre post)) (id rfl) ≪≫
      rebrConj (brN1 X Y Z pre post) (brN2 X Y Z pre post) (ctxIso (pre.comp (Word.assocInv X Y Z)) (ybW' X Y Z) ((Word.assocInv Z Y X).comp post))
        (braids_brN1_S2p X Y Z pre post) (id rfl) ≪≫
      rebrConj (brN2 X Y Z pre post) C
        (ctxIso pre (hexSLastW X Y Z) (((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X)).comp post))
        (braids_brN2_S3p X Y Z pre post) ((braids_brT3p_Wn X Y Z pre post).trans h₂) := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.comp_id, Category.assoc]
  rw [← rebr_hom_trans_assoc A (brW0 X Y Z pre post) (brS1 X Y Z pre post) h₁ (braids_brW0_S1 X Y Z pre post),
    ← rebr_hom_trans_assoc A (brW0 X Y Z pre post) (brS1p X Y Z pre post) h₁ (braids_brW0_S1p X Y Z pre post),
    ← rebr_hom_trans (brT3 X Y Z pre post) (brWn X Y Z pre post) C (braids_brT3_Wn X Y Z pre post) h₂,
    ← rebr_hom_trans (brT3p X Y Z pre post) (brWn X Y Z pre post) C (braids_brT3p_Wn X Y Z pre post) h₂]
  rw [cancel_epi]
  simp only [← Category.assoc]
  rw [cancel_mono]
  simp only [Category.assoc]
  erw [rebr_eq_cell (brCell_W0_S1 X Y Z pre post) _, rebr_eq_cell (brCell_M1_S2 X Y Z pre post) _, rebr_eq_cell (brCell_M2_S3 X Y Z pre post) _,
    rebr_eq_cell (brCell_T3_Wn X Y Z pre post) _, rebr_eq_cell (brCell_W0_S1p X Y Z pre post) _, rebr_eq_cell (brCell_N1_S2p X Y Z pre post) _,
    rebr_eq_cell (brCell_N2_S3p X Y Z pre post) _, rebr_eq_cell (brCell_T3p_Wn X Y Z pre post) _]
  simp only [brCell_W0_S1, brCell_M1_S2, brCell_M2_S3, brCell_T3_Wn, brCell_W0_S1p, brCell_N1_S2p, brCell_N2_S3p,
    brCell_T3p_Wn, Cell.eval, ctxIso, hexRVar₁W, hexSFirstW, hexSLastW, ybW, ybW']
  dsimp only [Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso, Word.eval, Obj.eval]
  have hB := congrArg (fun t => pre.eval ◁ (t ▷ post.eval)) (breen X.eval Y.eval Z.eval)
  simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp,
    Category.comp_id] at hB
  refine Eq.trans ?_ (Eq.trans hB ?_) <;> bicategory

end Breen


section DemateWords

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} (X Y Z : Obj B)

theorem braids_hexSFirst_src : (((Word.braid (X.tensor Y) Z).comp (Word.assocInv Z X Y))).braids = (((Word.id ((X.tensor Y).tensor Z)).comp ((Word.braid (X.tensor Y) Z).comp (Word.assocInv Z X Y)))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]
theorem braids_hexSFirst_tgt : (((Word.id ((X.tensor Y).tensor Z)).comp (((Word.assoc X Y Z).comp ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y))))).comp (Word.assocInv Z X Y)))).braids = (((Word.assoc X Y Z).comp ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp (Word.whiskerR (Word.braid X Z) Y))))).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]
theorem braids_hexSLast_src : (((Word.assocInv X Y Z).comp (Word.braid (X.tensor Y) Z))).braids = (((Word.assocInv X Y Z).comp ((Word.braid (X.tensor Y) Z).comp (Word.id (Z.tensor (X.tensor Y)))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]
theorem braids_hexSLast_tgt : (((Word.assocInv X Y Z).comp (((Word.assoc X Y Z).comp ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y))))).comp (Word.id (Z.tensor (X.tensor Y)))))).braids = (((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y))))).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]

end DemateWords

section Demate

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B] (X Y Z : Obj B)

/-- `S'₁(X,Y,Z)` is `S₁(X,Y,Z)` over `a•_{Z,X,Y}`, with the unit of `a_{Z,X,Y}` as bookkeeping (Jump's `hexSVar₁_demate`). -/
theorem hexSFirstW_eq_hexSVar₁W :
    hexSFirstW X Y Z =
      rebrConj ((Word.braid (X.tensor Y) Z).comp (Word.assocInv Z X Y)) ((Word.assoc X Y Z).comp ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp (Word.whiskerR (Word.braid X Z) Y)))) (ctxIso (Word.id ((X.tensor Y).tensor Z)) (hexSVar₁W X Y Z) (Word.assocInv Z X Y))
        (braids_hexSFirst_src X Y Z) (braids_hexSFirst_tgt X Y Z) := by
  rw [rebrConj, rebr_eq_cell (Cell.symm (Cell.idComp ((Word.braid (X.tensor Y) Z).comp (Word.assocInv Z X Y)))) _, rebr_eq_cell (Cell.trans (Cell.trans (Cell.compL (Word.id ((X.tensor Y).tensor Z)) (Cell.trans (Cell.compAssoc (Word.assoc X Y Z) ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y)))) (Word.assocInv Z X Y)) (Cell.compL (Word.assoc X Y Z) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.braid Y Z)) ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y))) (Word.assocInv Z X Y)) (Cell.compL (Word.whiskerL X (Word.braid Y Z)) (Cell.trans (Cell.compAssoc (Word.assocInv X Z Y) ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y)) (Word.assocInv Z X Y)) (Cell.compL (Word.assocInv X Z Y) (Cell.compAssoc (Word.whiskerR (Word.braid X Z) Y) (Word.assoc Z X Y) (Word.assocInv Z X Y))))))))) (Cell.idComp ((Word.assoc X Y Z).comp ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp ((Word.assoc Z X Y).comp (Word.assocInv Z X Y)))))))) (Cell.compL (Word.assoc X Y Z) (Cell.compL (Word.whiskerL X (Word.braid Y Z)) (Cell.compL (Word.assocInv X Z Y) (Cell.trans (Cell.compL (Word.whiskerR (Word.braid X Z) Y) (Cell.symm (Cell.assocUnit Z X Y))) (Cell.compId (Word.whiskerR (Word.braid X Z) Y))))))) _]
  ext
  dsimp only [hexSFirstW, hexSVar₁W, Cell.eval, ctxIso, Word.eval, Obj.eval, whiskerLeftIso, whiskerRightIso, Iso.trans,
    Iso.symm, Iso.refl]
  rw [← hexSVar₁_demate X.eval Y.eval Z.eval]
  simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id]
  bicategory

/-- `S''₁(X,Y,Z)` is `S₁(X,Y,Z)` under `a•_{X,Y,Z}`, with the counit of `a_{X,Y,Z}` as bookkeeping (Jump's `hexSVarFirst_demate`). -/
theorem hexSLastW_eq_hexSVar₁W :
    hexSLastW X Y Z =
      rebrConj ((Word.assocInv X Y Z).comp (Word.braid (X.tensor Y) Z)) ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y)))) (ctxIso (Word.assocInv X Y Z) (hexSVar₁W X Y Z) (Word.id (Z.tensor (X.tensor Y))))
        (braids_hexSLast_src X Y Z) (braids_hexSLast_tgt X Y Z) := by
  rw [rebrConj, rebr_eq_cell (Cell.symm (Cell.compL (Word.assocInv X Y Z) (Cell.compId (Word.braid (X.tensor Y) Z)))) _, rebr_eq_cell (Cell.trans (Cell.compL (Word.assocInv X Y Z) (Cell.trans (Cell.compAssoc (Word.assoc X Y Z) ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y)))) (Word.id (Z.tensor (X.tensor Y)))) (Cell.compL (Word.assoc X Y Z) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.braid Y Z)) ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y))) (Word.id (Z.tensor (X.tensor Y)))) (Cell.compL (Word.whiskerL X (Word.braid Y Z)) (Cell.trans (Cell.compAssoc (Word.assocInv X Z Y) ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y)) (Word.id (Z.tensor (X.tensor Y)))) (Cell.compL (Word.assocInv X Z Y) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.braid X Z) Y) (Word.assoc Z X Y) (Word.id (Z.tensor (X.tensor Y)))) (Cell.compL (Word.whiskerR (Word.braid X Z) Y) (Cell.compId (Word.assoc Z X Y))))))))))) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assocInv X Y Z) (Word.assoc X Y Z) ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y)))))) (Cell.trans (Cell.compR (Cell.assocCounit X Y Z) ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y))))) (Cell.idComp ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y)))))))) _]
  ext
  dsimp only [hexSLastW, hexSVarLast, hexSVar₁W, hexSVar₁, varSrcLast, bicategoricalIsoComp, Cell.eval, ctxIso, Word.eval,
    Obj.eval, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm, Iso.refl]
  rw [← hexSVarFirst_demate X.eval Y.eval Z.eval]
  simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id]
  bicategory

end Demate


section BreenYBWords

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} (X Y Z : Obj B)

/-- The stations of the Yang–Baxter form of Breen (`breen_yb_rebrConj`): the common source `ybW0`, the words before and
after each atom of the left side (`ybS₂`, `ybS₃`, `ybS₄`; `ybM1`, `ybM2`, `ybM3`, `ybT4`), the word after the right side's
first atom (`ybN1`). -/
abbrev ybW0 : Word (X.tensor (Y.tensor Z)) (Z.tensor (Y.tensor X)) := (((Word.id (X.tensor (Y.tensor Z))).comp (Word.whiskerL X (Word.braid Y Z))).comp ((Word.braid X (Z.tensor Y)).comp (Word.assoc Z Y X)))
abbrev ybM1 : Word (X.tensor (Y.tensor Z)) (Z.tensor (Y.tensor X)) := (((Word.id (X.tensor (Y.tensor Z))).comp (Word.whiskerL X (Word.braid Y Z))).comp (((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp ((Word.assoc Z X Y).comp ((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X))))).comp (Word.assoc Z Y X)))
abbrev ybS2 : Word (X.tensor (Y.tensor Z)) (Z.tensor (Y.tensor X)) := (((Word.id (X.tensor (Y.tensor Z))).comp (Word.assocInv X Y Z)).comp (((Word.assoc X Y Z).comp ((Word.whiskerL X (Word.braid Y Z)).comp ((Word.assocInv X Z Y).comp ((Word.whiskerR (Word.braid X Z) Y).comp (Word.assoc Z X Y))))).comp ((Word.id (Z.tensor (X.tensor Y))).comp (((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X)).comp (Word.assoc Z Y X)))))
abbrev ybM2 : Word (X.tensor (Y.tensor Z)) (Z.tensor (Y.tensor X)) := (((Word.id (X.tensor (Y.tensor Z))).comp (Word.assocInv X Y Z)).comp ((Word.braid (X.tensor Y) Z).comp ((Word.id (Z.tensor (X.tensor Y))).comp (((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X)).comp (Word.assoc Z Y X)))))
abbrev ybS3 : Word (X.tensor (Y.tensor Z)) (Z.tensor (Y.tensor X)) := (((Word.id (X.tensor (Y.tensor Z))).comp (Word.assocInv X Y Z)).comp (((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y))).comp ((Word.assocInv Z Y X).comp (Word.assoc Z Y X))))
abbrev ybM3 : Word (X.tensor (Y.tensor Z)) (Z.tensor (Y.tensor X)) := (((Word.id (X.tensor (Y.tensor Z))).comp (Word.assocInv X Y Z)).comp (((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z)).comp ((Word.assocInv Z Y X).comp (Word.assoc Z Y X))))
abbrev ybS4 : Word (X.tensor (Y.tensor Z)) (Z.tensor (Y.tensor X)) := ((((Word.id (X.tensor (Y.tensor Z))).comp ((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z))).comp (Word.id ((Y.tensor X).tensor Z))).comp ((Word.braid (Y.tensor X) Z).comp ((Word.assocInv Z Y X).comp (Word.assoc Z Y X))))
abbrev ybT4 : Word (X.tensor (Y.tensor Z)) (Z.tensor (Y.tensor X)) := ((((Word.id (X.tensor (Y.tensor Z))).comp ((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z))).comp (Word.id ((Y.tensor X).tensor Z))).comp (((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp ((Word.assocInv Y Z X).comp ((Word.whiskerR (Word.braid Y Z) X).comp (Word.assoc Z Y X))))).comp ((Word.assocInv Z Y X).comp (Word.assoc Z Y X))))
abbrev ybN1 : Word (X.tensor (Y.tensor Z)) (Z.tensor (Y.tensor X)) := ((Word.id (X.tensor (Y.tensor Z))).comp (((Word.braid X (Y.tensor Z)).comp (Word.whiskerR (Word.braid Y Z) X)).comp (Word.assoc Z Y X)))

theorem braids_ybW0_R1 : (ybW0 X Y Z).braids = (((Word.id (X.tensor (Y.tensor Z))).comp (((Word.whiskerL X (Word.braid Y Z)).comp (Word.braid X (Z.tensor Y))).comp (Word.assoc Z Y X)))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]
theorem braids_ybN1_R2 : (ybN1 X Y Z).braids = (((Word.id (X.tensor (Y.tensor Z))).comp ((Word.braid X (Y.tensor Z)).comp ((Word.whiskerR (Word.braid Y Z) X).comp (Word.assoc Z Y X))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]
theorem braids_R2_ybT4 : (((Word.id (X.tensor (Y.tensor Z))).comp (((Word.assocInv X Y Z).comp ((Word.whiskerR (Word.braid X Y) Z).comp ((Word.assoc Y X Z).comp ((Word.whiskerL Y (Word.braid X Z)).comp (Word.assocInv Y Z X))))).comp ((Word.whiskerR (Word.braid Y Z) X).comp (Word.assoc Z Y X))))).braids = (ybT4 X Y Z).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_ybT4_brW0 : (ybT4 X Y Z).braids = (brW0 X Y Z (Word.id (X.tensor (Y.tensor Z))) (Word.assoc Z Y X)).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]
theorem braids_brWn_ybM1 : (brWn X Y Z (Word.id (X.tensor (Y.tensor Z))) (Word.assoc Z Y X)).braids = (ybM1 X Y Z).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]

end BreenYBWords

section BreenYB

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The inverse of an atom in a context is the inverse atom in the context. -/
theorem ctxIso_inv {a m n b : Obj B} (pre : Word a m) {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (post : Word n b) :
    (ctxIso pre η post).inv = (ctxIso pre η.symm post).hom := rfl

end BreenYB

section BreenYB'

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B] (X Y Z : Obj B)

/-- **The Breen axiom in Yang–Baxter form** (`hsCP_ybRS`): `R₁(X,Z,Y)`, `S₁(X,Y,Z)⁻¹`, `YB'(X,Y,Z)⁻¹`, `S₁(Y,X,Z)` equals
`YB(X,Y,Z)`, `R₁(X,Y,Z)`, from `(X ⊗ b_{Y,Z}) ⊙ b_{X,Z⊗Y} ⊙ a_{Z,Y,X}` to the singles word
`a• ⊙ (b_{X,Y} ⊗ Z) ⊙ a ⊙ (Y ⊗ b_{X,Z}) ⊙ a• ⊙ (b_{Y,Z} ⊗ X) ⊙ a`, with any stations `M₁ M₂ M₃` between the left side's
atoms — Breen (`breen_rebrConj`) with `S'₁`, `S''₁` read as `S₁` (`hexSFirstW_eq_hexSVar₁W`, `hexSLastW_eq_hexSVar₁W`),
inverted, and the shared `R₁(X,Z,Y)` cancelled. -/
theorem breen_yb_rebrConj {A M₁ M₂ M₃ C : Word (X.tensor (Y.tensor Z)) (Z.tensor (Y.tensor X))}
    (h₁ : A.braids = (ybW0 X Y Z).braids) (k₁ : (ybM1 X Y Z).braids = M₁.braids) (k₁' : M₁.braids = (ybS2 X Y Z).braids)
    (k₂ : (ybM2 X Y Z).braids = M₂.braids) (k₂' : M₂.braids = (ybS3 X Y Z).braids) (k₃ : (ybM3 X Y Z).braids = M₃.braids)
    (k₃' : M₃.braids = (ybS4 X Y Z).braids) (h₂ : (ybT4 X Y Z).braids = C.braids) :
    rebrConj A M₁ (ctxIso ((Word.id (X.tensor (Y.tensor Z))).comp (Word.whiskerL X (Word.braid Y Z))) (hexRVar₁W X Z Y) (Word.assoc Z Y X)) h₁ k₁ ≪≫
      rebrConj M₁ M₂ (ctxIso ((Word.id (X.tensor (Y.tensor Z))).comp (Word.assocInv X Y Z)) (hexSVar₁W X Y Z).symm ((Word.id (Z.tensor (X.tensor Y))).comp (((Word.whiskerL Z (Word.braid X Y)).comp (Word.assocInv Z Y X)).comp (Word.assoc Z Y X)))) k₁' k₂ ≪≫
      rebrConj M₂ M₃ (ctxIso ((Word.id (X.tensor (Y.tensor Z))).comp (Word.assocInv X Y Z)) (ybW' X Y Z).symm ((Word.assocInv Z Y X).comp (Word.assoc Z Y X))) k₂' k₃ ≪≫
      rebrConj M₃ C (ctxIso (((Word.id (X.tensor (Y.tensor Z))).comp ((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z))).comp (Word.id ((Y.tensor X).tensor Z))) (hexSVar₁W Y X Z) ((Word.assocInv Z Y X).comp (Word.assoc Z Y X))) k₃' h₂ =
    rebrConj A (ybN1 X Y Z) (ctxIso (Word.id (X.tensor (Y.tensor Z))) (ybW X Y Z) (Word.assoc Z Y X)) (h₁.trans (braids_ybW0_R1 X Y Z)) (id rfl) ≪≫
      rebrConj (ybN1 X Y Z) C (ctxIso (Word.id (X.tensor (Y.tensor Z))) (hexRVar₁W X Y Z) ((Word.whiskerR (Word.braid Y Z) X).comp (Word.assoc Z Y X))) (braids_ybN1_R2 X Y Z)
        ((braids_R2_ybT4 X Y Z).trans h₂) := by
  have hB := breen_rebrConj X Y Z (Word.id (X.tensor (Y.tensor Z))) (Word.assoc Z Y X) (A := C) (C := ybM1 X Y Z)
    (h₂.symm.trans (braids_ybT4_brW0 X Y Z)) (braids_brWn_ybM1 X Y Z)
  rw [hexSFirstW_eq_hexSVar₁W Y X Z, rebrConj_symm, ctxIso_symm, hexSLastW_eq_hexSVar₁W X Y Z, ctxIso_rebrConj,
    ctxIso_rebrConj, rebrConj_conj, rebrConj_conj, rebrConj_ctx_nest, rebrConj_ctx_nest] at hB
  have key := congrArg Iso.inv hB
  simp only [Iso.trans_inv, rebrConj_inv, Category.assoc, rebr_hom_trans_assoc, rebr_hom_self, Category.id_comp,
    ctxIso_inv, Iso.symm_symm_eq] at key
  ext
  simp only [Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.comp_id, Category.assoc,
    rebr_hom_trans_assoc]
  rw [← key, ← ctxIso_symm, Iso.symm_hom, Iso.hom_inv_id_assoc, rebr_hom_trans_assoc]

end BreenYB'


section NuBraidNatWords

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} {a b : Obj B} (X Y Z : Obj B) (pre : Word a ((X.tensor Y).tensor Z)) (post : Word (Z.tensor (X.tensor Y)) b)

/-- The stations of `nu_braidNat_rebrConj`: `nbW0 = pre ⊙ (b_{X⊗Y,Z} ⊙ (Z ⊗ (b_{X,Y} ⊙ b_{Y,X}))) ⊙ post` to
`nbWn = pre ⊙ (b_{X⊗Y,Z} ⊙ (Z ⊗ U)) ⊙ post`; `nbS1 nbT1 nbS2 nbT2 nbS3 nbT3` around the three atoms of the left side,
`nbS0 nbT0` around the right side's atom. -/
abbrev nbW0 : Word a b := (pre.comp (((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z ((Word.braid X Y).comp (Word.braid Y X)))).comp post))
abbrev nbWn : Word a b := (pre.comp (((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.id (X.tensor Y)))).comp post))
abbrev nbS1 : Word a b := (pre.comp (((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y))).comp ((Word.whiskerL Z (Word.braid Y X)).comp post)))
abbrev nbT1 : Word a b := (pre.comp (((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z)).comp ((Word.whiskerL Z (Word.braid Y X)).comp post)))
abbrev nbS2 : Word a b := ((pre.comp (Word.whiskerR (Word.braid X Y) Z)).comp (((Word.braid (Y.tensor X) Z).comp (Word.whiskerL Z (Word.braid Y X))).comp post))
abbrev nbT2 : Word a b := ((pre.comp (Word.whiskerR (Word.braid X Y) Z)).comp (((Word.whiskerR (Word.braid Y X) Z).comp (Word.braid (X.tensor Y) Z)).comp post))
abbrev nbS3 : Word a b := (pre.comp ((Word.whiskerR ((Word.braid X Y).comp (Word.braid Y X)) Z).comp ((Word.braid (X.tensor Y) Z).comp post)))
abbrev nbT3 : Word a b := (pre.comp ((Word.whiskerR (Word.id (X.tensor Y)) Z).comp ((Word.braid (X.tensor Y) Z).comp post)))
abbrev nbS0 : Word a b := ((pre.comp (Word.braid (X.tensor Y) Z)).comp ((Word.whiskerL Z ((Word.braid X Y).comp (Word.braid Y X))).comp post))
abbrev nbT0 : Word a b := ((pre.comp (Word.braid (X.tensor Y) Z)).comp ((Word.whiskerL Z (Word.id (X.tensor Y))).comp post))

theorem braids_nbW0_S1 : (nbW0 X Y Z pre post).braids = (nbS1 X Y Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append]
theorem braids_nbT3_Wn : (nbT3 X Y Z pre post).braids = (nbWn X Y Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]
theorem braids_nbW0_S0 : (nbW0 X Y Z pre post).braids = (nbS0 X Y Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append]
theorem braids_nbT0_Wn : (nbT0 X Y Z pre post).braids = (nbWn X Y Z pre post).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end NuBraidNatWords

section NuBraidNatCells

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} {a b : Obj B} (X Y Z : Obj B) (pre : Word a ((X.tensor Y).tensor Z)) (post : Word (Z.tensor (X.tensor Y)) b)

def nbCell_W0_S1 : Cell (nbW0 X Y Z pre post) (nbS1 X Y Z pre post) :=
  (Cell.trans (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.braid (X.tensor Y) Z) (Word.whiskerL Z ((Word.braid X Y).comp (Word.braid Y X))) post)) (Cell.compL pre (Cell.compL (Word.braid (X.tensor Y) Z) (Cell.symm (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL Z (Word.braid X Y)) (Word.whiskerL Z (Word.braid Y X)) post)) (Cell.compR (Cell.whiskerLComp Z (Word.braid X Y) (Word.braid Y X)) post)))))) (Cell.symm (Cell.compL pre (Cell.compAssoc (Word.braid (X.tensor Y) Z) (Word.whiskerL Z (Word.braid X Y)) ((Word.whiskerL Z (Word.braid Y X)).comp post)))))
def nbCell_T1_S2 : Cell (nbT1 X Y Z pre post) (nbS2 X Y Z pre post) :=
  (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.whiskerR (Word.braid X Y) Z) (Word.braid (Y.tensor X) Z) ((Word.whiskerL Z (Word.braid Y X)).comp post))) (Cell.symm (Cell.trans (Cell.compL (pre.comp (Word.whiskerR (Word.braid X Y) Z)) (Cell.compAssoc (Word.braid (Y.tensor X) Z) (Word.whiskerL Z (Word.braid Y X)) post)) (Cell.compAssoc pre (Word.whiskerR (Word.braid X Y) Z) ((Word.braid (Y.tensor X) Z).comp ((Word.whiskerL Z (Word.braid Y X)).comp post))))))
def nbCell_T2_S3 : Cell (nbT2 X Y Z pre post) (nbS3 X Y Z pre post) :=
  (Cell.trans (Cell.trans (Cell.compL (pre.comp (Word.whiskerR (Word.braid X Y) Z)) (Cell.compAssoc (Word.whiskerR (Word.braid Y X) Z) (Word.braid (X.tensor Y) Z) post)) (Cell.compAssoc pre (Word.whiskerR (Word.braid X Y) Z) ((Word.whiskerR (Word.braid Y X) Z).comp ((Word.braid (X.tensor Y) Z).comp post)))) (Cell.compL pre (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.braid X Y) Z) (Word.whiskerR (Word.braid Y X) Z) ((Word.braid (X.tensor Y) Z).comp post))) (Cell.compR (Cell.whiskerRComp (Word.braid X Y) (Word.braid Y X) Z) ((Word.braid (X.tensor Y) Z).comp post)))))
def nbCell_T3_Wn : Cell (nbT3 X Y Z pre post) (nbWn X Y Z pre post) :=
  (Cell.trans (Cell.trans (Cell.compL pre (Cell.trans (Cell.compR (Cell.whiskerRId (X.tensor Y) Z) ((Word.braid (X.tensor Y) Z).comp post)) (Cell.idComp ((Word.braid (X.tensor Y) Z).comp post)))) (Cell.compL pre (Cell.compL (Word.braid (X.tensor Y) Z) (Cell.symm (Cell.trans (Cell.compR (Cell.whiskerLId Z (X.tensor Y)) post) (Cell.idComp post)))))) (Cell.symm (Cell.compL pre (Cell.compAssoc (Word.braid (X.tensor Y) Z) (Word.whiskerL Z (Word.id (X.tensor Y))) post))))
def nbCell_W0_S0 : Cell (nbW0 X Y Z pre post) (nbS0 X Y Z pre post) :=
  (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.braid (X.tensor Y) Z) (Word.whiskerL Z ((Word.braid X Y).comp (Word.braid Y X))) post)) (Cell.symm (Cell.compAssoc pre (Word.braid (X.tensor Y) Z) ((Word.whiskerL Z ((Word.braid X Y).comp (Word.braid Y X))).comp post))))
def nbCell_T0_Wn : Cell (nbT0 X Y Z pre post) (nbWn X Y Z pre post) :=
  (Cell.trans (Cell.compAssoc pre (Word.braid (X.tensor Y) Z) ((Word.whiskerL Z (Word.id (X.tensor Y))).comp post)) (Cell.symm (Cell.compL pre (Cell.compAssoc (Word.braid (X.tensor Y) Z) (Word.whiskerL Z (Word.id (X.tensor Y))) post))))

end NuBraidNatCells

section NuBraidNat

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B] {a b : Obj B} (X Y Z : Obj B)
  (pre : Word a ((X.tensor Y).tensor Z)) (post : Word (Z.tensor (X.tensor Y)) b)

/-- **The syllepsis passes the braiding's pseudonaturality**: `YB'(X,Y,Z)⁻¹`, `YB'(Y,X,Z)⁻¹`, `ν_{X,Y} ⊗ U_Z` equals
`U_Z ⊗ ν_{X,Y}` after `b_{X⊗Y,Z}`, in the context `pre ⊙ _ ⊙ post`, with free stations `M₁ M₂` (the naturality
`braidNat_natural` of `b_{(−,U_Z)}` at `ν_{X,Y}`, `braidNat_split` along `b_{X,Y} ⊙ b_{Y,X}`, the unit law
`braidNat_id_id_hom`). -/
theorem nu_braidNat_rebrConj {A M₁ M₂ C : Word a b} (h₁ : A.braids = (nbS1 X Y Z pre post).braids)
    (k₁ : (nbT1 X Y Z pre post).braids = M₁.braids) (k₁' : M₁.braids = (nbS2 X Y Z pre post).braids)
    (k₂ : (nbT2 X Y Z pre post).braids = M₂.braids) (k₂' : M₂.braids = (nbS3 X Y Z pre post).braids)
    (h₂ : (nbT3 X Y Z pre post).braids = C.braids) :
    rebrConj A M₁ (ctxIso pre (ybW' X Y Z).symm ((Word.whiskerL Z (Word.braid Y X)).comp post)) h₁ k₁ ≪≫
      rebrConj M₁ M₂ (ctxIso (pre.comp (Word.whiskerR (Word.braid X Y) Z)) (ybW' Y X Z).symm post) k₁' k₂ ≪≫
      rebrConj M₂ C (ctxIso pre (trW (nuW X Y) Z) ((Word.braid (X.tensor Y) Z).comp post)) k₂' h₂ =
    rebrConj A C (ctxIso (pre.comp (Word.braid (X.tensor Y) Z)) (tlW Z (nuW X Y)) post) ((h₁.trans (braids_nbW0_S1 X Y Z pre post).symm).trans (braids_nbW0_S0 X Y Z pre post))
      ((braids_nbT0_Wn X Y Z pre post).trans ((braids_nbT3_Wn X Y Z pre post).symm.trans h₂)) := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]
  rw [← rebr_hom_trans_assoc A (nbW0 X Y Z pre post) (nbS1 X Y Z pre post) (h₁.trans (braids_nbW0_S1 X Y Z pre post).symm) (braids_nbW0_S1 X Y Z pre post),
    ← rebr_hom_trans_assoc A (nbW0 X Y Z pre post) (nbS0 X Y Z pre post) (h₁.trans (braids_nbW0_S1 X Y Z pre post).symm) (braids_nbW0_S0 X Y Z pre post),
    ← rebr_hom_trans (nbT3 X Y Z pre post) (nbWn X Y Z pre post) C (braids_nbT3_Wn X Y Z pre post) ((braids_nbT3_Wn X Y Z pre post).symm.trans h₂),
    ← rebr_hom_trans (nbT0 X Y Z pre post) (nbWn X Y Z pre post) C (braids_nbT0_Wn X Y Z pre post) ((braids_nbT3_Wn X Y Z pre post).symm.trans h₂)]
  rw [cancel_epi]
  simp only [← Category.assoc]
  rw [cancel_mono]
  simp only [Category.assoc]
  erw [rebr_eq_cell (nbCell_W0_S1 X Y Z pre post) _, rebr_eq_cell (nbCell_T1_S2 X Y Z pre post) _, rebr_eq_cell (nbCell_T2_S3 X Y Z pre post) _,
    rebr_eq_cell (nbCell_T3_Wn X Y Z pre post) _, rebr_eq_cell (nbCell_W0_S0 X Y Z pre post) _, rebr_eq_cell (nbCell_T0_Wn X Y Z pre post) _]
  simp only [nbCell_W0_S1, nbCell_T1_S2, nbCell_T2_S3, nbCell_T3_Wn, nbCell_W0_S0, nbCell_T0_Wn, Cell.eval, ctxIso, trW, tlW,
    ybW', nuW, tensorLeftComp, tensorRightComp]
  dsimp only [Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso, Word.eval, Obj.eval]
  have hn := braidNat_natural (syllepsis X.eval Y.eval).hom (𝟙 (𝟙 Z.eval))
  rw [braidNat_id_id_hom, braidNat_split (Iso.refl (braid X.eval Y.eval ≫ braid Y.eval X.eval)) (λ_ (𝟙 Z.eval)).symm,
    ← Iso.inv_comp_eq] at hn
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerLeftIso_inv,
    squarePaste, Iso.symm_inv, Category.assoc] at hn
  have hn' := congrArg (fun t => pre.eval ◁ (t ▷ post.eval)) hn
  refine Eq.trans ?_ (Eq.trans hn' ?_) <;> bicategory

theorem nu_braidNat_rebrConj_assoc {A M₁ M₂ C : Word a b} (h₁ : A.braids = (nbS1 X Y Z pre post).braids)
    (k₁ : (nbT1 X Y Z pre post).braids = M₁.braids) (k₁' : M₁.braids = (nbS2 X Y Z pre post).braids)
    (k₂ : (nbT2 X Y Z pre post).braids = M₂.braids) (k₂' : M₂.braids = (nbS3 X Y Z pre post).braids)
    (h₂ : (nbT3 X Y Z pre post).braids = C.braids) {Zc : a.eval ⟶ b.eval} (R : C.eval ≅ Zc) :
    rebrConj A M₁ (ctxIso pre (ybW' X Y Z).symm ((Word.whiskerL Z (Word.braid Y X)).comp post)) h₁ k₁ ≪≫
      (rebrConj M₁ M₂ (ctxIso (pre.comp (Word.whiskerR (Word.braid X Y) Z)) (ybW' Y X Z).symm post) k₁' k₂ ≪≫
      (rebrConj M₂ C (ctxIso pre (trW (nuW X Y) Z) ((Word.braid (X.tensor Y) Z).comp post)) k₂' h₂ ≪≫ R)) =
    rebrConj A C (ctxIso (pre.comp (Word.braid (X.tensor Y) Z)) (tlW Z (nuW X Y)) post) ((h₁.trans (braids_nbW0_S1 X Y Z pre post).symm).trans (braids_nbW0_S0 X Y Z pre post))
      ((braids_nbT0_Wn X Y Z pre post).trans ((braids_nbT3_Wn X Y Z pre post).symm.trans h₂)) ≪≫ R := by
  have h := congrArg (fun t => t ≪≫ R) (nu_braidNat_rebrConj X Y Z pre post h₁ k₁ k₁' k₂ k₂' h₂)
  simpa only [Iso.trans_assoc] using h

end NuBraidNat

section ExchangeWords

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} {a m n m' n' b : Obj B} (pre : Word a m) (u u' : Word m n) (mid : Word n m') (v v' : Word m' n') (post : Word n' b)

/-- The stations of `rebrConj_exchange`: two atoms on disjoint segments, `u ⇒ u'` before `mid` and `v ⇒ v'` after it. -/
abbrev exW0 : Word a b := (pre.comp (u.comp (mid.comp (v.comp post))))
abbrev exT1 : Word a b := (pre.comp (u'.comp (mid.comp (v.comp post))))
abbrev exS2 : Word a b := ((pre.comp (u'.comp mid)).comp (v.comp post))
abbrev exWn : Word a b := ((pre.comp (u'.comp mid)).comp (v'.comp post))
abbrev exS1' : Word a b := ((pre.comp (u.comp mid)).comp (v.comp post))
abbrev exM : Word a b := ((pre.comp (u.comp mid)).comp (v'.comp post))
abbrev exS2' : Word a b := (pre.comp (u.comp (mid.comp (v'.comp post))))
abbrev exT2' : Word a b := (pre.comp (u'.comp (mid.comp (v'.comp post))))

theorem braids_exW0_S1' : (exW0 pre u mid v post).braids = (exS1' pre u mid v post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]
theorem braids_exT1_S2 : (exT1 pre u' mid v post).braids = (exS2 pre u' mid v post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]
theorem braids_exM_S2' : (exM pre u mid v' post).braids = (exS2' pre u mid v' post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]
theorem braids_exT2'_Wn : (exT2' pre u' mid v' post).braids = (exWn pre u' mid v' post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

end ExchangeWords

section ExchangeCells

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} {a m n m' n' b : Obj B} (pre : Word a m) (u u' : Word m n) (mid : Word n m') (v v' : Word m' n') (post : Word n' b)

def exCell_T1_S2 : Cell (exT1 pre u' mid v post) (exS2 pre u' mid v post) :=
  (Cell.symm (Cell.trans (Cell.compAssoc pre (u'.comp mid) (v.comp post)) (Cell.compL pre (Cell.compAssoc u' mid (v.comp post)))))
def exCell_W0_S1' : Cell (exW0 pre u mid v post) (exS1' pre u mid v post) :=
  (Cell.symm (Cell.trans (Cell.compAssoc pre (u.comp mid) (v.comp post)) (Cell.compL pre (Cell.compAssoc u mid (v.comp post)))))
def exCell_M_S2' : Cell (exM pre u mid v' post) (exS2' pre u mid v' post) :=
  (Cell.trans (Cell.compAssoc pre (u.comp mid) (v'.comp post)) (Cell.compL pre (Cell.compAssoc u mid (v'.comp post))))
def exCell_T2'_Wn : Cell (exT2' pre u' mid v' post) (exWn pre u' mid v' post) :=
  (Cell.symm (Cell.trans (Cell.compAssoc pre (u'.comp mid) (v'.comp post)) (Cell.compL pre (Cell.compAssoc u' mid (v'.comp post)))))

end ExchangeCells

section Exchange

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] {a m n m' n' b : Obj B} (pre : Word a m)
  {u u' : Word m n} (η : u.eval ≅ u'.eval) (mid : Word n m') {v v' : Word m' n'} (θ : v.eval ≅ v'.eval) (post : Word n' b)

/-- **Interchange of two atoms on disjoint segments**: `η` on `u` then `θ` on `v` (left, station `exT1`) is `θ` then `η`
(right, any station `M'`) — the whisker exchange. Stated for use right to left. -/
theorem rebrConj_exchange {A M' C : Word a b} (h₁ : A.braids = (exS1' pre u mid v post).braids)
    (k₂ : (exM pre u mid v' post).braids = M'.braids) (k₂' : M'.braids = (exS2' pre u mid v' post).braids)
    (h₂ : (exT2' pre u' mid v' post).braids = C.braids) :
    rebrConj A (exT1 pre u' mid v post) (ctxIso pre η (mid.comp (v.comp post))) (h₁.trans (braids_exW0_S1' pre u mid v post).symm) (id rfl) ≪≫
      rebrConj (exT1 pre u' mid v post) C (ctxIso (pre.comp (u'.comp mid)) θ post) (braids_exT1_S2 pre u' mid v post) ((braids_exT2'_Wn pre u' mid v' post).symm.trans h₂) =
    rebrConj A M' (ctxIso (pre.comp (u.comp mid)) θ post) h₁ k₂ ≪≫
      rebrConj M' C (ctxIso pre η (mid.comp (v'.comp post))) k₂' h₂ := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.assoc, rebr_hom_trans_assoc]
  rw [← rebr_hom_trans_assoc A (exW0 pre u mid v post) (exS1' pre u mid v post) (h₁.trans (braids_exW0_S1' pre u mid v post).symm) (braids_exW0_S1' pre u mid v post),
    ← rebr_hom_trans (exT2' pre u' mid v' post) (exWn pre u' mid v' post) C (braids_exT2'_Wn pre u' mid v' post) ((braids_exT2'_Wn pre u' mid v' post).symm.trans h₂)]
  rw [cancel_epi]
  simp only [← Category.assoc]
  rw [cancel_mono]
  simp only [Category.assoc]
  erw [rebr_eq_cell (exCell_T1_S2 pre u' mid v post) _, rebr_eq_cell (exCell_W0_S1' pre u mid v post) _,
    rebr_eq_cell (exCell_M_S2' pre u mid v' post) _, rebr_eq_cell (exCell_T2'_Wn pre u' mid v' post) _]
  simp only [exCell_T1_S2, exCell_W0_S1', exCell_M_S2', exCell_T2'_Wn, Cell.eval, ctxIso]
  dsimp only [Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso, Word.eval]
  calc _ = pre.eval ◁ ((α_ u.eval mid.eval (v.eval ≫ post.eval)).inv ≫ ((η.hom ▷ mid.eval) ▷ (v.eval ≫ post.eval)) ≫
          ((u'.eval ≫ mid.eval) ◁ (θ.hom ▷ post.eval))) ≫ (α_ pre.eval (u'.eval ≫ mid.eval) (v'.eval ≫ post.eval)).inv := by
        bicategory
    _ = pre.eval ◁ ((α_ u.eval mid.eval (v.eval ≫ post.eval)).inv ≫ ((u.eval ≫ mid.eval) ◁ (θ.hom ▷ post.eval)) ≫
          ((η.hom ▷ mid.eval) ▷ (v'.eval ≫ post.eval))) ≫ (α_ pre.eval (u'.eval ≫ mid.eval) (v'.eval ≫ post.eval)).inv := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

end Exchange

section AssocVariants

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] {s t : Obj B} {a b c : Word s t} {w₁ w₂ : Word s t}

theorem rebrConj_trans_self_symm_assoc (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids)
    (h₁' : b.braids = w₂.braids) (h₂' : w₁.braids = c.braids) {Z : s.eval ⟶ t.eval} (R : c.eval ≅ Z) :
    rebrConj a b η h₁ h₂ ≪≫ (rebrConj b c η.symm h₁' h₂' ≪≫ R) = rebr a c (h₁.trans h₂') ≪≫ R := by
  rw [← Iso.trans_assoc, rebrConj_trans_self_symm]

theorem rebrConj_trans_symm_self_assoc (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₂.braids) (h₂ : w₁.braids = b.braids)
    (h₁' : b.braids = w₁.braids) (h₂' : w₂.braids = c.braids) {Z : s.eval ⟶ t.eval} (R : c.eval ≅ Z) :
    rebrConj a b η.symm h₁ h₂ ≪≫ (rebrConj b c η h₁' h₂' ≪≫ R) = rebr a c (h₁.trans h₂') ≪≫ R := by
  rw [← Iso.trans_assoc, rebrConj_trans_symm_self]

/-- An atom in a context followed by its inverse in the same context cancels (to a `rebr`), with a continuation. -/
theorem rebrConj_ctx_trans_self_symm_assoc {a' m n b' : Obj B} (pre : Word a' m) {ws wt : Word m n} (η : ws.eval ≅ wt.eval)
    (post : Word n b') {x y z : Word a' b'} (h₁ : x.braids = (pre.comp (ws.comp post)).braids)
    (h₂ : (pre.comp (wt.comp post)).braids = y.braids) (h₁' : y.braids = (pre.comp (wt.comp post)).braids)
    (h₂' : (pre.comp (ws.comp post)).braids = z.braids) {Z : a'.eval ⟶ b'.eval} (R : z.eval ≅ Z) :
    rebrConj x y (ctxIso pre η post) h₁ h₂ ≪≫ (rebrConj y z (ctxIso pre η.symm post) h₁' h₂' ≪≫ R) =
      rebr x z (h₁.trans h₂') ≪≫ R := by
  rw [← ctxIso_symm, ← Iso.trans_assoc, rebrConj_trans_self_symm]

theorem rebrConj_ctx_trans_symm_self_assoc {a' m n b' : Obj B} (pre : Word a' m) {ws wt : Word m n} (η : ws.eval ≅ wt.eval)
    (post : Word n b') {x y z : Word a' b'} (h₁ : x.braids = (pre.comp (wt.comp post)).braids)
    (h₂ : (pre.comp (ws.comp post)).braids = y.braids) (h₁' : y.braids = (pre.comp (ws.comp post)).braids)
    (h₂' : (pre.comp (wt.comp post)).braids = z.braids) {Z : a'.eval ⟶ b'.eval} (R : z.eval ≅ Z) :
    rebrConj x y (ctxIso pre η.symm post) h₁ h₂ ≪≫ (rebrConj y z (ctxIso pre η post) h₁' h₂' ≪≫ R) =
      rebr x z (h₁.trans h₂') ≪≫ R := by
  rw [← ctxIso_symm, ← Iso.trans_assoc, rebrConj_trans_symm_self]

end AssocVariants

section YbNuWords

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} (X Y Z : Obj B)

theorem braids_ybnu_src : (((Word.assocInv X Y Z).comp ((wS₁Tgt X Y Z).comp ((Word.id (Z.tensor (X.tensor Y))).comp ((Word.whiskerL Z ((Word.braid X Y).comp (Word.braid Y X))).comp (Word.id (Z.tensor (X.tensor Y)))))))).braids = ((((Word.assocInv X Y Z).comp ((wS₁Tgt X Y Z).comp (Word.id (Z.tensor (X.tensor Y))))).comp ((Word.whiskerL Z ((Word.braid X Y).comp (Word.braid Y X))).comp (Word.id (Z.tensor (X.tensor Y)))))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_ybnu_tgt : ((((Word.assocInv X Y Z).comp ((wS₁Tgt X Y Z).comp (Word.id (Z.tensor (X.tensor Y))))).comp ((Word.whiskerL Z (Word.id (X.tensor Y))).comp (Word.id (Z.tensor (X.tensor Y)))))).braids = (((Word.assocInv X Y Z).comp ((Word.whiskerR (Word.id (X.tensor Y)) Z).comp ((Word.id ((X.tensor Y).tensor Z)).comp ((wS₁Tgt X Y Z).comp (Word.id (Z.tensor (X.tensor Y)))))))).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]

end YbNuWords

section YbNu

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B] (X Y Z : Obj B)

/-- **Yang–Baxter against the syllepsis** (`hsCP_ybnu`): the chain `S₁(X,Y,Z)⁻¹ · YB'(X,Y,Z)⁻¹ · S₁(Y,X,Z) · S₁(Y,X,Z)⁻¹ ·
YB'(Y,X,Z)⁻¹ · S₁(X,Y,Z) · (ν_{X,Y} ⊗ U_Z)` on the word `a• ⊙ b_{X⊗Y,Z} ⊙ (Z ⊗ (b_{X,Y} ⊙ b_{Y,X}))`-ish, with free
stations, is `U_Z ⊗ ν_{X,Y}` after `a• ⊙ S₁-target`: the middle pair cancels, the two `YB'⁻¹` and `ν ⊗ U` are
`nu_braidNat_rebrConj`, and `S₁(X,Y,Z)` passes `ν` by `rebrConj_exchange` twice and cancels with its inverse. -/
theorem ybnu_rebrConj {A M₁ M₂ M₃ M₄ M₅ M₆ C : Word (X.tensor (Y.tensor Z)) (Z.tensor (X.tensor Y))}
    (h₁ : A.braids = ((Word.assocInv X Y Z).comp ((wS₁Tgt X Y Z).comp ((Word.id (Z.tensor (X.tensor Y))).comp ((Word.whiskerL Z ((Word.braid X Y).comp (Word.braid Y X))).comp (Word.id (Z.tensor (X.tensor Y))))))).braids) (k1 : ((Word.assocInv X Y Z).comp ((Word.braid (X.tensor Y) Z).comp ((Word.id (Z.tensor (X.tensor Y))).comp ((Word.whiskerL Z ((Word.braid X Y).comp (Word.braid Y X))).comp (Word.id (Z.tensor (X.tensor Y))))))).braids = M₁.braids) (k1' : M₁.braids = ((Word.assocInv X Y Z).comp (((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y))).comp ((Word.whiskerL Z (Word.braid Y X)).comp (Word.id (Z.tensor (X.tensor Y)))))).braids) (k2 : ((Word.assocInv X Y Z).comp (((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z)).comp ((Word.whiskerL Z (Word.braid Y X)).comp (Word.id (Z.tensor (X.tensor Y)))))).braids = M₂.braids) (k2' : M₂.braids = (((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z)).comp ((Word.braid (Y.tensor X) Z).comp ((Word.whiskerL Z (Word.braid Y X)).comp (Word.id (Z.tensor (X.tensor Y)))))).braids) (k3 : (((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z)).comp ((wS₁Tgt Y X Z).comp ((Word.whiskerL Z (Word.braid Y X)).comp (Word.id (Z.tensor (X.tensor Y)))))).braids = M₃.braids) (k3' : M₃.braids = (((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z)).comp ((wS₁Tgt Y X Z).comp ((Word.whiskerL Z (Word.braid Y X)).comp (Word.id (Z.tensor (X.tensor Y)))))).braids) (k4 : (((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z)).comp ((Word.braid (Y.tensor X) Z).comp ((Word.whiskerL Z (Word.braid Y X)).comp (Word.id (Z.tensor (X.tensor Y)))))).braids = M₄.braids) (k4' : M₄.braids = (((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z)).comp (((Word.braid (Y.tensor X) Z).comp (Word.whiskerL Z (Word.braid Y X))).comp (Word.id (Z.tensor (X.tensor Y))))).braids) (k5 : (((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z)).comp (((Word.whiskerR (Word.braid Y X) Z).comp (Word.braid (X.tensor Y) Z)).comp (Word.id (Z.tensor (X.tensor Y))))).braids = M₅.braids) (k5' : M₅.braids = (((Word.assocInv X Y Z).comp ((Word.whiskerR ((Word.braid X Y).comp (Word.braid Y X)) Z).comp (Word.id ((X.tensor Y).tensor Z)))).comp ((Word.braid (X.tensor Y) Z).comp (Word.id (Z.tensor (X.tensor Y))))).braids) (k6 : (((Word.assocInv X Y Z).comp ((Word.whiskerR ((Word.braid X Y).comp (Word.braid Y X)) Z).comp (Word.id ((X.tensor Y).tensor Z)))).comp ((wS₁Tgt X Y Z).comp (Word.id (Z.tensor (X.tensor Y))))).braids = M₆.braids) (k6' : M₆.braids = ((Word.assocInv X Y Z).comp ((Word.whiskerR ((Word.braid X Y).comp (Word.braid Y X)) Z).comp ((Word.id ((X.tensor Y).tensor Z)).comp ((wS₁Tgt X Y Z).comp (Word.id (Z.tensor (X.tensor Y))))))).braids) (h₂ : ((Word.assocInv X Y Z).comp ((Word.whiskerR (Word.id (X.tensor Y)) Z).comp ((Word.id ((X.tensor Y).tensor Z)).comp ((wS₁Tgt X Y Z).comp (Word.id (Z.tensor (X.tensor Y))))))).braids = C.braids) :
    rebrConj A M₁ (ctxIso (Word.assocInv X Y Z) (hexSVar₁W X Y Z).symm ((Word.id (Z.tensor (X.tensor Y))).comp ((Word.whiskerL Z ((Word.braid X Y).comp (Word.braid Y X))).comp (Word.id (Z.tensor (X.tensor Y)))))) h₁ k1 ≪≫
      rebrConj M₁ M₂ (ctxIso (Word.assocInv X Y Z) (ybW' X Y Z).symm ((Word.whiskerL Z (Word.braid Y X)).comp (Word.id (Z.tensor (X.tensor Y))))) k1' k2 ≪≫
      rebrConj M₂ M₃ (ctxIso ((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z)) (hexSVar₁W Y X Z) ((Word.whiskerL Z (Word.braid Y X)).comp (Word.id (Z.tensor (X.tensor Y))))) k2' k3 ≪≫
      rebrConj M₃ M₄ (ctxIso ((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z)) (hexSVar₁W Y X Z).symm ((Word.whiskerL Z (Word.braid Y X)).comp (Word.id (Z.tensor (X.tensor Y))))) k3' k4 ≪≫
      rebrConj M₄ M₅ (ctxIso ((Word.assocInv X Y Z).comp (Word.whiskerR (Word.braid X Y) Z)) (ybW' Y X Z).symm (Word.id (Z.tensor (X.tensor Y)))) k4' k5 ≪≫
      rebrConj M₅ M₆ (ctxIso ((Word.assocInv X Y Z).comp ((Word.whiskerR ((Word.braid X Y).comp (Word.braid Y X)) Z).comp (Word.id ((X.tensor Y).tensor Z)))) (hexSVar₁W X Y Z) (Word.id (Z.tensor (X.tensor Y)))) k5' k6 ≪≫
      rebrConj M₆ C (ctxIso (Word.assocInv X Y Z) (trW (nuW X Y) Z) ((Word.id ((X.tensor Y).tensor Z)).comp ((wS₁Tgt X Y Z).comp (Word.id (Z.tensor (X.tensor Y)))))) k6' h₂ =
    rebrConj A C (ctxIso ((Word.assocInv X Y Z).comp ((wS₁Tgt X Y Z).comp (Word.id (Z.tensor (X.tensor Y))))) (tlW Z (nuW X Y)) (Word.id (Z.tensor (X.tensor Y)))) (h₁.trans (braids_ybnu_src X Y Z))
      ((braids_ybnu_tgt X Y Z).trans h₂) := by
  rw [rebrConj_ctx_trans_self_symm_assoc, rebr_trans_rebrConj_assoc]
  rw [← rebrConj_exchange (Word.assocInv X Y Z) (trW (nuW X Y) Z) (Word.id ((X.tensor Y).tensor Z)) (hexSVar₁W X Y Z) (Word.id (Z.tensor (X.tensor Y)))]
  rw [rebrConj_ctx (trW (nuW X Y) Z) (Word.assocInv X Y Z) (Word.assocInv X Y Z) ((Word.id ((X.tensor Y).tensor Z)).comp ((Word.braid (X.tensor Y) Z).comp (Word.id (Z.tensor (X.tensor Y))))) ((Word.braid (X.tensor Y) Z).comp (Word.id (Z.tensor (X.tensor Y))))
    (by simp only [Word.braids, Word.braidsAux]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil])]
  rw [nu_braidNat_rebrConj_assoc X Y Z (Word.assocInv X Y Z) (Word.id (Z.tensor (X.tensor Y)))]
  rw [rebrConj_ctx (tlW Z (nuW X Y)) ((Word.assocInv X Y Z).comp (Word.braid (X.tensor Y) Z)) ((Word.assocInv X Y Z).comp ((Word.braid (X.tensor Y) Z).comp (Word.id (Z.tensor (X.tensor Y))))) (Word.id (Z.tensor (X.tensor Y))) (Word.id (Z.tensor (X.tensor Y))) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux]),
    rebrConj_ctx (hexSVar₁W X Y Z) ((Word.assocInv X Y Z).comp ((Word.whiskerR (Word.id (X.tensor Y)) Z).comp (Word.id ((X.tensor Y).tensor Z)))) (Word.assocInv X Y Z) (Word.id (Z.tensor (X.tensor Y))) ((Word.id (Z.tensor (X.tensor Y))).comp ((Word.whiskerL Z (Word.id (X.tensor Y))).comp (Word.id (Z.tensor (X.tensor Y))))) (by simp only [Word.braids, Word.braidsAux, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, List.append_nil])]
  rw [← rebrConj_exchange (Word.assocInv X Y Z) (hexSVar₁W X Y Z) (Word.id (Z.tensor (X.tensor Y))) (tlW Z (nuW X Y)) (Word.id (Z.tensor (X.tensor Y)))]
  rw [rebrConj_ctx_trans_symm_self_assoc, rebr_trans_rebrConj]

end YbNu


section CtxTrans

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- An atom chain in a context is the chain of the atoms in the context. -/
theorem ctxIso_trans {a m n b : Obj B} (pre : Word a m) {w₁ w₂ w₃ : Word m n} (η : w₁.eval ≅ w₂.eval) (θ : w₂.eval ≅ w₃.eval)
    (post : Word n b) : ctxIso pre (η ≪≫ θ) post = ctxIso pre η post ≪≫ ctxIso pre θ post :=
  Iso.ext (by
    change pre.eval ◁ ((η.hom ≫ θ.hom) ▷ post.eval) = pre.eval ◁ (η.hom ▷ post.eval) ≫ pre.eval ◁ (θ.hom ▷ post.eval)
    rw [comp_whiskerRight, whiskerLeft_comp])

end CtxTrans

section HexR3Words

variable {B : Type u} {a b : Obj B} (X Y Z W : Obj B) (pre : Word a (((X.tensor Y).tensor Z).tensor W))
  (post : Word (Y.tensor (Z.tensor (W.tensor X))) b)

theorem braids_hr3_s1 : ((pre.comp (sPreL X Y Z W)).comp (((wHexRSrc X Y (Z.tensor W))).comp ((sD X Y Z W).comp post))).braids = (pre.comp ((wP X Y Z W).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_hr3_s1' : ((pre.comp (sA₀ X Y Z W)).comp (((wHexRSrc X (Y.tensor Z) W)).comp ((sA₃ X Y Z W).comp post))).braids = (pre.comp ((wP X Y Z W).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_hr3_s2 : ((pre.comp (sPre₆ X Y Z W)).comp ((Word.whiskerL Y (wHexRSrc X Z W)).comp ((Word.id (Y.tensor (Z.tensor (W.tensor X)))).comp post))).braids = (pre.comp ((wQ X Y Z W).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end HexR3Words

section HexR3

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] {a b : Obj B} (X Y Z W : Obj B)
  (pre : Word a (((X.tensor Y).tensor Z).tensor W)) (post : Word (Y.tensor (Z.tensor (W.tensor X))) b)

/-- **Hexagon coherence for `R`, pair form** (`hsCP_hexR3`): `R_{X,Y,Z⊗W}` then `Y ⊗ R_{X,Z,W}` equals `R_{X,Y⊗Z,W}` then
`R_{X,Y,Z} ⊗ W`, in the contexts of axiom (1,3) (`shuffle_rebrConj`) conjugated by `pre ⊙ _ ⊙ post`, stations free. -/
theorem hexR3_rebrConj {A M N C : Word a b} (h₁ : A.braids = ((pre.comp (sPreL X Y Z W)).comp (((wHexRSrc X Y (Z.tensor W))).comp ((sD X Y Z W).comp post))).braids) (k₁ : ((pre.comp (sPreL X Y Z W)).comp (((wHexRTgt X Y (Z.tensor W))).comp ((sD X Y Z W).comp post))).braids = M.braids)
    (k₁' : M.braids = ((pre.comp (sPre₆ X Y Z W)).comp ((Word.whiskerL Y (wHexRSrc X Z W)).comp ((Word.id (Y.tensor (Z.tensor (W.tensor X)))).comp post))).braids) (h₂ : ((pre.comp (sPre₆ X Y Z W)).comp ((Word.whiskerL Y (wHexRTgt X Z W)).comp ((Word.id (Y.tensor (Z.tensor (W.tensor X)))).comp post))).braids = C.braids)
    (h₁' : A.braids = ((pre.comp (sA₀ X Y Z W)).comp (((wHexRSrc X (Y.tensor Z) W)).comp ((sA₃ X Y Z W).comp post))).braids) (l₁ : ((pre.comp (sA₀ X Y Z W)).comp (((wHexRTgt X (Y.tensor Z) W)).comp ((sA₃ X Y Z W).comp post))).braids = N.braids)
    (l₁' : N.braids = ((pre.comp (Word.id (((X.tensor Y).tensor Z).tensor W))).comp ((Word.whiskerR (wHexRSrc X Y Z) W).comp ((sP₄ X Y Z W).comp post))).braids) (h₂' : ((pre.comp (Word.id (((X.tensor Y).tensor Z).tensor W))).comp ((Word.whiskerR (wHexRTgt X Y Z) W).comp ((sP₄ X Y Z W).comp post))).braids = C.braids) :
    rebrConj A M (ctxIso (pre.comp (sPreL X Y Z W)) (hexW X Y (Z.tensor W)) ((sD X Y Z W).comp post)) h₁ k₁ ≪≫
      rebrConj M C (ctxIso (pre.comp (sPre₆ X Y Z W)) (tlW Y (hexW X Z W)) ((Word.id (Y.tensor (Z.tensor (W.tensor X)))).comp post)) k₁' h₂ =
    rebrConj A N (ctxIso (pre.comp (sA₀ X Y Z W)) (hexW X (Y.tensor Z) W) ((sA₃ X Y Z W).comp post)) h₁' l₁ ≪≫
      rebrConj N C (ctxIso (pre.comp (Word.id (((X.tensor Y).tensor Z).tensor W))) (trW (hexW X Y Z) W) ((sP₄ X Y Z W).comp post)) l₁' h₂' := by
  have hB := congrArg (fun t => ctxIso pre t post) (shuffle_rebrConj X Y Z W)
  rw [ctxIso_trans, ctxIso_trans, ctxIso_rebrConj, ctxIso_rebrConj, ctxIso_rebrConj, ctxIso_rebrConj, rebrConj_ctx_nest,
    rebrConj_ctx_nest, rebrConj_ctx_nest, rebrConj_ctx_nest] at hB
  have key := congrArg Iso.hom hB
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc] at key
  rw [← ctxIso_inv] at key
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]
  rw [← rebr_hom_trans_assoc A (pre.comp ((wP X Y Z W).comp post)) ((pre.comp (sPreL X Y Z W)).comp (((wHexRSrc X Y (Z.tensor W))).comp ((sD X Y Z W).comp post))) (h₁.trans (braids_hr3_s1 X Y Z W pre post)) (braids_hr3_s1 X Y Z W pre post).symm,
    ← rebr_hom_trans_assoc A (pre.comp ((wP X Y Z W).comp post)) ((pre.comp (sA₀ X Y Z W)).comp (((wHexRSrc X (Y.tensor Z) W)).comp ((sA₃ X Y Z W).comp post))) (h₁.trans (braids_hr3_s1 X Y Z W pre post)) (braids_hr3_s1' X Y Z W pre post).symm]
  rw [cancel_epi]
  rw [← cancel_mono ((rebr C ((pre.comp (sPre₆ X Y Z W)).comp ((Word.whiskerL Y (wHexRTgt X Z W)).comp ((Word.id (Y.tensor (Z.tensor (W.tensor X)))).comp post))) h₂.symm).hom ≫
    (ctxIso (pre.comp (sPre₆ X Y Z W)) (tlW Y (hexW X Z W)).symm ((Word.id (Y.tensor (Z.tensor (W.tensor X)))).comp post)).hom ≫
    (rebr ((pre.comp (sPre₆ X Y Z W)).comp ((Word.whiskerL Y (wHexRSrc X Z W)).comp ((Word.id (Y.tensor (Z.tensor (W.tensor X)))).comp post))) (pre.comp ((wQ X Y Z W).comp post)) (braids_hr3_s2 X Y Z W pre post)).hom)]
  simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_self, Category.id_comp]
  rw [← ctxIso_inv, Iso.hom_inv_id_assoc, rebr_hom_trans]
  exact key

end HexR3

section HexR3Pair

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B] (X Y Z W : Obj B)

/-- Bookkeeping words of the hexR3 critical pair (the generated contexts of `hsCP_hexR3L/R`, read off `Ctx.pre`/`Ctx.post`). -/
abbrev hr3pL1 : Word ((Y.tensor (Z.tensor W)).tensor X) (Y.tensor (Z.tensor (W.tensor X))) :=
  (Word.assoc Y (Z.tensor W) X).comp (Word.whiskerL Y (Word.assoc Z W X))
abbrev hr3qL2 : Word (X.tensor (Y.tensor (Z.tensor W))) (Y.tensor (X.tensor (Z.tensor W))) :=
  (Word.assocInv X Y (Z.tensor W)).comp ((Word.whiskerR (Word.braid X Y) (Z.tensor W)).comp (Word.assoc Y X (Z.tensor W)))
abbrev hr3pL2 : Word (Y.tensor ((Z.tensor W).tensor X)) (Y.tensor (Z.tensor (W.tensor X))) := Word.whiskerL Y (Word.assoc Z W X)
abbrev hr3qR1 : Word (X.tensor (Y.tensor (Z.tensor W))) (X.tensor ((Y.tensor Z).tensor W)) := Word.whiskerL X (Word.assocInv Y Z W)
abbrev hr3pR1 : Word (((Y.tensor Z).tensor W).tensor X) (Y.tensor (Z.tensor (W.tensor X))) :=
  (Word.assoc (Y.tensor Z) W X).comp (Word.assoc Y Z (W.tensor X))
abbrev hr3qR2 : Word (X.tensor (Y.tensor (Z.tensor W))) ((X.tensor (Y.tensor Z)).tensor W) :=
  (Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W)
abbrev hr3pR2 : Word (((Y.tensor Z).tensor X).tensor W) (Y.tensor (Z.tensor (W.tensor X))) :=
  ((Word.assoc (Y.tensor Z) X W).comp (Word.assoc Y Z (X.tensor W))).comp
    ((Word.assocInv Y Z (X.tensor W)).comp ((Word.whiskerL (Y.tensor Z) (Word.braid X W)).comp (Word.assoc Y Z (W.tensor X))))

variable {a b : Obj B} (pre : Word a (X.tensor (Y.tensor (Z.tensor W)))) (post : Word (Y.tensor (Z.tensor (W.tensor X))) b)

/-- Stations of the hexR3 pair: sources and targets of its four framed cells, in a free outer context `pre`/`post`. -/
abbrev hr3sL1 : Word a b := pre.comp ((Word.braid X (Y.tensor (Z.tensor W))).comp ((hr3pL1 X Y Z W).comp post))
abbrev hr3tL1 : Word a b := pre.comp ((wR₁Tgt X Y (Z.tensor W)).comp ((hr3pL1 X Y Z W).comp post))
abbrev hr3sL2 : Word a b :=
  (pre.comp (hr3qL2 X Y Z W)).comp ((Word.whiskerL Y (Word.braid X (Z.tensor W))).comp ((hr3pL2 X Y Z W).comp post))
abbrev hr3tL2 : Word a b := (pre.comp (hr3qL2 X Y Z W)).comp ((Word.whiskerL Y (wR₁Tgt X Z W)).comp ((hr3pL2 X Y Z W).comp post))
abbrev hr3sR1 : Word a b :=
  (pre.comp (hr3qR1 X Y Z W)).comp ((Word.braid X ((Y.tensor Z).tensor W)).comp ((hr3pR1 X Y Z W).comp post))
abbrev hr3tR1 : Word a b := (pre.comp (hr3qR1 X Y Z W)).comp ((wR₁Tgt X (Y.tensor Z) W).comp ((hr3pR1 X Y Z W).comp post))
abbrev hr3sR2 : Word a b :=
  (pre.comp (hr3qR2 X Y Z W)).comp ((Word.whiskerR (Word.braid X (Y.tensor Z)) W).comp ((hr3pR2 X Y Z W).comp post))
abbrev hr3tR2 : Word a b := (pre.comp (hr3qR2 X Y Z W)).comp ((Word.whiskerR (wR₁Tgt X Y Z) W).comp ((hr3pR2 X Y Z W).comp post))

/-- The hexR3 critical pair in `rebrConj` form, with free stations and plain proof binders (applied by `exact`): the two
framed hexagons `R₁(X,Y,Z⊗W) · (Y ⊗ R₁(X,Z,W))` equal `R₁(X,Y⊗Z,W) · (R₁(X,Y,Z) ⊗ W)` in their generated contexts. Proof: each
framed cell is unframed by `hexRVar₁W_rebrConj` (through `tlW_ctx_eq`/`trW_ctx_eq` under the whiskers), the contexts are
aligned by `rebrConj_ctx`, and the result is `hexR3_rebrConj`, the (1,3) shuffle axiom in a context. -/
theorem hexR3_pair {A M N C : Word a b}
    (h₁ : A.braids = (hr3sL1 X Y Z W pre post).braids) (k₁ : (hr3tL1 X Y Z W pre post).braids = M.braids)
    (k₁' : M.braids = (hr3sL2 X Y Z W pre post).braids) (h₂ : (hr3tL2 X Y Z W pre post).braids = C.braids)
    (h₁' : A.braids = (hr3sR1 X Y Z W pre post).braids) (l₁ : (hr3tR1 X Y Z W pre post).braids = N.braids)
    (l₁' : N.braids = (hr3sR2 X Y Z W pre post).braids) (h₂' : (hr3tR2 X Y Z W pre post).braids = C.braids) :
    rebrConj A M (ctxIso pre (hexRVar₁W X Y (Z.tensor W)) ((hr3pL1 X Y Z W).comp post)) h₁ k₁ ≪≫
      rebrConj M C (ctxIso (pre.comp (hr3qL2 X Y Z W)) (tlW Y (hexRVar₁W X Z W)) ((hr3pL2 X Y Z W).comp post)) k₁' h₂ =
    rebrConj A N (ctxIso (pre.comp (hr3qR1 X Y Z W)) (hexRVar₁W X (Y.tensor Z) W) ((hr3pR1 X Y Z W).comp post)) h₁' l₁ ≪≫
      rebrConj N C (ctxIso (pre.comp (hr3qR2 X Y Z W)) (trW (hexRVar₁W X Y Z) W) ((hr3pR2 X Y Z W).comp post)) l₁' h₂' := by
  rw [hexRVar₁W_rebrConj X Y (Z.tensor W), ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [hexRVar₁W_rebrConj X Z W, rebrConj_tlW, ctxIso_rebrConj, rebrConj_conj, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj,
    rebrConj_ctx_nest]
  rw [hexRVar₁W_rebrConj X (Y.tensor Z) W, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [hexRVar₁W_rebrConj X Y Z, rebrConj_trW, ctxIso_rebrConj, rebrConj_conj, trW_ctx_eq, ctxIso_rebrConj, rebrConj_conj,
    rebrConj_ctx_nest]
  rw [rebrConj_ctx (hexW X Y (Z.tensor W)) (pre.comp (Word.assocInv X Y (Z.tensor W)))
      ((pre.comp ((Word.assocInv X Y (Z.tensor W)).comp (Word.assocInv (X.tensor Y) Z W))).comp (sPreL X Y Z W))
      ((Word.assocInv Y (Z.tensor W) X).comp ((hr3pL1 X Y Z W).comp post)) ((sD X Y Z W).comp post)
      (by simp only [Word.braids, Word.braidsAux, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]),
    rebrConj_ctx (tlW Y (hexW X Z W)) ((pre.comp (hr3qL2 X Y Z W)).comp (Word.whiskerL Y (Word.assocInv X Z W)))
      ((pre.comp ((Word.assocInv X Y (Z.tensor W)).comp (Word.assocInv (X.tensor Y) Z W))).comp (sPre₆ X Y Z W))
      ((Word.whiskerL Y (Word.assocInv Z W X)).comp ((hr3pL2 X Y Z W).comp post))
      ((Word.id (Y.tensor (Z.tensor (W.tensor X)))).comp post)
      (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, List.nil_append]),
    rebrConj_ctx (hexW X (Y.tensor Z) W) ((pre.comp (hr3qR1 X Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))
      ((pre.comp ((Word.assocInv X Y (Z.tensor W)).comp (Word.assocInv (X.tensor Y) Z W))).comp (sA₀ X Y Z W))
      ((Word.assocInv (Y.tensor Z) W X).comp ((hr3pR1 X Y Z W).comp post)) ((sA₃ X Y Z W).comp post)
      (by simp only [Word.braids, Word.braidsAux, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]),
    rebrConj_ctx (trW (hexW X Y Z) W) ((pre.comp (hr3qR2 X Y Z W)).comp (Word.whiskerR (Word.assocInv X Y Z) W))
      ((pre.comp ((Word.assocInv X Y (Z.tensor W)).comp (Word.assocInv (X.tensor Y) Z W))).comp
        (Word.id (((X.tensor Y).tensor Z).tensor W)))
      ((Word.whiskerR (Word.assocInv Y Z X) W).comp ((hr3pR2 X Y Z W).comp post)) ((sP₄ X Y Z W).comp post)
      (by simp only [Word.braids, Word.braidsAux, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil])]
  exact hexR3_rebrConj X Y Z W (pre.comp ((Word.assocInv X Y (Z.tensor W)).comp (Word.assocInv (X.tensor Y) Z W))) post
    _ _ _ _ _ _ _ _

end HexR3Pair

end BraidedMonoidalBicategory
end Cattrace
