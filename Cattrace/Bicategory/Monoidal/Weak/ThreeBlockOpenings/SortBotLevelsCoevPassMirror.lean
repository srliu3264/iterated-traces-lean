import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPeelMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevExtractEqMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPass

/-!
# MIRROR — `pextMirror` with a free source, and its splitting at a composite prefix (G1, step (E), the pass calculus)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevPass` (febc44a0), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; `pext` with a free source, split at a composite prefix (the pass calculus)).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). `pextMirror Φ C` (`SortBotLevelsCoevPext`) passes the front
`(L•_Z ⊗ U_W) ⊙ ((C ⊗ U_Z) ⊗ U_W)` through a prefix `Φ : I ⟶ Z ⊗ W`; its four cells make sense for any source `X`, and the letter bricks of
step (E) need them letter by letter, so: `frontMerge C Z W` reads the two front letters at the block `Z ⊗ W` (`runitInvTensor`, `k16Gen`),
`passCore C h` passes `L•` and the block through any 1-cell `h` (`L•`-naturality, `blockInterchange`), and `passFront C g` is their
composite — `pextMirror Φ C` when the source is the unit (`pext_hom_eq_passFront`, the cells `k16Gen` and `L•`-nat exchanged). `passCore_comp` and
`passFront_comp` split the pass at a composite `h ⊙ g` into the passes at `g` (under `h`) and at `h`, with the tensorator
`tensorLeftComp (A ⊗ A') h g` closing (`runitInvNat_comp_hom`, `blockInterchange_comp_left_inv`; the tensorators `tensorLeftComp I h g` cancel).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Defs

variable {A A' : B} (C : unitObj B ⟶ A' ⊗ A)

/-- Mirror of `frontMerge` (`SortBotLevelsCoevPass`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The two front letters `L•_Z ⊗ U_W`, `(C ⊗ U_Z) ⊗ U_W` read at the block `Z ⊗ W`:
`(L•_Z ⊗ U_W) ⊙ ((C ⊗ U_Z) ⊗ U_W) ≅ L•_{Z⊗W} ⊙ (C ⊗ U_{Z⊗W}) ⊙ a_{A⊗A',Z,W}` (Stay's `λ` for `L•`, `runitInvTensor Z W`, and `a` past
`C ⊗ U`, `k16Gen C Z W`). -/
def frontMergeMirror (Z W : B) :
    (𝟙 W ⊗ₘ runitInv Z) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C)) ≅
      runitInv (W ⊗ Z) ≫ (𝟙 (W ⊗ Z) ⊗ₘ C) ≫ assoc W Z (A' ⊗ A) :=
  whiskerRightIso (runitInvTensor W Z) (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C)) ≪⊗≫
    whiskerLeftIso (runitInv (W ⊗ Z)) (k16Gen W Z C) ≪⊗≫
    Iso.refl _

/-- Mirror of `passCore` (`SortBotLevelsCoevPass`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `L•` and the block `C ⊗ U` passed through a 1-cell `h`: `h ⊙ L•_X ⊙ (C ⊗ U_X) ≅ L•_{X₀} ⊙ (C ⊗ U_{X₀}) ⊙ (U_{A⊗A'} ⊗ h)` (the naturality of
`L•` at `h`, the interchange of `C` with `h`). -/
def passCoreMirror {X₀ X : B} (h : X₀ ⟶ X) :
    h ≫ runitInv X ≫ (𝟙 X ⊗ₘ C) ≅
      runitInv X₀ ≫ (𝟙 X₀ ⊗ₘ C) ≫ (h ⊗ₘ 𝟙 (A' ⊗ A)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (runitInvNaturalityWeak h) (𝟙 X ⊗ₘ C) ≪⊗≫
    whiskerLeftIso (runitInv X₀) (blockInterchange h C).symm ≪⊗≫
    Iso.refl _

/-- Mirror of `passFront` (`SortBotLevelsCoevPass`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pextMirror` with a free source: the front `(L•_Z ⊗ U_W) ⊙ ((C ⊗ U_Z) ⊗ U_W)` passed through `g : X ⟶ Z ⊗ W`, as `frontMergeMirror` under `g` and
`passCoreMirror C g` before `a`. -/
def passFrontMirror {X Z W : B} (g : X ⟶ W ⊗ Z) :
    g ≫ (𝟙 W ⊗ₘ runitInv Z) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C)) ≅
      runitInv X ≫ (𝟙 X ⊗ₘ C) ≫ (g ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W Z (A' ⊗ A) :=
  whiskerLeftIso g (frontMergeMirror C Z W) ≪⊗≫
    whiskerRightIso (passCoreMirror C g) (assoc W Z (A' ⊗ A)) ≪⊗≫
    Iso.refl _

theorem frontMergeMirror_hom (Z W : B) :
    (frontMergeMirror C Z W).hom =
      (runitInvTensor W Z).hom ▷ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C)) ≫ (α_ _ _ _).hom ≫ runitInv (W ⊗ Z) ◁ (k16Gen W Z C).hom := by
  simp only [frontMergeMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id]
  bicategory

theorem passCoreMirror_hom {X₀ X : B} (h : X₀ ⟶ X) :
    (passCoreMirror C h).hom =
      (α_ _ _ _).inv ≫ (runitInvNaturalityWeak h).hom ▷ (𝟙 X ⊗ₘ C) ≫ (α_ _ _ _).hom ≫ runitInv X₀ ◁ (blockInterchange h C).inv := by
  simp only [passCoreMirror, bicategoricalIsoComp, Iso.symm_hom, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory

theorem passFrontMirror_hom {X Z W : B} (g : X ⟶ W ⊗ Z) :
    (passFrontMirror C g).hom =
      g ◁ (frontMergeMirror C Z W).hom ≫ g ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (passCoreMirror C g).hom ▷ assoc W Z (A' ⊗ A) ≫ (α_ _ _ _).hom ≫ runitInv X ◁ (α_ _ _ _).hom := by
  simp only [passFrontMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id]
  bicategory

/-- Mirror of `pext_hom_eq_passFront` (`SortBotLevelsCoevPass`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pextMirror Φ C` is `passFrontMirror C Φ`: the same four cells, `k16Gen` and the naturality of `L•` exchanged (disjoint factors). -/
theorem pext_hom_eq_passFront_mirror {Z W : B} (Φ : unitObj B ⟶ W ⊗ Z) :
    (pextMirror Φ C).hom =
      (passFrontMirror C Φ).hom := by
  rw [pextMirror_hom, passFrontMirror_hom, frontMergeMirror_hom, passCoreMirror_hom]
  calc _ = 𝟙 _ ⊗≫
        Φ ◁ ((runitInvTensor W Z).hom ▷ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ⊗≫
        ((runitInvNaturalityWeak Φ).hom ▷ (assoc W Z (unitObj B) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ≫ (runitInv (unitObj B) ≫ (Φ ⊗ₘ 𝟙 (unitObj B))) ◁ (k16Gen W Z C).hom) ⊗≫
        runitInv (unitObj B) ◁ ((blockInterchange Φ C).inv ▷ assoc W Z (A' ⊗ A)) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          Φ ◁ ((runitInvTensor W Z).hom ▷ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ⊗≫
          ((Φ ≫ runitInv (W ⊗ Z)) ◁ (k16Gen W Z C).hom ≫ (runitInvNaturalityWeak Φ).hom ▷ ((𝟙 (W ⊗ Z) ⊗ₘ C) ≫ assoc W Z (A' ⊗ A))) ⊗≫
          runitInv (unitObj B) ◁ ((blockInterchange Φ C).inv ▷ assoc W Z (A' ⊗ A)) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- Mirror of `passCore_comp` (`SortBotLevelsCoevPass`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The pass through a composite `h ⊙ g`: the pass through `g` under `h`, then through `h` before `U ⊗ g`, then the tensorator
`tensorLeftComp (A ⊗ A') h g` (the naturality of `L•` and the interchange split along the composite; the tensorators
`tensorLeftComp I h g` cancel). -/
theorem passCoreMirror_comp {X₀ X₁ X : B} (h : X₀ ⟶ X₁) (g : X₁ ⟶ X) :
    (passCoreMirror C (h ≫ g)).hom =
      𝟙 _ ⊗≫
      h ◁ (passCoreMirror C g).hom ⊗≫
      (passCoreMirror C h).hom ▷ (g ⊗ₘ 𝟙 (A' ⊗ A)) ⊗≫
      runitInv X₀ ◁ ((𝟙 X₀ ⊗ₘ C) ◁ (tensorRightComp h g (A' ⊗ A)).hom) := by
  have hL : (runitInvNaturalityWeak (h ≫ g)).hom = (α_ h g (runitInv X)).hom ≫ h ◁ (runitInvNaturalityWeak g).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak h).hom ▷ (g ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom ≫ runitInv X₀ ◁ (tensorRightComp h g (unitObj B)).hom :=
      runitInvNat_comp_hom h g
  rw [passCoreMirror_hom, passCoreMirror_hom, passCoreMirror_hom, hL, blockInterchange_comp_left_inv]
  calc _ = 𝟙 _ ⊗≫
        h ◁ ((runitInvNaturalityWeak g).hom ▷ (𝟙 X ⊗ₘ C)) ⊗≫
        (runitInvNaturalityWeak h).hom ▷ ((g ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ C)) ⊗≫
        runitInv X₀ ◁ (((tensorRightComp h g (unitObj B)).hom ≫ (tensorRightComp h g (unitObj B)).inv) ▷ (𝟙 X ⊗ₘ C)) ⊗≫
        runitInv X₀ ◁ ((h ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange g C).inv) ⊗≫
        runitInv X₀ ◁ ((blockInterchange h C).inv ▷ (g ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫
        runitInv X₀ ◁ ((𝟙 X₀ ⊗ₘ C) ◁ (tensorRightComp h g (A' ⊗ A)).hom) := by
        bicategory
    _ = 𝟙 _ ⊗≫
          h ◁ ((runitInvNaturalityWeak g).hom ▷ (𝟙 X ⊗ₘ C)) ⊗≫
          ((runitInvNaturalityWeak h).hom ▷ ((g ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 X ⊗ₘ C)) ≫ (runitInv X₀ ≫ (h ⊗ₘ 𝟙 (unitObj B))) ◁ (blockInterchange g C).inv) ⊗≫
          runitInv X₀ ◁ ((blockInterchange h C).inv ▷ (g ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫
          runitInv X₀ ◁ ((𝟙 X₀ ⊗ₘ C) ◁ (tensorRightComp h g (A' ⊗ A)).hom) := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫
          h ◁ ((runitInvNaturalityWeak g).hom ▷ (𝟙 X ⊗ₘ C)) ⊗≫
          ((h ≫ runitInv X₁) ◁ (blockInterchange g C).inv ≫ (runitInvNaturalityWeak h).hom ▷ ((𝟙 X₁ ⊗ₘ C) ≫ (g ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          runitInv X₀ ◁ ((blockInterchange h C).inv ▷ (g ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫
          runitInv X₀ ◁ ((𝟙 X₀ ⊗ₘ C) ◁ (tensorRightComp h g (A' ⊗ A)).hom) := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- Mirror of `passFront_comp` (`SortBotLevelsCoevPass`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The front passed through a composite `h ⊙ g`: `passFrontMirror C g` under `h`, `passCoreMirror C h` before `(U ⊗ g) ⊙ a`, then the tensorator. -/
theorem passFrontMirror_comp {X₀ X Z W : B} (h : X₀ ⟶ X) (g : X ⟶ W ⊗ Z) :
    (passFrontMirror C (h ≫ g)).hom =
      𝟙 _ ⊗≫
      h ◁ (passFrontMirror C g).hom ⊗≫
      (passCoreMirror C h).hom ▷ ((g ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W Z (A' ⊗ A)) ⊗≫
      runitInv X₀ ◁ ((𝟙 X₀ ⊗ₘ C) ◁ ((tensorRightComp h g (A' ⊗ A)).hom ▷ assoc W Z (A' ⊗ A))) ⊗≫
      𝟙 _ := by
  rw [passFrontMirror_hom, passFrontMirror_hom, passCoreMirror_comp]
  bicategory

/-- Mirror of `passCore_natural` (`SortBotLevelsCoevPass`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `passCoreMirror` is natural in the 1-cell passed. -/
theorem passCoreMirror_natural {X₀ X : B} {h h' : X₀ ⟶ X} (θ : h ⟶ h') :
    θ ▷ (runitInv X ≫ (𝟙 X ⊗ₘ C)) ≫ (passCoreMirror C h').hom =
      (passCoreMirror C h).hom ≫ runitInv X₀ ◁ ((𝟙 X₀ ⊗ₘ C) ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (A' ⊗ A)))) := by
  rw [passCoreMirror_hom, passCoreMirror_hom]
  have h1 : θ ▷ runitInv X ≫ (runitInvNaturalityWeak h').hom = (runitInvNaturalityWeak h).hom ≫ runitInv X₀ ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (unitObj B))) :=
      runitInvNat_natural_direct θ
  have h2 := blockInterchange_inv_natural_left_weak θ C
  calc _ = 𝟙 _ ⊗≫
        (θ ▷ runitInv X ≫ (runitInvNaturalityWeak h').hom) ▷ (𝟙 X ⊗ₘ C) ⊗≫
        runitInv X₀ ◁ (blockInterchange h' C).inv := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (runitInvNaturalityWeak h).hom ▷ (𝟙 X ⊗ₘ C) ⊗≫
          runitInv X₀ ◁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ (𝟙 X ⊗ₘ C) ≫ (blockInterchange h' C).inv) := by
        rw [h1]; bicategory
    _ = _ := by rw [h2]; bicategory

/-- Mirror of `passFront_natural` (`SortBotLevelsCoevPass`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `passFrontMirror` is natural in the 1-cell passed. -/
theorem passFrontMirror_natural {X Z W : B} {g g' : X ⟶ W ⊗ Z} (θ : g ⟶ g') :
    θ ▷ ((𝟙 W ⊗ₘ runitInv Z) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ≫ (passFrontMirror C g').hom =
      (passFrontMirror C g).hom ≫ runitInv X ◁ ((𝟙 X ⊗ₘ C) ◁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (A' ⊗ A))) ▷ assoc W Z (A' ⊗ A))) := by
  rw [passFrontMirror_hom, passFrontMirror_hom]
  calc _ = 𝟙 _ ⊗≫
        (θ ▷ ((𝟙 W ⊗ₘ runitInv Z) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ C))) ≫ g' ◁ (frontMergeMirror C Z W).hom) ⊗≫
        (passCoreMirror C g').hom ▷ assoc W Z (A' ⊗ A) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          g ◁ (frontMergeMirror C Z W).hom ⊗≫
          (θ ▷ (runitInv (W ⊗ Z) ≫ (𝟙 (W ⊗ Z) ⊗ₘ C)) ≫ (passCoreMirror C g').hom) ▷ assoc W Z (A' ⊗ A) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [passCoreMirror_natural]; bicategory

end Defs

section Slot

variable {A A' : B} (C : unitObj B ⟶ A' ⊗ A)

/-- Mirror of `passFront_tensorRight` (`SortBotLevelsCoevPass`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The pass through a slot letter `x ⊗ U_Q`** (the generic form of `coevExtractMirror_hom_normal`'s (A1)+(A2)): `passFrontMirror C (x ⊗ U_Q)` is the
naturality of `L•` at `x` in the slot (`k2MirrorGen Q x`), the interchange of `C` with `x` in the slot (`k3MirrorGen C x Q`), the front read at the block
`X ⊗ Q` (`frontMergeMirror C X Q`) and `a` past `(U ⊗ x) ⊗ U` (`k8MirrorGen (A ⊗ A') x Q`) — by `runitInvTensor_natural_right x Q` and
`assocNat_pass_interchange C x`, the cells `k8MirrorGen I x Q` cancelling. -/
theorem passFrontMirror_tensorRight {X Y : B} (x : X ⟶ Y) (Q : B) :
    (passFrontMirror C (𝟙 Q ⊗ₘ x)).hom =
      𝟙 _ ⊗≫
      (k2MirrorGen Q x).hom ▷ (𝟙 Q ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
      (𝟙 Q ⊗ₘ runitInv X) ◁ (k3MirrorGen Q C x).hom ⊗≫
      (frontMergeMirror C X Q).hom ▷ (𝟙 Q ⊗ₘ (x ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫
      runitInv (Q ⊗ X) ◁ ((𝟙 (Q ⊗ X) ⊗ₘ C) ◁ (k8MirrorGen Q x (A' ⊗ A)).hom) ⊗≫
      𝟙 _ := by
  -- (A1) solved for the pass form, and (A2)
  have hA1 : (𝟙 Q ⊗ₘ x) ◁ (runitInvTensor Q Y).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (𝟙 Q ⊗ₘ x)).hom ▷ assoc Q Y (unitObj B) ≫ (α_ _ _ _).hom = (k2MirrorGen Q x).hom ≫ (runitInvTensor Q X).hom ▷ (𝟙 Q ⊗ₘ (x ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫ runitInv (Q ⊗ X) ◁ (k8MirrorGen Q x (unitObj B)).hom := by
    have h : (k2MirrorGen Q x).hom ≫ (runitInvTensor Q X).hom ▷ (𝟙 Q ⊗ₘ (x ⊗ₘ 𝟙 (unitObj B))) = (𝟙 Q ⊗ₘ x) ◁ (runitInvTensor Q Y).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (𝟙 Q ⊗ₘ x)).hom ▷ assoc Q Y (unitObj B) ≫ (α_ (runitInv (Q ⊗ X)) ((𝟙 Q ⊗ₘ x) ⊗ₘ 𝟙 (unitObj B)) (assoc Q Y (unitObj B))).hom ≫ runitInv (Q ⊗ X) ◁ (k8MirrorGen Q x (unitObj B)).inv ≫ (α_ _ _ _).inv :=
      runitInvTensor_natural_right x Q
    conv_rhs => rw [← Category.assoc, h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id]
  have hA2 := assocNat_pass_interchange C x (W := Q)
  rw [passFrontMirror_hom, frontMergeMirror_hom, frontMergeMirror_hom, passCoreMirror_hom]
  calc _ = 𝟙 _ ⊗≫
        (𝟙 Q ⊗ₘ x) ◁ ((runitInvTensor Q Y).hom ▷ (𝟙 Q ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
        (((𝟙 Q ⊗ₘ x) ≫ runitInv (Q ⊗ Y)) ◁ (k16Gen Q Y C).hom ≫ (runitInvNaturalityWeak (𝟙 Q ⊗ₘ x)).hom ▷ ((𝟙 (Q ⊗ Y) ⊗ₘ C) ≫ assoc Q Y (A' ⊗ A))) ⊗≫
        runitInv (Q ⊗ X) ◁ ((blockInterchange (𝟙 Q ⊗ₘ x) C).inv ▷ assoc Q Y (A' ⊗ A)) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 Q ⊗ₘ x) ◁ ((runitInvTensor Q Y).hom ▷ (𝟙 Q ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          ((runitInvNaturalityWeak (𝟙 Q ⊗ₘ x)).hom ▷ (assoc Q Y (unitObj B) ≫ (𝟙 Q ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (runitInv (Q ⊗ X) ≫ ((𝟙 Q ⊗ₘ x) ⊗ₘ 𝟙 (unitObj B))) ◁ (k16Gen Q Y C).hom) ⊗≫
          runitInv (Q ⊗ X) ◁ ((blockInterchange (𝟙 Q ⊗ₘ x) C).inv ▷ assoc Q Y (A' ⊗ A)) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫
          ((𝟙 Q ⊗ₘ x) ◁ (runitInvTensor Q Y).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (𝟙 Q ⊗ₘ x)).hom ▷ assoc Q Y (unitObj B) ≫ (α_ _ _ _).hom) ▷ (𝟙 Q ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
          runitInv (Q ⊗ X) ◁ ((α_ _ _ _).hom ≫ ((𝟙 Q ⊗ₘ x) ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen Q Y C).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange (𝟙 Q ⊗ₘ x) C).inv ▷ assoc Q Y (A' ⊗ A) ≫ (α_ _ _ _).hom) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((k2MirrorGen Q x).hom ≫ (runitInvTensor Q X).hom ▷ (𝟙 Q ⊗ₘ (x ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫ runitInv (Q ⊗ X) ◁ (k8MirrorGen Q x (unitObj B)).hom) ▷ (𝟙 Q ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
          runitInv (Q ⊗ X) ◁ ((α_ _ _ _).hom ≫ ((𝟙 Q ⊗ₘ x) ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen Q Y C).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange (𝟙 Q ⊗ₘ x) C).inv ▷ assoc Q Y (A' ⊗ A) ≫ (α_ _ _ _).hom) ⊗≫
          𝟙 _ := by
        rw [hA1]
    _ = 𝟙 _ ⊗≫
          (k2MirrorGen Q x).hom ▷ (𝟙 Q ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
          (runitInvTensor Q X).hom ▷ ((𝟙 Q ⊗ₘ (x ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 Q ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          runitInv (Q ⊗ X) ◁ ((α_ _ _ _).inv ≫ (k8MirrorGen Q x (unitObj B)).hom ▷ (𝟙 Q ⊗ₘ (𝟙 Y ⊗ₘ C)) ≫ (α_ _ _ _).hom ≫ ((𝟙 Q ⊗ₘ x) ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen Q Y C).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange (𝟙 Q ⊗ₘ x) C).inv ▷ assoc Q Y (A' ⊗ A) ≫ (α_ _ _ _).hom) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (k2MirrorGen Q x).hom ▷ (𝟙 Q ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
          ((runitInvTensor Q X).hom ▷ ((𝟙 Q ⊗ₘ (x ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 Q ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (runitInv (Q ⊗ X) ≫ assoc Q X (unitObj B)) ◁ (k3MirrorGen Q C x).hom) ⊗≫
          runitInv (Q ⊗ X) ◁ ((k16Gen Q X C).hom ▷ (𝟙 Q ⊗ₘ (x ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          runitInv (Q ⊗ X) ◁ ((𝟙 (Q ⊗ X) ⊗ₘ C) ◁ (k8MirrorGen Q x (A' ⊗ A)).hom) ⊗≫
          𝟙 _ := by
        rw [← hA2]
        bicategory
    _ = 𝟙 _ ⊗≫
          (k2MirrorGen Q x).hom ▷ (𝟙 Q ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
          ((𝟙 Q ⊗ₘ runitInv X) ◁ (k3MirrorGen Q C x).hom ≫ (runitInvTensor Q X).hom ▷ ((𝟙 Q ⊗ₘ (𝟙 X ⊗ₘ C)) ≫ (𝟙 Q ⊗ₘ (x ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          runitInv (Q ⊗ X) ◁ ((k16Gen Q X C).hom ▷ (𝟙 Q ⊗ₘ (x ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          runitInv (Q ⊗ X) ◁ ((𝟙 (Q ⊗ X) ⊗ₘ C) ◁ (k8MirrorGen Q x (A' ⊗ A)).hom) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

end Slot

end Cattrace.MonoidalBicategory
