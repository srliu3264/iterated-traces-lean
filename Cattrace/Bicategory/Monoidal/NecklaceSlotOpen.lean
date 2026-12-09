import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceWord

/-!
# Opening a slot whose content is a crossing, a sink, a source and a crossing; nesting a composite under strands

Helpers of the pentagon residues (`lem_compare_3_shadows_rearrangement_compat(_right)`, G3; WIDENING_REQUEST.md §4), generic.
A slot on the pair `(y₁, y₂)` over the rest `R` is the engine's F-form `assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc`; when its content is
the composite `b ≫ F ≫ S ≫ b'` of a crossing, a sink, a source and a crossing (the γ₁ slot's content `b ≫ E ≫ E* ≫ b'` of both
residues), it is isomorphic, by the tensorator `tensorRightComp` and the unit/counit cells of `a` and `L`, to the four necklace
events in the engine's canonical shapes (`openSlotFour`; the crossing's shape `assocInv ≫ (b ⊗ₘ 𝟙 R) ≫ assoc` is the `cross` event's
word, the sink's and source's are `NEvCore.sink`/`NEvCore.src`). `nestComp`/`nestSplit₄` distribute the nesting under a list of strands
(`nestHom`, `NecklaceWord`) over a composite, so that the opened events are nested one by one as `NWord.eval` writes them.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The F-form of the content `b ≫ F ≫ S ≫ b'` on the pair `(y₁, y₂)` over `R`, opened into the crossing `b`, the sink `F`, the source `S`
and the crossing `b'` (each in its canonical necklace shape; the crossings' shape `(assocInv ≫ (b ⊗ₘ 𝟙 R)) ≫ assoc` is the left-nested `Word.eval` of the engine's `cross` word): `tensorRightComp⁻¹` thrice, the unit `assocUnit` of `a` after `b` and after
`S`, `lunitUnitIso'` between `F` and `S`. -/
noncomputable def openSlotFour {y₁ y₂ z₁ z₂ w₁ w₂ v₁ v₂ : B} (b : y₁ ⊗ y₂ ⟶ z₁ ⊗ z₂) (F : z₁ ⊗ z₂ ⟶ unitObj B)
    (S : unitObj B ⟶ w₁ ⊗ w₂) (b' : w₁ ⊗ w₂ ⟶ v₁ ⊗ v₂) (R : B) :
    assocInv y₁ y₂ R ≫ ((b ≫ F ≫ S ≫ b') ⊗ₘ 𝟙 R) ≫ assoc v₁ v₂ R ≅
      ((assocInv y₁ y₂ R ≫ (b ⊗ₘ 𝟙 R)) ≫ assoc z₁ z₂ R) ≫ (assocInv z₁ z₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≫
        (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc w₁ w₂ R) ≫ ((assocInv w₁ w₂ R ≫ (b' ⊗ₘ 𝟙 R)) ≫ assoc v₁ v₂ R) :=
  whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso (tensorRightComp b (F ≫ S ≫ b') R).symm (assoc v₁ v₂ R)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R) (whiskerLeftIso (b ⊗ₘ 𝟙 R)
      (whiskerRightIso (tensorRightComp F (S ≫ b') R).symm (assoc v₁ v₂ R))) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R) (whiskerLeftIso (b ⊗ₘ 𝟙 R) (whiskerLeftIso (F ⊗ₘ 𝟙 R)
      (whiskerRightIso (tensorRightComp S b' R).symm (assoc v₁ v₂ R)))) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R) (whiskerLeftIso (b ⊗ₘ 𝟙 R)
      (whiskerRightIso (assocUnit z₁ z₂ R) ((F ⊗ₘ 𝟙 R) ≫ (S ⊗ₘ 𝟙 R) ≫ (b' ⊗ₘ 𝟙 R) ≫ assoc v₁ v₂ R))) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R) (whiskerLeftIso (b ⊗ₘ 𝟙 R) (whiskerLeftIso (assoc z₁ z₂ R) (whiskerLeftIso (assocInv z₁ z₂ R)
      (whiskerLeftIso (F ⊗ₘ 𝟙 R) (whiskerRightIso (lunitUnitIso' R) ((S ⊗ₘ 𝟙 R) ≫ (b' ⊗ₘ 𝟙 R) ≫ assoc v₁ v₂ R)))))) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R) (whiskerLeftIso (b ⊗ₘ 𝟙 R) (whiskerLeftIso (assoc z₁ z₂ R) (whiskerLeftIso (assocInv z₁ z₂ R)
      (whiskerLeftIso (F ⊗ₘ 𝟙 R) (whiskerLeftIso (lunit R) (whiskerLeftIso (lunitInv R) (whiskerLeftIso (S ⊗ₘ 𝟙 R)
        (whiskerRightIso (assocUnit w₁ w₂ R) ((b' ⊗ₘ 𝟙 R) ≫ assoc v₁ v₂ R))))))))) ≪⊗≫
    Iso.refl _

/-- A 2-cell nested under a list of strands (`tlWhisk` strand by strand). -/
def nestIso : (P : List B) → {X Y : B} → {f g : X ⟶ Y} → (f ≅ g) → (nestHom P f ≅ nestHom P g)
  | [], _, _, _, _, h => h
  | x :: xs, _, _, _, _, h => tlWhisk x (nestIso xs h)

/-- Nesting distributes over composition: `nestHom P (f ≫ g) ≅ nestHom P f ≫ nestHom P g` (`tensorLeftComp` strand by strand). -/
noncomputable def nestComp : (P : List B) → {X Y Z : B} → (f : X ⟶ Y) → (g : Y ⟶ Z) → (nestHom P (f ≫ g) ≅ nestHom P f ≫ nestHom P g)
  | [], _, _, _, _, _ => Iso.refl _
  | x :: xs, _, _, _, f, g => tlWhisk x (nestComp xs f g) ≪≫ (tensorLeftComp x (nestHom xs f) (nestHom xs g)).symm

/-- Four events nested as one composite, followed by the rest of the word, against the four events nested one by one in the
right-nested word (`nestComp` thrice and the associators). -/
noncomputable def nestSplit₄ (P : List B) {X Y Z W V U : B} (e₁ : X ⟶ Y) (e₂ : Y ⟶ Z) (e₃ : Z ⟶ W) (e₄ : W ⟶ V)
    (rest : nestObj P V ⟶ U) :
    nestHom P (e₁ ≫ e₂ ≫ e₃ ≫ e₄) ≫ rest ≅ nestHom P e₁ ≫ nestHom P e₂ ≫ nestHom P e₃ ≫ nestHom P e₄ ≫ rest :=
  whiskerRightIso (nestComp P e₁ (e₂ ≫ e₃ ≫ e₄) ≪≫ whiskerLeftIso _ (nestComp P e₂ (e₃ ≫ e₄) ≪≫
    whiskerLeftIso _ (nestComp P e₃ e₄))) rest ≪⊗≫ Iso.refl _

end MonoidalBicategory

end Cattrace
