import Cattrace.Paper.ThreeBlockOpeningsS7M.RightG
import Cattrace.Paper.ThreeBlockOpeningsS7M.MovesL2
import Cattrace.Paper.ThreeBlockOpeningsS7M.Splits
import Cattrace.Paper.ThreeBlockOpeningsS7M.Generic

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7M.Compare`: the sorted LEFT and RIGHT letter by letter (G1 hand G)

Both sides are `W = h j b a d f l` (`…S7M.MovesL2`, `…S7M.RightG`); the LEFT's `L6′` is split into `b a d` by `s7m_split_L6` in its
post-exchange frame (`s7m_split_L6_post`). Every letter of both sides is brought to the common flat form `u ◁ (Σ ▷ t)` with the RIGHT's
spelling of `Σ`: the RIGHT's letters by flattening (`s7m_flatR_*`), the LEFT's by flattening and the frame equations (cast normal form), the
LEFT's `b`, `d`, `l` through the middle-strand law (D-iii) `s7m_diii` after the cast re-bracketings `s7m_split_bcast/lcast/lcast2`, the
LEFT's `f` through `s7m_split_fcast2`, (D-ii) backwards `s7_dii_hom` and `s7_tl_whiskerRight` (`s7m_cmp_*`). After these rewrites the two
words coincide letter for letter and the casts between them are equal by proof irrelevance. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory
section Compare
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### The RIGHT's letters flattened -/

/-- `h` (R1) flat. -/
theorem s7m_flatR_h :
    CastWord₁
      (dR.coev ◁ ((𝟙 dR.dual ⊗ₘ runitInv R) ◁ (assocInv dR.dual R (unitObj B) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) dS.coev).hom ▷ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N ≫ dP.T ≫ Q) ≫ braid dR.dual R ≫ dR.ev)))))
      ((dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) dS.coev).hom ▷ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N ≫ dP.T ≫ Q) ≫ braid dR.dual R ≫ dR.ev))) :=
  ((((CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _))

/-- `j` flat. -/
theorem s7m_flatR_j :
    CastWord₁
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ (assocInv dR.dual (S ⊗ dS.dual) S ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) N).hom ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ runitInv P ≫ (𝟙 P ⊗ₘ dP.coev) ≫ assocInv P dP.dual P ≫ (dP.ev ⊗ₘ 𝟙 P) ≫ lunit P ≫ Q) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))))
      ((runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) N).hom ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ runitInv P ≫ (𝟙 P ⊗ₘ dP.coev) ≫ assocInv P dP.dual P ≫ (dP.ev ⊗ₘ 𝟙 P) ≫ lunit P ≫ Q) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) :=
  ((((((((((CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _))

/-- `b` flat. -/
theorem s7m_flatR_b :
    CastWord₁
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ (assocInv dR.dual (S ⊗ dS.dual) S ◁ ((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ N) ◁ ((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ runitInv P) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (𝟙 P ⊗ₘ dP.coev)).hom ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ assocInv P dP.dual P ≫ (dP.ev ⊗ₘ 𝟙 P) ≫ lunit P ≫ Q) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))))))
      ((runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S ≫ (𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ N) ≫ (𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ runitInv P)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (𝟙 P ⊗ₘ dP.coev)).hom ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ assocInv P dP.dual P ≫ (dP.ev ⊗ₘ 𝟙 P) ≫ lunit P ≫ Q) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) :=
  ((((((((((((((CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _))

/-- `a′` flat. -/
theorem s7m_flatR_a :
    CastWord₁
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ◁ ((interchanger (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) dP.coev).hom ▷ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ▷ ((((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ P)) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ lunit P ≫ Q) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))
      ((runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B))) ◁ ((interchanger (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) dP.coev).hom ▷ ((assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])) ≫ ((((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ P)) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ lunit P ≫ Q) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) :=
  (((((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _)).whiskerLeft _).whiskerLeft _).whiskerLeft _).trans ((((((CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _))

/-- `d` flat. -/
theorem s7m_flatR_d :
    CastWord₁
      (runitInv (unitObj B) ◁ ((((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)).hom ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc]) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ P))))) ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ (((dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ lunit R)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      ((runitInv (unitObj B) ≫ ((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)).hom ▷ (((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc]) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ P))) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ (((dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ lunit R)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) :=
  (((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _)).whiskerLeft _).trans ((CastWord₁.comp_whiskerLeft' _ _ _))

/-- `f″` flat. -/
theorem s7m_flatR_f :
    CastWord₁
      (runitInv (unitObj B) ◁ ((((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P)))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc]) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ P))))) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ unitObj B)) ×ₘ ((interchanger dP.ev Q).hom ▷ lunit R)) ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      ((runitInv (unitObj B) ≫ (((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P)))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc]) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ P)))))) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ unitObj B)) ×ₘ ((interchanger dP.ev Q).hom ▷ lunit R)) ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) :=
  ((CastWord₁.comp_whiskerLeft' _ _ _))

/-- `l′` flat. -/
theorem s7m_flatR_l :
    CastWord₁
      (runitInv (unitObj B) ◁ ((((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P)))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (𝟙 (P ⊗ dP.dual) ⊗ₘ Q)).hom ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((dP.ev ⊗ₘ 𝟙 R) ≫ (lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      ((runitInv (unitObj B) ≫ (((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P)))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc]))))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (𝟙 (P ⊗ dP.dual) ⊗ₘ Q)).hom ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((dP.ev ⊗ₘ 𝟙 R) ≫ (lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) :=
  ((CastWord₁.comp_whiskerLeft' _ _ _))

/-! ### `L6′` split into `b a d` (flat) -/

/-- **`L6′` split** in its post-exchange frame, the three letters flat. -/
theorem s7m_split_L6_post :
    CastWord₃
      (runitInv (unitObj B) ◁ ((((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ◁ (interchanger (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) dP.coev).hom) ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      ((runitInv (unitObj B) ≫ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (unitObj B)) ≫ ((assoc dR.dual S (dS.dual ⊗ P)) ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (unitObj B))) ◁ (((interchanger (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) dP.coev).hom) ▷ ((((𝟙 dR.dual ⊗ₘ lunit P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      ((runitInv (unitObj B) ≫ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (unitObj B))) ◁ (((interchanger (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) dP.coev).hom) ▷ ((((assoc dR.dual S (dS.dual ⊗ P)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      ((runitInv (unitObj B) ≫ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B)))) ◁ (((interchanger ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) dP.coev).hom) ▷ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ (assoc dR.dual S (dS.dual ⊗ P)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) := by
  refine (((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).trans_castWord₃
    ((((s7m_split_L6 dR dS dP M N).whiskerRight _).whiskerLeft _).whiskerLeft _)).congr₁ ?_ |>.congr₂ ?_ |>.congr₃ ?_
  · exact (((((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans (((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans (((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans (((CastWord₁.whiskerLeft_whiskerRight _ _ _)).whiskerLeft _)).whiskerLeft _)).whiskerLeft _))).trans ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _)).whiskerLeft _ |>.whiskerLeft _).trans ((((((((((CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _))
  · exact (((((CastWord₁.whiskerLeft_whiskerRight _ _ _))).trans ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _)).whiskerLeft _ |>.whiskerLeft _).trans ((((CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _))
  · exact ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _ |>.whiskerLeft _).trans ((CastWord₁.comp_whiskerLeft' _ _ _))

/-! ### The LEFT's letters compared -/

theorem s7m_cmpf_h_u :
    runitInv (unitObj B) ≫ (runit (unitObj B) ≫ dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B)) = dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B) := by
  simp only [ShadowSide.pair, 
    assocInv_eqToHom, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem s7m_cmpf_h_t :
    (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)) = assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N ≫ dP.T ≫ Q) ≫ braid dR.dual R ≫ dR.ev := by
  simp only [ShadowDatum.T, ShadowSide.triangleOneCell, MonoidalBicategory.triangleOneCellDual, ShadowSide.pair, 
    tensorHom_assoc, s7_id_tensorObj_tensorHom, id_tensorHom, id_tensorHom_comp, 
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **`h`.** -/
theorem s7m_cmp_h :
    CastWord₁
      (runitInv (unitObj B) ◁ (((runit (unitObj B) ≫ dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) dS.coev).hom ▷ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      ((dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) dS.coev).hom ▷ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N ≫ dP.T ≫ Q) ≫ braid dR.dual R ≫ dR.ev))) :=
  (((((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _)).whiskerLeft _).trans
    (CastWord₁.comp_whiskerLeft' _ _ _)).trans (CastWord₁.whiskerLeft_congr (s7m_cmpf_h_u dR) _)).trans
    ((CastWord₁.whiskerRight_congr _ (s7m_cmpf_h_t dR dS dP N Q)).whiskerLeft _)

theorem s7m_cmpf_j_u :
    runitInv (unitObj B) ≫ (runit (unitObj B) ≫ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S) = runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S := by
  simp only [ShadowSide.pair, 
    tensorHom_assoc, 
    assoc_eqToHom, assocInv_eqToHom, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem s7m_cmpf_j_t :
    (assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)) = (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ runitInv P ≫ (𝟙 P ⊗ₘ dP.coev) ≫ assocInv P dP.dual P ≫ (dP.ev ⊗ₘ 𝟙 P) ≫ lunit P ≫ Q) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev := by
  simp only [ShadowSide.pair, 
    tensorHom_assoc, s7_id_tensorObj_tensorHom, id_tensorHom, id_tensorHom_comp, 
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **`j`.** -/
theorem s7m_cmp_j :
    CastWord₁
      (runitInv (unitObj B) ◁ (((runit (unitObj B) ≫ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) N).hom ▷ (assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      ((runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) N).hom ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ runitInv P ≫ (𝟙 P ⊗ₘ dP.coev) ≫ assocInv P dP.dual P ≫ (dP.ev ⊗ₘ 𝟙 P) ≫ lunit P ≫ Q) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) :=
  (((((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _)).whiskerLeft _).trans
    (CastWord₁.comp_whiskerLeft' _ _ _)).trans (CastWord₁.whiskerLeft_congr (s7m_cmpf_j_u dR dS M) _)).trans
    ((CastWord₁.whiskerRight_congr _ (s7m_cmpf_j_t dR dP Q)).whiskerLeft _)

theorem s7m_cmpf_a_u :
    runitInv (unitObj B) ≫ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (unitObj B)) = runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) := by
  simp only [ShadowSide.pair, 
    tensorHom_assoc, tensorHom_id, comp_tensorHom_id,
    assocInv_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem s7m_cmpf_a_t :
    (((assoc dR.dual S (dS.dual ⊗ P)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) = (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])) ≫ ((((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ P)) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ lunit P ≫ Q) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)) := by
  rw [DualPair.tensorHom_id_cast (𝟙 dR.dual ⊗ₘ dS.ev) (tensorObj_assoc P dP.dual P)]
  simp only [ShadowSide.pair, 
    tensorHom_assoc, s7_id_tensorObj_tensorHom, id_tensorHom, id_tensorHom_id, id_tensorHom_comp, comp_tensorHom_id,
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **`a`.** -/
theorem s7m_cmp_a :
    CastWord₁
      ((runitInv (unitObj B) ≫ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (unitObj B))) ◁ (((interchanger (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) dP.coev).hom) ▷ ((((assoc dR.dual S (dS.dual ⊗ P)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      ((runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B))) ◁ ((interchanger (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) dP.coev).hom ▷ ((assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])) ≫ ((((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ P)) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ (dP.ev ⊗ₘ 𝟙 P))) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ lunit P ≫ Q) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) :=
  (CastWord₁.whiskerLeft_congr (s7m_cmpf_a_u dR dS M) _).trans
    ((CastWord₁.whiskerRight_congr _ (s7m_cmpf_a_t dR dS dP Q)).whiskerLeft _)

theorem s7m_cmpf_d_u :
    runitInv (unitObj B) ≫ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) = (runitInv (unitObj B) ≫ ((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))))) ≫ eqToHom (tensorObj_assoc (dR.dual ⊗ R) (dS.dual ⊗ S) (unitObj B)).symm := by
  simp only [ShadowSide.pair, 
    tensorHom_id, 
    runitInv_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem s7m_cmpf_d_t :
    (((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ (assoc dR.dual S (dS.dual ⊗ P)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) = eqToHom (tensorObj_assoc (dR.dual ⊗ S) (dS.dual ⊗ S) (dP.dual ⊗ P)) ≫ (((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc]) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ P))) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ (((dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ lunit R)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) := by
  rw [DualPair.tensorHom_id_cast (𝟙 dR.dual ⊗ₘ dS.ev) (tensorObj_assoc P dP.dual P)]
  simp only [ShadowSide.pair, 
    tensorHom_assoc, s7_id_tensorObj_tensorHom, id_tensorHom, id_tensorHom_id, id_tensorHom_comp, comp_tensorHom_id,
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **`d`** ((D-iii)). -/
theorem s7m_cmp_d :
    CastWord₁
      ((runitInv (unitObj B) ≫ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B)))) ◁ (((interchanger ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) dP.coev).hom) ▷ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ (assoc dR.dual S (dS.dual ⊗ P)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 dR.dual ⊗ₘ lunit P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      ((runitInv (unitObj B) ≫ ((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)).hom ▷ (((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc]) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ P))) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ (((dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ lunit R)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))) :=
  ((((CastWord₁.whiskerLeft_congr (s7m_cmpf_d_u dR dS) _).trans
    ((CastWord₁.whiskerRight_congr _ (s7m_cmpf_d_t dR dS dP N Q)).whiskerLeft _)).trans (CastWord₁.comp_whiskerLeft _ _ _)).trans
    ((((CastWord₁.whiskerLeft_whiskerRight' _ _ _).trans (CastWord₁.whiskerRight_comp _ _ _)).trans
      ((s7m_diii (𝟙 dR.dual ⊗ₘ M) (dS.dual ⊗ S) dP.coev).whiskerRight _)).whiskerLeft _))

theorem s7m_cmpf_b_fst :
    𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P) = eqToHom (show dR.dual ⊗ ((S ⊗ dS.dual) ⊗ P) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ P by simp only [tensorObj_assoc]) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 P) ≫ eqToHom (show (dR.dual ⊗ unitObj B) ⊗ P = dR.dual ⊗ (unitObj B ⊗ P) by simp only [tensorObj_unit, unit_tensorObj]) := by
  simp only [ShadowSide.pair, 
    tensorHom_assoc, 
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

theorem s7m_cmpf_b_u :
    (runitInv (unitObj B) ≫ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (unitObj B)) ≫ ((assoc dR.dual S (dS.dual ⊗ P)) ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (unitObj B))) ≫ ((eqToHom (show dR.dual ⊗ ((S ⊗ dS.dual) ⊗ P) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ P by simp only [tensorObj_assoc])) ⊗ₘ 𝟙 (unitObj B)) = (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S ≫ (𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ N) ≫ (𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ runitInv P)) ≫ eqToHom (tensorObj_assoc (dR.dual ⊗ (S ⊗ dS.dual)) P (unitObj B)).symm := by
  simp only [ShadowSide.pair, 
    tensorHom_assoc, s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom_comp, comp_tensorHom_id,
    assoc_eqToHom, assocInv_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem s7m_cmpf_b_t :
    (((eqToHom (show (dR.dual ⊗ unitObj B) ⊗ P = dR.dual ⊗ (unitObj B ⊗ P) by simp only [tensorObj_unit, unit_tensorObj]))) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((((𝟙 dR.dual ⊗ₘ lunit P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)) = eqToHom (tensorObj_assoc (dR.dual ⊗ unitObj B) P (dP.dual ⊗ P)) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ assocInv P dP.dual P ≫ (dP.ev ⊗ₘ 𝟙 P) ≫ lunit P ≫ Q) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) := by
  simp only [
    tensorHom_assoc, s7_id_tensorObj_tensorHom, id_tensorHom, id_tensorHom_comp, 
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **`b`** (the first argument re-bracketed, then (D-iii)). -/
theorem s7m_cmp_b :
    CastWord₁
      ((runitInv (unitObj B) ≫ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (unitObj B)) ≫ ((assoc dR.dual S (dS.dual ⊗ P)) ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual P) ⊗ₘ 𝟙 (unitObj B))) ◁ (((interchanger (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 P)) dP.coev).hom) ▷ ((((𝟙 dR.dual ⊗ₘ lunit P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      ((runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S ≫ (𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ N) ≫ (𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ runitInv P)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (𝟙 P ⊗ₘ dP.coev)).hom ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ assocInv P dP.dual P ≫ (dP.ev ⊗ₘ 𝟙 P) ≫ lunit P ≫ Q) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) :=
  ((((((s7_interchanger_congr_fst_hom (s7m_cmpf_b_fst dR dS) dP.coev).trans (s7m_split_bcast dR dS dP)).whiskerRight _).whiskerLeft _).trans
    (((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _)).whiskerLeft _)).trans
    (CastWord₁.comp_whiskerLeft' _ _ _)).trans
    (((((CastWord₁.whiskerLeft_congr (s7m_cmpf_b_u dR dS M N) _).trans
      ((CastWord₁.whiskerRight_congr _ (s7m_cmpf_b_t dR dP Q)).whiskerLeft _)).trans (CastWord₁.comp_whiskerLeft _ _ _)).trans
      ((((CastWord₁.whiskerLeft_whiskerRight' _ _ _).trans (CastWord₁.whiskerRight_comp _ _ _)).trans
        ((s7m_diii (𝟙 dR.dual ⊗ₘ dS.ev) P dP.coev).whiskerRight _)).whiskerLeft _)))

theorem s7m_cmpf_l_fst :
    𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P = eqToHom (show dR.dual ⊗ (S ⊗ (dS.dual ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ P by simp only [tensorObj_assoc]) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 P) ≫ eqToHom (show (dR.dual ⊗ unitObj B) ⊗ P = dR.dual ⊗ P by simp only [tensorObj_unit]) := by
  simp only [ShadowDatum.blockCloseMirror,
    tensorHom_assoc, id_tensorHom_comp, 
    assocInv_eqToHom, lunit_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

theorem s7m_cmpf_l_snd :
    𝟙 (P ⊗ dP.dual) ⊗ₘ Q = eqToHom (show (P ⊗ dP.dual) ⊗ P = P ⊗ (dP.dual ⊗ P) by simp only [tensorObj_assoc]) ≫ (𝟙 P ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ eqToHom (show P ⊗ (dP.dual ⊗ R) = (P ⊗ dP.dual) ⊗ R by simp only [tensorObj_assoc]) := by
  simp only [
    s7_id_tensorObj_tensorHom]

theorem s7m_cmpf_l_u :
    runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ ((eqToHom (show dR.dual ⊗ (S ⊗ (dS.dual ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ P by simp only [tensorObj_assoc])) ⊗ₘ 𝟙 (dP.dual ⊗ P)) = ((runitInv (unitObj B) ≫ (((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P)))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc]))))) ≫ (𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (eqToHom (show (P ⊗ dP.dual) ⊗ P = P ⊗ (dP.dual ⊗ P) by simp only [tensorObj_assoc])))) ≫ eqToHom (tensorObj_assoc (dR.dual ⊗ (S ⊗ dS.dual)) P (dP.dual ⊗ P)).symm := by
  rw [tensorHom_eq_comp (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)]
  rw [tensorHom_eq_comp (dR.coev ⊗ₘ dS.coev) dP.coev]
  simp only [ShadowSide.pair, 
    tensorHom_assoc, s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom_id, id_tensorHom_comp, comp_tensorHom_id,
    assoc_eqToHom, assocInv_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem s7m_cmpf_l_t :
    (((eqToHom (show (dR.dual ⊗ unitObj B) ⊗ P = dR.dual ⊗ P by simp only [tensorObj_unit]))) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev) = eqToHom (tensorObj_assoc (dR.dual ⊗ unitObj B) P (dP.dual ⊗ R)) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((eqToHom (show P ⊗ (dP.dual ⊗ R) = (P ⊗ dP.dual) ⊗ R by simp only [tensorObj_assoc])))) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((dP.ev ⊗ₘ 𝟙 R) ≫ (lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)) := by
  simp only [ShadowDatum.blockCloseMirror,
    s7_id_tensorObj_tensorHom, id_tensorHom, id_tensorHom_comp, 
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- **`l`** (the first argument re-bracketed, (D-iii), the second argument re-bracketed). -/
theorem s7m_cmp_l :
    CastWord₁
      (runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) (𝟙 dP.dual ⊗ₘ Q)).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))))))
      ((runitInv (unitObj B) ≫ (((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P)))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc]))))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (𝟙 (P ⊗ dP.dual) ⊗ₘ Q)).hom ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((dP.ev ⊗ₘ 𝟙 R) ≫ (lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) := by
  refine ((((s7_interchanger_congr_fst_hom (s7m_cmpf_l_fst dR dS) (𝟙 dP.dual ⊗ₘ Q)).trans (s7m_split_lcast dR dS dP Q)).whiskerRight _).whiskerLeft _
    |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _).trans ?_
  refine ((((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _)).whiskerLeft _ |>.whiskerLeft _
    |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _).trans ((((((((((CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _))).trans ?_
  refine ((CastWord₁.whiskerLeft_congr (s7m_cmpf_l_u dR dS dP M N) _).trans
    ((CastWord₁.whiskerRight_congr _ (s7m_cmpf_l_t dR dP)).whiskerLeft _)).trans ?_
  refine ((CastWord₁.comp_whiskerLeft _ _ _).trans ((((CastWord₁.whiskerLeft_whiskerRight' _ _ _).trans (CastWord₁.whiskerRight_comp _ _ _)).trans
    ((s7m_diii (𝟙 dR.dual ⊗ₘ dS.ev) P (𝟙 dP.dual ⊗ₘ Q)).whiskerRight _)).whiskerLeft _)).trans ?_
  exact (CastWord₁.comp_whiskerLeft _ _ _).trans (((((CastWord₁.whiskerRight_comp _ _ _).whiskerLeft _).trans (CastWord₁.whiskerLeft_whiskerRight' _ _ _)).trans
    (((s7m_split_lcast2 dR dS dP Q).symm.trans (s7_interchanger_congr_snd_hom _ (s7m_cmpf_l_snd dP Q).symm)).whiskerRight _)).whiskerLeft _)

theorem s7m_cmpf_f_fst :
    𝟙 dR.dual ⊗ₘ dP.ev = eqToHom (show dR.dual ⊗ (P ⊗ dP.dual) = (dR.dual ⊗ unitObj B) ⊗ (P ⊗ dP.dual) by simp only [tensorObj_unit]) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ dP.ev) ≫ eqToHom (show (dR.dual ⊗ unitObj B) ⊗ unitObj B = dR.dual ⊗ unitObj B by simp only [tensorObj_unit]) := by
  simp only [ShadowSide.pair, 
    s7_id_tensorObj_tensorHom, id_tensorHom, id_tensorHom_comp, 
    id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

theorem s7m_cmpf_f_u :
    runitInv (unitObj B) ≫ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 ((dR.dual ⊗ R) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)))) ≫ assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ ((eqToHom (show dR.dual ⊗ (P ⊗ dP.dual) = (dR.dual ⊗ unitObj B) ⊗ (P ⊗ dP.dual) by simp only [tensorObj_unit])) ⊗ₘ 𝟙 (P)) = (runitInv (unitObj B) ≫ (((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P)))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc]) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ P)))))) ≫ assocInv (dR.dual ⊗ unitObj B) (P ⊗ dP.dual) P := by
  rw [tensorHom_eq_comp (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)]
  rw [DualPair.tensorHom_id_cast (𝟙 dR.dual ⊗ₘ dS.ev) (tensorObj_assoc P dP.dual P)]
  simp only [ShadowSide.pair, ShadowDatum.blockCloseMirror,
    tensorHom_assoc, s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom_id, id_tensorHom_comp, comp_tensorHom_id,
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem s7m_cmpf_f_t :
    (((eqToHom (show (dR.dual ⊗ unitObj B) ⊗ unitObj B = dR.dual ⊗ unitObj B by simp only [tensorObj_unit]))) ⊗ₘ 𝟙 (R)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) = assoc (dR.dual ⊗ unitObj B) (unitObj B) R ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ lunit R) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)) := by
  simp only [
    assoc_eqToHom, lunit_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, eqToHom_trans_assoc]

/-- **`f`** (the first argument re-bracketed, (D-ii) backwards, the unitor into the slot). -/
theorem s7m_cmp_f :
    CastWord₁
      (runitInv (unitObj B) ◁ ((((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 ((dR.dual ⊗ R) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)))) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))))
      ((runitInv (unitObj B) ≫ (((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P)))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc]) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ P)))))) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ unitObj B)) ×ₘ ((interchanger dP.ev Q).hom ▷ lunit R)) ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) := by
  refine ((((s7_interchanger_congr_fst_hom (s7m_cmpf_f_fst dR dP) Q).trans (s7m_split_fcast2 dR dP Q)).whiskerRight _).whiskerLeft _
    |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _).trans ?_
  refine ((((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _)).whiskerLeft _ |>.whiskerLeft _
    |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _).trans ((((((((((CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _))).trans ?_
  refine ((CastWord₁.whiskerLeft_congr (s7m_cmpf_f_u dR dS dP M N) _).trans
    ((CastWord₁.whiskerRight_congr _ (s7m_cmpf_f_t dR)).whiskerLeft _)).trans ?_
  refine ((CastWord₁.comp_whiskerLeft _ _ _).trans ((((CastWord₁.whiskerLeft_whiskerRight' _ _ _).trans (CastWord₁.whiskerRight_comp _ _ _)).trans
    ((s7_dii_hom (dR.dual ⊗ unitObj B) dP.ev Q).symm.whiskerRight _)).whiskerLeft _)).trans ?_
  exact ((CastWord₁.whiskerRight_comp _ _ _).trans ((s7_tl_whiskerRight (dR.dual ⊗ unitObj B) (interchanger dP.ev Q).hom (lunit R)).symm.whiskerRight _)).whiskerLeft _

end Compare
end ShadowDatum
end Cattrace
