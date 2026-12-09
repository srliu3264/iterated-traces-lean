import Cattrace.Bicategory.Monoidal.Struct

/-!
# The fully weak monoidal bicategory (Stay)

`Cattrace.MonoidalBicategoryWeak`: a monoidal bicategory in the FULLY WEAK sense of Stay (`literature/stay-compact-closed-bicategories/src/ccb.tex`
lines 690-1103), as the paper's Definition 6.3 recalls it (`iterated_traces.tex` lines 963-983): the 1-cell data of
`Cattrace.MonoidalBicategoryStruct` with the pentagonator `π`, the 2-unitors `λ`, `μ`, `ρ` and Stay's five axioms (A1), (U1)-(U4), and no
strictness of any kind. DAG node `def_monoidal_bicategory_weak` (the human's decision of 2026-11-11, `SETUP.md`; the `_weak` rule of
`dag/README.md`).

The thirteen fields are the landed text of `Cattrace.MonoidalBicategory` (Basic.lean lines 741-897 of commit `cf5502b6`) moved here
verbatim on 2026-11-12 under `coord/changes/weak_classes.md` (option (P), the weak classes as parents): the quasistrict class
`Cattrace.MonoidalBicategory` now `extends` this one and adds its 17 `Prop` normalizations, so every theorem proved over this class holds
for a quasistrict `B` by instance inheritance. The conventions are those of the landed class: composition diagrammatic (`f ≫ g`), the
tensorator `(tensorFun B).mapComp`, the unit constraint `(tensorFun B).mapId`, naturality 2-cells `σ_f : F f ⊙ σ_Y ≅ σ_X ⊙ G f`. The
field names stay reachable under the quasistrict class's name through `export` (`MonoidalBicategory.pentagonator`, …).

Also here, re-typed over this class (they use no normalization field): the pentagonator variations `pentRev`, `pentVar₁`-`pentVar₄` and
the eight coherence cells `runitInvTensorIso`, `pentagonCell`, …, `pentagonCellMirror'` (Basic.lean lines 994-1175), in their namespace
`Cattrace.MonoidalBicategory`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u
open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory in
/-- A monoidal bicategory in the fully weak sense (Campbell–Ponto, Definition 6.3, `iterated_traces.tex` lines 961-983, following Stay,
`ccb.tex` lines 690-1103; DAG node `def_monoidal_bicategory_weak`): the 1-cell data of `Cattrace.MonoidalBicategoryStruct` (tensor
product pseudofunctor with tensorator and unit constraint, unit 0-cell, associator and unitors as pseudonatural adjoint equivalences),
the pentagonator `π` and the 2-unitors `λ`, `μ`, `ρ` as invertible modifications, given by their component 2-isomorphisms together with
the modification axiom (naturality in 1-cells) written out with the naturality isomorphisms of their source and target
transformations, and the five axioms: the associahedron (A1) and the four unit equations (U1-U4), each an equation between two pasting
composites of 2-cells, with the associators and unitors of `B` inserted by `⊗≫` and the constraint cells of `⊗` written explicitly.
Nothing is strict. The quasistrict class `Cattrace.MonoidalBicategory` extends this one (`coord/changes/weak_classes.md`). -/
class MonoidalBicategoryWeak (B : Type u) [Bicategory.{w, v} B] extends MonoidalBicategoryStruct B where
  /-- The pentagonator `π` (node D7; paper line 971; Stay lines 703-720): the invertible modification
  from `[⊗ ∘ (a × 1)] ⊙ [a ∘ (1 × ⊗ × 1)] ⊙ [⊗ ∘ (1 × a)]` to `[a ∘ (⊗ × 1 × 1)] ⊙ [a ∘ (1 × 1 × ⊗)]`,
  given by its components `π_{X,Y,Z,W} : (a_{X,Y,Z} ⊗ W) ⊙ a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W}) ≅
  a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}` (Stay: from the lower path to the upper path of his pentagon). -/
  pentagonator (X Y Z W : B) : pentSrc X Y Z W ≅ pentTgt X Y Z W
  /-- The modification axiom of `π` (Mathlib's `Modification.naturality`): for every 1-cell
  `(f, g, h, k)`, `(((f ⊗ g) ⊗ h) ⊗ k) ◁ π' ≫ (target naturality) = (source naturality) ≫ π ▷ (f ⊗ (g ⊗ (h ⊗ k)))`,
  with the naturality isomorphisms `pentSrcNat`, `pentTgtNat` of the two composite transformations. -/
  pentagonator_naturality {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
      (k : W ⟶ W') :
    (((f ⊗ₘ g) ⊗ₘ h) ⊗ₘ k) ◁ (pentagonator X' Y' Z' W').hom ≫ (pentTgtNat f g h k).hom =
      (pentSrcNat f g h k).hom ≫ (pentagonator X Y Z W).hom ▷ (f ⊗ₘ (g ⊗ₘ (h ⊗ₘ k)))
  /-- The left 2-unitor `λ` (node D8; paper line 979, `λ : l ⊗ B ⇒ l ∘ a`; Stay lines 843-851): the
  invertible modification from `⊗ ∘ (L × 1)` to `[a ∘ (I, 1, 1)] ⊙ [L ∘ ⊗]`, by its components
  `λ_{X,Y} : L_X ⊗ Y ≅ a_{I,X,Y} ⊙ L_{X⊗Y}`. -/
  leftTwoUnitor (X Y : B) : leftTwoUnitorSrc X Y ≅ leftTwoUnitorTgt X Y
  /-- The modification axiom of `λ`, with the naturality isomorphisms `leftTwoUnitorSrcNat`,
  `leftTwoUnitorTgtNat` of its source and target transformations. -/
  leftTwoUnitor_naturality {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ g) ◁ (leftTwoUnitor X' Y').hom ≫ (leftTwoUnitorTgtNat f g).hom =
      (leftTwoUnitorSrcNat f g).hom ≫ (leftTwoUnitor X Y).hom ▷ (f ⊗ₘ g)
  /-- The middle 2-unitor `μ` (node D8; paper line 979, `μ : r ⊗ B ⇒ (A ⊗ l) ∘ a`; Stay lines 853-862):
  the invertible modification from `⊗ ∘ (R × 1)` to `[a ∘ (1, I, 1)] ⊙ [⊗ ∘ (1 × L)]`, by its components
  `μ_{X,Y} : R_X ⊗ Y ≅ a_{X,I,Y} ⊙ (X ⊗ L_Y)`. -/
  middleTwoUnitor (X Y : B) : middleTwoUnitorSrc X Y ≅ middleTwoUnitorTgt X Y
  /-- The modification axiom of `μ`, with `middleTwoUnitorSrcNat`, `middleTwoUnitorTgtNat`. -/
  middleTwoUnitor_naturality {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ g) ◁ (middleTwoUnitor X' Y').hom ≫ (middleTwoUnitorTgtNat f g).hom =
      (middleTwoUnitorSrcNat f g).hom ≫ (middleTwoUnitor X Y).hom ▷ (f ⊗ₘ g)
  /-- The right 2-unitor `ρ` (node D8; paper line 980, `ρ : r ⇒ (A ⊗ r) ∘ a`; Stay lines 864-873): the
  invertible modification from `R ∘ ⊗` to `[a ∘ (1, 1, I)] ⊙ [⊗ ∘ (1 × R)]`, by its components
  `ρ_{X,Y} : R_{X⊗Y} ≅ a_{X,Y,I} ⊙ (X ⊗ R_Y)`. -/
  rightTwoUnitor (X Y : B) : rightTwoUnitorSrc X Y ≅ rightTwoUnitorTgt X Y
  /-- The modification axiom of `ρ`, with `rightTwoUnitorSrcNat`, `rightTwoUnitorTgtNat`. -/
  rightTwoUnitor_naturality {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((f ⊗ₘ g) ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor X' Y').hom ≫ (rightTwoUnitorTgtNat f g).hom =
      (rightTwoUnitorSrcNat f g).hom ≫ (rightTwoUnitor X Y).hom ▷ (f ⊗ₘ g)
  /-- (A1) The associahedron (node A1; paper line 973, "an equation of modifications relating the
  various ways of getting from the parentheses clustered at the left of five objects to clustered at
  the right"; Stay lines 721-836, his upper and lower diagrams). Both sides are 2-cells from
  `S = ((a_{X,Y,Z} ⊗ W) ⊗ V) ⊙ (a_{X,Y⊗Z,W} ⊗ V) ⊙ ((X ⊗ a_{Y,Z,W}) ⊗ V) ⊙ a_{X,Y⊗(Z⊗W),V} ⊙ (X ⊗ a_{Y,Z⊗W,V}) ⊙ (X ⊗ (Y ⊗ a_{Z,W,V}))`
  to `T = a_{(X⊗Y)⊗Z,W,V} ⊙ a_{X⊗Y,Z,W⊗V} ⊙ a_{X,Y,Z⊗(W⊗V)}`.
  Left side (Stay's upper diagram), in order: 1. the naturality of `a` at `(U_X, a_{Y,Z,W}, U_V)`
  (`assocNat`), whiskered; 2. `X ⊗ π_{Y,Z,W,V}` (`tensorLeftIso₃₂`: `U_X ⊗ π` conjugated by the
  tensorators `tensorLeftComp₃`, `tensorLeftComp`, with `λ_ (𝟙 X)`); 3. `π_{X,Y⊗Z,W,V}`; 4. the
  naturality of `a` at `(a_{X,Y,Z}, U_W, U_V)` followed by the unit constraint `tensorIdRight`
  (`a_{X,Y,Z} ⊗ (U_W ⊗ U_V) ≅ a_{X,Y,Z} ⊗ U_{W⊗V}`, i.e. `tensor.mapId (W, V)`); 5. `π_{X,Y,Z,W⊗V}`.
  Right side (Stay's lower diagram): 1. `π_{X,Y,Z,W} ⊗ V` (`tensorRightIso₃₂`, with
  `tensorRightComp₃`, `tensorRightComp` and `λ_ (𝟙 V)`); 2. `π_{X,Y,Z⊗W,V}`; 3. the inverse of the
  naturality of `a` at `(U_X, U_Y, a_{Z,W,V})` followed by the unit constraint `tensorIdLeft`
  (`(U_X ⊗ U_Y) ⊗ a_{Z,W,V} ≅ U_{X⊗Y} ⊗ a_{Z,W,V}`, i.e. `tensor.mapId (X, Y)`); 4. `π_{X⊗Y,Z,W,V}`.
  Between the steps `⊗≫` inserts the associators of `B` (and `𝟙 S ⊗≫`, `⊗≫ 𝟙 T` rebracket the ends). -/
  associahedron (X Y Z W V : B) :
    𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫
          ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫
          (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
      ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁
        ((assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ▷
          ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))) ⊗≫
      ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ◁ assoc X ((Y ⊗ Z) ⊗ W) V ◁
        (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ⊗≫
      ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁
        ((pentagonator X (Y ⊗ Z) W V).hom ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
      ((assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).hom ≫
          assoc ((X ⊗ Y) ⊗ Z) W V ◁ (tensorIdRight (assoc X Y Z) W V).hom) ▷
        (assoc X (Y ⊗ Z) (W ⊗ V) ≫ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ⊗≫
      assoc ((X ⊗ Y) ⊗ Z) W V ◁ (pentagonator X Y Z (W ⊗ V)).hom =
    𝟙 (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ≫
          ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ assoc X (Y ⊗ (Z ⊗ W)) V ≫
          (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
      (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom ▷
        (assoc X (Y ⊗ (Z ⊗ W)) V ≫ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫
          (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
      (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁
        ((pentagonator X Y (Z ⊗ W) V).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ⊗≫
      (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ assoc (X ⊗ Y) (Z ⊗ W) V ◁
        ((assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).inv ≫
          (tensorIdLeft X Y (assoc Z W V)).hom ▷ assoc X Y (Z ⊗ (W ⊗ V))) ⊗≫
      (pentagonator (X ⊗ Y) Z W V).hom ▷ assoc X Y (Z ⊗ (W ⊗ V)) ⊗≫
      𝟙 (assoc ((X ⊗ Y) ⊗ Z) W V ≫ assoc (X ⊗ Y) Z (W ⊗ V) ≫ assoc X Y (Z ⊗ (W ⊗ V)))
  /-- (U1) The unit equation for the objects `I, Y, Z, W` (node U1; paper line 982; Stay lines
  879-947, his first prism). Both sides are 2-cells from
  `(a_{I,Y,Z} ⊗ W) ⊙ a_{I,Y⊗Z,W} ⊙ (I ⊗ a_{Y,Z,W}) ⊙ L_{Y⊗(Z⊗W)}` to `a_{I⊗Y,Z,W} ⊙ (L_Y ⊗ (Z ⊗ W))`.
  Left side: `π_{I,Y,Z,W}` whiskered by `L`, then `λ_{Y,Z⊗W}⁻¹` whiskered by `a_{I⊗Y,Z,W}`.
  Right side: 1. the naturality `L_{a_{Y,Z,W}}` of `L` at `a_{Y,Z,W}` (`lunitNat`); 2. `λ_{Y⊗Z,W}⁻¹`
  whiskered by `a_{Y,Z,W}`; 3. `λ_{Y,Z}⁻¹ ⊗ W` (`tensorRightIso₁₂`, with the tensorator
  `tensorRightComp` and `λ_ (𝟙 W)`); 4. the naturality of `a` at `(L_Y, U_Z, U_W)` followed by the
  unit constraint `tensorIdRight` (`L_Y ⊗ (U_Z ⊗ U_W) ≅ L_Y ⊗ U_{Z⊗W}`, `tensor.mapId (Z, W)`). `⊗≫`
  inserts the associators of `B`. (Stay's label `(lC)D` on the edge `(IB)(CD) → B(CD)` of his
  right-hand diagram is `l(CD) = L_Y ⊗ (Z ⊗ W)`, as on his left-hand diagram.) -/
  unit_IYZW (Y Z W : B) :
    (pentagonator (unitObj B) Y Z W).hom ▷ lunit (Y ⊗ (Z ⊗ W)) ⊗≫
      assoc (unitObj B ⊗ Y) Z W ◁ (leftTwoUnitor Y (Z ⊗ W)).inv =
    𝟙 (pentSrc (unitObj B) Y Z W ≫ lunit (Y ⊗ (Z ⊗ W))) ⊗≫
      (assoc (unitObj B) Y Z ⊗ₘ 𝟙 W) ◁ assoc (unitObj B) (Y ⊗ Z) W ◁
        (lunitNat (assoc Y Z W)).hom ⊗≫
      (assoc (unitObj B) Y Z ⊗ₘ 𝟙 W) ◁ ((leftTwoUnitor (Y ⊗ Z) W).inv ▷ assoc Y Z W) ⊗≫
      (tensorRightIso₁₂ (leftTwoUnitor Y Z) W).inv ▷ assoc Y Z W ⊗≫
      ((assocNat (lunit Y) (𝟙 Z) (𝟙 W)).hom ≫
        assoc (unitObj B ⊗ Y) Z W ◁ (tensorIdRight (lunit Y) Z W).hom)
  /-- (U2) The unit equation for the objects `X, I, Z, W` (node U2; Stay lines 949-1001, his second
  prism). Both sides are 2-cells from `(a_{X,I,Z} ⊗ W) ⊙ a_{X,I⊗Z,W} ⊙ (X ⊗ (L_Z ⊗ W))` to
  `a_{X⊗I,Z,W} ⊙ (R_X ⊗ (Z ⊗ W))`.
  Left side: 1. `X ⊗ λ_{Z,W}` (`tensorLeftIso₁₂`, with the tensorator `tensorLeftComp` and
  `λ_ (𝟙 X)`); 2. `π_{X,I,Z,W}` whiskered by `X ⊗ L_{Z⊗W}`; 3. `μ_{X,Z⊗W}⁻¹` whiskered by `a_{X⊗I,Z,W}`.
  Right side: 1. the inverse naturality of `a` at `(U_X, L_Z, U_W)`; 2. `μ_{X,Z}⁻¹ ⊗ W`
  (`tensorRightIso₁₂`); 3. the naturality of `a` at `(R_X, U_Z, U_W)` followed by the unit
  constraint `tensorIdRight` (`tensor.mapId (Z, W)`). `⊗≫` inserts the associators of `B`. -/
  unit_XIZW (X Z W : B) :
    (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ assoc X (unitObj B ⊗ Z) W ◁
        (tensorLeftIso₁₂ X (leftTwoUnitor Z W)).hom ⊗≫
      (pentagonator X (unitObj B) Z W).hom ▷ (𝟙 X ⊗ₘ lunit (Z ⊗ W)) ⊗≫
      assoc (X ⊗ unitObj B) Z W ◁ (middleTwoUnitor X (Z ⊗ W)).inv =
    (assoc X (unitObj B) Z ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (lunit Z) (𝟙 W)).inv ⊗≫
      (tensorRightIso₁₂ (middleTwoUnitor X Z) W).inv ▷ assoc X Z W ⊗≫
      ((assocNat (runit X) (𝟙 Z) (𝟙 W)).hom ≫
        assoc (X ⊗ unitObj B) Z W ◁ (tensorIdRight (runit X) Z W).hom)
  /-- (U3) The unit equation for the objects `X, Y, I, W` (node U3; Stay lines 1003-1055, his third
  prism). Both sides are 2-cells from `(a_{X,Y,I} ⊗ W) ⊙ a_{X,Y⊗I,W} ⊙ (X ⊗ (R_Y ⊗ W))` to
  `a_{X⊗Y,I,W} ⊙ a_{X,Y,I⊗W} ⊙ (X ⊗ (Y ⊗ L_W))`.
  Left side: 1. `X ⊗ μ_{Y,W}` (`tensorLeftIso₁₂`); 2. `π_{X,Y,I,W}` whiskered by `X ⊗ (Y ⊗ L_W)`.
  Right side: 1. the inverse naturality of `a` at `(U_X, R_Y, U_W)`; 2. `ρ_{X,Y}⁻¹ ⊗ W`
  (`tensorRightIso₁₂`); 3. `μ_{X⊗Y,W}` whiskered by `a_{X,Y,W}`; 4. the unit constraint
  `tensorIdLeft` (`U_{X⊗Y} ⊗ L_W ≅ (U_X ⊗ U_Y) ⊗ L_W`, `tensor.mapId (X, Y)`) followed by the
  naturality of `a` at `(U_X, U_Y, L_W)`, both whiskered by `a_{X⊗Y,I,W}`. `⊗≫` inserts the
  associators of `B`. -/
  unit_XYIW (X Y W : B) :
    (assoc X Y (unitObj B) ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ unitObj B) W ◁
        (tensorLeftIso₁₂ X (middleTwoUnitor Y W)).hom ⊗≫
      (pentagonator X Y (unitObj B) W).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit W)) ⊗≫
      𝟙 (assoc (X ⊗ Y) (unitObj B) W ≫ assoc X Y (unitObj B ⊗ W) ≫
          (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ lunit W))) =
    (assoc X Y (unitObj B) ⊗ₘ 𝟙 W) ◁ (assocNat (𝟙 X) (runit Y) (𝟙 W)).inv ⊗≫
      (tensorRightIso₁₂ (rightTwoUnitor X Y) W).inv ▷ assoc X Y W ⊗≫
      (middleTwoUnitor (X ⊗ Y) W).hom ▷ assoc X Y W ⊗≫
      assoc (X ⊗ Y) (unitObj B) W ◁ ((tensorIdLeft X Y (lunit W)).inv ▷ assoc X Y W ≫
        (assocNat (𝟙 X) (𝟙 Y) (lunit W)).hom)
  /-- (U4) The unit equation for the objects `X, Y, Z, I` (node U4; Stay lines 1057-1103, his fourth
  prism). Both sides are 2-cells from `(a_{X,Y,Z} ⊗ I) ⊙ R_{X⊗(Y⊗Z)}` to
  `a_{X⊗Y,Z,I} ⊙ a_{X,Y,Z⊗I} ⊙ (X ⊗ (Y ⊗ R_Z))`.
  Left side: 1. `ρ_{X,Y⊗Z}` whiskered by `a_{X,Y,Z} ⊗ I`; 2. `X ⊗ ρ_{Y,Z}` (`tensorLeftIso₁₂`);
  3. `π_{X,Y,Z,I}` whiskered by `X ⊗ (Y ⊗ R_Z)`.
  Right side: 1. the naturality `R_{a_{X,Y,Z}}` of `R` at `a_{X,Y,Z}` (`runitNat`); 2. `ρ_{X⊗Y,Z}`
  whiskered by `a_{X,Y,Z}`; 3. the unit constraint `tensorIdLeft` (`tensor.mapId (X, Y)`) followed by
  the naturality of `a` at `(U_X, U_Y, R_Z)`, both whiskered by `a_{X⊗Y,Z,I}`. `⊗≫` inserts the
  associators of `B`. -/
  unit_XYZI (X Y Z : B) :
    (assoc X Y Z ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor X (Y ⊗ Z)).hom ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 (unitObj B)) ◁ assoc X (Y ⊗ Z) (unitObj B) ◁
        (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)).hom ⊗≫
      (pentagonator X Y Z (unitObj B)).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ⊗≫
      𝟙 (assoc (X ⊗ Y) Z (unitObj B) ≫ assoc X Y (Z ⊗ unitObj B) ≫
          (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z))) =
    (runitNat (assoc X Y Z)).hom ⊗≫
      (rightTwoUnitor (X ⊗ Y) Z).hom ▷ assoc X Y Z ⊗≫
      assoc (X ⊗ Y) Z (unitObj B) ◁ ((tensorIdLeft X Y (runit Z)).inv ▷ assoc X Y Z ≫
        (assocNat (𝟙 X) (𝟙 Y) (runit Z)).hom)

namespace MonoidalBicategory

/-! The thirteen fields of the weak class under the quasistrict class's name: `MonoidalBicategory.pentagonator` and the bare
`pentagonator` under `open MonoidalBicategory` resolve to `MonoidalBicategoryWeak.pentagonator` (`coord/changes/weak_classes.md` §2.1;
Lean v4.35.0 does not reach an inherited field under the child's name without this). -/
export MonoidalBicategoryWeak (pentagonator pentagonator_naturality leftTwoUnitor leftTwoUnitor_naturality middleTwoUnitor
  middleTwoUnitor_naturality rightTwoUnitor rightTwoUnitor_naturality associahedron unit_IYZW unit_XIZW unit_XYIW unit_XYZI)

section PentagonatorVariations

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `π^•_{X,Y,Z,W} : (X ⊗ a^•_{Y,Z,W}) ⊙ a^•_{X,Y⊗Z,W} ⊙ (a^•_{X,Y,Z} ⊗ W) ≅ a^•_{X,Y,Z⊗W} ⊙ a^•_{X⊗Y,Z,W}`,
the full reversal of the pentagonator (the node's `π^•`; Stay's `π^•`, lines 1338-1507): `fullMate`
of `π` with the counit of the source composite (from `whiskerRightEquivCounit`, `assocCounit`,
`whiskerLeftEquivCounit` by `compCounit₂`) and the unit of the target composite (`compUnit₂` of two
`assocUnit`), the associator of `B` rebracketing the source. -/
def pentRev (X Y Z W : B) :
    (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≅
      assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W :=
  (α_ _ _ _).symm ≪≫
    fullMate
      (compCounit₂ (whiskerRightEquivCounit (assocCounit X Y Z) W)
        (compCounit₂ (assocCounit X (Y ⊗ Z) W) (whiskerLeftEquivCounit X (assocCounit Y Z W))))
      (compUnit₂ (assocUnit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W)))
      (pentagonator X Y Z W)

/-- `π_1(X,Y,Z,W) : (a^•_{X,Y,Z} ⊗ W) ⊙ a_{X⊗Y,Z,W} ≅ a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W}) ⊙ a^•_{X,Y,Z⊗W}`:
from `π⁻¹` by (V2) along `a_{X,Y,Z} ⊗ W` (counit `whiskerRightEquivCounit`), then (V3) along
`a_{X,Y,Z⊗W}` (unit `assocUnit`) (the node's `π_1`; Stay's `π_1`, line 1663). -/
def pentVar₁ (X Y Z W : B) :
    (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≅
      assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) :=
  varSrcLast (assocUnit X Y (Z ⊗ W))
    (α_ _ _ _ ≪≫
      varTgtFirst (whiskerRightEquivCounit (assocCounit X Y Z) W) (pentagonator X Y Z W).symm) ≪≫
    α_ _ _ _

/-- `π_2(X,Y,Z,W) : a_{X,Y,Z⊗W} ⊙ (X ⊗ a^•_{Y,Z,W}) ≅ a^•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ W) ⊙ a_{X,Y⊗Z,W}`:
from `π⁻¹` by (V1) along `a_{X⊗Y,Z,W}` (counit `assocCounit`), then (V4) along `X ⊗ a_{Y,Z,W}`
(unit `whiskerLeftEquivUnit`) (the node's `π_2`; Stay's `π_2`, line 1664). -/
def pentVar₂ (X Y Z W : B) :
    assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≅
      assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W :=
  varTgtLast (whiskerLeftEquivUnit X (assocUnit Y Z W))
    (varSrcFirst (assocCounit (X ⊗ Y) Z W) (pentagonator X Y Z W).symm ≪⊗≫
      Iso.refl ((assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫
        (𝟙 X ⊗ₘ assoc Y Z W)))

/-- `π_3(X,Y,Z,W) : a_{X,Y⊗Z,W} ≅ (a^•_{X,Y,Z} ⊗ W) ⊙ a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W} ⊙ (X ⊗ a^•_{Y,Z,W})`: from
`π` by (V1) along `a_{X,Y,Z} ⊗ W`, then (V3) along `X ⊗ a_{Y,Z,W}` (the node's `π_3`; Stay's `π_3`,
line 1764). -/
def pentVar₃ (X Y Z W : B) :
    assoc X (Y ⊗ Z) W ≅
      (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) :=
  varSrcLast (whiskerLeftEquivUnit X (assocUnit Y Z W))
    (varSrcFirst (whiskerRightEquivCounit (assocCounit X Y Z) W) (pentagonator X Y Z W)) ≪⊗≫
    Iso.refl _

/-- `π_4(X,Y,Z,W) : (X ⊗ a_{Y,Z,W}) ⊙ a^•_{X,Y,Z⊗W} ⊙ a^•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ W) ≅ a^•_{X,Y⊗Z,W}`: from
`π⁻¹` by (V2) along `a_{X,Y,Z} ⊗ W` and (V4) along `X ⊗ a_{Y,Z,W}`, giving
`Θ : (a^•_{X,Y,Z} ⊗ W) ⊙ a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W} ⊙ (X ⊗ a^•_{Y,Z,W}) ≅ a_{X,Y⊗Z,W}`, then the full
reversal `Θ^•` (the node's `π_4`; Stay's `π_4`, line 1752). -/
def pentVar₄ (X Y Z W : B) :
    (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≅
      assocInv X (Y ⊗ Z) W :=
  Iso.refl _ ≪⊗≫
    fullMate
      (compCounit₂
        (compCounit₂ (whiskerRightEquivUnit (assocUnit X Y Z) W).symm
          (compCounit₂ (assocCounit (X ⊗ Y) Z W) (assocCounit X Y (Z ⊗ W))))
        (whiskerLeftEquivUnit X (assocUnit Y Z W)).symm)
      (assocUnit X (Y ⊗ Z) W)
      (varTgtLast (whiskerLeftEquivUnit X (assocUnit Y Z W))
        (varTgtFirst (whiskerRightEquivCounit (assocCounit X Y Z) W) (pentagonator X Y Z W).symm))

end PentagonatorVariations

section Cells

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-! The following eight coherence cells (inverse 2-unitors and pentagonator cells of a monoidal
bicategory) were written by G3 for `Cattrace.Bicategory.Monoidal.DualPairHomEquiv` (DAG node
`lem_dual_pair_hom_equiv`, 'node step' below refers to that node) and adopted here verbatim, in the
namespace `Cattrace.MonoidalBicategory`, because they use no dual pair and no braiding
(`coord/changes/monoidal_basic_cells.md`). -/

/-- The inverse middle 2-unitor `μ•_{X,W} : R•_X ⊗ U_W ≅ (U_X ⊗ L•_W) ⊙ a•_{X,I,W}` (node step 1,
"the variations `μ•`"): the full mate of `μ_{X,W} : R_X ⊗ U_W ≅ a_{X,I,W} ⊙ (U_X ⊗ L_W)`
(`middleTwoUnitor`) along the adjoint equivalences, with the counit of `R_X ⊗ U_W`
(`whiskerRightEquivCounit`) and the unit of `a ⊙ (U_X ⊗ L_W)` (`compUnit₂`, `assocUnit`,
`whiskerLeftEquivUnit`). -/
def runitInvTensorIso (X W : B) :
    (runitInv X ⊗ₘ 𝟙 W) ≅ (𝟙 X ⊗ₘ lunitInv W) ≫ assocInv X (unitObj B) W :=
  fullMate (whiskerRightEquivCounit ((runitEquiv B).counitApp X) W)
    (compUnit₂ (assocUnit X (unitObj B) W) (whiskerLeftEquivUnit X ((lunitEquiv B).unitApp W)))
    (middleTwoUnitor X W)

/-- The pentagonator cell `Π : a•_{X,YZ,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ⊙ a_{XY,Z,W} ≅ (U_X ⊗ a_{Y,Z,W}) ⊙
a•_{X,Y,ZW}` (node step 7 (iii)): insert the unit of `a_{X,Y,ZW}` at the end, apply `π⁻¹_{X,Y,Z,W}`
to `a_{XY,Z,W} ⊙ a_{X,Y,ZW}`, cancel `(a•_{X,Y,Z} ⊗ U_W) ⊙ (a_{X,Y,Z} ⊗ U_W)` and then
`a•_{X,YZ,W} ⊙ a_{X,YZ,W}`; written as the variation `varSrcLast` along `a_{X,Y,ZW}` of the
cancelled pasting. -/
def pentagonCell (X Y Z W : B) :
    assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≅
      (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) :=
  varSrcLast (assocUnit X Y (Z ⊗ W))
    (Iso.refl ((assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ≫
        assoc X Y (Z ⊗ W)) ≪⊗≫
      whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W))
        (pentagonator X Y Z W).symm ≪⊗≫
      whiskerLeftIso (assocInv X (Y ⊗ Z) W)
        (whiskerRightIso (whiskerRightEquivCounit (assocCounit X Y Z) W)
          (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))) ≪⊗≫
      whiskerRightIso (assocCounit X (Y ⊗ Z) W) (𝟙 X ⊗ₘ assoc Y Z W) ≪⊗≫
      Iso.refl (𝟙 X ⊗ₘ assoc Y Z W))

/-- The inverse right 2-unitor `ρ•_{Y,W} : R•_{Y ⊗ W} ≅ (U_Y ⊗ R•_W) ⊙ a•_{Y,W,I}` (node step 1, "the
variations `ρ•`"): the full mate of `ρ_{Y,W} : R_{Y ⊗ W} ≅ a_{Y,W,I} ⊙ (U_Y ⊗ R_W)` (`rightTwoUnitor`). -/
def runitInvOfTensor (Y W : B) :
    runitInv (Y ⊗ W) ≅ (𝟙 Y ⊗ₘ runitInv W) ≫ assocInv Y W (unitObj B) :=
  fullMate ((runitEquiv B).counitApp (Y ⊗ W))
    (compUnit₂ (assocUnit Y W (unitObj B)) (whiskerLeftEquivUnit Y ((runitEquiv B).unitApp W)))
    (rightTwoUnitor Y W)

/-- The pentagonator cell `Π' : a•_{X,Y,ZW} ⊙ a•_{XY,Z,W} ⊙ (a_{X,Y,Z} ⊗ U_W) ≅ (U_X ⊗ a•_{Y,Z,W}) ⊙
a•_{X,YZ,W}` (node step 11 (iii)): the full mate of `π⁻¹_{X,Y,Z,W}` along the adjoint equivalences
(the inverse of `a_{XY,Z,W} ⊙ a_{X,Y,ZW}` against the inverse of `(a ⊗ U_W) ⊙ a ⊙ (U_X ⊗ a)`),
then the cancellation of `(a•_{X,Y,Z} ⊗ U_W) ⊙ (a_{X,Y,Z} ⊗ U_W)`. -/
def pentagonCell' (X Y Z W : B) :
    assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≅
      (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W :=
  Iso.refl (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W)) ≪⊗≫
    whiskerRightIso
      (fullMate (compCounit₂ (assocCounit (X ⊗ Y) Z W) (assocCounit X Y (Z ⊗ W)))
        (compUnit₂ (whiskerRightEquivUnit (assocUnit X Y Z) W)
          (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W))))
        (pentagonator X Y Z W).symm)
      (assoc X Y Z ⊗ₘ 𝟙 W) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W)
      (whiskerRightEquivCounit (assocCounit X Y Z) W) ≪⊗≫
    Iso.refl ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W)

/-- The inverse middle 2-unitor, mirrored: `μ'_{W,X} : U_W ⊗ L•_X ≅ (R•_W ⊗ U_X) ⊙ a_{W,I,X}` (node
step 15 (i')): the full mate of the variation `U_W ⊗ L_X ≅ a•_{W,I,X} ⊙ (R_W ⊗ U_X)` of
`μ_{W,X}⁻¹` along `a_{W,I,X}`. -/
def lunitInvTensorIso (W X : B) :
    (𝟙 W ⊗ₘ lunitInv X) ≅ (runitInv W ⊗ₘ 𝟙 X) ≫ assoc W (unitObj B) X :=
  fullMate (whiskerLeftEquivCounit W ((lunitEquiv B).counitApp X))
    (compUnit₂ (assocCounit W (unitObj B) X).symm
      (whiskerRightEquivUnit ((runitEquiv B).unitApp W) X))
    (varSrcFirst (assocCounit W (unitObj B) X) (middleTwoUnitor W X).symm)

/-- The inverse left 2-unitor `λ•_{W,Y} : L•_{W ⊗ Y} ≅ (L•_W ⊗ U_Y) ⊙ a_{I,W,Y}` (node step 15
(i'')): the full mate of the variation `L_{W ⊗ Y} ≅ a•_{I,W,Y} ⊙ (L_W ⊗ U_Y)` of `λ_{W,Y}⁻¹`
(`leftTwoUnitor`) along `a_{I,W,Y}`. -/
def lunitInvOfTensor (W Y : B) :
    lunitInv (W ⊗ Y) ≅ (lunitInv W ⊗ₘ 𝟙 Y) ≫ assoc (unitObj B) W Y :=
  fullMate ((lunitEquiv B).counitApp (W ⊗ Y))
    (compUnit₂ (assocCounit (unitObj B) W Y).symm
      (whiskerRightEquivUnit ((lunitEquiv B).unitApp W) Y))
    (varSrcFirst (assocCounit (unitObj B) W Y) (leftTwoUnitor W Y).symm)

/-- The pentagonator cell `Π₂ : a_{X,YZ,W} ⊙ (U_X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,ZW} ≅ (a•_{X,Y,Z} ⊗ U_W) ⊙
a_{XY,Z,W}` (node step 15 (iii')): insert the unit of `(a_{X,Y,Z} ⊗ U_W)` in front, apply
`π_{X,Y,Z,W}`, and take the variation along `a_{X,Y,ZW}` (`varTgtLast`). -/
def pentagonCellMirror (X Y Z W : B) :
    assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≅
      (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W :=
  Iso.refl (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W)) ≪⊗≫
    varTgtLast (assocUnit X Y (Z ⊗ W))
      (Iso.refl (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≪⊗≫
        whiskerRightIso (whiskerRightEquivCounit (assocCounit X Y Z) W).symm
          (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)) ≪⊗≫
        whiskerLeftIso (assocInv X Y Z ⊗ₘ 𝟙 W) (pentagonator X Y Z W) ≪⊗≫
        Iso.refl (((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W) ≫ assoc X Y (Z ⊗ W)))

/-- The pentagonator cell `Π₂' : a_{XY,Z,W} ⊙ a_{X,Y,ZW} ⊙ (U_X ⊗ a•_{Y,Z,W}) ≅ (a_{X,Y,Z} ⊗ U_W) ⊙
a_{X,YZ,W}` (node step 15 (iii'')): the variation of `π⁻¹_{X,Y,Z,W}` along `U_X ⊗ a_{Y,Z,W}`
(`varTgtLast` with the unit of the whiskered adjoint equivalence). -/
def pentagonCellMirror' (X Y Z W : B) :
    assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≅
      (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W :=
  Iso.refl (assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ≪⊗≫
    varTgtLast (whiskerLeftEquivUnit X (assocUnit Y Z W))
      ((pentagonator X Y Z W).symm ≪⊗≫
        Iso.refl (((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫ (𝟙 X ⊗ₘ assoc Y Z W)))

end Cells

end MonoidalBicategory

end Cattrace
