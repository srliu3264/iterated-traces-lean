import Cattrace.DoubleCategory.FunctorConstructions
import Cattrace.DoubleCategory.ThetaFunctorConstraints
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# The constructions of double functors are double functors and compose strictly

DAG node `lem_double_functor_constructions_axioms` (the statement part of
`def_double_functor_constructions`): the identity, composite, pairing, projections, product, twist and
constant double functors of `Cattrace.DoubleCategory.Functor`, `Prod` and `FunctorConstructions` are
double functors (their structure fields), and they satisfy the equations of the strict 2-category
`Dbl` of Shulman's line 346 *with their constraints*:

* (a) `DoubleFunctor.id`, `DoubleFunctor.comp` (Functor.lean) — nothing to add;
* (b) `comp_assoc`, `id_comp`, `comp_id`: composition is strictly associative and unital;
* (c) `fst_comp_pair`, `snd_comp_pair`, `pair_eta` (uniqueness of the pairing), `twist_comp_twist`;
  `prod_eq_pair` is in `FunctorConstructions`;
* (d) `DoubleFunctor.const` (Functor.lean) is a double functor; the terminal double category on
  Mathlib's `Discrete PUnit`, the unique functor `bang D₀` to it, the functor `ofObj I := const _ I`
  picking an object, and `bang_comp_ofObj : c_I = I ∘ !`.

All of them are proved through `DoubleFunctor.ext`, the extensionality principle for double functors
stated here (and not in `Functor.lean`, so that nothing is rebuilt): two double functors with the same
underlying functor and the same action on horizontal 1-cells, on squares (at the literal boundary; the
other boundaries follow through `mapSq_eq_cast`) and the same constraints are equal — the remaining
fields are proofs. The hypotheses are `HEq`s because the fields live over `toFunctor`; a user whose
data agree definitionally supplies `HEq.rfl`, and `heq_of_eq` otherwise.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂ w₃ v₃' v₃ u₃ w₄ v₄' v₄ u₄ t

open CategoryTheory

namespace Cattrace.DoubleFunctor

open DoubleCategory DoubleCategoryStruct

section Ext

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

/-- Extensionality for double functors: `F = G` when `F₀ = G₀` and the actions on horizontal 1-cells,
on squares over the literal boundary, and the two constraints agree (as `HEq`s, the types depending on
`F₀`). The action on squares over every other boundary then agrees too (`mapSq_eq_cast`), and the
remaining fields are proofs. -/
theorem ext {F G : DoubleFunctor D₀ E₀} (h₀ : F.toFunctor = G.toFunctor)
    (h₁ : ∀ {A B : D₀} (M : Hor A B), HEq (F.mapHor M) (G.mapHor M))
    (h₂ : ∀ {A B C D : D₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B} {N : Hor C D} (α : Sq f g M N),
      HEq (F.mapSq α rfl rfl) (G.mapSq α rfl rfl))
    (h₃ : ∀ A : D₀, HEq (F.mapUnit A) (G.mapUnit A))
    (h₄ : ∀ {A B C : D₀} (M : Hor A B) (N : Hor B C), HEq (F.mapHcomp M N) (G.mapHcomp M N)) :
    F = G := by
  have h₂' : ∀ {A B C D : D₀} {f : A ⟶ C} {g : B ⟶ D} {M : Hor A B} {N : Hor C D} (α : Sq f g M N)
      {f' : F.obj A ⟶ F.obj C} {g' : F.obj B ⟶ F.obj D} (hf : F.map f = f') (hg : F.map g = g')
      {f'' : G.obj A ⟶ G.obj C} {g'' : G.obj B ⟶ G.obj D} (hf' : G.map f = f'') (hg' : G.map g = g''),
      HEq (F.mapSq α hf hg) (G.mapSq α hf' hg') := by
    intro A B C D f g M N α f' g' hf hg f'' g'' hf' hg'
    rw [F.mapSq_eq_cast α hf hg, G.mapSq_eq_cast α hf' hg']
    exact ((Sq.cast_heq hf hg _).trans (h₂ α)).trans (Sq.cast_heq hf' hg' _).symm
  obtain ⟨F₀, FH, FS, _, _, FU, FC, _, _, _, _, _⟩ := F
  obtain ⟨G₀, GH, GS, _, _, GU, GC, _, _, _, _, _⟩ := G
  dsimp only at h₀
  subst h₀
  have eH : @FH = @GH := by
    funext A B M
    exact eq_of_heq (h₁ M)
  subst eH
  have eS : @FS = @GS := by
    funext A B C D f g M N α f' g' hf hg
    exact eq_of_heq (h₂' α hf hg hf hg)
  subst eS
  have eU : FU = GU := by
    funext A
    exact eq_of_heq (h₃ A)
  subst eU
  have eC : @FC = @GC := by
    funext A B C M N
    exact eq_of_heq (h₄ M N)
  subst eC
  rfl

end Ext

section Comp

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]
  {K₀ : Type u₃} [Category.{v₃} K₀] [DoubleCategory.{w₃, v₃'} K₀]
  {L₀ : Type u₄} [Category.{v₄} L₀] [DoubleCategory.{w₄, v₄'} L₀]

/-- A composite on globular squares: `(G ∘ F)(α) = G(F(α))`. -/
theorem comp_mapG (F : DoubleFunctor D₀ E₀) (G : DoubleFunctor E₀ K₀) {A B : D₀} {M N : Hor A B}
    (α : Sq (𝟙 A) (𝟙 B) M N) : (F.comp G).mapG α = G.mapG (F.mapG α) :=
  mapSq_mapSq_rfl F G α _ _

/-- A composite on globular isomorphisms: `(G ∘ F)(e) = G(F(e))`. -/
theorem comp_mapGlobularIso (F : DoubleFunctor D₀ E₀) (G : DoubleFunctor E₀ K₀) {A B : D₀}
    {M N : Hor A B} (e : GlobularIso M N) :
    (F.comp G).mapGlobularIso e = G.mapGlobularIso (F.mapGlobularIso e) :=
  GlobularIso.ext (comp_mapG F G e.hom)

/-- `F` on a composite of globular isomorphisms. -/
theorem mapGlobularIso_trans (F : DoubleFunctor D₀ E₀) {A B : D₀} {M N P : Hor A B}
    (e : GlobularIso M N) (e' : GlobularIso N P) :
    F.mapGlobularIso (e.trans e') = (F.mapGlobularIso e).trans (F.mapGlobularIso e') :=
  GlobularIso.ext (by
    rw [mapGlobularIso_hom, GlobularIso.trans_hom, GlobularIso.trans_hom, mapGlobularIso_hom,
      mapGlobularIso_hom, mapG_gcomp])

/-- `F` on an identity globular isomorphism. -/
theorem mapGlobularIso_refl (F : DoubleFunctor D₀ E₀) {A B : D₀} (M : Hor A B) :
    F.mapGlobularIso (GlobularIso.refl M) = GlobularIso.refl (F.mapHor M) :=
  GlobularIso.ext (by rw [mapGlobularIso_hom, GlobularIso.refl_hom, mapG_idSq, GlobularIso.refl_hom])

/-- **(b) Associativity of composition, with constraints**: `(H ∘ G) ∘ F = H ∘ (G ∘ F)` as double
functors (node `lem_double_functor_constructions_axioms` (b), step 2): the data agree definitionally,
and `((H ∘ G) ∘ F)_U = H_U then H(G_U) then H(G(F_U)) = H_U then H(G_U then G(F_U)) = (H ∘ (G ∘ F))_U`
since `H` is a functor on squares (`mapG_gcomp`); likewise for `(−)_⊙`. -/
theorem comp_assoc (F : DoubleFunctor D₀ E₀) (G : DoubleFunctor E₀ K₀) (H : DoubleFunctor K₀ L₀) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    (fun A => heq_of_eq (GlobularIso.ext (by
      show gcomp (H.mapUnit _).hom (H.mapG (gcomp (G.mapUnit _).hom (G.mapG (F.mapUnit A).hom))) =
        gcomp (gcomp (H.mapUnit _).hom (H.mapG (G.mapUnit _).hom))
          ((G.comp H).mapG (F.mapUnit A).hom)
      rw [comp_mapG, mapG_gcomp]
      exact (gcomp_assoc _ _ _).symm)))
    (fun M N => heq_of_eq (GlobularIso.ext (by
      show gcomp (H.mapHcomp _ _).hom
          (H.mapG (gcomp (G.mapHcomp _ _).hom (G.mapG (F.mapHcomp M N).hom))) =
        gcomp (gcomp (H.mapHcomp _ _).hom (H.mapG (G.mapHcomp _ _).hom))
          ((G.comp H).mapG (F.mapHcomp M N).hom)
      rw [comp_mapG, mapG_gcomp]
      exact (gcomp_assoc _ _ _).symm)))

/-- **(b) Left unit**: `F ∘ 1_D = F` with constraints (`(F ∘ 1)_U = F_U then F(1) = F_U`). In this
project's order of arguments the identity comes first: `(id D₀).comp F`. -/
theorem id_comp (F : DoubleFunctor D₀ E₀) : (id D₀).comp F = F :=
  ext rfl (fun _ => HEq.rfl)
    (fun α => heq_of_eq (by
      show F.mapSq (vcomp α (idSq _) _ _) rfl rfl = F.mapSq α rfl rfl
      exact congrArg (fun x => F.mapSq x rfl rfl) (DoubleCategory.vcomp_id α)))
    (fun A => heq_of_eq (GlobularIso.ext (by
      show gcomp (F.mapUnit A).hom (F.mapG (GlobularIso.refl (DoubleCategoryStruct.unit A)).hom) =
        (F.mapUnit A).hom
      rw [GlobularIso.refl_hom, mapG_idSq, gcomp_id])))
    (fun M N => heq_of_eq (GlobularIso.ext (by
      show gcomp (F.mapHcomp M N).hom (F.mapG (GlobularIso.refl (M ⊙ N)).hom) = (F.mapHcomp M N).hom
      rw [GlobularIso.refl_hom, mapG_idSq, gcomp_id])))

/-- **(b) Right unit**: `1_E ∘ F = F` with constraints (`(1 ∘ F)_U = 1 then F_U = F_U`). -/
theorem comp_id (F : DoubleFunctor D₀ E₀) : F.comp (id E₀) = F :=
  ext rfl (fun _ => HEq.rfl)
    (fun α => heq_of_eq (by
      show vcomp (F.mapSq α rfl rfl) (idSq _) _ _ = F.mapSq α rfl rfl
      exact DoubleCategory.vcomp_id _))
    (fun A => heq_of_eq (GlobularIso.ext (by
      show gcomp (idSq _) (vcomp (F.mapUnit A).hom (idSq _) _ _) = (F.mapUnit A).hom
      rw [DoubleCategory.vcomp_id, id_gcomp])))
    (fun M N => heq_of_eq (GlobularIso.ext (by
      show gcomp (idSq _) (vcomp (F.mapHcomp M N).hom (idSq _) _ _) = (F.mapHcomp M N).hom
      rw [DoubleCategory.vcomp_id, id_gcomp])))

end Comp

section Prod

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]
  {K₀ : Type u₃} [Category.{v₃} K₀] [DoubleCategory.{w₃, v₃'} K₀]

/-- **(c)** `π₁ ∘ (F, G) = F` with constraints (node step 3): the projection has identity constraints
and acts on the pairs of squares by the first component. -/
theorem fst_comp_pair (F : DoubleFunctor K₀ D₀) (G : DoubleFunctor K₀ E₀) :
    (pair F G).comp (fst D₀ E₀) = F :=
  ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    (fun A => heq_of_eq (GlobularIso.ext (by
      show gcomp (idSq _) (F.mapUnit A).hom = (F.mapUnit A).hom
      exact id_gcomp _)))
    (fun M N => heq_of_eq (GlobularIso.ext (by
      show gcomp (idSq _) (F.mapHcomp M N).hom = (F.mapHcomp M N).hom
      exact id_gcomp _)))

/-- **(c)** `π₂ ∘ (F, G) = G` with constraints. -/
theorem snd_comp_pair (F : DoubleFunctor K₀ D₀) (G : DoubleFunctor K₀ E₀) :
    (pair F G).comp (snd D₀ E₀) = G :=
  ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    (fun A => heq_of_eq (GlobularIso.ext (by
      show gcomp (idSq _) (G.mapUnit A).hom = (G.mapUnit A).hom
      exact id_gcomp _)))
    (fun M N => heq_of_eq (GlobularIso.ext (by
      show gcomp (idSq _) (G.mapHcomp M N).hom = (G.mapHcomp M N).hom
      exact id_gcomp _)))

/-- **(c) Uniqueness of the pairing**: a double functor into `D × E` is the pairing of its two
projections, `(π₁ ∘ P, π₂ ∘ P) = P` with constraints (node step 3: "(F, F') the unique double functor
with these projections"). -/
theorem pair_eta (P : DoubleFunctor K₀ (D₀ × E₀)) :
    pair (P.comp (fst D₀ E₀)) (P.comp (snd D₀ E₀)) = P :=
  ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    (fun A => heq_of_eq (GlobularIso.ext (Prod.ext
      (by
        show gcomp (idSq _) (P.mapUnit A).hom.1 = (P.mapUnit A).hom.1
        exact id_gcomp _)
      (by
        show gcomp (idSq _) (P.mapUnit A).hom.2 = (P.mapUnit A).hom.2
        exact id_gcomp _))))
    (fun M N => heq_of_eq (GlobularIso.ext (Prod.ext
      (by
        show gcomp (idSq _) (P.mapHcomp M N).hom.1 = (P.mapHcomp M N).hom.1
        exact id_gcomp _)
      (by
        show gcomp (idSq _) (P.mapHcomp M N).hom.2 = (P.mapHcomp M N).hom.2
        exact id_gcomp _))))

/-- **(c)** `τ ∘ τ = 1_{D × E}` as double functors with constraints (node step 3), from the pointwise
lemmas `twist_comp_twist_*` of `FunctorConstructions`. -/
theorem twist_comp_twist : (twist D₀ E₀).comp (twist E₀ D₀) = id (D₀ × E₀) :=
  ext rfl (fun _ => HEq.rfl)
    (fun α => heq_of_eq (by
      show α = vcomp α (idSq _) _ _
      exact (DoubleCategory.vcomp_id α).symm))
    (fun A => heq_of_eq (twist_comp_twist_mapUnit A))
    (fun M N => heq_of_eq (twist_comp_twist_mapHcomp M N))

end Prod

section Terminal

/-- The terminal double category `*` (node step 5: "one object, one vertical 1-morphism, one horizontal
1-cell `U_*`, one square"), on Mathlib's terminal category `Discrete PUnit`: one horizontal 1-cell and
one square (`PUnit`), every operation the unique one (the data, `terminalStruct`), every axiom `rfl`
(`terminal`). All three universes are `t`, so that the instances are determined by their type. -/
instance _root_.Cattrace.DoubleCategory.terminalStruct :
    DoubleCategoryStruct.{t, t} (Discrete PUnit.{t + 1}) where
  Hor _ _ := PUnit.{t + 1}
  Sq _ _ _ _ := PUnit.{t + 1}
  idSq _ := ⟨⟩
  vcomp _ _ _ _ := ⟨⟩
  unit _ := ⟨⟩
  unitSq _ := ⟨⟩
  hcomp _ _ := ⟨⟩
  hcompSq _ _ := ⟨⟩

/-- The axioms of the terminal double category: every equation is between terms of `PUnit`. -/
instance _root_.Cattrace.DoubleCategory.terminal : DoubleCategory.{t, t} (Discrete PUnit.{t + 1}) where
  vcomp_id := by intros; rfl
  id_vcomp := by intros; rfl
  vcomp_assoc := by intros; rfl
  unitSq_id := by intros; rfl
  unitSq_comp := by intros; rfl
  hcompSq_id := by intros; rfl
  hcompSq_vcomp := by intros; rfl
  associator := fun _ _ _ => ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  leftUnitor := fun _ => ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  rightUnitor := fun _ => ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  associator_naturality := by intros; rfl
  leftUnitor_naturality := by intros; rfl
  rightUnitor_naturality := by intros; rfl
  pentagon := by intros; rfl
  triangle := by intros; rfl

variable (D₀ : Type u₁) [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]

/-- The unique double functor `! : D → *` to the terminal double category (node step 5): everything to
the unique datum; `!_U = 1` and `!_⊙ = 1` are forced. -/
def bang : DoubleFunctor D₀ (Discrete PUnit.{t + 1}) where
  toFunctor := (Functor.const D₀).obj ⟨PUnit.unit⟩
  mapHor _ := ⟨⟩
  mapSq := by
    intros
    exact ⟨⟩
  mapSq_id := by intros; rfl
  mapSq_vcomp := by intros; rfl
  mapUnit _ := GlobularIso.refl _
  mapHcomp := fun _ _ => GlobularIso.refl _
  mapUnit_naturality := by intros; rfl
  mapHcomp_naturality := by intros; rfl
  map_associator := by intros; rfl
  map_leftUnitor := by intros; rfl
  map_rightUnitor := by intros; rfl

variable {D₀}
variable {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

/-- Shulman's unit functor `I : * → E` picking an object `I` (Definition 2.9, line 358), with
`I_U = 1_{U_I}` and `I_⊙ = l_{U_I}` (the values forced by the unpacked convention of
`def_monoidal_double_category` (2), the unit of `D₁` being `U_I`): the constant double functor at `I`
on the terminal double category. For a monoidal double category, `I := 𝟙_ E₀`. -/
def ofObj (I : E₀) : DoubleFunctor (Discrete PUnit.{t + 1}) E₀ := const (Discrete PUnit.{t + 1}) I

theorem ofObj_mapUnit (I : E₀) (X : Discrete PUnit.{t + 1}) :
    (ofObj I).mapUnit X = GlobularIso.refl (DoubleCategoryStruct.unit I) := rfl

theorem ofObj_mapHcomp (I : E₀) {X Y Z : Discrete PUnit.{t + 1}} (M : Hor X Y) (N : Hor Y Z) :
    (ofObj I).mapHcomp M N = leftUnitor (DoubleCategoryStruct.unit I) := rfl

/-- **(d)** `c_I = I ∘ !` as double functors with constraints (node step 5): the constant functor at `I`
is the composite of `!` with the functor picking `I`; the data agree definitionally and the constraints
`1 then I(1) = 1`, `l_{U_I} then I(1) = l_{U_I}`. -/
theorem bang_comp_ofObj (I : E₀) : (bang.{w₁, v₁', v₁, u₁, t} D₀).comp (ofObj I) = const D₀ I :=
  ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    (fun A => heq_of_eq (GlobularIso.ext (by
      show gcomp (idSq (DoubleCategoryStruct.unit I))
        (vcomp (idSq (DoubleCategoryStruct.unit I)) (idSq (DoubleCategoryStruct.unit I)) _ _) =
        idSq (DoubleCategoryStruct.unit I)
      rw [DoubleCategory.vcomp_id, gcomp_id])))
    (fun M N => heq_of_eq (GlobularIso.ext (by
      show gcomp (leftUnitor (DoubleCategoryStruct.unit I)).hom
        (vcomp (idSq (DoubleCategoryStruct.unit I)) (idSq (DoubleCategoryStruct.unit I)) _ _) =
        (leftUnitor (DoubleCategoryStruct.unit I)).hom
      rw [DoubleCategory.vcomp_id, gcomp_id])))

end Terminal

end Cattrace.DoubleFunctor
