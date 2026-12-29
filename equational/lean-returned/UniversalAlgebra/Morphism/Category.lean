import UniversalAlgebra.Morphism.Hom

/-!
# The category of algebras of an equational theory

Objects carry their own operations, so distinct structures on the same type
remain distinct objects. The category fixes a carrier universe. The individual
homomorphisms and products below can also span different universes.
-/

namespace UniversalAlgebra

universe s u v w i

/-- Category data and laws using function order for composition.
The optional mathlib adapter uses the same objects and homomorphisms. -/
structure AlgebraCategory (Obj : Type u) where
  Hom : Obj → Obj → (Type v)
  id : ∀ (X : Obj), Hom X X
  comp : ∀ {X Y Z : Obj}, (Hom Y Z) → (Hom X Y) → (Hom X Z)
  id_comp : ∀ {X Y : Obj}, ∀ (f : Hom X Y), (comp (id Y) f) = f
  comp_id : ∀ {X Y : Obj}, ∀ (f : Hom X Y), (comp f (id X)) = f
  comp_assoc : ∀ {W X Y Z : Obj}, ∀ (h : Hom Y Z), ∀ (g : Hom X Y), ∀ (f : Hom W X), (comp (comp h g) f) = (comp h (comp g f))

/-- A model of a fixed theory together with its carrier. -/
structure Algebra {S : Nat → (Type s)} (T : Theory S) where
  carrier : Type u
  model : Model T carrier

namespace Algebra

variable {S : Nat → (Type s)} {T : UniversalAlgebra.Theory S}

instance : CoeSort (Algebra.{s,u} T) (Type u) := ⟨Algebra.carrier⟩

/-- Arrows are ordinary operation-preserving functions between the two models. -/
abbrev Hom (X : UniversalAlgebra.Algebra.{s,u} T) (Y : UniversalAlgebra.Algebra.{s,v} T) :=
  UniversalAlgebra.Hom (UniversalAlgebra.Algebra.model X) (UniversalAlgebra.Algebra.model Y)

/-- The category of all models of the theory in the specified carrier universe. -/
abbrev category (T : UniversalAlgebra.Theory S) : UniversalAlgebra.AlgebraCategory.{max s (u+1), u} (UniversalAlgebra.Algebra.{s,u} T) where
  Hom := UniversalAlgebra.Algebra.Hom
  id X := UniversalAlgebra.Hom.id (UniversalAlgebra.Algebra.model X)
  comp := UniversalAlgebra.Hom.comp
  id_comp := UniversalAlgebra.Hom.id_comp
  comp_id := UniversalAlgebra.Hom.comp_id
  comp_assoc := UniversalAlgebra.Hom.comp_assoc

section Binary

variable {X : UniversalAlgebra.Algebra.{s,u} T} {Y : UniversalAlgebra.Algebra.{s,v} T} {Z : UniversalAlgebra.Algebra.{s,w} T}

def prod (X : UniversalAlgebra.Algebra.{s,u} T) (Y : UniversalAlgebra.Algebra.{s,v} T) : UniversalAlgebra.Algebra.{s,max u v} T :=
  ⟨X × Y, UniversalAlgebra.Model.prod (UniversalAlgebra.Algebra.model X) (UniversalAlgebra.Algebra.model Y)⟩

def fst (X : UniversalAlgebra.Algebra.{s,u} T) (Y : UniversalAlgebra.Algebra.{s,v} T) : UniversalAlgebra.Algebra.Hom (X.prod Y) X :=
  ⟨Prod.fst, fun {_} _ _ => rfl⟩

def snd (X : UniversalAlgebra.Algebra.{s,u} T) (Y : UniversalAlgebra.Algebra.{s,v} T) : UniversalAlgebra.Algebra.Hom (X.prod Y) Y :=
  ⟨Prod.snd, fun {_} _ _ => rfl⟩

def pair (f : UniversalAlgebra.Algebra.Hom Z X) (g : UniversalAlgebra.Algebra.Hom Z Y) : UniversalAlgebra.Algebra.Hom Z (X.prod Y) :=
  ⟨fun z => (f z, g z), fun {_} op xs => Prod.ext (f.map_op op xs) (g.map_op op xs)⟩

@[simp] theorem fst_pair (f : UniversalAlgebra.Algebra.Hom Z X) (g : UniversalAlgebra.Algebra.Hom Z Y) : (UniversalAlgebra.Hom.comp (fst X Y) (pair f g)) = f := rfl

@[simp] theorem snd_pair (f : UniversalAlgebra.Algebra.Hom Z X) (g : UniversalAlgebra.Algebra.Hom Z Y) : (UniversalAlgebra.Hom.comp (snd X Y) (pair f g)) = g := rfl

/-- A map into the product is uniquely determined by its two projections. -/
theorem pair_unique {f : UniversalAlgebra.Algebra.Hom Z X} {g : UniversalAlgebra.Algebra.Hom Z Y} (h : UniversalAlgebra.Algebra.Hom Z (X.prod Y)) (hf : (UniversalAlgebra.Hom.comp (fst X Y) h) = f) (hg : (UniversalAlgebra.Hom.comp (snd X Y) h) = g) : h = (pair f g) := by
  subst f g
  rfl

end Binary

section Indexed

variable {I : Type i} {X : I → (UniversalAlgebra.Algebra.{s,u} T)} {Z : UniversalAlgebra.Algebra.{s,v} T}

def pi (X : I → (UniversalAlgebra.Algebra.{s,u} T)) : UniversalAlgebra.Algebra.{s,max u i} T :=
  ⟨∀ (j : I), X j, UniversalAlgebra.Model.pi (fun j => UniversalAlgebra.Algebra.model (X j))⟩

def proj (X : I → (UniversalAlgebra.Algebra.{s,u} T)) (j : I) : UniversalAlgebra.Algebra.Hom (pi X) (X j) :=
  ⟨fun x => x j, fun {_} _ _ => rfl⟩

def lift (f : ∀ (j : I), UniversalAlgebra.Algebra.Hom Z (X j)) : UniversalAlgebra.Algebra.Hom Z (pi X) :=
  ⟨fun z j => (f j) z, fun {_} op xs => funext fun j => (f j).map_op op xs⟩

@[simp] theorem proj_lift (f : ∀ (j : I), UniversalAlgebra.Algebra.Hom Z (X j)) (j : I) : (UniversalAlgebra.Hom.comp (proj X j) (lift f)) = (f j) := rfl

/-- Universal property of the indexed product, including the empty family. -/
theorem lift_unique (f : ∀ (j : I), UniversalAlgebra.Algebra.Hom Z (X j)) (h : UniversalAlgebra.Algebra.Hom Z (pi X)) (hf : ∀ (j : I), (UniversalAlgebra.Hom.comp (proj X j) h) = (f j)) : h = (lift f) := by
  apply UniversalAlgebra.Hom.ext
  intro z
  funext j
  exact congrArg (fun k : Hom Z (X j) => k z) (hf j)

end Indexed

end Algebra

end UniversalAlgebra
