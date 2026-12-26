import Equational.Hom

/-!
# The category of algebras of an equational theory

Objects carry their own operations, so distinct structures on the same type
remain distinct objects. The category fixes a carrier universe. The individual
homomorphisms and products below can also span different universes.
-/

namespace Equational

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

variable {S : Nat → (Type s)} {T : Equational.Theory S}

instance : CoeSort (Algebra.{s,u} T) (Type u) := ⟨Algebra.carrier⟩

/-- Arrows are ordinary operation-preserving functions between the two models. -/
abbrev Hom (X : Equational.Algebra.{s,u} T) (Y : Equational.Algebra.{s,v} T) :=
  Equational.Hom (Equational.Algebra.model X) (Equational.Algebra.model Y)

/-- The category of all models of the theory in the specified carrier universe. -/
abbrev category (T : Equational.Theory S) : Equational.AlgebraCategory.{max s (u+1), u} (Equational.Algebra.{s,u} T) where
  Hom := Equational.Algebra.Hom
  id X := Equational.Hom.id (Equational.Algebra.model X)
  comp := Equational.Hom.comp
  id_comp := Equational.Hom.id_comp
  comp_id := Equational.Hom.comp_id
  comp_assoc := Equational.Hom.comp_assoc

section Binary

variable {X : Equational.Algebra.{s,u} T} {Y : Equational.Algebra.{s,v} T} {Z : Equational.Algebra.{s,w} T}

def prod (X : Equational.Algebra.{s,u} T) (Y : Equational.Algebra.{s,v} T) : Equational.Algebra.{s,max u v} T :=
  ⟨X × Y, Equational.Model.prod (Equational.Algebra.model X) (Equational.Algebra.model Y)⟩

def fst (X : Equational.Algebra.{s,u} T) (Y : Equational.Algebra.{s,v} T) : Equational.Algebra.Hom (X.prod Y) X :=
  ⟨Prod.fst, fun {_} _ _ => rfl⟩

def snd (X : Equational.Algebra.{s,u} T) (Y : Equational.Algebra.{s,v} T) : Equational.Algebra.Hom (X.prod Y) Y :=
  ⟨Prod.snd, fun {_} _ _ => rfl⟩

def pair (f : Equational.Algebra.Hom Z X) (g : Equational.Algebra.Hom Z Y) : Equational.Algebra.Hom Z (X.prod Y) :=
  ⟨fun z => (f z, g z), fun {_} op xs => Prod.ext (f.map_op op xs) (g.map_op op xs)⟩

@[simp] theorem fst_pair (f : Equational.Algebra.Hom Z X) (g : Equational.Algebra.Hom Z Y) : (Equational.Hom.comp (fst X Y) (pair f g)) = f := rfl

@[simp] theorem snd_pair (f : Equational.Algebra.Hom Z X) (g : Equational.Algebra.Hom Z Y) : (Equational.Hom.comp (snd X Y) (pair f g)) = g := rfl

/-- A map into the product is uniquely determined by its two projections. -/
theorem pair_unique {f : Equational.Algebra.Hom Z X} {g : Equational.Algebra.Hom Z Y} (h : Equational.Algebra.Hom Z (X.prod Y)) (hf : (Equational.Hom.comp (fst X Y) h) = f) (hg : (Equational.Hom.comp (snd X Y) h) = g) : h = (pair f g) := by
  subst f g
  rfl

end Binary

section Indexed

variable {I : Type i} {X : I → (Equational.Algebra.{s,u} T)} {Z : Equational.Algebra.{s,v} T}

def pi (X : I → (Equational.Algebra.{s,u} T)) : Equational.Algebra.{s,max u i} T :=
  ⟨∀ (j : I), X j, Equational.Model.pi (fun j => Equational.Algebra.model (X j))⟩

def proj (X : I → (Equational.Algebra.{s,u} T)) (j : I) : Equational.Algebra.Hom (pi X) (X j) :=
  ⟨fun x => x j, fun {_} _ _ => rfl⟩

def lift (f : ∀ (j : I), Equational.Algebra.Hom Z (X j)) : Equational.Algebra.Hom Z (pi X) :=
  ⟨fun z j => (f j) z, fun {_} op xs => funext fun j => (f j).map_op op xs⟩

@[simp] theorem proj_lift (f : ∀ (j : I), Equational.Algebra.Hom Z (X j)) (j : I) : (Equational.Hom.comp (proj X j) (lift f)) = (f j) := rfl

/-- Universal property of the indexed product, including the empty family. -/
theorem lift_unique (f : ∀ (j : I), Equational.Algebra.Hom Z (X j)) (h : Equational.Algebra.Hom Z (pi X)) (hf : ∀ (j : I), (Equational.Hom.comp (proj X j) h) = (f j)) : h = (lift f) := by
  apply Equational.Hom.ext
  intro z
  funext j
  exact congrArg (fun k : Hom Z (X j) => k z) (hf j)

end Indexed

end Algebra

end Equational
