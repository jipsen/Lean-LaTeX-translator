import Mathlib.Order.Hom.Lattice
import Mathlib.Order.PFilter
import Mathlib.Order.Sublattice
import Mathlib.Algebra.Group.Defs

/-!
A sample written to test the format: a few facts on residuated lattices, filters, sublattices and
homomorphisms, to try the wording for subsets and maps.
-/

universe u v

/-!
### Residuated lattices
-/

/-- A residuated lattice is a lattice with a monoid operation that has both residuals. -/
class ResiduatedLattice (α : Type u) extends Lattice α, Monoid α where
  /-- the left residual -/
  ld : α → α → α
  /-- the right residual -/
  rd : α → α → α
  le_ld_iff : ∀ a b c : α, b ≤ ld a c ↔ a * b ≤ c
  le_rd_iff : ∀ a b c : α, a ≤ rd c b ↔ a * b ≤ c

namespace ResiduatedLattice

theorem mul_ld_le {α : Type u} [ResiduatedLattice α] (a b : α) :
    a * ResiduatedLattice.ld a b ≤ b :=
  (le_ld_iff a (ld a b) b).1 le_rfl

theorem mul_le_mul_left {α : Type u} [ResiduatedLattice α] {a b : α}
    (h : a ≤ b) (c : α) :
    c * a ≤ c * b :=
  (le_ld_iff c a (c * b)).1 (h.trans ((le_ld_iff c b (c * b)).2 le_rfl))

/- Multiplication distributes over joins. The proof uses only that $a\cdot x\le y$ and
$x\le a\backslash y$ say the same. -/

theorem mul_sup {α : Type u} [ResiduatedLattice α] (a b c : α) :
    a * (b ⊔ c) = a * b ⊔ a * c := by
  apply le_antisymm
  · exact (le_ld_iff _ _ _).1 (sup_le ((le_ld_iff _ _ _).2 le_sup_left) ((le_ld_iff _ _ _).2 le_sup_right))
  · exact sup_le (mul_le_mul_left le_sup_left a) (mul_le_mul_left le_sup_right a)

theorem ld_inf {α : Type u} [ResiduatedLattice α] (a b c : α) :
    ResiduatedLattice.ld a (b ⊓ c) = ResiduatedLattice.ld a b ⊓ ResiduatedLattice.ld a c := by
  apply le_antisymm
  · exact le_inf ((le_ld_iff _ _ _).2 ((mul_ld_le _ _).trans inf_le_left))
      ((le_ld_iff _ _ _).2 ((mul_ld_le _ _).trans inf_le_right))
  · exact (le_ld_iff _ _ _).2 (le_inf ((mul_le_mul_left inf_le_left a).trans (mul_ld_le _ _))
      ((mul_le_mul_left inf_le_right a).trans (mul_ld_le _ _)))

theorem one_ld {α : Type u} [ResiduatedLattice α] (a : α) :
    ResiduatedLattice.ld 1 a = a := by
  apply le_antisymm
  · simpa using mul_ld_le 1 a
  · exact (le_ld_iff _ _ _).2 (by simp)

end ResiduatedLattice

/-!
### Subsets, filters and sublattices
-/

theorem inf_le_of_forall_mem {α : Type u} [SemilatticeInf α] {s : Set α}
    {a : α} (h : ∀ x ∈ s, x ≤ a) {x y : α} (hx : x ∈ s) :
    x ⊓ y ≤ a :=
  inf_le_left.trans (h x hx)

theorem filter_inf_mem_iff {α : Type u} [SemilatticeInf α]
    (F : Order.PFilter α) (a b : α) :
    a ⊓ b ∈ F ↔ a ∈ F ∧ b ∈ F :=
  Order.PFilter.inf_mem_iff

theorem sublattice_mem {α : Type u} [Lattice α] (S : Sublattice α)
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) :
    a ⊔ b ∈ S :=
  S.supClosed ha hb

/-!
### Homomorphisms
-/

theorem hom_sup {α : Type u} {β : Type v} [Lattice α] [Lattice β]
    (f : LatticeHom α β) (a b : α) :
    f (a ⊔ b) = f a ⊔ f b :=
  map_sup f a b

theorem hom_monotone {α : Type u} {β : Type v} [Lattice α] [Lattice β]
    (f : LatticeHom α β) :
    ∀ a b : α, a ≤ b → f a ≤ f b :=
  fun a b h => by rw [← sup_eq_right, ← map_sup, sup_eq_right.2 h]

theorem sublattice_isLattice {α : Type u} [Lattice α] (S : Sublattice α)
    (x : { x : α // x ∈ S }) :
    x ⊔ x = x :=
  sup_idem x

