import Equational.Core

/-!
# Terms on arbitrary generators and equational deduction

Each defining identity still has its original finite context. Substituting
terms for those variables lets the same theory act on any generator type.
The deduction rules include all substitution instances of the axioms.
Substitution in an entire derivation is then an admissible rule.
-/

namespace Equational

universe s u v w

variable {S : Nat → (Type s)} {X : Type u} {Y : Type v} {Z : Type w} {A : Type v} {B : Type w} {n : Nat}

/-- Finitary terms with variables ranging over an arbitrary type. -/
inductive TermOn (S : Nat → (Type s)) (X : Type u) where
  | var (x : X)
  | app {n : Nat} (f : S n) (args : (Fin n) → (TermOn S X))

instance TermOn.ops : Ops S (TermOn S X) where
  act := TermOn.app

/-- Replace each variable of a defining term by a term on X. -/
def Term.instantiate (σ : (Fin n) → (TermOn S X)) (t : Term S n) : TermOn S X :=
  eval σ t

namespace TermOn

def eval [Equational.Ops S A] (ρ : X → A) : (Equational.TermOn S X) → A
  | var x => ρ x
  | app f ts => Equational.Ops.act f (fun j => eval ρ (ts j))

def subst (σ : X → (Equational.TermOn S Y)) (t : Equational.TermOn S X) : Equational.TermOn S Y :=
  eval σ t

theorem eval_preserves [Equational.Ops S A] (ρ : X → A) : Equational.Preserves S (eval ρ : (Equational.TermOn S X) → A) :=
  fun {_} _ _ => rfl

theorem map_eval [Equational.Ops S A] [Equational.Ops S B] (h : A → B) (hh : Equational.Preserves S h) (ρ : X → A) (t : Equational.TermOn S X) : (h (eval ρ t)) = (eval (h ∘ ρ) t) := by
  induction t with
  | var => rfl
  | app f ts ih =>
    exact (hh f (fun j => eval ρ (ts j))).trans (congrArg (Ops.act f) (funext ih))

theorem eval_instantiate [Equational.Ops S A] (ρ : X → A) (σ : (Fin n) → (Equational.TermOn S X)) (t : Equational.Term S n) : (eval ρ (Equational.Term.instantiate σ t)) = (Equational.eval ((eval ρ) ∘ σ) t) :=
  Equational.map_eval _ (eval_preserves ρ) σ t

theorem eval_subst {D : Type w} [Equational.Ops S D] (ρ : Y → D) (σ : X → (Equational.TermOn S Y)) (t : Equational.TermOn S X) : (eval ρ (subst σ t)) = (eval ((eval ρ) ∘ σ) t) :=
  map_eval _ (eval_preserves ρ) σ t

@[simp] theorem subst_var (σ : X → (Equational.TermOn S Y)) (x : X) : (subst σ (var x)) = (σ x) := rfl

@[simp] theorem subst_id (t : Equational.TermOn S X) : (subst var t) = t := by
  induction t with
  | var => rfl
  | app f ts ih => exact congrArg (app f) (funext ih)

theorem subst_subst (σ : X → (Equational.TermOn S Y)) (τ : Y → (Equational.TermOn S Z)) (t : Equational.TermOn S X) : (subst τ (subst σ t)) = (subst ((subst τ) ∘ σ) t) :=
  eval_subst τ σ t

theorem subst_instantiate (τ : X → (Equational.TermOn S Y)) (σ : (Fin n) → (Equational.TermOn S X)) (t : Equational.Term S n) : (subst τ (Equational.Term.instantiate σ t)) = (Equational.Term.instantiate ((subst τ) ∘ σ) t) :=
  eval_instantiate τ σ t

end TermOn

/-- Equational proofs, with arbitrary simultaneous instantiation of axioms. -/
inductive Derives {S : Nat → (Type s)} (T : Theory S) {X : Type u} : (TermOn S X) → (TermOn S X) → Prop where
  | axiom_ {n : Nat} {l r : Term S n} (e : T n l r) (σ : (Fin n) → (TermOn S X)) : Derives T (Term.instantiate σ l) (Term.instantiate σ r)
  | refl (t : TermOn S X) : Derives T t t
  | symm {p q : TermOn S X} : (Derives T p q) → (Derives T q p)
  | trans {p q r : TermOn S X} : (Derives T p q) → (Derives T q r) → (Derives T p r)
  | congr {n : Nat} (f : S n) {p q : (Fin n) → (TermOn S X)} (h : ∀ (i : Fin n), Derives T (p i) (q i)) : Derives T (TermOn.app f p) (TermOn.app f q)

namespace Derives

variable {T U : Equational.Theory S} {l r : Equational.TermOn S X}

/-- A proof remains valid after substituting terms in a new variable type. -/
theorem subst (d : Equational.Derives T l r) (σ : X → (Equational.TermOn S Y)) : Equational.Derives T (Equational.TermOn.subst σ l) (Equational.TermOn.subst σ r) := by
  induction d with
  | axiom_ e τ =>
    rw [TermOn.subst_instantiate, TermOn.subst_instantiate]
    exact .axiom_ e _
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr f _ ih => exact .congr f ih

theorem mono (d : Equational.Derives T l r) (incl : ∀ ⦃m : Nat⦄, ∀ ⦃a b : Equational.Term S m⦄, (T m a b) → (U m a b)) : Equational.Derives U l r := by
  induction d with
  | axiom_ e τ => exact .axiom_ (incl e) τ
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr f _ ih => exact .congr f ih

/-- Every derivation is valid under every valuation in every model,
independently of the universes of the signature, variables and carrier. -/
theorem sound (d : Equational.Derives T l r) (a : Equational.Model T A) (ρ : X → A) : (@Equational.TermOn.eval _ _ A (Equational.Model.ops a) ρ l) = (@Equational.TermOn.eval _ _ A (Equational.Model.ops a) ρ r) := by
  letI := a.ops
  induction d with
  | axiom_ e τ =>
    rw [TermOn.eval_instantiate, TermOn.eval_instantiate]
    exact @Models.holds S T A a.ops a.laws _ _ _ e _
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr f _ ih => exact congrArg (Ops.act f) (funext ih)

end Derives

end Equational
