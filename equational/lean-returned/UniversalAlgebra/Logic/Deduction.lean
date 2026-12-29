import UniversalAlgebra.Basic.Core

/-!
# Terms on arbitrary generators and equational deduction

Each defining identity still has its original finite context. Substituting
terms for those variables lets the same theory act on any generator type.
The deduction rules include all substitution instances of the axioms.
Substitution in an entire derivation is then an admissible rule.
-/

namespace UniversalAlgebra

universe s u v w

variable {S : Nat → (Type s)} {X : Type u} {Y : Type v} {Z : Type w} {A : Type v} {B : Type w} {n : Nat}

/-- Replace each variable of a defining term by a term on X. -/
def Term.instantiate (σ : (Fin n) → (TermOn S X)) (t : Term S n) : TermOn S X :=
  eval σ t

namespace TermOn

def subst (σ : X → (UniversalAlgebra.TermOn S Y)) (t : UniversalAlgebra.TermOn S X) : UniversalAlgebra.TermOn S Y :=
  eval σ t

theorem eval_preserves [UniversalAlgebra.Ops S A] (ρ : X → A) : UniversalAlgebra.Preserves S (eval ρ : (UniversalAlgebra.TermOn S X) → A) :=
  fun {_} _ _ => rfl

theorem eval_instantiate [UniversalAlgebra.Ops S A] (ρ : X → A) (σ : (Fin n) → (UniversalAlgebra.TermOn S X)) (t : UniversalAlgebra.Term S n) : (eval ρ (UniversalAlgebra.Term.instantiate σ t)) = (UniversalAlgebra.eval ((eval ρ) ∘ σ) t) :=
  UniversalAlgebra.map_eval _ (eval_preserves ρ) σ t

theorem eval_subst {D : Type w} [UniversalAlgebra.Ops S D] (ρ : Y → D) (σ : X → (UniversalAlgebra.TermOn S Y)) (t : UniversalAlgebra.TermOn S X) : (eval ρ (subst σ t)) = (eval ((eval ρ) ∘ σ) t) :=
  map_eval _ (eval_preserves ρ) σ t

@[simp] theorem subst_var (σ : X → (UniversalAlgebra.TermOn S Y)) (x : X) : (subst σ (var x)) = (σ x) := rfl

@[simp] theorem subst_id (t : UniversalAlgebra.TermOn S X) : (subst var t) = t := by
  induction t with
  | var => rfl
  | app f ts ih => exact congrArg (app f) (funext ih)

theorem subst_subst (σ : X → (UniversalAlgebra.TermOn S Y)) (τ : Y → (UniversalAlgebra.TermOn S Z)) (t : UniversalAlgebra.TermOn S X) : (subst τ (subst σ t)) = (subst ((subst τ) ∘ σ) t) :=
  eval_subst τ σ t

theorem subst_instantiate (τ : X → (UniversalAlgebra.TermOn S Y)) (σ : (Fin n) → (UniversalAlgebra.TermOn S X)) (t : UniversalAlgebra.Term S n) : (subst τ (UniversalAlgebra.Term.instantiate σ t)) = (UniversalAlgebra.Term.instantiate ((subst τ) ∘ σ) t) :=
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

variable {T U : UniversalAlgebra.Theory S} {l r : UniversalAlgebra.TermOn S X}

/-- A proof remains valid after substituting terms in a new variable type. -/
theorem subst (d : UniversalAlgebra.Derives T l r) (σ : X → (UniversalAlgebra.TermOn S Y)) : UniversalAlgebra.Derives T (UniversalAlgebra.TermOn.subst σ l) (UniversalAlgebra.TermOn.subst σ r) := by
  induction d with
  | axiom_ e τ =>
    rw [TermOn.subst_instantiate, TermOn.subst_instantiate]
    exact .axiom_ e _
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr f _ ih => exact .congr f ih

theorem mono (d : UniversalAlgebra.Derives T l r) (incl : ∀ ⦃m : Nat⦄, ∀ ⦃a b : UniversalAlgebra.Term S m⦄, (T m a b) → (U m a b)) : UniversalAlgebra.Derives U l r := by
  induction d with
  | axiom_ e τ => exact .axiom_ (incl e) τ
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr f _ ih => exact .congr f ih

/-- Every derivation is valid under every valuation in every model,
independently of the universes of the signature, variables and carrier. -/
theorem sound (d : UniversalAlgebra.Derives T l r) (a : UniversalAlgebra.Model T A) (ρ : X → A) : (@UniversalAlgebra.TermOn.eval _ _ A (UniversalAlgebra.Model.ops a) ρ l) = (@UniversalAlgebra.TermOn.eval _ _ A (UniversalAlgebra.Model.ops a) ρ r) := by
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

end UniversalAlgebra
