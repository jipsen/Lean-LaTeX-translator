import UniversalAlgebra.Logic.Deduction
import UniversalAlgebra.Congruence.Quotient
import UniversalAlgebra.Morphism.Category

/-!
# Free algebras on an arbitrary type of generators

The raw term algebra need not satisfy the theory. We first form its quotient
in the empty theory of the same signature. The proof system supplies both
a congruence on terms and the proof that the quotient satisfies all axioms.
-/

namespace UniversalAlgebra

universe s u v

variable {S : Nat → (Type s)} {T : Theory S} {X : Type u} {A : Type v}

namespace Free

/-- The signature alone, with no identities assumed. -/
def noLaws (S : Nat → (Type s)) : UniversalAlgebra.Theory S :=
  fun _ _ _ => False

/-- View an interpretation as a model of the empty theory. -/
def raw (ops : UniversalAlgebra.Ops S A) : UniversalAlgebra.Model (noLaws S) A :=
  ⟨ops, ⟨fun {_ _ _} h => False.elim h⟩⟩

/-- Derivability is a congruence on the absolutely free term algebra. -/
def congruence (T : UniversalAlgebra.Theory S) (X : Type u) : UniversalAlgebra.Congruence (raw (inferInstance : UniversalAlgebra.Ops S (UniversalAlgebra.TermOn S X))) where
  r := UniversalAlgebra.Derives T
  iseqv := ⟨Derives.refl, Derives.symm, Derives.trans⟩
  compatible f _ _ h := Derives.congr f h

end Free

/-- Terms on `X` modulo provable equality in `T`. -/
abbrev Free (T : Theory S) (X : Type u) : Type (max s u) :=
  Congruence.Quotient (Free.congruence T X)

namespace Free

/-- The equivalence class of a term. -/
def ofTerm (T : UniversalAlgebra.Theory S) (t : UniversalAlgebra.TermOn S X) : UniversalAlgebra.Free T X :=
  UniversalAlgebra.Congruence.mkQ (congruence T X) t

theorem ofTerm_surjective (T : UniversalAlgebra.Theory S) (q : UniversalAlgebra.Free T X) : ∃ t : UniversalAlgebra.TermOn S X, (ofTerm T t) = q := (congruence T X).mkQ_surjective q

theorem ofTerm_eq (T : UniversalAlgebra.Theory S) {l r : UniversalAlgebra.TermOn S X} : ((ofTerm T l) = (ofTerm T r)) ↔ (UniversalAlgebra.Derives T l r) :=
  (congruence T X).mkQ_eq_mkQ

/-- Every valuation of the variables of one axiom lifts to a finite tuple
of terms. Its two instances have equal classes by the axiom rule. -/
def model (T : UniversalAlgebra.Theory S) (X : Type u) : UniversalAlgebra.Model T (UniversalAlgebra.Free T X) where
  ops := (congruence T X).quotientModel.ops
  laws := by
    let q := (congruence T X).mkQ
    refine @Models.mk S T _ (congruence T X).quotientModel.ops ?_
    intro n l r e ρ
    obtain ⟨σ, rfl⟩ := liftTuple q (congruence T X).mkQ_surjective ρ
    rw [← q.map_term σ l, ← q.map_term σ r]
    exact (ofTerm_eq T).mpr (Derives.axiom_ e σ)

/-- The generator map is defined without any claim of injectivity.
For instance, a theory may identify every pair of elements. -/
def gen (T : UniversalAlgebra.Theory S) (x : X) : UniversalAlgebra.Free T X :=
  ofTerm T (UniversalAlgebra.TermOn.var x)

theorem ofTerm_app (T : UniversalAlgebra.Theory S) {n : Nat} (f : S n) (ts : (Fin n) → (UniversalAlgebra.TermOn S X)) : (ofTerm T (UniversalAlgebra.TermOn.app f ts)) = (@UniversalAlgebra.Ops.act _ _ (UniversalAlgebra.Model.ops (model T X)) _ f ((ofTerm T) ∘ ts)) :=
  (congruence T X).mkQ.map_op f ts

/-- To prove a property on a free algebra it suffices to establish it on
generators and to show that the basic operations preserve it. -/
theorem induction {P : (UniversalAlgebra.Free T X) → Prop} (hv : ∀ (x : X), P (gen T x)) (ha : ∀ {n : Nat}, ∀ (f : S n), ∀ (xs : (Fin n) → (UniversalAlgebra.Free T X)), (∀ (i : Fin n), P (xs i)) → (P (@UniversalAlgebra.Ops.act _ _ (UniversalAlgebra.Model.ops (model T X)) _ f xs))) (q : UniversalAlgebra.Free T X) : P q := by
  obtain ⟨t, rfl⟩ := ofTerm_surjective T q
  induction t with
  | var x => exact hv x
  | app f ts ih =>
    rw [ofTerm_app]
    exact ha f _ ih

/-- Evaluation at the generators gives the quotient projection. -/
@[simp] theorem eval_gen (T : UniversalAlgebra.Theory S) (t : UniversalAlgebra.TermOn S X) : (@UniversalAlgebra.TermOn.eval _ _ _ (UniversalAlgebra.Model.ops (model T X)) (gen T) t) = (ofTerm T t) := by
  induction t with
  | var => rfl
  | app f ts ih =>
    exact (congrArg (@Ops.act S _ (model T X).ops _ f) (funext ih)).trans
      (ofTerm_app T f ts).symm

private def interpret (a : UniversalAlgebra.Model T A) (ρ : X → A) : UniversalAlgebra.Hom (raw (inferInstance : UniversalAlgebra.Ops S (UniversalAlgebra.TermOn S X))) (raw (UniversalAlgebra.Model.ops a)) :=
  ⟨@UniversalAlgebra.TermOn.eval _ _ A (UniversalAlgebra.Model.ops a) ρ, fun {_} _ _ => rfl⟩

/-- Extend an assignment on generators by evaluating representatives.
Soundness makes this independent of the representative. -/
def lift (a : UniversalAlgebra.Model T A) (ρ : X → A) : UniversalAlgebra.Hom (model T X) a :=
  let h := (congruence T X).lift (interpret a ρ)
    (fun ⦃_ _⦄ d => Derives.sound d a ρ)
  ⟨h.toFun, h.map_op⟩

@[simp] theorem lift_ofTerm (a : UniversalAlgebra.Model T A) (ρ : X → A) (t : UniversalAlgebra.TermOn S X) : (lift a ρ (ofTerm T t)) = (@UniversalAlgebra.TermOn.eval _ _ A (UniversalAlgebra.Model.ops a) ρ t) := rfl

@[simp] theorem lift_gen (a : UniversalAlgebra.Model T A) (ρ : X → A) (x : X) : (lift a ρ (gen T x)) = (ρ x) := rfl

theorem hom_ofTerm {a : UniversalAlgebra.Model T A} (f : UniversalAlgebra.Hom (model T X) a) (t : UniversalAlgebra.TermOn S X) : (f (ofTerm T t)) = (@UniversalAlgebra.TermOn.eval _ _ A (UniversalAlgebra.Model.ops a) (f.toFun ∘ (gen T)) t) := by
  rw [← eval_gen T t]
  letI := (model T X).ops
  letI := a.ops
  exact TermOn.map_eval f.toFun f.map_op (gen T) t

/-- Maps out of a free algebra are determined by their values on generators. -/
theorem hom_ext {a : UniversalAlgebra.Model T A} {f g : UniversalAlgebra.Hom (model T X) a} (h : ∀ (x : X), (f (gen T x)) = (g (gen T x))) : f = g := by
  apply Hom.ext
  intro q
  obtain ⟨t, rfl⟩ := ofTerm_surjective T q
  rw [hom_ofTerm, hom_ofTerm]
  exact congrArg (fun ρ => @TermOn.eval S X A a.ops ρ t) (funext h)

theorem lift_unique (a : UniversalAlgebra.Model T A) (ρ : X → A) (f : UniversalAlgebra.Hom (model T X) a) (h : ∀ (x : X), (f (gen T x)) = (ρ x)) : f = (lift a ρ) := hom_ext h

/-- In a theory with a model containing two distinct elements, generators
can be separated by two-valued assignments. Decidable equality on X makes
the assignment constructive. -/
theorem gen_injective [DecidableEq X] (a : UniversalAlgebra.Model T A) {p q : A} (hne : p ≠ q) ⦃x y : X⦄ (h : (gen T x) = (gen T y)) : x = y := by
  by_cases hxy : x = y
  · exact hxy
  · have e := congrArg (lift a (fun z => if x = z then p else q)).toFun h
    simp [hxy] at e
    exact False.elim (hne e)

end Free

end UniversalAlgebra
