import UniversalAlgebra.Logic.Consequence

/-!
# Algebras by generators and relations

The identities of `T` are universal. The additional relations `R` are
requirements on the chosen generators, so we impose them by an ordinary
congruence on the free algebra. A map out of the resulting algebra amounts
to a valuation satisfying these particular relations.
-/

namespace UniversalAlgebra

universe s u v

variable {S : Nat → (Type s)} {X : Type u} {A : Type v} {T : Theory S} {R : (TermOn S X) → (TermOn S X) → Prop}

namespace Presented

/-- Image of the defining pairs in the free algebra. -/
def pairs (T : UniversalAlgebra.Theory S) (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) (x y : UniversalAlgebra.Free T X) : Prop :=
  ∃ p q : UniversalAlgebra.TermOn S X, (R p q) ∧ (((UniversalAlgebra.Free.ofTerm T p) = x) ∧ ((UniversalAlgebra.Free.ofTerm T q) = y))

/-- The least congruence identifying the defining pairs. -/
def congruence (T : UniversalAlgebra.Theory S) (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) : UniversalAlgebra.Congruence (UniversalAlgebra.Free.model T X) :=
  UniversalAlgebra.Congruence.generated (UniversalAlgebra.Free.model T X) (pairs T R)

theorem congruence_le_iff (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) (θ : UniversalAlgebra.Congruence (UniversalAlgebra.Free.model T X)) : (∀ ⦃x y : UniversalAlgebra.Free T X⦄, ((congruence T R).r x y) → (θ.r x y)) ↔ (∀ ⦃p q : UniversalAlgebra.TermOn S X⦄, (R p q) → (θ.r (UniversalAlgebra.Free.ofTerm T p) (UniversalAlgebra.Free.ofTerm T q))) := by
  unfold congruence
  rw [Congruence.generated_le_iff]
  constructor
  · exact fun h ⦃p q⦄ hr => h ⟨p, q, hr, rfl, rfl⟩
  · rintro h _ _ ⟨p, q, hr, rfl, rfl⟩
    exact h hr

end Presented

/-- The algebra on generators `X` with local defining relations `R` in theory `T`. -/
abbrev Presented (T : Theory S) (R : (TermOn S X) → (TermOn S X) → Prop) : Type (max s u) :=
  Congruence.Quotient (Presented.congruence T R)

namespace Presented

def model (T : UniversalAlgebra.Theory S) (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) : UniversalAlgebra.Model T (UniversalAlgebra.Presented T R) :=
  UniversalAlgebra.Congruence.quotientModel (congruence T R)

def algebra (T : UniversalAlgebra.Theory S) (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) : UniversalAlgebra.Algebra T :=
  ⟨UniversalAlgebra.Presented T R, model T R⟩

def ofTerm (T : UniversalAlgebra.Theory S) (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) (t : UniversalAlgebra.TermOn S X) : UniversalAlgebra.Presented T R :=
  UniversalAlgebra.Congruence.mkQ (congruence T R) (UniversalAlgebra.Free.ofTerm T t)

def gen (T : UniversalAlgebra.Theory S) (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) (x : X) : UniversalAlgebra.Presented T R :=
  ofTerm T R (UniversalAlgebra.TermOn.var x)

@[simp] theorem eval_gen (T : UniversalAlgebra.Theory S) (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) (t : UniversalAlgebra.TermOn S X) : (@UniversalAlgebra.TermOn.eval _ _ _ (UniversalAlgebra.Model.ops (model T R)) (gen T R) t) = (ofTerm T R t) :=
  (Free.hom_ofTerm (congruence T R).mkQ t).symm

theorem rel (T : UniversalAlgebra.Theory S) {p q : UniversalAlgebra.TermOn S X} (h : R p q) : (ofTerm T R p) = (ofTerm T R q) :=
  (congruence T R).mkQ_eq_mkQ.mpr
    ((congruence_le_iff R (congruence T R)).mp (fun ⦃_ _⦄ e => e) h)

/-- Satisfaction of the given pairs by one valuation. -/
def Respects (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) (a : UniversalAlgebra.Model T A) (ρ : X → A) : Prop :=
  ∀ ⦃p q : UniversalAlgebra.TermOn S X⦄, (R p q) → ((@UniversalAlgebra.TermOn.eval _ _ A (UniversalAlgebra.Model.ops a) ρ p) = (@UniversalAlgebra.TermOn.eval _ _ A (UniversalAlgebra.Model.ops a) ρ q))

theorem respects_gen (T : UniversalAlgebra.Theory S) (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) : Respects R (model T R) (gen T R) := by
  intro p q h
  rw [eval_gen, eval_gen]
  exact rel T h

/-- Evaluate representatives using a valuation that satisfies the defining pairs. -/
def lift (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) (a : UniversalAlgebra.Model T A) (ρ : X → A) (h : Respects R a ρ) : UniversalAlgebra.Hom (model T R) a :=
  UniversalAlgebra.Congruence.lift (congruence T R) (UniversalAlgebra.Free.lift a ρ) ((congruence_le_iff R (Free.lift a ρ).ker).mpr h)

@[simp] theorem lift_ofTerm (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) (a : UniversalAlgebra.Model T A) (ρ : X → A) (h : Respects R a ρ) (t : UniversalAlgebra.TermOn S X) : (lift R a ρ h (ofTerm T R t)) = (@UniversalAlgebra.TermOn.eval _ _ A (UniversalAlgebra.Model.ops a) ρ t) := rfl

@[simp] theorem lift_gen (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) (a : UniversalAlgebra.Model T A) (ρ : X → A) (h : Respects R a ρ) (x : X) : (lift R a ρ h (gen T R x)) = (ρ x) := rfl

theorem hom_ext {a : UniversalAlgebra.Model T A} {f g : UniversalAlgebra.Hom (model T R) a} (h : ∀ (x : X), (f (gen T R x)) = (g (gen T R x))) : f = g :=
  (congruence T R).cancel_mkQ (Free.hom_ext h)

theorem lift_unique (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) (a : UniversalAlgebra.Model T A) (ρ : X → A) (h : Respects R a ρ) (f : UniversalAlgebra.Hom (model T R) a) (hf : ∀ (x : X), (f (gen T R x)) = (ρ x)) : f = (lift R a ρ h) := hom_ext hf

theorem respects_iff_extends (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) (a : UniversalAlgebra.Model T A) (ρ : X → A) : (Respects R a ρ) ↔ (∃ f : UniversalAlgebra.Hom (model T R) a, ∀ (x : X), (f (gen T R x)) = (ρ x)) := by
  constructor
  · exact fun h => ⟨lift R a ρ h, lift_gen R a ρ h⟩
  · rintro ⟨f, hf⟩ p q hr
    have he := Free.lift_unique a ρ (f.comp (congruence T R).mkQ) hf
    have h : f.comp (congruence T R).mkQ (Free.ofTerm T p) =
        f.comp (congruence T R).mkQ (Free.ofTerm T q) := congrArg f.toFun (rel T hr)
    rw [he] at h
    exact h

/-- Local semantic consequence in the carrier universe containing the presentation. -/
def Entails (T : UniversalAlgebra.Theory S) (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) (p q : UniversalAlgebra.TermOn S X) : Prop :=
  ∀ {B : Type (max s u)}, ∀ (b : UniversalAlgebra.Model T B), ∀ (ρ : X → B), (Respects R b ρ) → ((@UniversalAlgebra.TermOn.eval _ _ B (UniversalAlgebra.Model.ops b) ρ p) = (@UniversalAlgebra.TermOn.eval _ _ B (UniversalAlgebra.Model.ops b) ρ q))

theorem ofTerm_eq_iff (T : UniversalAlgebra.Theory S) (R : (UniversalAlgebra.TermOn S X) → (UniversalAlgebra.TermOn S X) → Prop) (p q : UniversalAlgebra.TermOn S X) : ((ofTerm T R p) = (ofTerm T R q)) ↔ (Entails T R p q) := by
  constructor
  · exact fun h {_} a ρ hr => congrArg (lift R a ρ hr).toFun h
  · intro h
    simpa only [eval_gen] using h (model T R) (gen T R) (respects_gen T R)

/-- Equalities in the presentation therefore hold for satisfying valuations
in models of any size. -/
theorem Entails.inModel {p q : UniversalAlgebra.TermOn S X} (e : Entails T R p q) (a : UniversalAlgebra.Model T A) (ρ : X → A) (h : Respects R a ρ) : (@UniversalAlgebra.TermOn.eval _ _ A (UniversalAlgebra.Model.ops a) ρ p) = (@UniversalAlgebra.TermOn.eval _ _ A (UniversalAlgebra.Model.ops a) ρ q) :=
  congrArg (lift R a ρ h).toFun ((ofTerm_eq_iff T R p q).mpr e)

end Presented

end UniversalAlgebra
