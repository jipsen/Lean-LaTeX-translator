/-!
### Join-semilattices
-/

/-- A `SemilatticeSup` is a join-semilattice, that is, a partial order
  with a join (a.k.a. lub / least upper bound, sup / supremum) operation
  `⊔` which is the least element larger than both factors. -/
class SemilatticeSup (α : Type u) extends PartialOrder α where
  /-- The binary supremum, used to derive `Max α` -/
  sup : α → α → α
  /-- The supremum is an upper bound on the first argument -/
  protected le_sup_left : ∀ a b : α, a ≤ sup a b
  /-- The supremum is an upper bound on the second argument -/
  protected le_sup_right : ∀ a b : α, b ≤ sup a b
  /-- The supremum is the *least* upper bound -/
  protected sup_le : ∀ a b c : α, a ≤ c → b ≤ c → sup a b ≤ c

/-- A `SemilatticeInf` is a meet-semilattice, that is, a partial order
  with a meet (a.k.a. glb / greatest lower bound, inf / infimum) operation
  `⊓` which is the greatest element smaller than both factors. -/
@[to_dual]
class SemilatticeInf (α : Type u) extends PartialOrder α where
  /-- The binary infimum, used to derive `Min α` -/
  inf : α → α → α
  /-- The infimum is a lower bound on the first argument -/
  protected inf_le_left : ∀ a b : α, inf a b ≤ a
  /-- The infimum is a lower bound on the second argument -/
  protected inf_le_right : ∀ a b : α, inf a b ≤ b
  /-- The infimum is the *greatest* lower bound -/
  protected le_inf : ∀ a b c : α, a ≤ b → a ≤ c → a ≤ inf b c

attribute [to_dual existing] SemilatticeSup.casesOn

@[to_dual]
instance SemilatticeSup.toMax {α : Type u} [SemilatticeSup α] :
    Max α where
  max a b := SemilatticeSup.sup a b

/--
A type with a commutative, associative and idempotent binary `sup` operation has the structure of a
join-semilattice.

The partial order is defined so that `a ≤ b` unfolds to `a ⊔ b = b`; cf. `sup_eq_right`.
-/
@[instance_reducible]
def SemilatticeSup.mk' {α : Type*} [Max α] (sup_comm : ∀ a b : α, a ⊔ b = b ⊔ a)
    (sup_assoc : ∀ a b c : α, a ⊔ b ⊔ c = a ⊔ (b ⊔ c)) (sup_idem : ∀ a : α, a ⊔ a = a) :
    SemilatticeSup α where
  sup a b := a ⊔ b
  le a b := a ⊔ b = b
  le_refl := sup_idem
  le_trans a b c hab hbc := by rw [← hbc, ← sup_assoc, hab]
  le_antisymm a b hab hba := by rwa [← hba, sup_comm]
  le_sup_left a b := by rw [← sup_assoc, sup_idem]
  le_sup_right a b := by rw [sup_comm, sup_assoc, sup_idem]
  sup_le a b c hac hbc := by rwa [sup_assoc, hbc]

/--
A type with a commutative, associative and idempotent binary `inf` operation has the structure of a
meet-semilattice.

The partial order is defined so that `a ≤ b` unfolds to `b ⊓ a = a`; cf. `inf_eq_right`.
-/
@[instance_reducible]
def SemilatticeInf.mk' {α : Type*} [Min α] (inf_comm : ∀ a b : α, a ⊓ b = b ⊓ a)
    (inf_assoc : ∀ a b c : α, a ⊓ b ⊓ c = a ⊓ (b ⊓ c)) (inf_idem : ∀ a : α, a ⊓ a = a) :
    SemilatticeInf α where
  inf a b := a ⊓ b
  le b a := a ⊓ b = b
  le_refl := inf_idem
  le_trans c b a hbc hab := by rw [← hbc, ← inf_assoc, hab]
  le_antisymm a b hba hab := by rwa [← hba, inf_comm]
  inf_le_left a b := by rw [← inf_assoc, inf_idem]
  inf_le_right a b := by rw [inf_comm, inf_assoc, inf_idem]
  le_inf a b c hac hbc := by rwa [inf_assoc, hbc]

@[to_dual (attr := simp) inf_le_left]
theorem le_sup_left {α : Type u} [SemilatticeSup α] {a b : α} :
    a ≤ a ⊔ b :=
  SemilatticeSup.le_sup_left a b

@[to_dual (attr := simp) inf_le_right]
theorem le_sup_right {α : Type u} [SemilatticeSup α] {a b : α} :
    b ≤ a ⊔ b :=
  SemilatticeSup.le_sup_right a b

@[to_dual (reorder := a b c) le_inf]
theorem sup_le {α : Type u} [SemilatticeSup α] {a b c : α} :
    a ≤ c → b ≤ c → a ⊔ b ≤ c :=
  SemilatticeSup.sup_le a b c

@[to_dual inf_le_of_left_le]
theorem le_sup_of_le_left {α : Type u} [SemilatticeSup α] {a b c : α} (h : c ≤ a) :
    c ≤ a ⊔ b :=
  le_trans h le_sup_left

@[to_dual inf_le_of_right_le]
theorem le_sup_of_le_right {α : Type u} [SemilatticeSup α] {a b c : α} (h : c ≤ b) :
    c ≤ a ⊔ b :=
  le_trans h le_sup_right

@[to_dual inf_lt_of_left_lt]
theorem lt_sup_of_lt_left {α : Type u} [SemilatticeSup α] {a b c : α} (h : c < a) :
    c < a ⊔ b :=
  h.trans_le le_sup_left

@[to_dual inf_lt_of_right_lt]
theorem lt_sup_of_lt_right {α : Type u} [SemilatticeSup α] {a b c : α} (h : c < b) :
    c < a ⊔ b :=
  h.trans_le le_sup_right

@[to_dual (attr := simp) (reorder := a b c) le_inf_iff]
theorem sup_le_iff {α : Type u} [SemilatticeSup α] {a b c : α} :
    a ⊔ b ≤ c ↔ a ≤ c ∧ b ≤ c :=
  ⟨fun h : a ⊔ b ≤ c => ⟨le_trans le_sup_left h, le_trans le_sup_right h⟩,
   fun ⟨h₁, h₂⟩ => sup_le h₁ h₂⟩

@[to_dual (attr := simp)]
theorem sup_eq_left {α : Type u} [SemilatticeSup α] {a b : α} :
    a ⊔ b = a ↔ b ≤ a :=
  le_antisymm_iff.trans <| by simp

@[to_dual (attr := simp)]
theorem sup_eq_right {α : Type u} [SemilatticeSup α] {a b : α} :
    a ⊔ b = b ↔ a ≤ b :=
  le_antisymm_iff.trans <| by simp

@[to_dual (attr := simp)]
theorem left_eq_sup {α : Type u} [SemilatticeSup α] {a b : α} :
    a = a ⊔ b ↔ b ≤ a :=
  eq_comm.trans sup_eq_left

@[to_dual (attr := simp)]
theorem right_eq_sup {α : Type u} [SemilatticeSup α] {a b : α} :
    b = a ⊔ b ↔ a ≤ b :=
  eq_comm.trans sup_eq_right

alias ⟨le_of_sup_eq', sup_of_le_left⟩ := sup_eq_left

alias ⟨le_of_sup_eq, sup_of_le_right⟩ := sup_eq_right

attribute [to_dual (attr := simp)] sup_of_le_left sup_of_le_right

attribute [to_dual le_of_inf_eq'] le_of_sup_eq

attribute [to_dual le_of_inf_eq] le_of_sup_eq'

@[to_dual (attr := simp) inf_lt_left]
theorem left_lt_sup {α : Type u} [SemilatticeSup α] {a b : α} :
    a < a ⊔ b ↔ ¬b ≤ a :=
  le_sup_left.lt_iff_ne.trans <| not_congr left_eq_sup

@[to_dual (attr := simp) inf_lt_right]
theorem right_lt_sup {α : Type u} [SemilatticeSup α] {a b : α} :
    b < a ⊔ b ↔ ¬a ≤ b :=
  le_sup_right.lt_iff_ne.trans <| not_congr right_eq_sup

@[to_dual inf_lt_left_or_right]
theorem left_or_right_lt_sup {α : Type u} [SemilatticeSup α] {a b : α} (h : a ≠ b) :
    a < a ⊔ b ∨ b < a ⊔ b :=
  h.not_le_or_not_ge.symm.imp left_lt_sup.2 right_lt_sup.2

@[to_dual]
theorem le_iff_exists_sup {α : Type u} [SemilatticeSup α] {a b : α} :
    a ≤ b ↔ ∃ c, b = a ⊔ c := by
  constructor
  · intro h
    exact ⟨b, (sup_eq_right.mpr h).symm⟩
  · rintro ⟨c, rfl : _ = _ ⊔ _⟩
    exact le_sup_left

@[to_dual (attr := gcongr)]
theorem sup_le_sup {α : Type u} [SemilatticeSup α] {a b c d : α} (h₁ : a ≤ b)
    (h₂ : c ≤ d) :
    a ⊔ c ≤ b ⊔ d :=
  sup_le (le_sup_of_le_left h₁) (le_sup_of_le_right h₂)

@[to_dual (reorder := h₁ c)]
theorem sup_le_sup_left {α : Type u} [SemilatticeSup α] {a b : α} (h₁ : a ≤ b)
    (c : α) :
    c ⊔ a ≤ c ⊔ b :=
  sup_le_sup le_rfl h₁

@[to_dual (reorder := h₁ c)]
theorem sup_le_sup_right {α : Type u} [SemilatticeSup α] {a b : α} (h₁ : a ≤ b)
    (c : α) :
    a ⊔ c ≤ b ⊔ c :=
  sup_le_sup h₁ le_rfl

@[to_dual]
theorem sup_idem {α : Type u} [SemilatticeSup α] (a : α) :
    a ⊔ a = a := by simp

@[to_dual]
instance {α : Type u} [SemilatticeSup α] :
    Std.IdempotentOp (α := α) (· ⊔ ·) := ⟨sup_idem⟩

@[to_dual]
theorem sup_comm {α : Type u} [SemilatticeSup α] (a b : α) :
    a ⊔ b = b ⊔ a := by apply le_antisymm <;> simp

@[to_dual]
instance {α : Type u} [SemilatticeSup α] :
    Std.Commutative (α := α) (· ⊔ ·) := ⟨sup_comm⟩

@[to_dual]
theorem sup_assoc {α : Type u} [SemilatticeSup α] (a b c : α) :
    a ⊔ b ⊔ c = a ⊔ (b ⊔ c) :=
  eq_of_forall_ge_iff fun x => by simp only [sup_le_iff]; rw [and_assoc]

@[to_dual]
instance {α : Type u} [SemilatticeSup α] :
    Std.Associative (α := α) (· ⊔ ·) := ⟨sup_assoc⟩

@[to_dual]
theorem sup_left_right_swap {α : Type u} [SemilatticeSup α] (a b c : α) :
    a ⊔ b ⊔ c = c ⊔ b ⊔ a := by
  rw [sup_comm, sup_comm a, sup_assoc]

@[to_dual]
theorem sup_left_idem {α : Type u} [SemilatticeSup α] (a b : α) :
    a ⊔ (a ⊔ b) = a ⊔ b := by simp

@[to_dual]
theorem sup_right_idem {α : Type u} [SemilatticeSup α] (a b : α) :
    a ⊔ b ⊔ b = a ⊔ b := by simp

@[to_dual]
theorem sup_left_comm {α : Type u} [SemilatticeSup α] (a b c : α) :
    a ⊔ (b ⊔ c) = b ⊔ (a ⊔ c) := by
  rw [← sup_assoc, ← sup_assoc, @sup_comm α _ a]

@[to_dual]
theorem sup_right_comm {α : Type u} [SemilatticeSup α] (a b c : α) :
    a ⊔ b ⊔ c = a ⊔ c ⊔ b := by
  rw [sup_assoc, sup_assoc, sup_comm b]

@[to_dual]
theorem sup_sup_sup_comm {α : Type u} [SemilatticeSup α] (a b c d : α) :
    a ⊔ b ⊔ (c ⊔ d) = a ⊔ c ⊔ (b ⊔ d) := by
  rw [sup_assoc, sup_left_comm b, ← sup_assoc]

@[to_dual]
theorem sup_rotate {α : Type u} [SemilatticeSup α] (a b c : α) :
    a ⊔ b ⊔ c = b ⊔ c ⊔ a := by
  rw [sup_assoc, sup_comm]

@[to_dual]
theorem sup_rotate' {α : Type u} [SemilatticeSup α] (a b c : α) :
    a ⊔ (b ⊔ c) = b ⊔ (c ⊔ a) := by
  rw [sup_comm, sup_assoc]

@[to_dual]
theorem sup_sup_distrib_left {α : Type u} [SemilatticeSup α] (a b c : α) :
    a ⊔ (b ⊔ c) = a ⊔ b ⊔ (a ⊔ c) := by
  rw [sup_sup_sup_comm, sup_idem]

@[to_dual]
theorem sup_sup_distrib_right {α : Type u} [SemilatticeSup α] (a b c : α) :
    a ⊔ b ⊔ c = a ⊔ c ⊔ (b ⊔ c) := by
  rw [sup_sup_sup_comm, sup_idem]

@[to_dual]
theorem sup_congr_left {α : Type u} [SemilatticeSup α] {a b c : α} (hb : b ≤ a ⊔ c)
    (hc : c ≤ a ⊔ b) :
    a ⊔ b = a ⊔ c :=
  (sup_le le_sup_left hb).antisymm <| sup_le le_sup_left hc

@[to_dual]
theorem sup_congr_right {α : Type u} [SemilatticeSup α] {a b c : α} (ha : a ≤ b ⊔ c)
    (hb : b ≤ a ⊔ c) :
    a ⊔ c = b ⊔ c :=
  (sup_le ha le_sup_right).antisymm <| sup_le hb le_sup_right

@[to_dual]
theorem sup_eq_sup_iff_left {α : Type u} [SemilatticeSup α] {a b c : α} :
    a ⊔ b = a ⊔ c ↔ b ≤ a ⊔ c ∧ c ≤ a ⊔ b :=
  ⟨fun h => ⟨h ▸ le_sup_right, h.symm ▸ le_sup_right⟩, fun h => sup_congr_left h.1 h.2⟩

@[to_dual]
theorem sup_eq_sup_iff_right {α : Type u} [SemilatticeSup α] {a b c : α} :
    a ⊔ c = b ⊔ c ↔ a ≤ b ⊔ c ∧ b ≤ a ⊔ c :=
  ⟨fun h => ⟨h ▸ le_sup_left, h.symm ▸ le_sup_left⟩, fun h => sup_congr_right h.1 h.2⟩

@[to_dual]
theorem sup_eq_sup_mono_left {α : Type u} [SemilatticeSup α] {a b c d : α}
    (h : a ⊔ b = a ⊔ c) (had : a ≤ d) :
    d ⊔ b = d ⊔ c := by
  rw [sup_eq_sup_iff_left] at *
  exact h.imp (le_trans · (sup_le_sup_right had _)) (le_trans · (sup_le_sup_right had _))

@[to_dual]
theorem sup_eq_sup_mono_right {α : Type u} [SemilatticeSup α] {a b c d : α}
    (h : a ⊔ c = b ⊔ c) (hcd : c ≤ d) :
    a ⊔ d = b ⊔ d := by
  rw [sup_eq_sup_iff_right] at *
  refine h.imp ?_ ?_ <;> intro h' <;> grw [hcd] at h' <;> assumption

@[to_dual inf_lt_or_inf_lt]
theorem Ne.lt_sup_or_lt_sup {α : Type u} [SemilatticeSup α] {a b : α} (hab : a ≠ b) :
    a < a ⊔ b ∨ b < a ⊔ b :=
  hab.symm.not_le_or_not_ge.imp left_lt_sup.2 right_lt_sup.2

@[to_dual inf_le_ite]
theorem ite_le_sup {α : Type u} [SemilatticeSup α] (a b : α)
    (P : Prop) [Decidable P] :
    ite P a b ≤ a ⊔ b :=
  if h : P then (ite_eq_left h).trans_le le_sup_left else (ite_eq_right h).trans_le le_sup_right

@[to_dual (reorder := H (x y))]
theorem SemilatticeSup.ext_sup {α : Type*} {A B : SemilatticeSup α}
    (H : ∀ x y : α, (haveI := A; x ≤ y) ↔ (haveI := B; x ≤ y)) (x y : α) :
    (haveI := A; x ⊔ y) = (haveI := B; x ⊔ y) :=
  eq_of_forall_ge_iff fun c => by simp only [sup_le_iff]; rw [← H, @sup_le_iff α A, H, H]

@[to_dual (reorder := H (x y))]
theorem SemilatticeSup.ext {α : Type*} {A B : SemilatticeSup α}
    (H : ∀ x y : α, (haveI := A; x ≤ y) ↔ (haveI := B; x ≤ y)) :
    A = B := by
  cases A
  cases B
  cases PartialOrder.ext H
  congr
  ext; apply SemilatticeSup.ext_sup H

@[to_dual]
instance OrderDual.instSemilatticeSup (α : Type*) [h : SemilatticeInf α] :
    SemilatticeSup αᵒᵈ where
  sup a b := SemilatticeInf.inf (α := α) a b
  le_sup_left := h.inf_le_left
  le_sup_right := h.inf_le_right
  sup_le _ _ _ := h.le_inf _ _ _

@[to_dual]
theorem SemilatticeSup.dual_dual (α : Type*) [H : SemilatticeSup α] :
    OrderDual.instSemilatticeSup αᵒᵈ = H :=
  SemilatticeSup.ext fun _ _ => Iff.rfl
