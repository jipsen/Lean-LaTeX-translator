## Subalgebras and homomorphic images

Every theorem applies to any signature and any set of identities.
The image argument only needs to lift a finite tuple of variables, so even
for an infinite theory it needs no choice principle.

### Names in `UniversalAlgebra`

**Setting.** Let $S$ be a signature, let $T$ be a theory of signature $S$, let $A$ be a set and let $B$ be a set.

### Section `Transfer`

**Setting.** Let $A$ be an $S$-algebra and let $B$ be an $S$-algebra.

<a id="Models.of_injective"></a>**Lemma 1** (`Models.of_injective`)

> An algebra embedding into a model of `T` is a model of `T`.

Let $B$ be a model of $T$ and let $h\colon A\to B$. Assume that $h$ preserves the operations of $S$. Assume that for all $x,y\in A$, if $h(x)= h(y)$, then $x= y$. Then $A$ is a model of $T$.

*Proof sketch.* From `map_identity`.

<details><summary>Lean</summary>

```lean
theorem Models.of_injective [Models T B] (h : A → B) (hh : Preserves S h)
    (inj : ∀ ⦃x y⦄, h x = h y → x = y) : Models T A where
  holds e ρ := inj (map_identity h hh e ρ)
```

</details>


Choose preimages for just the variables of one equation.

<a id="liftTuple"></a>**Lemma 2** (`liftTuple`)

Let $h\colon A\to B$. Assume that for all $y\in B$, there is $x\in A$ such that $h(x)= y$. Let $m\in \mathbb{N}$ and let $\rho\in B^{m}$. Then there is $\sigma\in A^{m}$ such that $h\circ \sigma= \rho$.

*Proof sketch.* Induction on $m$.

<details><summary>Lean</summary>

```lean
theorem liftTuple (h : A → B) (onto : ∀ y, ∃ x, h x = y)
    {m : Nat} (ρ : Fin m → B) : ∃ σ : Fin m → A, h ∘ σ = ρ := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, funext fun i => nomatch i⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ := onto (ρ 0)
    obtain ⟨σ, hσ⟩ := ih (fun i => ρ i.succ)
    refine ⟨Fin.cases x σ, ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => exact hx
    | succ j => exact congrFun hσ j
```

</details>


<a id="Models.of_surjective"></a>**Lemma 3** (`Models.of_surjective`)

> A surjective homomorphism carries the identities of its domain to its codomain.

Let $A$ be a model of $T$ and let $h\colon A\to B$. Assume that $h$ preserves the operations of $S$. Assume that for all $y\in B$, there is $x\in A$ such that $h(x)= y$. Then $B$ is a model of $T$.

*Proof sketch.* From [Lemma 2](#liftTuple), `map_eval` and `Models.holds`.

<details><summary>Lean</summary>

```lean
theorem Models.of_surjective [Models T A] (h : A → B) (hh : Preserves S h)
    (onto : ∀ y, ∃ x, h x = y) : Models T B where
  holds e ρ := by
    obtain ⟨σ, rfl⟩ := liftTuple h onto ρ
    rw [← map_eval h hh, ← map_eval h hh]
    exact congrArg h (Models.holds e σ)
```

</details>


*End of* `Transfer`

<a id="Closed"></a>**Definition 4** (`Closed`)

> A predicate closed under all basic operations, including all constants.

Let $S$ be a signature, let $A$ be an $S$-algebra and let $P$ be a property of elements of $A$. We say that $P$ is closed under the operations of $S$ if for all $n\in \mathbb{N}$, all $f\in S_{n}$ and all $a\in A^{n}$, if for all $i\in \mathbb{N} _ {< n}$, $P(a_{i})$, then $P(f(a))$.

<details><summary>Lean</summary>

```lean
def Closed (S : Nat → Type s) [Ops S A] (P : A → Prop) : Prop :=
  ∀ {n} (f : S n) (a : Fin n → A), (∀ i, P (a i)) → P (Ops.act f a)
```

</details>


### Names in `Closed`

**Setting.** Let $A$ be an $S$-algebra and let $P$ be a property of elements of $A$.

<a id="ops"></a>**Definition 5** (`ops`)

> Restriction to the subtype. Use `letI := hp.ops` for local instance search.

Assume that $P$ is closed under the operations of $S$. Define $\mathrm{ops} _ {P}$, an $S$-algebra structure on $\lbrace x\mid P(x)\rbrace$, by setting:

- $\mathrm{act}(f, a):=\langle f(\iota\circ a), \checkmark\rangle$

<details><summary>Lean</summary>

```lean
abbrev ops (hp : Closed S P) : Ops S (Subtype P) where
  act f a := ⟨Ops.act f (Subtype.val ∘ a), hp f _ (fun i => (a i).property)⟩
```

</details>


<a id="preserves"></a>**Lemma 6** (`preserves`)

> The inclusion of the subalgebra preserves operations by construction.

Assume that $P$ is closed under the operations of $S$. Then with the structure $\mathrm{ops} _ {P}$, $\iota$ preserves the operations of $S$.

<details><summary>Lean</summary>

```lean
theorem preserves (hp : Closed S P) :
    letI := hp.ops
    Preserves S (Subtype.val : Subtype P → A) := by
  intro n f a
  rfl
```

</details>


<a id="models"></a>**Lemma 7** (`models`)

> Every subalgebra inherits its ambient identities.

Let $A$ be a model of $T$. Assume that $P$ is closed under the operations of $S$. Then $\lbrace x\mid P(x)\rbrace$ with the operations $\mathrm{ops} _ {P}$ is a model of $T$.

*Proof sketch.* From [Lemma 1](#Models.of_injective) and [Lemma 6](#preserves).

<details><summary>Lean</summary>

```lean
theorem models [Models T A] (hp : Closed S P) :
    @Models S T (Subtype P) hp.ops := by
  letI := hp.ops
  exact Models.of_injective Subtype.val hp.preserves (fun _ _ h => Subtype.ext h)
```

</details>


*End of* `Closed`

### Names in `Model`

<a id="sub"></a>**Definition 8** (`sub`)

> Restrict a model to a closed predicate, keeping all operations explicit.

Let $\mathbf{A}$ be a model of $T$ on $A$ and let $P$ be a property of elements of $A$. Assume that $P$ is closed under the operations of $S$ in $\mathbf{A}$. Define $\mathbf{A}\vert  _ {P}$, a model of $T$ on $\lbrace x\mid P(x)\rbrace$, in the Lean code.

<details><summary>Lean</summary>

```lean
def sub (a : Model T A) (P : A → Prop) (hp : @Closed A S a.ops P) :
    Model T (Subtype P) := by
  letI := a.ops
  letI := a.laws
  exact ⟨hp.ops, hp.models⟩
```

</details>


<a id="image"></a>**Definition 9** (`image`)

> Given operations on the target, transfer the laws along an onto homomorphism.

Let $\mathbf{A}$ be a model of $T$ on $A$, let $\mathit{ops}$ be an $S$-algebra structure on $B$ and let $h\colon A\to B$. Assume that $h$ preserves the operations of $S$, given by $\mathrm{ops}(\mathbf{A})$ and $\mathit{ops}$. Assume that for all $y\in B$, there is $x\in A$ such that $h(x)= y$. Define $h\lbrack \mathbf{A}\rbrack$, a model of $T$ on $B$, in the Lean code.

<details><summary>Lean</summary>

```lean
def image (a : Model T A) (ops : Ops S B) (h : A → B)
    (hh : @Preserves A B S a.ops ops h) (onto : ∀ y, ∃ x, h x = y) : Model T B := by
  letI := a.ops
  letI := a.laws
  letI := ops
  exact ⟨ops, Models.of_surjective h hh onto⟩
```

</details>


*End of* `Model`

*End of* `UniversalAlgebra`
