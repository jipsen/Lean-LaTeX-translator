## Congruences and quotient algebras

A congruence is a setoid respected by all basic operations. Its quotient
operations are computable, including nullary symbols and arbitrary finite
arities. The projection is a surjective homomorphism. A homomorphism
constant on each class factors uniquely through the projection.

### Names in `UniversalAlgebra`

**Setting.** Let $A$ be a set and let $B$ be a set.

### Names in `Tuple`

**Setting.** Let $s$ be an equivalence relation on $A$ and let $n\in \mathbb{N}$.

<a id="related"></a>**Lemma 1** (`related`)

Let $x,y\in A$ and let $a,b\in A^{n}$. Assume that $x\mathrel{s}y$. Assume that for all $i\in \mathbb{N} _ {< n}$, $a_{i}\mathrel{s}b_{i}$. Let $j\in \mathbb{N} _ {< n+ 1}$. Then $\langle x,a\rangle(j)\mathrel{s}\langle y,b\rangle(j)$.

<details><summary>Lean</summary>

```lean
private theorem related {x y : A} {a b : Fin n → A} (h : s.r x y)
    (k : ∀ i, s.r (a i) (b i)) (j : Fin (n+1)) :
    s.r (Fin.cases x a j) (Fin.cases y b j) := by
  cases j using Fin.cases with
  | zero => exact h
  | succ i => exact k i
```

</details>


<a id="Invariant"></a>**Definition 2** (`Invariant`)

Let $f\colon A^{n}\to B$. We say that $f$ is invariant under $s$ if for all $x,y\in A^{n}$, if for all $i\in \mathbb{N} _ {< n}$, $x_{i}\mathrel{s}y_{i}$, then $f(x)= f(y)$.

<details><summary>Lean</summary>

```lean
private def Invariant (f : (Fin n → A) → B) : Prop :=
  ∀ x y, (∀ i, s.r (x i) (y i)) → f x = f y
```

</details>


<a id="fixHead"></a>**Definition 3** (`fixHead`)

Let $f\colon A^{n+ 1}\to B$. Assume that $f$ is invariant under $s$. Let $q\in A/s$ and let $a\in A^{n}$. Define $f_{q}(a)\in B$ as $\overline{x\mapsto f(\langle x,a\rangle)}(q)$.

<details><summary>Lean</summary>

```lean
private def fixHead (f : (Fin (n+1) → A) → B) (h : Invariant s f)
    (q : Quotient s) (a : Fin n → A) : B :=
  Quotient.lift (fun x => f (Fin.cases x a))
    (fun _ _ r => h _ _ (related s r (fun i => s.iseqv.refl (a i)))) q
```

</details>


<a id="invariant_fixHead"></a>**Lemma 4** (`invariant_fixHead`)

Let $f\colon A^{n+ 1}\to B$. Assume that $f$ is invariant under $s$. Let $q\in A/s$. Then $f_{q}$ is invariant under $s$.

*Proof sketch.* Induction on $q$, with [Lemma 1](#related).

<details><summary>Lean</summary>

```lean
private theorem invariant_fixHead (f : (Fin (n+1) → A) → B) (h : Invariant s f)
    (q : Quotient s) : Invariant s (fixHead s f h q) := by
  induction q using Quotient.ind with
  | _ x => exact fun _ _ k => h _ _ (related s (s.iseqv.refl x) k)
```

</details>


Lift one argument at a time. No choice of representatives is required.

<a id="descend"></a>**Definition 5** (`descend`)

Let $m\in \mathbb{N}$ and let $f\colon A^{m}\to B$. Assume that $f$ is invariant under $s$. Let $x\in (A/s)^{m}$. Define $\overline{f}(x)\in B$ in the Lean code.

<details><summary>Lean</summary>

```lean
private def descend {m : Nat} (f : (Fin m → A) → B) (h : Invariant s f)
    (x : Fin m → Quotient s) : B :=
  match m with
  | 0 => f Fin.elim0
  | _+1 => descend (fixHead s f h (x 0)) (invariant_fixHead s f h (x 0)) (fun i => x i.succ)
```

</details>


<a id="descend_mk"></a>**Lemma 6** (`descend_mk`)

Let $f\colon A^{n}\to B$. Assume that $f$ is invariant under $s$. Let $x\in A^{n}$. Then $\overline{f}(\lbrack \cdot\rbrack  _ {s}\circ x)= f(x)$.

*Proof sketch.* Induction on $n$.

<details><summary>Lean</summary>

```lean
private theorem descend_mk (f : (Fin n → A) → B) (h : Invariant s f) (x : Fin n → A) :
    descend s f h (Quotient.mk s ∘ x) = f x := by
  induction n with
  | zero =>
    exact congrArg f (funext fun i => nomatch i)
  | succ n ih =>
    simp only [descend]
    exact (ih _ _ (fun j => x j.succ)).trans (congrArg f (by
      funext i
      cases i using Fin.cases <;> rfl))
```

</details>


*End of* `Tuple`

**Setting.** Let $S$ be a signature, let $T$ be a theory of signature $S$, let $\mathbf{A}$ be a model of $T$ on $A$ and let $\mathbf{B}$ be a model of $T$ on $B$.

<a id="Congruence"></a>**Definition 7** (`Congruence`)

> An equivalence relation compatible with every operation on this model.

Let $\mathbf{A}$ be a model of $T$ on $A$. An element of $\mathrm{Con}(\mathbf{A})$ consists of an equivalence relation on $A$ and the following:

- `compatible`: For all $n\in \mathbb{N}$, all $f\in S_{n}$ and all $x,y\in A^{n}$, if for all $i\in \mathbb{N} _ {< n}$, $r(x_{i}, y_{i})$, then $r(f^{\mathbf{A}}(x), f^{\mathbf{A}}(y))$

<details><summary>Lean</summary>

```lean
structure Congruence (a : Model T A) extends Setoid A where
  compatible : ∀ {n} (f : S n) (x y : Fin n → A), (∀ i, r (x i) (y i)) →
    r (@Ops.act S A a.ops n f x) (@Ops.act S A a.ops n f y)
```

</details>


<a id="Hom.ker"></a>**Definition 8** (`Hom.ker`)

> Every homomorphism determines a congruence on its source.

Let $f\colon \mathbf{A}\to \mathbf{B}$ be a homomorphism. Define $\ker(f)$, a congruence of $\mathbf{A}$, by setting:

- $\mathrm{r}(x, y):=f(x)= f(y)$

<details><summary>Lean</summary>

```lean
def Hom.ker (f : Hom a b) : Congruence a where
  r x y := f x = f y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  compatible op x y h := (f.map_op op x).trans
    ((congrArg (@Ops.act S B b.ops _ op) (funext h)).trans (f.map_op op y).symm)
```

</details>


### Names in `Congruence`

<a id="ext"></a>**Lemma 9** (`ext`)

Let $\theta,\varphi$ be congruences of $\mathbf{A}$. Assume that for all $x,y\in A$, $x\mathrel{\theta}y$ if and only if $x\mathrel{\varphi}y$. Then $\theta= \varphi$.

<details><summary>Lean</summary>

```lean
theorem ext {θ φ : Congruence a} (h : ∀ x y, θ.r x y ↔ φ.r x y) : θ = φ := by
  cases θ with | mk p hp =>
  cases φ with | mk q hq =>
  have he : p = q := by
    cases p
    cases q
    congr
    funext x y
    exact propext (h x y)
  cases he
  rfl
```

</details>


<a id="diag"></a>**Definition 10** (`diag`)

> The smallest congruence.

Let $\mathbf{A}$ be a model of $T$ on $A$. Define $\Delta_{\mathbf{A}}$, a congruence of $\mathbf{A}$, as $\ker(\mathrm{id} _ {\mathbf{A}})$.

<details><summary>Lean</summary>

```lean
def diag (a : Model T A) : Congruence a := (Hom.id a).ker
```

</details>


<a id="total"></a>**Definition 11** (`total`)

> The largest congruence.

Let $\mathbf{A}$ be a model of $T$ on $A$. Define $\nabla_{\mathbf{A}}$, a congruence of $\mathbf{A}$, by setting:

- $\mathrm{r}(\underline{\hspace{0.5em}}, \underline{\hspace{0.5em}}):=\mathrm{true}$

<details><summary>Lean</summary>

```lean
def total (a : Model T A) : Congruence a where
  r _ _ := True
  iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  compatible _ _ _ _ := trivial
```

</details>


<a id="intersection"></a>**Definition 12** (`intersection`)

> An arbitrary intersection of congruences, including the empty family.

Let $\mathbf{A}$ be a model of $T$ on $A$ and let $P$ be a property of elements of $\mathrm{Con}(\mathbf{A})$. Define $\textstyle\bigcap P$, a congruence of $\mathbf{A}$, by setting:

- $\mathrm{r}(x, y):=\forall \theta\in \mathrm{Con}(\mathbf{A})\colon P(\theta)\Rightarrow x\mathrel{\theta}y$

<details><summary>Lean</summary>

```lean
def intersection (a : Model T A) (P : Congruence a → Prop) : Congruence a where
  r x y := ∀ θ, P θ → θ.r x y
  iseqv := {
    refl := fun x θ _ => θ.iseqv.refl x
    symm := fun h θ p => θ.iseqv.symm (h θ p)
    trans := fun h k θ p => θ.iseqv.trans (h θ p) (k θ p) }
  compatible op x y h θ p := θ.compatible op x y (fun i => h i θ p)
```

</details>


<a id="generated"></a>**Definition 13** (`generated`)

> The least congruence containing an arbitrary binary relation.

Let $\mathbf{A}$ be a model of $T$ on $A$ and let $R$ be a relation on $A$. Define $\mathrm{Cg}^{\mathbf{A}}(R)$, a congruence of $\mathbf{A}$, as $\textstyle\bigcap (\theta\mapsto \forall x,y\in A\colon R(x, y)\Rightarrow x\mathrel{\theta}y)$.

<details><summary>Lean</summary>

```lean
def generated (a : Model T A) (R : A → A → Prop) : Congruence a :=
  intersection a (fun θ => ∀ ⦃x y⦄, R x y → θ.r x y)
```

</details>


<a id="subset_generated"></a>**Lemma 14** (`subset_generated`)

Let $\mathbf{A}$ be a model of $T$ on $A$, let $R$ be a relation on $A$ and let $x,y\in A$. Assume that $R(x, y)$. Then $x\mathrel{\mathrm{Cg}^{\mathbf{A}}(R)}y$.

<details><summary>Lean</summary>

```lean
theorem subset_generated (a : Model T A) (R : A → A → Prop) ⦃x y⦄ (h : R x y) :
    (generated a R).r x y := fun _ hr => hr h
```

</details>


<a id="generated_le_iff"></a>**Lemma 15** (`generated_le_iff`)

Let $R$ be a relation on $A$ and let $\varphi$ be a congruence of $\mathbf{A}$. Then $\forall x,y\in A\colon x\mathrel{\mathrm{Cg}^{\mathbf{A}}(R)}y\Rightarrow x\mathrel{\varphi}y$ if and only if $\forall x,y\in A\colon R(x, y)\Rightarrow x\mathrel{\varphi}y$.

*Proof sketch.* From [Lemma 14](#subset_generated).

<details><summary>Lean</summary>

```lean
theorem generated_le_iff (R : A → A → Prop) (φ : Congruence a) :
    (∀ ⦃x y⦄, (generated a R).r x y → φ.r x y) ↔ (∀ ⦃x y⦄, R x y → φ.r x y) :=
  ⟨fun h ⦃_ _⦄ hr => h (subset_generated a R hr), fun hr ⦃_ _⦄ h => h φ hr⟩
```

</details>


**Setting.** Let $\theta$ be a congruence of $\mathbf{A}$.

<a id="compatible_term"></a>**Lemma 16** (`compatible_term`)

> Congruences respect all term operations.

Let $m\in \mathbb{N}$, let $t\in \mathrm{Tm} _ {S}(m)$ and let $x,y\in A^{m}$. Assume that for all $i\in \mathbb{N} _ {< m}$, $x_{i}\mathrel{\theta}y_{i}$. Then $t^{\mathbf{A}}(x)\mathrel{\theta}t^{\mathbf{A}}(y)$.

*Proof sketch.* Induction on $t$, with `Congruence.compatible`.

<details><summary>Lean</summary>

```lean
theorem compatible_term {m : Nat} (t : Term S m) (x y : Fin m → A)
    (h : ∀ i, θ.r (x i) (y i)) :
    θ.r (@eval S m A a.ops x t) (@eval S m A a.ops y t) := by
  induction t with
  | var i => exact h i
  | app f ts ih => exact θ.compatible f _ _ ih
```

</details>


<a id="Quotient"></a>**Definition 17** (`Quotient`)

> The carrier of the quotient, using Lean's setoid quotient.

Define $A/\theta$ as $A/\theta$.

<details><summary>Lean</summary>

```lean
abbrev Quotient := _root_.Quotient θ.toSetoid
```

</details>


<a id="proj"></a>**Definition 18** (`proj`)

Define $\nu_{\theta}$ as $\lbrack \cdot\rbrack  _ {\theta}$.

<details><summary>Lean</summary>

```lean
private abbrev proj := _root_.Quotient.mk θ.toSetoid
```

</details>


<a id="invariant"></a>**Lemma 19** (`invariant`)

Let $\mathit{op}\in S_{n}$. Then $\nu_{\theta}\circ \mathit{op}^{\mathbf{A}}(\cdot)$ is invariant under $\theta$.

*Proof sketch.* From `Congruence.compatible`.

<details><summary>Lean</summary>

```lean
private theorem invariant (op : S n) :
    Tuple.Invariant θ.toSetoid (θ.proj ∘ @Ops.act S A a.ops n op) :=
  fun x y h => _root_.Quotient.sound (θ.compatible op x y h)
```

</details>


<a id="quotientOps"></a>**Definition 20** (`quotientOps`)

> Interpret each symbol on equivalence classes by finite quotient lifting.

Define $\mathrm{ops}/\theta$, an $S$-algebra structure on $A/\theta$, by setting:

- $\mathrm{act}(\mathit{op}):=\overline{\nu_{\theta}\circ \mathit{op}^{\mathbf{A}}(\cdot)}(\cdot)$

<details><summary>Lean</summary>

```lean
abbrev quotientOps : Ops S θ.Quotient where
  act op := Tuple.descend θ.toSetoid _ (θ.invariant op)
```

</details>


<a id="preserves_proj"></a>**Lemma 21** (`preserves_proj`)

$\nu_{\theta}$ preserves the operations of $S$, given by $\mathrm{ops}(\mathbf{A})$ and $\mathrm{ops}/\theta$.

*Proof sketch.* From [Lemma 6](#descend_mk) and [Lemma 19](#invariant).

<details><summary>Lean</summary>

```lean
private theorem preserves_proj : @Preserves A θ.Quotient S a.ops θ.quotientOps θ.proj :=
  fun {_} op x => (Tuple.descend_mk θ.toSetoid _ (θ.invariant op) x).symm
```

</details>


<a id="quotientModel"></a>**Definition 22** (`quotientModel`)

> The quotient satisfies every identity of the original algebra.

Define $\mathbf{A}/\theta$, a model of $T$ on $A/\theta$, as $\nu_{\theta}\lbrack \mathbf{A}\rbrack$.

<details><summary>Lean</summary>

```lean
def quotientModel : Model T θ.Quotient :=
  a.image θ.quotientOps θ.proj θ.preserves_proj _root_.Quotient.exists_rep
```

</details>


<a id="mkQ"></a>**Definition 23** (`mkQ`)

> Canonical projection onto the quotient.

Define a homomorphism $\nu_{\theta}\colon \mathbf{A}\to \mathbf{A}/\theta$ as $\langle \nu_{\theta}, \checkmark\rangle$.

<details><summary>Lean</summary>

```lean
def mkQ : Hom a θ.quotientModel := ⟨θ.proj, θ.preserves_proj⟩
```

</details>


<a id="mkQ_surjective"></a>**Lemma 24** (`mkQ_surjective`)

Let $q\in A/\theta$. Then there is $x\in A$ such that $\nu_{\theta}(x)= q$.

<details><summary>Lean</summary>

```lean
theorem mkQ_surjective (q : θ.Quotient) : ∃ x, θ.mkQ x = q :=
  _root_.Quotient.exists_rep q
```

</details>


<a id="mkQ_eq_mkQ"></a>**Lemma 25** (`mkQ_eq_mkQ`)

Let $x,y\in A$. Then $\nu_{\theta}(x)= \nu_{\theta}(y)$ if and only if $x\mathrel{\theta}y$.

<details><summary>Lean</summary>

```lean
theorem mkQ_eq_mkQ {x y : A} : θ.mkQ x = θ.mkQ y ↔ θ.r x y :=
  ⟨_root_.Quotient.exact, _root_.Quotient.sound⟩
```

</details>


<a id="ker_mkQ"></a>**Lemma 26** (`ker_mkQ`)

$\ker(\nu_{\theta})= \theta$.

*Proof sketch.* From [Lemma 9](#ext) and [Lemma 25](#mkQ_eq_mkQ).

<details><summary>Lean</summary>

```lean
@[simp] theorem ker_mkQ : θ.mkQ.ker = θ :=
  ext fun _ _ => θ.mkQ_eq_mkQ
```

</details>


**Setting.** Let $f\colon \mathbf{A}\to \mathbf{B}$ be a homomorphism. Assume that for all $x,y\in A$, if $x\mathrel{\theta}y$, then $f(x)= f(y)$.

<a id="lift"></a>**Definition 27** (`lift`)

> Descend a homomorphism constant on the classes of θ.

Assume that for all $x,y\in A$, if $x\mathrel{\theta}y$, then $f(x)= f(y)$. Define a homomorphism $\overline{f} _ {\theta}\colon \mathbf{A}/\theta\to \mathbf{B}$ by setting:

- $\mathrm{toFun}:=\overline{f}(\cdot)$

<details><summary>Lean</summary>

```lean
def lift (h : ∀ ⦃x y⦄, θ.r x y → f x = f y) : Hom θ.quotientModel b where
  toFun := _root_.Quotient.lift f (fun _ _ r => h r)
  map_op := by
    intro n op ys
    obtain ⟨xs, rfl⟩ := liftTuple θ.mkQ θ.mkQ_surjective ys
    rw [← θ.mkQ.map_op op xs]
    exact f.map_op op xs
```

</details>


<a id="lift_mkQ"></a>**Lemma 28** (`lift_mkQ`)

Let $x\in A$. Then $\overline{f} _ {\theta}(\nu_{\theta}(x))= f(x)$.

*Proof sketch.* By definition.

<details><summary>Lean</summary>

```lean
@[simp] theorem lift_mkQ (x : A) : θ.lift f h (θ.mkQ x) = f x := rfl
```

</details>


<a id="lift_comp_mkQ"></a>**Lemma 29** (`lift_comp_mkQ`)

$\overline{f} _ {\theta}\circ \nu_{\theta}= f$.

*Proof sketch.* From `Hom.ext`.

<details><summary>Lean</summary>

```lean
@[simp] theorem lift_comp_mkQ : (θ.lift f h).comp θ.mkQ = f :=
  Hom.ext (fun _ => rfl)
```

</details>


<a id="cancel_mkQ"></a>**Lemma 30** (`cancel_mkQ`)

> The projection is epic.

Let $g,k\colon \mathbf{A}/\theta\to \mathbf{B}$ be homomorphisms. Assume that $g\circ \nu_{\theta}= k\circ \nu_{\theta}$. Then $g= k$.

*Proof sketch.* From `Hom.ext` and [Lemma 24](#mkQ_surjective).

<details><summary>Lean</summary>

```lean
theorem cancel_mkQ {g k : Hom θ.quotientModel b} (e : g.comp θ.mkQ = k.comp θ.mkQ) :
    g = k := by
  apply Hom.ext
  intro q
  obtain ⟨x, rfl⟩ := θ.mkQ_surjective q
  exact congrArg (fun l : Hom a b => l x) e
```

</details>


<a id="lift_unique"></a>**Lemma 31** (`lift_unique`)

Let $g\colon \mathbf{A}/\theta\to \mathbf{B}$ be a homomorphism. Assume that $g\circ \nu_{\theta}= f$. Then $g= \overline{f} _ {\theta}$.

*Proof sketch.* From [Lemma 30](#cancel_mkQ) and [Lemma 29](#lift_comp_mkQ).

<details><summary>Lean</summary>

```lean
theorem lift_unique (g : Hom θ.quotientModel b) (e : g.comp θ.mkQ = f) : g = θ.lift f h :=
  θ.cancel_mkQ (e.trans (θ.lift_comp_mkQ f h).symm)
```

</details>


*End of* `Congruence`

### Names in `Hom`

**Setting.** Let $f\colon \mathbf{A}\to \mathbf{B}$ be a homomorphism.

<a id="factor"></a>**Definition 32** (`factor`)

> The map induced by a homomorphism on its kernel quotient.

Define a homomorphism $\bar{f}\colon \mathbf{A}/\ker(f)\to \mathbf{B}$ as $\overline{f} _ {\ker(f)}$.

<details><summary>Lean</summary>

```lean
def factor : Hom f.ker.quotientModel b := f.ker.lift f (fun ⦃_ _⦄ h => h)
```

</details>


<a id="factor_mkQ"></a>**Lemma 33** (`factor_mkQ`)

Let $x\in A$. Then $\bar{f}(\nu_{\ker(f)}(x))= f(x)$.

*Proof sketch.* By definition.

<details><summary>Lean</summary>

```lean
@[simp] theorem factor_mkQ (x : A) : f.factor (f.ker.mkQ x) = f x := rfl
```

</details>


<a id="factor_injective"></a>**Lemma 34** (`factor_injective`)

Let $x,y\in A/\ker(f)$. Assume that $\bar{f}(x)= \bar{f}(y)$. Then $x= y$.

*Proof sketch.* From [Lemma 24](#mkQ_surjective) and [Lemma 25](#mkQ_eq_mkQ).

<details><summary>Lean</summary>

```lean
theorem factor_injective ⦃x y⦄ (h : f.factor x = f.factor y) : x = y := by
  obtain ⟨x, rfl⟩ := f.ker.mkQ_surjective x
  obtain ⟨y, rfl⟩ := f.ker.mkQ_surjective y
  exact f.ker.mkQ_eq_mkQ.mpr h
```

</details>


<a id="factor_surjective"></a>**Lemma 35** (`factor_surjective`)

Assume that for all $y\in B$, there is $x\in A$ such that $f(x)= y$. Let $y\in B$. Then there is $q\in A/\ker(f)$ such that $\bar{f}(q)= y$.

<details><summary>Lean</summary>

```lean
theorem factor_surjective (onto : ∀ y, ∃ x, f x = y) (y : B) : ∃ q, f.factor q = y := by
  obtain ⟨x, rfl⟩ := onto y
  exact ⟨f.ker.mkQ x, rfl⟩
```

</details>


*End of* `Hom`

*End of* `UniversalAlgebra`
