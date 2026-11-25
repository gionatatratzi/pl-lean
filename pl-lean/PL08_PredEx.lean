import PL_Lean.PL08_Pred

section Exercises

/-
In the exercises, you are free to write proofs in term or in tactic mode
(unless otherwise specified).
-/

section Universal

/- __Exercise (difficulty: 1/4)__ Two universal quantifiers commute. -/

theorem forall_forall_swap {A B : Type} {R : A → B → Prop} :
    (∀ x, ∀ y, R x y) → ∀ y, ∀ x, R x y :=
  fun h y x => h x y


/- __Exercise (difficulty 1/4)__ Prove the following theorem. -/

example (f : Nat → Nat) (P Q : Nat → Prop) (h1 : ∀ x, P x → Q (f x)) (h2 : ∀ y, P y) :
  ∀ x, Q (f x) := by
  intro x
  apply h1
  apply h2


/- __Exercise (difficulty: 2/4)__ A universal quantifier distributes over conjunction. -/

theorem forall_and_tac {A : Type} {P Q : A → Prop} :
    (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ (∀ x, Q x) := by
  constructor
  . intro h
    constructor
    . intro x
      exact (h x).left
    . intro x
      exact (h x).right
  . intro h x
    constructor
    . exact h.left x
    . exact h.right x


/- __Exercise (difficulty: 2/4)__ Same as before, but in term mode. -/

theorem forall_and_term {A : Type} {P Q : A → Prop} :
    (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ (∀ x, Q x) :=
  sorry


/- __Exercise (difficulty 2/4)__ Prove the following theorem. -/

example (f : Nat → Nat) (P : Nat → Prop) (h : ∀ x, P x → P (f x)) :
  ∀ x, P x → P (f (f x)) := by
  intro x px
  apply h
  apply h
  exact px


/- __Exercise (difficulty: 2/4)__ -/

example: True ↔ (∀ q: Prop, q → q) := by
  constructor
  . intro _ q hq
    exact hq
  . intro h
    trivial


/- __Exercise (difficulty: 3/4)__ Yoneda lemma. -/

theorem yoneda (P : Prop) : P ↔ (∀ Q: Prop, (P → Q) → Q) := by
  constructor
  . intro p Q h
    exact h p
  . intro h
    apply h
    exact id

end Universal



section Existential

/- __Exercise (difficulty: 1/4)__ If `P` is satisfied by every element of `A`, and `A` is
inhabited, then there exists some element of `A` that satisfies `P`. -/

example {A : Type} {P : A → Prop} (a : A) :
    (∀ x, P x) → (∃ y, P y) := by
  intro h
  exact ⟨a, h a⟩


/- __Exercise (difficulty: 2/4)__ If `P` is satisfied by some element of `A`, and `Q` is
satisfied when `P x` is satisfied, then `Q` is satisfied. -/

example {A : Type} {P : A → Prop} {Q : Prop} :
    (∃ x, P x) → (∀ x, P x → Q) → Q := by
  intro ⟨a, pa⟩ h
  exact h a pa


/- __Exercise (difficulty: 2/4)__  -/

example {A : Type} {P Q : A → Prop} :
    (∃ x, P x) → (∀ y, P y → Q y) → (∃ z, Q z) := by
  intro ⟨a, pa⟩ h
  exact ⟨a, h a pa⟩


/- __Exercise (difficulty: 2/4)__  -/

example {A B : Type} {P : A → B → Prop} :
    (∃ x : A, ∀ y : B, P x y) → (∀ y : B, ∃ x : A, P x y) := by
  intro ⟨a, h⟩ y
  exact ⟨a, h y⟩


/- __Exercise (difficulty: 2/4)__  -/

example {A : Type} {P : A → Prop} {Q : Prop} :
    (∀ x, P x → Q) ↔ ((∃ x, P x) → Q) := by
  constructor
  . intro h ⟨a, pa⟩
    exact h a pa
  . intro h a pa
    apply h
    exact ⟨a, pa⟩


/- __Exercise (difficulty: 2/4)__ Proof term. -/

theorem exists_forall_forall_exists_term {A B : Type} {R : A → B → Prop} :
    (∃ x, ∀ y, R x y) → ∀ y, ∃ x, R x y :=
  fun ⟨a, fa⟩ y => ⟨a, fa y⟩


/- __Exercise (difficulty: 2/4)__ Proof term. -/

theorem exists_and_term {A : Type} {P Q : A → Prop} :
    (∃ x, P x ∧ Q x) → (∃ x, P x) ∧ (∃ x, Q x) :=
  fun ⟨a, pa, qa⟩ => ⟨⟨a, pa⟩, ⟨a, qa⟩⟩


/- __Exercise (difficulty: 3/4)__ An existential quantifier distributes over disjunction. -/

theorem exists_or_tac {A : Type} {P Q : A → Prop} :
    (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x) := by
  sorry


/- __Exercise (difficulty: 3/4)__ Proof term. -/

theorem exists_or_term {A : Type} {P Q : A → Prop} :
    (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x) :=
  sorry


end Existential



section Bounded_quantifiers

/- __Exercise (difficulty: 2/4)__ Prove that if every element of `l` satisfies `P`,
and `P` implies `Q` for every object, then every element of `l` satisfies `Q`. -/

theorem bounded_forall_tac {A : Type} {P Q : A → Prop} {l : List A} :
    (∀ x ∈ l, P x) → (∀ x, P x → Q x) → ∀ x ∈ l, Q x := by
  intro h1 h2 x hx
  apply h2 x
  apply h1 x hx

theorem bounded_forall_term {A : Type} {P Q : A → Prop} {l : List A} :
    (∀ x ∈ l, P x) → (∀ x, P x → Q x) → ∀ x ∈ l, Q x :=
  fun h1 h2 x hx => h2 x (h1 x hx)

/- __Exercise (difficulty: 3/4)__ Prove that if `P` implies `Q` for every object,
and some element of `l` satisfies `P`, then some element of `l` satisfies `Q`. -/

theorem bounded_exists_tac {A : Type} {P Q : A → Prop} {l : List A} :
    (∀ x, P x → Q x) → (∃ x ∈ l, P x) → ∃ x ∈ l, Q x := by
  intro h1 ⟨a, ha, pa⟩
  exists a
  constructor
  . exact ha
  . apply h1 a pa

theorem bounded_exists_term {A : Type} {P Q : A → Prop} {l : List A} :
    (∀ x, P x → Q x) → (∃ x ∈ l, P x) → ∃ x ∈ l, Q x :=
  fun h1 ⟨a, ha, pa⟩ => ⟨a, ha, h1 a pa⟩

end Bounded_quantifiers



section Negation

/- __Exercise (difficulty: 2/4).__ If every element satisfies `P`, there cannot
exist an element that fails to satisfy `P`. -/

theorem forall_not_exists_not {A : Type} {P : A → Prop} :
    (∀ x, P x) → ¬ (∃ x, ¬ P x) := by
  intro h1 ⟨a, h2⟩
  have h3 := h1 a
  contradiction


/- __Exercise (difficulty: 2/4)__ Proof term. -/

theorem not_exists_forall_not_term {A : Type} {P : A → Prop} :
    (¬ ∃ x, P x) ↔ ∀ x, ¬ P x :=
  sorry


/- __Exercise (difficulty: 2/4)__ Proof term. -/

theorem exists_not_not_forall_term {A : Type} {P : A → Prop} :
    (∃ x, ¬ P x) → ¬ ∀ x, P x :=
  fun ⟨a, h1⟩ h2 => h1 (h2 a)


/- __Exercise (difficulty: 2/4)__ -/

example: False ↔ (∀ q: Prop, q) := by
  constructor
  . intro h q
    contradiction
  . intro h
    have hq := h False
    contradiction

end Negation



section Disproving_false_conjectures

/- __Exercise (difficulty: 1/4)__ Disprove the conjecture. -/

example : ¬ (∀ b : Bool, b = false) := by
  intro h
  have h1 := h true
  contradiction


/-
__Exercise (difficulty: 2/4)__ Disprove the conjecture that every natural number is zero.
Use `1` as a counterexample.
-/

example : ¬ (∀ n : Nat, n = 0) := by
  intro h
  have h1 := h 1
  contradiction


/-
__Exercise (difficulty: 3/4)__ Disprove the conjecture that every natural number is even.
Hint: choose a witness for the counterexample and unfold the definition of `Even`.
To close the proof, proceed by `cases` on the `Nat` in the proof context.
-/

example : ¬ (∀ n : Nat, Even n) := by
  sorry


/-
__Exercise (difficulty: 3/4)__  In Checkpoint 3 you saw that the converse of `forall_or`
is not provable.  Now disprove it formally, with the same method as above: choose `Bool`,
and the two predicates `IsTrue` and `IsFalse`.  Every Boolean is true or false,
but it is not true that every Boolean is true, nor that every Boolean is false.
-/

example : ¬ (∀ (A : Type) (P Q : A → Prop),
    (∀ x, P x ∨ Q x) → (∀ x, P x) ∨ (∀ x, Q x)) := by
  sorry


/-
__Exercise (difficulty: 4/4)__ Consider again the false conjecture:

   ∀ (A : Type) (P Q : A → Prop),
    (∃ x, P x) ∧ (∃ x, Q x) →
      ∃ x, P x ∧ Q x

We can give a more mathematically interesting counterexample by taking:

* `A = Nat`;
* `P x = Even x`;
* `Q x = Odd x`.

There are even numbers and there are odd numbers, but no natural number is
both even and odd.

Assume that `Even` and `Odd` have previously been defined by:

    def Even (n : Nat) : Prop := ∃ k, n = 2 * k
    def Odd  (n : Nat) : Prop := ∃ k, n = 2 * k + 1

Hint: use `omega` to find the final contradiction.
-/

example :
    ¬ (∀ (A : Type) (P Q : A → Prop),
        ((∃ x, P x) ∧ (∃ x, Q x) →
          ∃ x, P x ∧ Q x)) := by
  sorry

end Disproving_false_conjectures



section Classical_boundary

/- __Exercise (difficulty: 2/4)__ Hint: use excluded middle on `∃ x, P x`. -/

theorem exists_or_forall_not {A : Type} {P : A → Prop} :
    (∃ x, P x) ∨ (∀ x, ¬ P x) := by
  sorry


/- __Exercise (difficulty: 3/4)__ Every predicate either holds everywhere or
has a counterexample.

Hint: use excluded middle, then reuse a theorem from the lecture. -/

example {A : Type} {P : A → Prop} :
    (∃ x , ¬ P x) ∨ (∀ y, P y) := by
  sorry


/-
__Exercise (difficulty: 3/4).__ Suppose that every `x` satisfies either `P` or `Q`.
Classically, either every `x` satisfies `P`, or some `x` satisfies `Q`.

Hint:
* use excluded middle on `∀ x, P x`;
* if it is false, obtain an `x` satisfying `¬ P x` (you can reuse a previous result);
* apply the hypothesis to that `x`.
-/

theorem forall_or_exists {A : Type} {P Q : A → Prop} :
    (∀ x, P x ∨ Q x) → (∀ x, P x) ∨ (∃ x, Q x) := by
  sorry


/-
__Exercise (difficulty: 4/4)__ The drinker paradox.

The argument does not claim that the selected person drinks. If everybody
drinks, choose any person. Otherwise, choose a person who does not drink.

Hint: use excluded middle on `∀ y, P y`.
-/

theorem drinker_paradox {A : Type} (a : A) (P : A → Prop) :
    ∃ x, P x → ∀ y, P y := by
  rcases Classical.em (∀ y, P y) with hp | hnp
  . exists a
    intro pa
    apply hp
  . have nex : ∃ x, ¬ P x := by
      apply not_forall_exists_not
      exact hnp
    rcases nex with ⟨a,ha⟩
    exists a
    intro pa
    contradiction


end Classical_boundary



section Equality

/- __Exercise (difficulty: 1/4)__ Transitivity of equality. -/

theorem eq_trans {A : Type} {a b c : A} : a = b → b = c → a = c := by
  intro h1 h2
  rw [h1]
  exact h2


/- __Exercise (difficulty: 1/4)__ Equal arguments give equal results (congruence):
if `a = b` then `f a = f b`, for every function `f`. -/

theorem eq_congr {A B : Type} {a b : A} (f : A → B) : a = b → f a = f b := by
  intro h
  rw [h]


/- __Exercise (difficulty: 2/4)__ Leibniz's principle: if `a = b` and the predicate `P`
holds for `a`, then it holds for `b`. -/

theorem eq_subst {A : Type} {P : A → Prop} {a b : A} : a = b → P a → P b := by
  sorry


/- __Exercise (difficulty: 1/4)__ Congruence for a function of two arguments. -/

theorem eq_congr₂
    {A B C : Type} {a₁ a₂ : A} {b₁ b₂ : B}
    (f : A → B → C) :
    a₁ = a₂ → b₁ = b₂ → f a₁ b₁ = f a₂ b₂ := by
  intro h1 h2
  rw [h1]
  rw [h2]

end Equality



section Dependent_types

/- __Exercise (difficulty: 1/4)__ Define an inhabitant of the dependent function type below.
-/

def depFunInhabitant₁ : (b1 b2 : Bool) →
  (match b1,b2 with
    | false,false => Bool
    | false,true  => Nat
    | true,_      => Prop) :=
  fun b1 b2 =>
    match b1,b2 with
    | false,false => true
    | false,true  => 0
    | true,_      => True

/- __Exercise (difficulty: 2/4)__ Define an inhabitant of the dependent function type below.
-/

def depFunInhabitant₂ : (n : Nat) → (if n<=1 then Bool else Unit) :=
  sorry

/-
__Exercise (difficulty: 2/4)__ The type of the second argument and of the
result both depend on `b`. For a natural number, add one. For a string, append `"!"`.
-/

#eval "hello " ++ "world"

def modifyChoice : (b : Bool) → Choice b → Choice b :=
  sorry

/-
__Exercise (difficulty: 1/4)__ Construct two dependent pairs, one containing
a natural number and one containing a string.
-/

def natChoicePair : (b : Bool) × Choice b :=
  sorry

def stringChoicePair : (b : Bool) × Choice b :=
  sorry


/-
__Exercise (difficulty: 2/4)__ Return the natural number stored in the pair
when the tag is `true`. When the tag is `false`, return the length of the
stored string. `s.length` gives the length of `s`. -/

def choiceSize : ((b : Bool) × Choice b) → Nat :=
  sorry


/-
__Exercise (difficulty: 2/4)__ Return twice `n`, together with a proof that
the result is even.
-/

def doubleWithProof (n : Nat) : {m : Nat // Even m} :=
  sorry

example : (doubleWithProof 7).val = 14 := by
  sorry


/-
__Exercise (difficulty: 1/4)__ Recover the correctness property stored in `sqrt4`.
-/

theorem sqrt4_correct : sqrt4.val * sqrt4.val = 4 :=
  rfl


/-
__Exercise (difficulty: 1/4)__ A subtype stores its witness as data, so it
can always be extracted.
-/

def subtypeWitness {A : Type} {P : A → Prop} :
    {x : A // P x} → A := by
  intro s
  exact s.val

/-
__Exercise (difficulty: 3/4).__ Prove the induction principle directly using
`Nat.rec`, without using the `induction` tactic.
-/

theorem nat_induction_term
    {P : Nat → Prop}
    (h0 : P 0)
    (hs : ∀ n, P n → P (n + 1)) :
    ∀ n, P n :=
  Nat.rec h0 hs


end Dependent_types


end Exercises
