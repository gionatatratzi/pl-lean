================================================================================
PL08_PredEx.lean — TRADUZIONE ITALIANA E SVOLGIMENTO ESERCIZI
Formato TXT — indentazione con spazi (nessun tab)
================================================================================

NOTA: Ogni blocco Lean è delimitato da righe "---". L'indentazione è fatta solo
con spazi, quindi copia-incolla in qualsiasi editor preserva la struttura.
Per il PDF usare Pandoc con --listings (comando in fondo).

================================================================================
SEZIONE: UNIVERSALE (Universal)
================================================================================

ESERCIZIO (difficoltà 1/4) — Due quantificatori universali commutano.
--------------------------------------------------------------------------------
theorem forall_forall_swap {A B : Type} {R : A → B → Prop} :
    (∀ x, ∀ y, R x y) → ∀ y, ∀ x, R x y :=
  fun h y x => h x y
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 1/4) — Dimostrare il teorema seguente.
--------------------------------------------------------------------------------
example (f : Nat → Nat) (P Q : Nat → Prop) (h1 : ∀ x, P x → Q (f x)) (h2 : ∀ y, P y) :
  ∀ x, Q (f x) := by
  intro x
  apply h1 x
  apply h2
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — Il ∀ distribuisce sulla congiunzione (tactic mode).
--------------------------------------------------------------------------------
theorem forall_and_tac {A : Type} {P Q : A → Prop} :
    (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ (∀ x, Q x) := by
  constructor
  · intro h
    constructor
    · intro x
      exact (h x).1
    · intro x
      exact (h x).2
  · intro h x
    constructor
    · exact h.1 x
    · exact h.2 x
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — Come sopra, ma in term mode.
--------------------------------------------------------------------------------
theorem forall_and_term {A : Type} {P Q : A → Prop} :
    (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ (∀ x, Q x) :=
  ⟨fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩,
   fun h x => ⟨h.1 x, h.2 x⟩⟩
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — Dimostrare il teorema seguente.
--------------------------------------------------------------------------------
example (f : Nat → Nat) (P : Nat → Prop) (h : ∀ x, P x → P (f x)) :
  ∀ x, P x → P (f (f x)) := by
  intro x hpx
  apply h
  apply h
  exact hpx
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — True ↔ (∀ q : Prop, q → q).
--------------------------------------------------------------------------------
example : True ↔ (∀ q : Prop, q → q) := by
  constructor
  · intro _ q hq
    exact hq
  · intro _
    trivial
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 3/4) — Lemma di Yoneda.
--------------------------------------------------------------------------------
theorem yoneda (P : Prop) : P ↔ (∀ Q : Prop, (P → Q) → Q) := by
  constructor
  · intro hp Q hpq
    exact hpq hp
  · intro h
    exact h P id
--------------------------------------------------------------------------------

================================================================================
SEZIONE: ESISTENZIALE (Existential)
================================================================================

ESERCIZIO (difficoltà 1/4) — Se P vale per ogni elemento di A, e A è abitato,
allora esiste un elemento di A che soddisfa P.
--------------------------------------------------------------------------------
example {A : Type} {P : A → Prop} (a : A) :
    (∀ x, P x) → (∃ y, P y) := by
  intro h
  exact ⟨a, h a⟩
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — Se P vale per qualche x e Q segue da P x,
allora Q vale.
--------------------------------------------------------------------------------
example {A : Type} {P : A → Prop} {Q : Prop} :
    (∃ x, P x) → (∀ x, P x → Q) → Q := by
  intro hex hall
  rcases hex with ⟨a, pa⟩
  exact hall a pa
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4).
--------------------------------------------------------------------------------
example {A : Type} {P Q : A → Prop} :
    (∃ x, P x) → (∀ y, P y → Q y) → (∃ z, Q z) := by
  intro hex hall
  rcases hex with ⟨a, pa⟩
  exact ⟨a, hall a pa⟩
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4).
--------------------------------------------------------------------------------
example {A B : Type} {P : A → B → Prop} :
    (∃ x : A, ∀ y : B, P x y) → (∀ y : B, ∃ x : A, P x y) := by
  intro hex y
  rcases hex with ⟨x, hx⟩
  exact ⟨x, hx y⟩
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — (∀ x, P x → Q) ↔ ((∃ x, P x) → Q).
--------------------------------------------------------------------------------
example {A : Type} {P : A → Prop} {Q : Prop} :
    (∀ x, P x → Q) ↔ ((∃ x, P x) → Q) := by
  constructor
  · intro h hex
    rcases hex with ⟨a, pa⟩
    exact h a pa
  · intro h x px
    exact h ⟨x, px⟩
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — Proof term.
--------------------------------------------------------------------------------
theorem exists_forall_forall_exists_term {A B : Type} {R : A → B → Prop} :
    (∃ x, ∀ y, R x y) → ∀ y, ∃ x, R x y :=
  fun ⟨x, hx⟩ y => ⟨x, hx y⟩
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — Proof term.
--------------------------------------------------------------------------------
theorem exists_and_term {A : Type} {P Q : A → Prop} :
    (∃ x, P x ∧ Q x) → (∃ x, P x) ∧ (∃ x, Q x) :=
  fun ⟨a, hp, hq⟩ => ⟨⟨a, hp⟩, ⟨a, hq⟩⟩
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 3/4) — Il ∃ distribuisce sulla disgiunzione (tactic).
--------------------------------------------------------------------------------
theorem exists_or_tac {A : Type} {P Q : A → Prop} :
    (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x) := by
  constructor
  · intro h
    rcases h with ⟨a, hp | hq⟩
    · exact Or.inl ⟨a, hp⟩
    · exact Or.inr ⟨a, hq⟩
  · intro h
    cases h with
    | inl hp =>
      rcases hp with ⟨a, pa⟩
      exact ⟨a, Or.inl pa⟩
    | inr hq =>
      rcases hq with ⟨a, qa⟩
      exact ⟨a, Or.inr qa⟩
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 3/4) — Proof term.
--------------------------------------------------------------------------------
theorem exists_or_term {A : Type} {P Q : A → Prop} :
    (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x) :=
  ⟨fun ⟨a, hp | hq⟩ => Or.elim (Or.inl hp) (fun h => Or.inl ⟨a, h⟩) (fun _ => Or.inr ⟨a, hq⟩),
   fun h => match h with
     | .inl ⟨a, pa⟩ => ⟨a, .inl pa⟩
     | .inr ⟨a, qa⟩ => ⟨a, .inr qa⟩⟩
--------------------------------------------------------------------------------

================================================================================
SEZIONE: QUANTIFICATORI LIMITATI (Bounded quantifiers)
================================================================================

ESERCIZIO (difficoltà 2/4) — Se ogni elemento di l soddisfa P, e P implica Q,
allora ogni elemento di l soddisfa Q (tactic).
--------------------------------------------------------------------------------
theorem bounded_forall_tac {A : Type} {P Q : A → Prop} {l : List A} :
    (∀ x ∈ l, P x) → (∀ x, P x → Q x) → ∀ x ∈ l, Q x := by
  intro hl hpq x hx
  apply hpq
  apply hl
  exact hx
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — Proof term.
--------------------------------------------------------------------------------
theorem bounded_forall_term {A : Type} {P Q : A → Prop} {l : List A} :
    (∀ x ∈ l, P x) → (∀ x, P x → Q x) → ∀ x ∈ l, Q x :=
  fun hl hpq x hx => hpq x (hl x hx)
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 3/4) — Se P implica Q, e qualche elemento di l soddisfa P,
allora qualche elemento di l soddisfa Q (tactic).
--------------------------------------------------------------------------------
theorem bounded_exists_tac {A : Type} {P Q : A → Prop} {l : List A} :
    (∀ x, P x → Q x) → (∃ x ∈ l, P x) → ∃ x ∈ l, Q x := by
  intro hpq hex
  rcases hex with ⟨a, ha, pa⟩
  exact ⟨a, ha, hpq a pa⟩
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 3/4) — Proof term.
--------------------------------------------------------------------------------
theorem bounded_exists_term {A : Type} {P Q : A → Prop} {l : List A} :
    (∀ x, P x → Q x) → (∃ x ∈ l, P x) → ∃ x ∈ l, Q x :=
  fun hpq ⟨a, ha, pa⟩ => ⟨a, ha, hpq a pa⟩
--------------------------------------------------------------------------------

================================================================================
SEZIONE: NEGAZIONE (Negation)
================================================================================

ESERCIZIO (difficoltà 2/4) — Se ogni elemento soddisfa P, non può esistere
un elemento che fallisce P.
--------------------------------------------------------------------------------
theorem forall_not_exists_not {A : Type} {P : A → Prop} :
    (∀ x, P x) → ¬ (∃ x, ¬ P x) := by
  intro hall hex
  rcases hex with ⟨a, npa⟩
  exact npa (hall a)
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — Proof term.
--------------------------------------------------------------------------------
theorem not_exists_forall_not_term {A : Type} {P : A → Prop} :
    (¬ ∃ x, P x) ↔ ∀ x, ¬ P x :=
  ⟨fun h x px => h ⟨x, px⟩,
   fun h ⟨a, pa⟩ => h a pa⟩
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — Proof term.
--------------------------------------------------------------------------------
theorem exists_not_not_forall_term {A : Type} {P : A → Prop} :
    (∃ x, ¬ P x) → ¬ ∀ x, P x :=
  fun ⟨a, npa⟩ hall => npa (hall a)
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — False ↔ (∀ q : Prop, q).
--------------------------------------------------------------------------------
example : False ↔ (∀ q : Prop, q) := by
  constructor
  · intro hf q
    exact hf.elim
  · intro h
    exact h False
--------------------------------------------------------------------------------

================================================================================
SEZIONE: CONFUTARE CONGETTURE FALSE (Disproving false conjectures)
================================================================================

ESERCIZIO (difficoltà 1/4) — Confutare la congettura.
--------------------------------------------------------------------------------
example : ¬ (∀ b : Bool, b = false) := by
  intro h
  have htrue : true = false := h true
  cases htrue
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — Confutare che ogni naturale sia zero.
Usare 1 come controesempio.
--------------------------------------------------------------------------------
example : ¬ (∀ n : Nat, n = 0) := by
  intro h
  have h1 : 1 = 0 := h 1
  cases h1
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 3/4) — Confutare che ogni naturale sia pari.
--------------------------------------------------------------------------------
example : ¬ (∀ n : Nat, Even n) := by
  intro h
  have h1 : Even 1 := h 1
  unfold Even at h1
  rcases h1 with ⟨k, hk⟩
  cases k with
  | zero => cases hk
  | succ k => cases hk
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 3/4) — Confutare il converso di forall_or.
--------------------------------------------------------------------------------
example : ¬ (∀ (A : Type) (P Q : A → Prop),
    (∀ x, P x ∨ Q x) → (∀ x, P x) ∨ (∀ x, Q x)) := by
  intro h
  have hb : (∀ x : Bool, IsTrue x ∨ IsFalse x) → (∀ x : Bool, IsTrue x) ∨ (∀ x : Bool, IsFalse x) :=
    h Bool IsTrue IsFalse
  have hall : ∀ x : Bool, IsTrue x ∨ IsFalse x := by
    intro x
    cases x
    · exact Or.inr rfl
    · exact Or.inl rfl
  rcases hb hall with htrue | hfalse
  · have : false = true := htrue false
    cases this
  · have : true = false := hfalse true
    cases this
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 4/4) — Controesempio con Even e Odd su Nat.
--------------------------------------------------------------------------------
example :
    ¬ (∀ (A : Type) (P Q : A → Prop),
        ((∃ x, P x) ∧ (∃ x, Q x) →
          ∃ x, P x ∧ Q x)) := by
  intro h
  have hboth : ∃ x, Even x ∧ Odd x := by
    apply h Nat Even Odd
    constructor
    · exact ⟨0, 0, rfl⟩
    · exact ⟨1, 0, rfl⟩
  rcases hboth with ⟨n, ⟨he, ho⟩⟩
  unfold Even at he
  unfold Odd at ho
  rcases he with ⟨k, hk⟩
  rcases ho with ⟨j, hj⟩
  omega
--------------------------------------------------------------------------------

================================================================================
SEZIONE: IL CONFINE CLASSICO (Classical boundary)
================================================================================

ESERCIZIO (difficoltà 2/4) — (∃ x, P x) ∨ (∀ x, ¬ P x).
Hint: usare il terzo escluso su ∃ x, P x.
--------------------------------------------------------------------------------
theorem exists_or_forall_not {A : Type} {P : A → Prop} :
    (∃ x, P x) ∨ (∀ x, ¬ P x) := by
  rcases Classical.em (∃ x, P x) with hex | hnex
  · exact Or.inl hex
  · exact Or.inr (not_exists_forall_not.mp hnex)
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 3/4) — Ogni predicato o vale ovunque o ha un controesempio.
--------------------------------------------------------------------------------
example {A : Type} {P : A → Prop} :
    (∃ x, ¬ P x) ∨ (∀ y, P y) := by
  rcases Classical.em (∀ y, P y) with hall | hnot
  · exact Or.inr hall
  · exact Or.inl (not_forall_exists_not hnot)
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 3/4) — Se ogni x soddisfa P o Q, classicamente
o ogni x soddisfa P, o qualche x soddisfa Q.
--------------------------------------------------------------------------------
theorem forall_or_exists {A : Type} {P Q : A → Prop} :
    (∀ x, P x ∨ Q x) → (∀ x, P x) ∨ (∃ x, Q x) := by
  intro h
  rcases Classical.em (∀ x, P x) with hall | hnot
  · exact Or.inl hall
  · right
    have hex : ∃ x, ¬ P x := not_forall_exists_not hnot
    rcases hex with ⟨a, npa⟩
    have hpq : P a ∨ Q a := h a
    cases hpq with
    | inl pa => exact absurd pa npa
    | inr qa => exact ⟨a, qa⟩
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 4/4) — Il paradosso dell'ubriacone.
--------------------------------------------------------------------------------
theorem drinker_paradox {A : Type} (a : A) (P : A → Prop) :
    ∃ x, P x → ∀ y, P y := by
  rcases Classical.em (∀ y, P y) with hp | hnp
  · exists a
    intro _
    exact hp
  · have nex : ∃ x, ¬ P x := not_forall_exists_not hnp
    rcases nex with ⟨a, ha⟩
    exists a
    intro pa
    exact absurd pa ha
--------------------------------------------------------------------------------

================================================================================
SEZIONE: UGUAGLIANZA (Equality)
================================================================================

ESERCIZIO (difficoltà 1/4) — Transitività dell'uguaglianza.
--------------------------------------------------------------------------------
theorem eq_trans {A : Type} {a b c : A} : a = b → b = c → a = c := by
  intro hab hbc
  rw [hab, hbc]
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 1/4) — Congruenza: se a = b allora f a = f b.
--------------------------------------------------------------------------------
theorem eq_congr {A B : Type} {a b : A} (f : A → B) : a = b → f a = f b := by
  intro h
  rw [h]
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — Principio di Leibniz.
--------------------------------------------------------------------------------
theorem eq_subst {A : Type} {P : A → Prop} {a b : A} : a = b → P a → P b := by
  intro hab pa
  rw [hab] at pa
  exact pa
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 1/4) — Congruenza per funzione a due argomenti.
--------------------------------------------------------------------------------
theorem eq_congr₂
    {A B C : Type} {a₁ a₂ : A} {b₁ b₂ : B}
    (f : A → B → C) :
    a₁ = a₂ → b₁ = b₂ → f a₁ b₁ = f a₂ b₂ := by
  intro ha hb
  rw [ha, hb]
--------------------------------------------------------------------------------

================================================================================
SEZIONE: TIPI DIPENDENTI (Dependent types)
================================================================================

ESERCIZIO (difficoltà 1/4) — Inabitante del tipo di funzione dipendente.
--------------------------------------------------------------------------------
def depFunInhabitant₁ : (b1 b2 : Bool) →
  (match b1,b2 with
    | false,false => Bool
    | false,true  => Nat
    | true,_      => Prop) :=
  fun b1 b2 =>
    match b1, b2 with
    | false, false => true
    | false, true  => 0
    | true, _      => True
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — Inabitante del tipo di funzione dipendente.
--------------------------------------------------------------------------------
def depFunInhabitant₂ : (n : Nat) → (if n<=1 then Bool else Unit) :=
  fun n =>
    if h : n <= 1 then true else ()
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — modifyChoice: per un naturale aggiungi uno,
per una stringa aggiungi "!".
--------------------------------------------------------------------------------
#eval "hello " ++ "world"

def modifyChoice : (b : Bool) → Choice b → Choice b :=
  fun b x =>
    match b with
    | true  => x + 1
    | false => x ++ "!"
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 1/4) — Costruire due coppie dipendenti.
--------------------------------------------------------------------------------
def natChoicePair : (b : Bool) × Choice b :=
  ⟨true, 42⟩

def stringChoicePair : (b : Bool) × Choice b :=
  ⟨false, "hello"⟩
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — choiceSize: se il tag è true restituisci il
naturale, se è false restituisci la lunghezza della stringa.
--------------------------------------------------------------------------------
def choiceSize : ((b : Bool) × Choice b) → Nat :=
  fun p =>
    match p with
    | ⟨true, n⟩  => n
    | ⟨false, s⟩ => s.length
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 2/4) — doubleWithProof: restituisci 2n con prova che è pari.
--------------------------------------------------------------------------------
def doubleWithProof (n : Nat) : {m : Nat // Even m} :=
  ⟨2 * n, ⟨n, rfl⟩⟩

example : (doubleWithProof 7).val = 14 := by
  rfl
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 1/4) — Recuperare la proprietà di correttezza da sqrt4.
--------------------------------------------------------------------------------
theorem sqrt4_correct : sqrt4.val * sqrt4.val = 4 :=
  sqrt4.property
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 1/4) — Un sottotipo conserva il testimone come dato.
--------------------------------------------------------------------------------
def subtypeWitness {A : Type} {P : A → Prop} :
    {x : A // P x} → A :=
  fun s => s.val
--------------------------------------------------------------------------------

ESERCIZIO (difficoltà 3/4) — Principio di induzione via Nat.rec, senza tactic.
--------------------------------------------------------------------------------
theorem nat_induction_term
    {P : Nat → Prop}
    (h0 : P 0)
    (hs : ∀ n, P n → P (n + 1)) :
    ∀ n, P n :=
  fun n => Nat.rec h0 (fun k ih => hs k ih) n
--------------------------------------------------------------------------------

================================================================================
COME GENERARE IL PDF DA QUESTO TXT
================================================================================

Opzione A — Pandoc con --listings (preserva indentazione):

  pandoc PL08_PredEx.txt -o PL08_PredEx.pdf \
    --pdf-engine=xelatex \
    -V geometry:margin=2cm \
    -V monofont="DejaVu Sans Mono" \
    --listings

Opzione B — rinomina in .md e usa:

  pandoc PL08_PredEx.md -o PL08_PredEx.pdf \
    --pdf-engine=xelatex \
    -V geometry:margin=2cm \
    --listings

Opzione C — compilazione Lean + verso:

  lake env lean PL08_PredEx.lean
  lake exe verso
  pandoc output.html -o PL08_PredEx.pdf --pdf-engine=xelatex

Nota: il file TXT usa solo spazi (nessun tab), quindi anche un semplice
copia-incolla in Notepad/gedit/writer mantiene l'allineamento verticale.
================================================================================
FINE
================================================================================