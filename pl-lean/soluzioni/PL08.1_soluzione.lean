================================================================================
PL08_Pred.lean — TRADUZIONE ITALIANA E SVOLGIMENTO ESERCIZI
Formato TXT — indentazione con spazi (nessun tab)
================================================================================

NOTA: Ogni blocco Lean è delimitato da righe di "---". L'indentazione è fatta
solo con spazi, quindi il copia-incolla in qualsiasi editor preserva la
struttura. Per il PDF usare Pandoc con --listings (vedi in fondo).

================================================================================
SEZIONE: PREDICATI (Predicates)
================================================================================

Un predicato su un tipo A è una funzione A → Prop: prende un valore di tipo A
e restituisce una proposizione.

--------------------------------------------------------------------------------
def IsZero (n : Nat) : Prop :=
  n = 0

def Even (n : Nat) : Prop :=
  ∃ k : Nat, n = 2 * k

def Odd (n : Nat) : Prop :=
  ∃ k : Nat, n = 2 * k + 1

example : IsZero 0 := by rfl

example : Even 42 := by exists 21

example : ¬ IsZero 3 := by
  intro h
  cases h
--------------------------------------------------------------------------------

CHECKPOINT 1 — Tipi delle espressioni:

  IsZero                              : Nat → Prop   (predicato)
  IsZero (2+2)                        : Prop         (proposizione)
  if True then True else False        : errore di tipo (mescola Prop e Bool)
  if (IsZero 0) = true then ...       : errore (IsZero 0 è Prop, non Bool)
  (fun (n : Nat) => n + 1 = 3)        : Nat → Prop   (predicato)
  (fun (n : Nat) => if n = 0 ...)     : errore (n = 0 è Prop, non Bool)
  Even                                : Nat → Prop
  (fun (d n : Nat) => ∃ q, n = d*q)   : Nat → Nat → Prop
  (fun n => ∀ q, (∃ d, n = d*q) → q = 1 ∨ q = n) : Nat → Prop

================================================================================
SEZIONE: QUANTIFICATORE UNIVERSALE (Universal)
================================================================================

--------------------------------------------------------------------------------
def AddZeroId (n : Nat) := n + 0 = n
#check AddZeroId

theorem add_zero : ∀ n : Nat, AddZeroId n := by
  intro n
  rfl

theorem add_zero_term : ∀ n : Nat, AddZeroId n :=
  fun _n => rfl

theorem univ_inst {A : Type} {P : A → Prop} (a : A) : (∀ x, P x) → P a := by
  intro h
  apply h a

theorem univ_inst_term {A : Type} {P : A → Prop} (a : A) : (∀ x, P x) → P a :=
  fun h => h a

theorem forall_imp_forall {A : Type} {P Q : A → Prop} :
    (∀ x, P x → Q x) → (∀ y, P y) → ∀ z, Q z := by
  intro hpq hp z
  have pz : P z := by apply hp z
  have pqz : P z → Q z := by apply hpq z
  apply pqz pz

theorem forall_imp_forall_term {A : Type} {P Q : A → Prop} :
    (∀ x, P x → Q x) → (∀ y, P y) → ∀ z, Q z :=
  fun hpq hp z => hpq z (hp z)
--------------------------------------------------------------------------------

CHECKPOINT 2 — Tipi:

  (∀ n : Nat, n + 0 = n)      : Prop
  (∀ P : Prop, P → P)         : Prop
  (∀ A : Type, A → A)         : Type 1

ESERCIZIO (difficoltà 2/4) — forall_or
--------------------------------------------------------------------------------
theorem forall_or {A : Type} {P Q : A → Prop} :
    (∀ x, P x) ∨ (∀ x, Q x) → ∀ x, P x ∨ Q x := by
  intro h x
  cases h with
  | inl hp => exact Or.inl (hp x)
  | inr hq => exact Or.inr (hq x)

theorem forall_or_term {A : Type} {P Q : A → Prop} :
    (∀ x, P x) ∨ (∀ x, Q x) → ∀ x, P x ∨ Q x :=
  fun h x => match h with
  | .inl hp => .inl (hp x)
  | .inr hq => .inr (hq x)
--------------------------------------------------------------------------------

CHECKPOINT 3 — Il converso (∀ x, P x ∨ Q x) → (∀ x, P x) ∨ (∀ x, Q x)
NON è dimostrabile costruttivamente. Controesempio: P x = "x è pari",
Q x = "x è dispari" sui naturali. L'ipotesi è vera, ma la conclusione
richiederebbe di decidere uniformemente quale delle due vale per tutti.

================================================================================
SEZIONE: QUANTIFICATORE ESISTENZIALE (Existential)
================================================================================

--------------------------------------------------------------------------------
theorem exists_five : ∃ n : Nat, n + 2 = 5 := by
  exists 3

theorem exists_five_term : ∃ n : Nat, n + 2 = 5 :=
  ⟨3, rfl⟩
--------------------------------------------------------------------------------

ESERCIZIO (1/4) — exists_pair
--------------------------------------------------------------------------------
theorem exists_pair : ∃ n : Nat, ∃ m : Nat, n + m = 5 ∧ n+1 = m := by
  exists 2
  exists 3
  constructor
  · rfl
  · rfl

theorem exists_pair_term : ∃ n : Nat, ∃ m : Nat, (n + m = 5 ∧ n+1 = m) :=
  ⟨2, 3, rfl, rfl⟩
--------------------------------------------------------------------------------

ESERCIZIO (1/4) — exists_intro
--------------------------------------------------------------------------------
theorem exists_intro {A : Type} {P : A → Prop} (a : A) : P a → ∃ x, P x := by
  intro h
  exact ⟨a, h⟩

theorem exists_intro_term {A : Type} {P : A → Prop} (a : A) : P a → ∃ x, P x :=
  fun h => ⟨a, h⟩
--------------------------------------------------------------------------------

--------------------------------------------------------------------------------
theorem exists_mono {A : Type} {P Q : A → Prop} :
    (∀ x, P x → Q x) → (∃ x, P x) → ∃ x, Q x := by
  intro f h
  rcases h with ⟨a, pa⟩
  exists a
  apply f a
  exact pa

theorem exists_mono_term {A : Type} {P Q : A → Prop} :
    (∀ x, P x → Q x) → (∃ x, P x) → ∃ x, Q x :=
  fun f ⟨a, pa⟩ => ⟨a, f a pa⟩
--------------------------------------------------------------------------------

ESERCIZIO (2/4) — exists_and
--------------------------------------------------------------------------------
theorem exists_and {A : Type} {P Q : A → Prop} :
    (∃ x, P x ∧ Q x) → (∃ x, P x) ∧ (∃ x, Q x) := by
  intro h
  rcases h with ⟨a, hp, hq⟩
  constructor
  · exact ⟨a, hp⟩
  · exact ⟨a, hq⟩
--------------------------------------------------------------------------------

CHECKPOINT 4 — Il converso (∃ x, P x) ∧ (∃ x, Q x) → ∃ x, P x ∧ Q x
NON è dimostrabile. Controesempio: su Bool, P b := b = false,
Q b := b = true. Esistono false con P e true con Q, ma nessun b con entrambi.

ESERCIZIO (3/4) — exists_forall_forall_exists
--------------------------------------------------------------------------------
theorem exists_forall_forall_exists {A B : Type} {R : A → B → Prop} :
    (∃ x, ∀ y, R x y) → ∀ y, ∃ x, R x y := by
  intro h y
  rcases h with ⟨x, hx⟩
  exact ⟨x, hx y⟩
--------------------------------------------------------------------------------

CHECKPOINT 5 — Il converso (∀ y, ∃ x, R x y) → ∃ x, ∀ y, R x y
NON è dimostrabile costruttivamente. "Ognuno ha un amico" non implica
"esiste qualcuno amico di tutti". Come programma: dal primo si ottiene
una funzione y ↦ x, ma non un singolo x uniforme.

================================================================================
SEZIONE: NEGAZIONE (Negation)
================================================================================

ESERCIZIO (2/4) — not_exists_forall_not
--------------------------------------------------------------------------------
theorem not_exists_forall_not {A : Type} {P : A → Prop} :
  (¬ ∃ x, P x) ↔ ∀ x, ¬ P x := by
  constructor
  · intro h x px
    exact h ⟨x, px⟩
  · intro h hex
    rcases hex with ⟨a, pa⟩
    exact h a pa
--------------------------------------------------------------------------------

================================================================================
SEZIONE: QUANTIFICATORI LIMITATI (Bounded quantifiers)
================================================================================

--------------------------------------------------------------------------------
example : 2 ∈ [1,5,2,3] := by trivial
example : ¬ (4 ∈ [1,5,2,3]) := by trivial

theorem forall_nil_tac {A : Type} {P : A → Prop} : ∀ x ∈ ([] : List A), P x := by
  intro x hx
  cases hx

theorem forall_nil_term {A : Type} {P : A → Prop} : ∀ x ∈ ([] : List A), P x :=
  fun _ hx => nomatch hx
--------------------------------------------------------------------------------

ESERCIZIO (1/4) — not_exists_nil
--------------------------------------------------------------------------------
theorem not_exists_nil_tac {A : Type} {P : A → Prop} : ¬ ∃ x ∈ ([] : List A), P x := by
  intro h
  rcases h with ⟨x, hx, _⟩
  cases hx

theorem not_exists_nil_term {A : Type} {P : A → Prop} : ¬ ∃ x ∈ ([] : List A), P x :=
  fun h => by
    rcases h with ⟨x, hx, _⟩
    cases hx
--------------------------------------------------------------------------------

================================================================================
SEZIONE: CONFUTARE CONGETTURE FALSE (Disproving false conjectures)
================================================================================

--------------------------------------------------------------------------------
example : ¬ (false = true) := by
  intro h
  cases h

example : ¬ (∀ b : Bool, b = true) := by
  intro h
  have hfalse : false = true := h false
  cases hfalse

theorem counterexample_disproves_forall {A : Type} {P : A → Prop} :
    (∃ x, ¬ P x) → ¬ ∀ x, P x := by
  intro hcex hall
  rcases hcex with ⟨a, npa⟩
  have pa : P a := hall a
  exact npa pa
--------------------------------------------------------------------------------

--------------------------------------------------------------------------------
def IsFalse : Bool → Prop := fun b => b = false
def IsTrue  : Bool → Prop := fun b => b = true

example :
    ¬ (∀ (A : Type) (P Q : A → Prop),
        ((∃ x, P x) ∧ (∃ x, Q x) →
          ∃ x, P x ∧ Q x)) := by
  intro h
  have hboth : ∃ x, IsFalse x ∧ IsTrue x := by
    apply h Bool IsFalse IsTrue
    constructor
    . exact ⟨false, rfl⟩
    . exact ⟨true, rfl⟩
  rcases hboth with ⟨b, ⟨hbfalse, hbtrue⟩⟩
  unfold IsFalse at hbfalse
  unfold IsTrue at hbtrue
  rw [hbfalse] at hbtrue
  cases hbtrue
--------------------------------------------------------------------------------

ESERCIZIO (1/4) — Confutare ∀ P Q : Prop, P ∨ Q → P
--------------------------------------------------------------------------------
example : ¬ (∀ P Q : Prop, P ∨ Q → P) := by
  intro h
  have hbad : False ∨ True → False := h False True
  have hf : False := hbad (Or.inr True.intro)
  exact hf
--------------------------------------------------------------------------------
(Controesempio: P = False, Q = True. P ∨ Q è vero, ma P è falso.)

================================================================================
SEZIONE: IL CONFINE CLASSICO (Classical boundary)
================================================================================

--------------------------------------------------------------------------------
#check Classical.byContradiction

theorem not_forall_exists_not {A : Type} {P : A → Prop} :
    (¬ ∀ x, P x) → ∃ x, ¬ P x := by
  intro h
  apply Classical.byContradiction
  intro hne
  apply h
  intro x
  apply Classical.byContradiction
  intro hnp
  apply hne
  exact ⟨x, hnp⟩

#print axioms counterexample_disproves_forall
#print axioms not_forall_exists_not
--------------------------------------------------------------------------------

================================================================================
SEZIONE: UGUAGLIANZA (Equality)
================================================================================

CHECKPOINT 6 — Quali claim accetta Lean?

  example (n : Nat) : n + 0 = n := rfl     ACCETTATO
  example (n : Nat) : 0 + n = n := rfl     NON accettato (serve induzione)
  example : 2 + 2 = 4 := rfl               ACCETTATO (calcolo)

ESERCIZIO (1/4) — eq_symm
--------------------------------------------------------------------------------
theorem eq_symm {A : Type} {a b : A} : a = b → b = a := by
  intro h
  rw [h]
--------------------------------------------------------------------------------
(Oppure in term mode: fun h => h.symm)

================================================================================
SEZIONE: TIPI DIPENDENTI COME DATI (Dependent types)
================================================================================

--------------------------------------------------------------------------------
example : ((x : Nat) → Bool) = (Nat → Bool) := rfl

abbrev Choice : Bool → Type
  | true  => Nat
  | false => String

#check Choice
#check Choice true
example : Choice true = Nat := rfl
example : Choice false = String := rfl

def pick : (b : Bool) → Choice b
  | true  => 42
  | false => "forty-two"

#check pick
#eval pick true
#eval pick false

def pickPair : (b : Bool) × Choice b :=
  ⟨true, 42⟩

#check pickPair

theorem sqrt4_exists : ∃ n : Nat, n * n = 4 :=
  ⟨2, rfl⟩

def sqrt4 : {n : Nat // n * n = 4} :=
  ⟨2, rfl⟩

#eval sqrt4.val
#check sqrt4.property

#check @Nat.rec

theorem nat_induction {P : Nat → Prop} (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) :
    ∀ n, P n := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih => exact hs k ih
--------------------------------------------------------------------------------

================================================================================
COME GENERARE IL PDF DA QUESTO TXT
================================================================================

Opzione A — Pandoc con --listings (preserva indentazione):

  pandoc PL08_Pred.txt -o PL08_Pred.pdf \
    --pdf-engine=xelatex \
    -V geometry:margin=2cm \
    -V monofont="DejaVu Sans Mono" \
    --listings

Opzione B — se vuoi che Pandoc tratti i blocchi come codice Lean,
rinomina il file in PL08_Pred.md e usa:

  pandoc PL08_Pred.md -o PL08_Pred.pdf \
    --pdf-engine=xelatex \
    -V geometry:margin=2cm \
    --listings

Opzione C — compilazione Lean + verso (output fedele):

  lake env lean PL08_Pred.lean
  lake exe verso
  pandoc output.html -o PL08_Pred.pdf --pdf-engine=xelatex

Nota: il file TXT usa solo spazi (nessun tab), quindi anche un semplice
"copia-incolla" in Notepad/gedit/writer mantiene l'allineamento verticale.
================================================================================
FINE
================================================================================