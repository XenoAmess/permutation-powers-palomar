module
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
section
namespace Landau
def order : List Nat → Nat
  | [] => 1
  | d :: l => Nat.lcm d (order l)
end Landau
end
section
namespace Model
def join (d : Nat) (p q : Nat → Nat) (i : Nat) := if i < d then p i else d + q (i-d)
def rot (d e i : Nat) := (i + e) % d
def blocks (e : Nat) : List Nat → Nat → Nat
  | [] => id
  | d :: ds => join d (rot d e) (blocks e ds)
def power (p : Nat → Nat) : Nat → Nat → Nat
  | 0, i => i
  | e + 1, i => p (power p e i)
def Emb (m : Nat) (p : Nat → Nat) (n : Nat) (q : Nat → Nat) : Prop := ∃ f : Nat → Nat, (∀ i, i < m → f i < n) ∧ (∀ i j, i < j → j < m → f i < f j) ∧ (∀ i j, i < m → j < m → (p i < p j ↔ q (f i) < q (f j)))
end Model
end
section
open Model
namespace Single
def shape (a i j : Nat) : Prop := (i < a ∧ j < a ∧ i < j) ∨ (a ≤ i ∧ j < a) ∨ (a ≤ i ∧ a ≤ j ∧ i < j)
end Single
end
section
namespace Compact
abbrev Test := List (Nat → Prop)
def Good (t : Test) : Prop := ∀ p ∈ t, ∃ N : Nat, ∀ n ≥ N, p n
inductive Hit : Test → List Nat → Prop where
  | nil {w} : Hit [] w
  | skip {t w x} : Hit t w → Hit t (x :: w)
  | keep {p : Nat → Prop} {t x w} : p x → Hit t w → Hit (p :: t) (x :: w)
universe u
end Compact
end
section
namespace Assign
open Model
end Assign
end
section
namespace Boundary
def Permutes (n : Nat) (p : Nat → Nat) : Prop := (∀ i, i < n → p i < n) ∧ (∀ i j, i < n → j < n → p i = p j → i = j) ∧ (∀ j, j < n → ∃ i, i < n ∧ p i = j)
def power (p : Nat → Nat) : Nat → Nat → Nat
  | 0, i => i
  | e + 1, i => p (power p e i)
def Avoids312 (n : Nat) (p : Nat → Nat) : Prop := ¬ ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p b < p c ∧ p c < p a
def HeightAtMostThree (n : Nat) (p : Nat → Nat) : Prop := ¬ ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧ p d < p c ∧ p c < p b ∧ p b < p a
def HeightAtLeastThree (n : Nat) (p : Nat → Nat) : Prop := ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p c < p b ∧ p b < p a
def Contains4132 (n : Nat) (p : Nat → Nat) : Prop := ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧ p b < p d ∧ p d < p c ∧ p c < p a
def expand (k j : Nat) := if j < k then j else j + 1
def compress (k i : Nat) := if i < k then i else i - 1
def wrap (n v : Nat) := if v < n then v else v - n
def turn (k e i : Nat) := if i = k then k else expand k (wrap (2 * k - 1) (compress k i + e))
def root (k : Nat) := turn k 1
end Boundary
end
section
namespace Decompose
open Model
open Boundary (Permutes Avoids312 HeightAtLeastThree)
end Decompose
end
section
open Model Compact
namespace FiniteTests
def letters (e : Nat) (w : List Nat) : Test :=
  w.map fun d D => D = d ∨ e + d < D
universe u
end FiniteTests
end
section
open Model Compact
namespace Forced
def peak (k i : Nat) := if i = 0 then k-1 else i-1
def pat : List Nat → Nat → Nat
  | [] => id
  | k :: l => join k (peak k) (pat l)
inductive Pair (e : Nat) : List Nat → List Nat → Prop where
  | nil : Pair e [] []
  | cons {k d : Nat} {l w : List Nat} : (k-1 ≤ e%d ∧ 0 < d) → Pair e l w → Pair e (k::l) (d::w)
end Forced
end
section
open Model Forced
namespace Delay
def extra (L : Nat) : Nat → List Nat
  | 0 => []
  | r+1 => ((r+1)*L-1) :: extra L r
def hit (l : List Nat) (L r e : Nat) := Emb (l ++ List.replicate r 2).sum (pat (l ++ List.replicate r 2)) (l ++ extra L r).sum (blocks e (l ++ extra L r))
end Delay
end
section
namespace Spectrum
structure Test where
  e : Nat
  a : Nat
  b : Nat
  deriving DecidableEq
def Test.Valid (t : Test) : Prop := 0 < t.a ∧ 0 < t.b ∧ t.b ≤ t.e
def Test.Pass (t : Test) (d : Nat) : Prop := t.b ≤ t.e % d ∧ t.a ≤ d - t.e % d
def Represents (D : List Nat) (L : List Test) : Prop := L ≠ [] ∧ (∀ t ∈ L, t.Valid) ∧ ∀ d, 0 < d → (d ∈ D ↔ ∀ t ∈ L, ¬ t.Pass d)
def Data (D : List Nat) (N : Nat) : Prop := 1 ∈ D ∧ N ∈ D ∧ ∀ d ∈ D, 0 < d ∧ d ≤ N
def period : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (period n) (n + 1)
def Witness (D : List Nat) (c e : Nat) : Prop := 0 < e % c ∧ ∀ d ∈ D, e % d < e % c ∨ d - e % d < c - e % c
def Criterion (D : List Nat) (N : Nat) : Prop := ∀ c, 0 < c → c ≤ N → c ∉ D → ∃ e, 0 < e ∧ e ≤ period N ∧ Witness D c e
def Normalized (D : List Nat) (N : Nat) : Prop := ∀ c, 0 < c → c ≤ N → c ∉ D → ∃ X, 0 < X ∧ X ≤ period N ∧ X % c = c - 1 ∧ ∀ d ∈ D, X % d < c - 1
def Test.normalize (t : Test) : Test := ⟨t.e + (t.a - 1), 1, t.b + (t.a - 1)⟩
def check (D : List Nat) (N : Nat) : Bool := Nat.allLTTR (N + 1) fun c _ => (c == 0) || D.contains c || Nat.anyLTTR (period N + 1) fun X _ => decide (0 < X) && decide (X % c = c - 1) && D.all (fun d => decide (X % d < c - 1))
def DivisorClosed (D : List Nat) : Prop := ∀ d ∈ D, ∀ c, 0 < c → c ∣ d → c ∈ D
def obstruction : List Nat := [1, 2, 3, 5, 10, 15]
end Spectrum
end
section
namespace Automaton
open Model
abbrev State := List Nat → Prop
def initial : State := fun v => v = []
def step (M T : Nat) (s : State) (d : Nat) : State := fun v => s v ∨ ∃ u, s u ∧ u.length < M ∧ v = u ++ [min d T]
def run (M T : Nat) (w : List Nat) : State := w.foldl (step M T) initial
def words : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | M+1, T => [] :: (List.range (T+1)).flatMap fun d => (words M T).map (d :: ·)
def subsets : List (List Nat) → List State
  | [] => [fun _ => False]
  | x :: xs => subsets xs ++ (subsets xs).map (fun s v => v = x ∨ s v)
def states (M T : Nat) := subsets (words M T)
def capacity : Nat → Nat → Nat
  | 0, _ => 1
  | M+1, T => (T+1) * capacity M T + 1
structure Constraint where
  m : Nat
  e : Nat
  p : Nat → Nat
def accepts (cs : List Constraint) (s : State) : Prop := ∀ c ∈ cs, ∀ v, s v → ¬ Emb c.m c.p (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat _)) v) (blocks c.e v)
def limits : List Constraint → Nat × Nat
  | [] => (0, 0)
  | c :: cs => (max c.m (limits cs).1, max (c.e + c.m) (limits cs).2)
end Automaton
end
section
namespace Loops
open Model
abbrev State := Automaton.State
abbrev Constraint := Automaton.Constraint
abbrev initial := Automaton.initial
abbrev accepts := Automaton.accepts
abbrev states := Automaton.states
def step (M T : Nat) (s : State) (d : Nat) : State := fun v => Automaton.step M T s d v ∨ Automaton.step M T s 1 v
def run (M T : Nat) (w : List Nat) : State := w.foldl (step M T) initial
open Classical in
noncomputable def missing (s : State) (xs : List (List Nat)) := xs.filter fun v => decide (¬ s v)
noncomputable def rank (M T : Nat) (s : State) : Nat := (missing s (Automaton.words M T)).length
def Effective (cs : List Constraint) : Prop := ∃ c ∈ cs, ∃ w : List Nat, (∀ d ∈ w, 0 < d) ∧ Emb c.m c.p (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat _)) w) (blocks c.e w)
end Loops
end
section
namespace Alphabet
open Model
open Automaton (Constraint)
def Safe (cs : List Constraint) (D : List Nat) : Prop := ∀ w : List Nat, (∀ d ∈ w, d ∈ D) → ∀ c ∈ cs, ¬ Emb c.m c.p (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat _)) w) (blocks c.e w)
end Alphabet
end
section
namespace Series
abbrev Seq := Nat → Nat → Int
variable {α : Type}
open Classical in
noncomputable def words (step : α → Nat → α) (accept : α → Prop) :
    α → Nat → Nat → List (List Nat)
  | s, n, 0 => if n = 0 ∧ accept s then [[]] else []
  | s, n, k+1 => (List.range n).flatMap fun i =>
      (words step accept (step s (i+1)) (n-(i+1)) k).map (List.cons (i+1))
noncomputable def count (step : α → Nat → α) (accept : α → Prop) (s : α) : Seq := fun n k => ((words step accept s n k).length : Int)
def zero : Seq := fun _ _ => 0
def delta : Seq := fun n k => if n = 0 ∧ k = 0 then 1 else 0
def plus (f g : Seq) : Seq := fun n k => f n k + g n k
def minus (f g : Seq) : Seq := fun n k => f n k - g n k
def shift (d b : Nat) (f : Seq) : Seq := fun n k => if d ≤ n ∧ b ≤ k then f (n-d) (k-b) else 0
local infixl:65 " +ₛ " => plus
local infixl:65 " -ₛ " => minus
inductive Poly : (Seq → Seq) → Prop
  | zero : Poly (fun _ => Series.zero)
  | one : Poly id
  | mono (d b : Nat) : Poly (shift d b)
  | add {P Q} : Poly P → Poly Q → Poly (fun f => P f +ₛ Q f)
  | sub {P Q} : Poly P → Poly Q → Poly (fun f => P f -ₛ Q f)
  | mul {P Q} : Poly P → Poly Q → Poly (P ∘ Q)
def Normal (P : Seq → Seq) : Prop := Poly P ∧ ∀ f, P f 0 0 = f 0 0
def Rational (f : Seq) : Prop := ∃ Q P : Seq → Seq, Normal Q ∧ Poly P ∧ Q f = P delta
def diff (f : Seq) : Seq := f -ₛ shift 1 0 f
def pieces (f : Nat → Seq) : Nat → Seq
  | 0 => zero
  | t+1 => pieces f t +ₛ shift (t+1) 1 (f (t+1))
def allParts (f : Nat → Seq) : Seq := fun n k => pieces f n n k
open Classical in
noncomputable def start (p : Prop) : Seq := if p then delta else zero
def System (step : α → Nat → α) (accept : α → Prop) (states : List α) (T : Nat) (F : α → Seq) : Prop := ∀ s ∈ states, diff (F s) = diff (start (accept s)) +ₛ (diff (pieces (fun d => F (step s d)) (T-1)) +ₛ shift T 1 (F (step s T)))
end Series
end
section
namespace Enumeration
open Model
open Boundary (Permutes Avoids312 HeightAtLeastThree)
open Automaton (Constraint limits)
def minimum (p : Nat → Nat) (i : Nat) : Prop := ∀ e, i ≤ power p e i
open Classical in
noncomputable def cycles (n : Nat) (p : Nat → Nat) : Nat := ((List.range n).filter fun i => decide (minimum p i)).length
def oneLine (n : Nat) (p : Nat → Nat) : List Nat := (List.range n).map p
def base (n : Nat) (p : Nat → Nat) : Prop := Permutes n p ∧ Avoids312 n p ∧ ¬ HeightAtLeastThree n p
def avoids (cs : List Constraint) (n : Nat) (p : Nat → Nat) : Prop := ∀ c ∈ cs, ¬ Emb c.m c.p n (power p c.e)
def size (cs : List Constraint) : Nat := (limits cs).1
def cutoff (cs : List Constraint) : Nat := max 1 (limits cs).2
noncomputable def accepted (cs : List Constraint) (n k : Nat) : List (List Nat) := Series.words (Loops.step (size cs) (cutoff cs)) (Loops.accepts cs) Loops.initial n k
noncomputable def enumerate (cs : List Constraint) (n k : Nat) : List (List Nat) := (accepted cs n k).map (fun w => oneLine n (blocks 1 w))
noncomputable def counts (cs : List Constraint) : Series.Seq := fun n k => ((enumerate cs n k).length : Int)
universe u
variable {ι : Type u}
def avoidsAll (m e : ι → Nat) (pat : ι → Nat → Nat) (n : Nat) (p : Nat → Nat) : Prop := ∀ i, ¬ Emb (m i) (pat i) n (power p (e i))
open Classical in
noncomputable def family (m e : ι → Nat) (pat : ι → Nat → Nat) (n k : Nat) : List (List Nat) := (enumerate [] n k).filter fun v => decide (∃ p, base n p ∧ cycles n p = k ∧ avoidsAll m e pat n p ∧ oneLine n p = v)
def constraints (m e : ι → Nat) (pat : ι → Nat → Nat) (is : List ι) : List Constraint := is.map fun i => ⟨m i,e i,pat i⟩
noncomputable def familyCounts (m e : ι → Nat) (pat : ι → Nat → Nat) : Series.Seq := fun n k => ((family m e pat n k).length : Int)
end Enumeration
end
section
namespace Realize
open Model Spectrum
open Automaton (Constraint)
open Compact (Hit)
open Classical in
noncomputable def count (P : Nat → Prop) (w : List Nat) : Nat := (w.filter fun d => decide (P d)).length
def repeated (t : Test) (h : Nat) : Constraint :=
  let shape := List.replicate h (t.a + t.b)
  ⟨shape.sum, t.normalize.e, Forced.pat shape⟩
def family (t : Test) (ts : List Test) (h : Nat) : List Constraint := repeated t h :: ts.map (fun s => repeated s 1)
def valid (c : Constraint) : Prop := 0 < c.e ∧ 0 < c.m ∧ Boundary.Permutes c.m c.p
def avoids (cs : List Constraint) (w : List Nat) : Prop := ∀ c ∈ cs, ¬ Emb c.m c.p (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat _)) w) (blocks c.e w)
def exceptional (t : Test) (ts : List Test) (d : Nat) : Prop := 0 < d ∧ t.Pass d ∧ ∀ s ∈ ts, ¬ s.Pass d
def language (D : List Nat) (E : Nat → Prop) (h : Nat) (w : List Nat) : Prop := (∀ d ∈ w, d ∈ D ∨ E d) ∧ count E w < h
def admissible (D : List Nat) (N : Nat) (E : Nat → Prop) : Prop := (∃ d, E d) ∧ (∀ d, E d → 0 < d ∧ d ∉ D) ∧ ((∀ d, E d ↔ 0 < d ∧ d ∉ D) ∨ (∀ d, E d → d ≤ period N))
def legal (cs : List Constraint) (N : Nat) : Prop := cs ≠ [] ∧ ∀ c ∈ cs, valid c ∧ c.e ≤ period N
end Realize
end
section
namespace Paths
open Loops (State Constraint step states rank accepts initial)
def Loop (M T : Nat) (s : State) (d : Nat) : Prop := 0 < d ∧ step M T s d = s
def Stays (M T : Nat) (s : State) (l : List Nat) : Prop := ∀ d ∈ l, Loop M T s d
def Edge (M T : Nat) (s t : State) (d : Nat) : Prop := 0 < d ∧ step M T s d = t ∧ t ≠ s
inductive Trace where
  | stop (l : List Nat)
  | go (l : List Nat) (d : Nat) (t : State) (rest : Trace)
namespace Trace
def word : Trace → List Nat
  | .stop l => l
  | .go l d _ r => l ++ d :: r.word
def weight : Trace → Nat
  | .stop l => l.sum
  | .go l d _ r => l.sum + d + r.weight
def parts : Trace → Nat
  | .stop l => l.length
  | .go l _ _ r => l.length + 1 + r.parts
def route : Trace → List State
  | .stop _ => []
  | .go _ _ t r => t :: r.route
def finish (s : State) : Trace → State
  | .stop _ => s
  | .go _ _ t r => finish t r
def Valid (M T : Nat) (s : State) : Trace → Prop
  | .stop l => Stays M T s l
  | .go l d t r => Stays M T s l ∧ Edge M T s t d ∧ Valid M T t r
def push (xs : List Nat) : Trace → Trace
  | .stop l => .stop (xs ++ l)
  | .go l d t r => .go (xs ++ l) d t r
variable {M T : Nat} {s : State} {q : Trace}
end Trace
variable {M T : Nat} {s : State} {q : Trace}
open Classical in
noncomputable def compress (M T : Nat) (s : State) : List Nat → Trace
  | [] => .stop []
  | d :: w =>
    if step M T s d = s then (compress M T s w).push [d]
    else .go [] d (step M T s d) (compress M T (step M T s d) w)
open Classical in
noncomputable def dedup {α : Type} : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs
def upTo {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => [] :: xs.flatMap fun x => (upTo xs k).map (List.cons x)
def Skeleton (M T : Nat) (cs : List Constraint) (s : State) : List State → Prop
  | [] => accepts cs s
  | t :: ts => accepts cs s ∧ (∃ d, Edge M T s t d) ∧ Skeleton M T cs t ts
open Classical in
noncomputable def skeletons (M T : Nat) (cs : List Constraint) (s : State) : List (List State) := (dedup (upTo (states M T) (rank M T s))).filter fun ts => decide (Skeleton M T cs s ts)
open Classical in
noncomputable def stays (M T : Nat) (s : State) (n k : Nat) : List (List Nat) := (dedup (upTo (List.range (n+1)) k)).filter fun l => decide (Stays M T s l ∧ l.sum ≤ n)
open Classical in
noncomputable def exits (M T : Nat) (s t : State) (l : List Nat) (n k : Nat) : List Nat := (List.range (n+1)).filter fun d => decide (Edge M T s t d ∧ l.sum + d ≤ n ∧ l.length + 1 ≤ k)
open Classical in
noncomputable def last (M T : Nat) (s : State) (n k : Nat) : List (List Nat) := (stays M T s n k).filter fun l => decide (l.sum = n ∧ l.length = k)
noncomputable def expand (M T : Nat) (s : State) :
    List State → Nat → Nat → List Trace
  | [], n, k => (last M T s n k).map Trace.stop
  | t :: ts, n, k =>
    (stays M T s n k).flatMap fun l =>
      (exits M T s t l n k).flatMap fun d =>
        (expand M T t ts (n-(l.sum+d)) (k-(l.length+1))).map (Trace.go l d t)
noncomputable def paths (M T : Nat) (cs : List Constraint) (s : State) (n k : Nat) : List Trace := (skeletons M T cs s).flatMap fun ts => expand M T s ts n k
open Classical in
noncomputable def labels (M T : Nat) (s : State) (n : Nat) : List Nat := (List.range (n+1)).filter fun d => decide (Loop M T s d)
end Paths
end
section
namespace Maximal
open Model
open Automaton (Constraint)
open Enumeration (size cutoff)
open Loops (run step accepts Effective)
abbrev Safe := Alphabet.Safe
def Positive (D : List Nat) : Prop := ∀ d ∈ D, 0 < d
def LoopSet (cs : List Constraint) (D : List Nat) : Prop := ∃ w : List Nat, Positive w ∧ accepts cs (run (size cs) (cutoff cs) w) ∧ ∀ d, d ∈ D ↔ 0 < d ∧ step (size cs) (cutoff cs) (run (size cs) (cutoff cs) w) d = run (size cs) (cutoff cs) w
def MaxSafe (cs : List Constraint) (D : List Nat) : Prop := D ≠ [] ∧ Positive D ∧ Safe cs D ∧ ∀ E : List Nat, Positive E → Safe cs E → D ⊆ E → E ⊆ D
def MaxLoop (cs : List Constraint) (D : List Nat) : Prop := D ≠ [] ∧ LoopSet cs D ∧ ∀ E : List Nat, LoopSet cs E → D ⊆ E → E ⊆ D
variable {cs : List Constraint} {D E : List Nat}
end Maximal
end

namespace PowersGF
open Series
open Automaton (Constraint)
open Classical

noncomputable def letter (A : Nat → Prop) (f : Seq) (d : Nat) : Seq :=
  if A d then f else zero

noncomputable def Y (A : Nat → Prop) (f : Seq) : Seq := allParts (letter A f)

noncomputable def Q (D : List Nat) (f : Seq) : Seq :=
  minus f (Y (fun d => d ∈ D) f)

attribute [-instance] instIsPartialOrder_mathlib in
noncomputable def step (D : List Nat) (E : Nat → Prop) (h d : Nat) :=
  if d ∈ D then h else if E d then h-1 else 0

def accept (h : Nat) : Prop := 0 < h

noncomputable def F (D : List Nat) (E : Nat → Prop) (h : Nat) : Seq :=
  Series.count (step D E) accept h

variable {D : List Nat} {E : Nat → Prop}
end PowersGF
noncomputable section

namespace Rates

def L (D : Finset ℕ) (x : ℝ) := ∑ d ∈ D, x^d

def Q (D : Finset ℕ) (x : ℝ) := 1 - L D x

def terms (D E : Finset ℕ) (h : ℕ) : ℝ → ℝ :=
  ∑ j ∈ Finset.range h, (L E)^j / (Q D)^(j+1)


end Rates
namespace Transfer
open Polynomial Filter Topology
open scoped PowerSeries


def Stable (Q : ℂ[X]) := ∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0
end Transfer
namespace Shape
open Polynomial Filter Topology
open scoped PowerSeries
open Classical

def Clear (r : ℝ) (Q : ℝ[X]) :=
  Transfer.Stable (Q.map Complex.ofRealHom) ∧ (r = 1 → Q = 1)

def Form (r : ℝ) (h : ℕ) (A : ℝ⟦X⟧) :=
  ∃ P Q : ℝ[X], Clear r Q ∧ 0 < P.eval 1 / Q.eval 1 ∧
    A * (Q : ℝ⟦X⟧) * (1-PowerSeries.X : ℝ⟦X⟧)^h = (P : ℝ⟦X⟧)


variable {r : ℝ} {Q R : ℝ[X]} {h k : ℕ} {A B : ℝ⟦X⟧}

end Shape
namespace Factors
open Polynomial Rates Shape
open scoped PowerSeries
open Classical

def letters (D : Finset ℕ) (r : ℝ) : ℝ[X] := ∑ d ∈ D, (C r*X)^d

def slope (D : Finset ℕ) (r : ℝ) : ℝ[X] :=
  ∑ d ∈ D, C (r^d) * ∑ i ∈ Finset.range d, X^i

variable {D : Finset ℕ} {r : ℝ}

def alphabet (D : Finset ℕ) : ℝ⟦X⟧ := ∑ d ∈ D, PowerSeries.X^d
def loops (D : Finset ℕ) : ℝ⟦X⟧ := (1-alphabet D)⁻¹
def edge (D : Finset ℕ) (T : ℕ) (inf : Prop) : ℝ⟦X⟧ :=
  alphabet D + if inf then PowerSeries.X^T * (1-PowerSeries.X : ℝ⟦X⟧)⁻¹ else 0

def realize (D E : Finset ℕ) (T : ℕ) (inf : Prop) (h : ℕ) :=
  ∑ j ∈ Finset.range h, (edge E T inf)^j * (loops D)^(j+1)

end Factors
namespace Ordinary
open scoped PowerSeries
open Classical Series Factors

def val (f : Series.Seq) (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n+1), (f n k : ℝ)
def series (f : Series.Seq) : ℝ⟦X⟧ := PowerSeries.mk (val f)
def Proper (f : Series.Seq) := ∀ n k, n < k → f n k = 0

variable {α : Type} (step : α → ℕ → α) (acc : α → Prop)

theorem proper (s : α) : Proper (count step acc s) := by sorry
theorem plus_val (f g : Series.Seq) (n : ℕ) :
    val (Series.plus f g) n = val f n + val g n := by sorry
theorem shift_val {f : Series.Seq} (a : Proper f) {d n : ℕ} (hd : 0 < d) (le : d ≤ n) :
    val (shift d 1 f) n = val f (n-d) := by sorry
theorem val_range {f : Series.Seq} (a : Proper f) {n m : ℕ} (le : n ≤ m) :
    (∑ k ∈ Finset.range (m+1), (f n k : ℝ)) = val f n := by sorry
theorem shift_ordinary {f : Series.Seq} (a : Proper f) {d : ℕ} (hd : 0 < d) :
    series (shift d 1 f) = series f * PowerSeries.X^d := by sorry
theorem diff_ordinary {f : Series.Seq} (a : Proper f) :
    series (diff f) = series f * (1-PowerSeries.X) := by sorry
theorem proper_parts {f : ℕ → Series.Seq} (a : ∀ i, Proper (f i)) (m : ℕ) :
    Proper (pieces f m) := by sorry
theorem plus_series (f g : Series.Seq) :
    series (Series.plus f g) = series f + series g := by sorry
theorem sum_pieces {f : ℕ → Series.Seq} (a : ∀ i, Proper (f i)) (m : ℕ) :
    series (pieces f m) = ∑ d ∈ Finset.Icc 1 m, series (f d) * PowerSeries.X^d := by sorry
theorem all {f : ℕ → Series.Seq} (a : ∀ i, Proper (f i)) {T : ℕ}
    (ht : 0 < T) (stable : ∀ d, T ≤ d → f d = f T) :
    series (allParts f) = (∑ d ∈ Finset.Icc 1 (T-1), series (f d) * PowerSeries.X^d) +
      series (f T) * PowerSeries.X^T * (1-PowerSeries.X : ℝ⟦X⟧)⁻¹ := by sorry
theorem start_series (p : Prop) :
    series (start p) = if p then 1 else 0 := by sorry
def F (s : α) := series (count step acc s)

theorem first (s : α) {T : ℕ} (ht : 0 < T) (stable : ∀ d, T ≤ d → step s d = step s T) :
    F step acc s = (if acc s then 1 else 0) +
      ((∑ d ∈ Finset.Icc 1 (T-1), F step acc (step s d) * PowerSeries.X^d) +
      F step acc (step s T) * PowerSeries.X^T * (1-PowerSeries.X : ℝ⟦X⟧)⁻¹) := by sorry
def keys (s : α) (T : ℕ) (t : α) :=
  (Finset.Icc 1 (T-1)).filter (fun d => step s d = t)

def W (s : α) (T : ℕ) (t : α) :=
  Factors.edge (keys step s T t) T (step s T = t)

theorem grouped (s : α) {T : ℕ} (ht : 0 < T) (stable : ∀ d, T ≤ d → step s d = step s T)
    (S : Finset α) (covers : ∀ d, 1 ≤ d → d ≤ T → step s d ∈ S) :
    F step acc s = (if acc s then 1 else 0) + ∑ t ∈ S, F step acc t * W step s T t := by sorry
theorem no_zero (s : α) (T : ℕ) (t : α) : 0 ∉ keys step s T t := by sorry
theorem no_words (s : α) (dead : ∀ w : List ℕ, (∀ d ∈ w, 0 < d) → ¬acc (w.foldl step s)) :
    F step acc s = 0 := by sorry
theorem zero_weight {s t : α} {T : ℕ} (ht : 0 < T)
    (none : ∀ d, 1 ≤ d → d ≤ T → step s d ≠ t) : W step s T t = 0 := by sorry
theorem decompose (s : α) {T : ℕ} (ht : 0 < T) (stable : ∀ d, T ≤ d → step s d = step s T)
    (S : Finset α) (covers : ∀ d, 1 ≤ d → d ≤ T → step s d ∈ S)
    (safe : acc s) (hs : s ∈ S) (nonloop : step s T ≠ s) :
    F step acc s = loops (keys step s T s) *
      (1 + ∑ t ∈ S.erase s, F step acc t * W step s T t) := by sorry
end Ordinary
namespace Attain
open Classical
open Ordinary Factors Series
open scoped PowerSeries

def part (E : ℕ → Prop) (T : ℕ) := (Finset.Icc 1 (T-1)).filter E

theorem y {f : Series.Seq} (a : Proper f) {E : ℕ → Prop} {T : ℕ} (ht : 0 < T)
    (stable : ∀ d, T ≤ d → (E d ↔ E T)) :
    series (PowersGF.Y E f) = series f * edge (part E T) T (E T) := by sorry
theorem minus (f g : Series.Seq) :
    series (Series.minus f g) = series f - series g := by sorry
theorem initial : series Series.delta = 1 := by sorry
theorem empty (D : List ℕ) (E : ℕ → Prop) : series (PowersGF.F D E 0) = 0 := by sorry
variable {D : List ℕ} {N : ℕ} {E : ℕ → Prop}

theorem regularity (hd : Spectrum.Data D N) (he : Realize.admissible D N E) :
    ∃ T : ℕ, 0 < T ∧ (∀ d ∈ D, d < T) ∧ (∀ d, T ≤ d → (E d ↔ E T)) ∧
    ((part E T).Nonempty ∨ E T) := by sorry
theorem combine (hd : Spectrum.Data D N) (he : Realize.admissible D N E) {T : ℕ}
    (ht : 0 < T) (small : ∀ d ∈ D, d < T) (st : ∀ d, T ≤ d → (E d ↔ E T)) (h : ℕ) :
    series (PowersGF.F D E h) = realize D.toFinset (part E T) T (E T) h := by sorry
def Count (cs : List Automaton.Constraint) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), ((Enumeration.enumerate cs n k).length : ℝ)

theorem coefficient (cs : List Automaton.Constraint) (n : ℕ) :
    PowerSeries.coeff n (series (Enumeration.counts cs)) = Count cs n := by sorry
def Growth (cs : List Automaton.Constraint) (r : ℝ) (h : ℕ) :=
  ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun n : ℕ => r^n * Count cs n / (n:ℝ)^h)
    Filter.atTop (nhds c)

theorem sufficiency (hd : Spectrum.Data D N) (hc : Spectrum.Normalized D N)
    (size : 2 ≤ D.toFinset.card) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Rates.L D.toFinset r = 1 ∧
      (∀ s : ℝ, 0 < s → Rates.L D.toFinset s = 1 → s = r) ∧
      ∀ h : ℕ, ∃ cs : List Automaton.Constraint, Realize.legal cs N ∧ Loops.Effective cs ∧
        (∀ A : List ℕ, (∀ d ∈ A, 0 < d) → (Alphabet.Safe cs A ↔ A ⊆ D)) ∧ Growth cs r h := by sorry
end Attain
namespace Routes
open Classical Loops
open Enumeration (size cutoff)
open scoped PowerSeries

def live (cs : List Constraint) (q : State) :=
  accepts cs q ∧ ∃ w : List ℕ, Maximal.Positive w ∧ run (size cs) (cutoff cs) w = q

def D (cs : List Constraint) (q : State) :=
  Ordinary.keys (step (size cs) (cutoff cs)) q (cutoff cs) q

def W (cs : List Constraint) (q t : State) :=
  Ordinary.W (step (size cs) (cutoff cs)) q (cutoff cs) t

def G (cs : List Constraint) (q : State) :=
  Ordinary.F (step (size cs) (cutoff cs)) (accepts cs) q

def exits (cs : List Constraint) (q : State) :=
  ((states (size cs) (cutoff cs)).toFinset.erase q).filter
    (fun t => accepts cs t ∧ ∃ d, Paths.Edge (size cs) (cutoff cs) q t d)

def count (cs : List Constraint) (r : ℝ) (q : State) :=
  if Rates.L (D cs q) r = 1 then (1:ℕ) else 0

def late (cs : List Constraint) (r : ℝ) (q t : State) :=
  if r = 1 ∧ step (size cs) (cutoff cs) q (cutoff cs) = t then (1:ℕ) else 0

def height (cs : List Constraint) (r : ℝ) (q : State) (ts : List State) : ℕ :=
  List.rec (motive:=fun _ => State → ℕ) (count cs r)
    (fun t _ rest s => count cs r s + (rest t + late cs r s t)) ts q

variable {cs : List Constraint} {q t : State} {r : ℝ}

theorem state (a : live cs q) : q ∈ states (size cs) (cutoff cs) := by sorry
theorem mem (a : live cs q) :
    t ∈ exits cs q ↔ accepts cs t ∧ ∃ d, Paths.Edge (size cs) (cutoff cs) q t d := by sorry
theorem advance (a : live cs q) (b : t ∈ exits cs q) :
    live cs t ∧ rank (size cs) (cutoff cs) t < rank (size cs) (cutoff cs) q := by sorry
theorem labels (eff : Effective cs) (a : live cs q) (d : ℕ) :
    d ∈ D cs q ↔ Paths.Loop (size cs) (cutoff cs) q d := by sorry
theorem one (eff : Effective cs) (a : live cs q) (ne : (D cs q).Nonempty) :
    1 ∈ D cs q := by sorry
theorem dead (x : ¬accepts cs t) : G cs t = 0 := by sorry
theorem decompose (eff : Effective cs) (a : live cs q) :
    G cs q = Factors.loops (D cs q) *
      (1 + ∑ t ∈ exits cs q, G cs t * W cs q t) := by sorry
theorem edge_form (hr : 0 < r) (le : r ≤ 1) (a : live cs q) (b : t ∈ exits cs q) :
    Shape.Form r (late cs r q t) (PowerSeries.rescale r (W cs q t)) := by sorry
theorem one_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ⟦X⟧} {g : ι → ℕ}
    (u : ∀ i ∈ s, Shape.Form r (g i) (f i)) :
    Shape.Form r (s.sup g) (1 + ∑ i ∈ s, f i) := by sorry
def Best (cs : List Constraint) (r : ℝ) (q : State) (h : ℕ) :=
  (∃ ts, Paths.Skeleton (size cs) (cutoff cs) cs q ts ∧ height cs r q ts = h) ∧
  ∀ ts, Paths.Skeleton (size cs) (cutoff cs) cs q ts → height cs r q ts ≤ h

theorem maximum (a : live cs q) {k : State → ℕ} (u : ∀ t ∈ exits cs q, Best cs r t (k t)) :
    Best cs r q (count cs r q + (exits cs q).sup (fun t => k t + late cs r q t)) := by sorry
theorem path_bound {q : State} (eff : Effective cs) (hr : 0 < r) (le : r ≤ 1)
    (ok : ∀ t, live cs t → Rates.L (D cs t) r ≤ 1) (a : live cs q) :
    ∃ h : ℕ, Best cs r q h ∧ Shape.Form r h (PowerSeries.rescale r (G cs q)) := by sorry
end Routes
namespace Growth
open Classical Loops Routes
open Enumeration (size cutoff)
open scoped PowerSeries

def proper (cs : List Constraint) := ∀ c ∈ cs, 0 < c.m

def Exp (cs : List Constraint) := ∃ q, live cs q ∧ 2 ≤ (D cs q).card

def Minimal (cs : List Constraint) (r : ℝ) :=
  0 < r ∧ r < 1 ∧ (∃ q, live cs q ∧ Rates.L (D cs q) r = 1) ∧
    ∀ q, live cs q → Rates.L (D cs q) r ≤ 1

variable {cs : List Constraint} {q : State} {r : ℝ}

theorem initial_live (a : proper cs) : live cs initial := by sorry
theorem small (eff : Effective cs) (a : live cs q) (lt : (D cs q).card < 2) :
    D cs q = ∅ ∨ D cs q = {1} := by sorry
theorem minimum (eff : Effective cs) (ex : Exp cs) : ∃ r, Minimal cs r := by sorry
theorem least (eff : Effective cs) (m : Minimal cs r)
    (a : live cs q) {s : ℝ} (p : 0 < s) (v : Rates.L (D cs q) s = 1) : r ≤ s := by sorry
theorem touch (q : State) (t : Paths.Trace) (cs : List Constraint) (r : ℝ) :
    Routes.count cs r (t.finish q) ≤ height cs r q t.route := by sorry
theorem positive (m : Minimal cs r) {h : ℕ} (b : Best cs r initial h) : 0 < h := by sorry
theorem original (cs : List Constraint) :
    G cs initial = Ordinary.series (Enumeration.counts cs) := by sorry
theorem exponential (a : proper cs) (eff : Effective cs) (ex : Exp cs) :
    ∃ r : ℝ, Minimal cs r ∧ ∃ h : ℕ, Best cs r initial (h+1) ∧ Attain.Growth cs r h := by sorry
theorem remaining (a : proper cs) (eff : Effective cs) (ex : ¬Exp cs) :
    (∀ q, live cs q → D cs q = ∅ ∨ D cs q = {1}) ∧
    (∀ q, live cs q → Routes.count cs 1 q = if D cs q = {1} then 1 else 0) ∧
    ((Best cs 1 initial 0 ∧ ∀ᶠ n in Filter.atTop, Attain.Count cs n = 0) ∨
    ∃ h : ℕ, Best cs 1 initial (h+1) ∧ ∃ P : Polynomial ℝ, P.natDegree = h ∧
      ∀ᶠ n in Filter.atTop, Attain.Count cs n = P.eval (n:ℝ)) := by sorry
end Growth
namespace SpectrumLimit
open Classical Loops Routes Filter Topology
open Enumeration (size cutoff)
open scoped PowerSeries

variable {cs : List Constraint} {q : State} {r : ℝ}

theorem maximal (eff : Effective cs) (m : Growth.Minimal cs r) (a : live cs q)
    (e : Rates.L (D cs q) r = 1) :
    Maximal.MaxLoop cs (D cs q).toList := by sorry
def Rate (cs : List Constraint) (x : ℝ) :=
  Tendsto (fun n : ℕ => (Attain.Count cs n) ^ ((1:ℝ) / n)) atTop (𝓝 x)


theorem rate {h : ℕ} (hr : 0 < r) (a : Attain.Growth cs r h) : Rate cs r⁻¹ := by sorry
theorem no_exp (a : Growth.proper cs) (eff : Effective cs) (ex : ¬Growth.Exp cs) :
    Rate cs 0 ∨ Rate cs 1 := by sorry
theorem necessary {x : ℝ} (a : Growth.proper cs) (eff : Effective cs) (hx : 1 < x)
    (lim : Rate cs x) :
    ∃ L : List ℕ, ∃ N, Spectrum.Data L N ∧ Spectrum.Normalized L N ∧
      2 ≤ L.toFinset.card ∧ Maximal.MaxLoop cs L ∧
      ∃ r : ℝ, 0 < r ∧ Rates.L L.toFinset r = 1 ∧ x = r⁻¹ := by sorry
theorem spectrum {x : ℝ} (hx : 1 < x) :
    (∃ cs : List Constraint, (∀ c ∈ cs, Realize.valid c) ∧ Effective cs ∧ Rate cs x) ↔
      ∃ L : List ℕ, ∃ N, Spectrum.Data L N ∧ Spectrum.Normalized L N ∧
        2 ≤ L.toFinset.card ∧ ∃ r : ℝ, 0 < r ∧ Rates.L L.toFinset r = 1 ∧ x = r⁻¹ := by sorry
theorem arbitrary (L : List ℕ) (N : ℕ) (d : Spectrum.Data L N) (c : Spectrum.Normalized L N)
    (k : 2 ≤ L.toFinset.card) (p : 0 < r) (e : Rates.L L.toFinset r = 1) (h : ℕ) :
    ∃ cs : List Constraint, Realize.legal cs N ∧ Effective cs ∧
      Rate cs r⁻¹ ∧ Attain.Growth cs r h := by sorry
end SpectrumLimit
