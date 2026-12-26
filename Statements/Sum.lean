module
public import Std
@[expose] public section
section
namespace Landau
def order : List Nat → Nat
  | [] => 1
  | d :: l => Nat.lcm d (order l)
def Achieved (n a : Nat) := ∃ l : List Nat, (∀ d ∈ l, 2 ≤ d) ∧ l.sum ≤ n ∧ order l = a
theorem maximum (n : Nat) : ∃ a, Achieved n a ∧ ∀ b, Achieved n b → b ≤ a := by sorry
noncomputable def g (n : Nat) := Classical.choose (maximum n)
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
namespace Window
def Success (xs : List (Nat × List Nat)) (j : Nat) : Prop := ∀ b ∈ xs, ∀ a ∈ b.2, j % b.1 ≠ a % b.1
def AffineSuccess (xs : List (Nat × List Nat × Nat × Nat)) (j : Nat) : Prop := ∀ b ∈ xs, ∀ a ∈ b.2.1, (b.2.2.1 + b.2.2.2 * j) % b.1 ≠ a % b.1
end Window
end
section
open Model
namespace FiniteTests
def products : Nat → Nat → List Nat
  | 0, _ => [1]
  | t+1, m => 1 :: (List.range m).flatMap fun i =>
    (products t (m-(i+1))).map fun p => (i+1)*p
def P (m : Nat) := (products m m).max (by cases m <;> simp [products])
end FiniteTests
end
section
open Model
namespace Delay
def Bound (m t : Nat) : Prop := ∀ (n : Nat) (q p : Nat → Nat), Boundary.Permutes m q → Boundary.Permutes n p → Boundary.Avoids312 n p → ¬ Boundary.HeightAtLeastThree n p → (∃ e, 0 < e ∧ Emb m q n (power p e)) → ∃ e, 0 < e ∧ e ≤ t ∧ Emb m q n (power p e)
theorem minimum (m : Nat) : ∃ t, Bound m t ∧ ∀ s, Bound m s → t ≤ s := by sorry
noncomputable def H (m : Nat) := Classical.choose (minimum m)
end Delay
end
section
namespace Rigid
open Model
open Boundary (Permutes)
def lead (p : Nat → Nat) : Nat → Nat → Nat
  | 0 => p
  | r+1 => join 2 (Forced.peak 2) (lead p r)
end Rigid
end
section
namespace Transfer
open Model Landau
def Clear (ds : List Nat) (x : Nat) : Prop := ∀ d ∈ ds, ¬ d ∣ x
def Run (ds : List Nat) (b y : Nat) : Prop := Clear ds (b+y) ∧ ∀ j, j < y → ¬ Clear ds (b+j)
def First (m A e : Nat) : Prop := ∃ (n : Nat) (q p : Nat → Nat), Boundary.Permutes m q ∧ Boundary.Permutes n p ∧ Boundary.Avoids312 n p ∧ ¬ Boundary.HeightAtLeastThree n p ∧ A ≤ e ∧ Emb m q n (power p e) ∧ ∀ f, A ≤ f → f < e → ¬ Emb m q n (power p f)
end Transfer
end
section
namespace Limit
open Landau
end Limit
end
section
namespace Quantitative
open Landau
def threshold (r : Nat) := 24*((4*r+4)*(4*r+4))
end Quantitative
end
section
namespace Transfer
open Landau
def Prime (p : Nat) := 1 < p ∧ ∀ d, ¬ p ∣ d → d.Coprime p
end Transfer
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
def accepts (cs : List Constraint) (s : State) : Prop := ∀ c ∈ cs, ∀ v, s v → ¬ Emb c.m c.p v.sum (blocks c.e v)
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
def Effective (cs : List Constraint) : Prop := ∃ c ∈ cs, ∃ w : List Nat, (∀ d ∈ w, 0 < d) ∧ Emb c.m c.p w.sum (blocks c.e w)
end Loops
end
section
namespace Alphabet
open Model
open Automaton (Constraint)
def Safe (cs : List Constraint) (D : List Nat) : Prop := ∀ w : List Nat, (∀ d ∈ w, d ∈ D) → ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w)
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
def avoids (cs : List Constraint) (w : List Nat) : Prop := ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w)
def exceptional (t : Test) (ts : List Test) (d : Nat) : Prop := 0 < d ∧ t.Pass d ∧ ∀ s ∈ ts, ¬ s.Pass d
def language (D : List Nat) (E : Nat → Prop) (h : Nat) (w : List Nat) : Prop := (∀ d ∈ w, d ∈ D ∨ E d) ∧ count E w < h
def admissible (D : List Nat) (N : Nat) (E : Nat → Prop) : Prop := (∃ d, E d) ∧ (∀ d, E d → 0 < d ∧ d ∉ D) ∧ ((∀ d, E d ↔ 0 < d ∧ d ∉ D) ∨ (∀ d, E d → d ≤ period N))
def legal (cs : List Constraint) (N : Nat) : Prop := cs ≠ [] ∧ ∀ c ∈ cs, valid c ∧ c.e ≤ period N
structure Gaps where
  front : List Nat
  rest : List (Nat × List Nat)
def Gaps.word (R : Gaps) : List Nat := R.front ++ R.rest.flatMap (fun z => z.1 :: z.2)
def Gaps.fits (R : Gaps) (D : List Nat) (E : Nat → Prop) : Prop := (∀ d ∈ R.front, d ∈ D) ∧ ∀ z ∈ R.rest, E z.1 ∧ ∀ d ∈ z.2, d ∈ D
def parse (D : List Nat) : List Nat → Gaps
  | [] => ⟨[], []⟩
  | d :: w =>
    let R := parse D w
    if d ∈ D then ⟨d :: R.front, R.rest⟩
    else ⟨[], (d, R.front) :: R.rest⟩
noncomputable def gapList (cs : List Constraint) (D : List Nat) (n k : Nat) : List Gaps := (Enumeration.accepted cs n k).map (parse D)
end Realize
end
section
namespace Examples
open Model
end Examples
end
section
namespace Increasing
open Model Landau
def cap (e d : Nat) : Nat := max (d-e%d) (e%d)
def slots (e : Nat) (w : List Nat) : Nat := (w.map (cap e)).sum
def Window (m t : Nat) : Prop := ∀ n, m ≤ n → ∀ p, Boundary.Permutes n p → Boundary.Avoids312 n p → ¬ Boundary.HeightAtLeastThree n p → ∃ e, 0 < e ∧ e ≤ t ∧ Emb m id n (power p e)
end Increasing
end
section
namespace Sieve
open Model
end Sieve
end
section
namespace Descents
open Model Transfer
def target (r : Nat) := Rigid.lead (blocks 1 []) r
def Hit (r n : Nat) (p : Nat → Nat) (e : Nat) := Emb (2*r) (target r) n (power p e)
def AP (r t : Nat) : Prop := ∀ (n : Nat) (p : Nat → Nat), Boundary.Permutes n p → Boundary.Avoids312 n p → ¬ Boundary.HeightAtLeastThree n p → ∀ A B, 0 < A → 0 < B → (∃ j, Hit r n p (A+B*j)) → ∃ j, j < t ∧ Hit r n p (A+B*j)
def Jacobsthal (r t : Nat) : Prop := ∀ ps : List Nat, ps.length ≤ r → (∀ p ∈ ps, Prime p) → ∀ b, 0 < b → ∃ j, j < t ∧ Clear ps (b+j)
theorem least (r : Nat) : ∃ t, Jacobsthal r t ∧ ∀ u, Jacobsthal r u → t ≤ u := by sorry
noncomputable def J (r : Nat) := Classical.choose (least r)
end Descents
end
section
namespace Brun
def valid (w : List Rat) : Prop := ∀ x ∈ w, 0 ≤ x ∧ x ≤ 1
def survival : List Rat → Rat
  | [] => 1
  | x::xs => (1-x) * survival xs
def cut : List Rat → Nat → Rat
  | [], _ => 1
  | _::_, 0 => 1
  | x::xs, s+1 => cut xs (s+1) - x * cut xs s
def term : List Rat → Nat → Rat
  | _, 0 => 1
  | [], _+1 => 0
  | x::xs, s+1 => term xs (s+1) + x * term xs s
def mass : List Rat → Rat
  | [] => 0
  | x::xs => x + mass xs
def fac : Nat → Rat
  | 0 => 1
  | n+1 => ((n:Rat)+1)*fac n
end Brun
end
section
namespace Mixed
open Model Realize Spectrum
def t : Test := ⟨5,1,2⟩
def u : Test := ⟨10,1,2⟩
def exceptional (d : Nat) : Prop := d ∈ [3,9,10]
end Mixed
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
section
namespace PowerTests
open Model
end PowerTests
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

noncomputable def step (D : List Nat) (E : Nat → Prop) (h d : Nat) :=
  if d ∈ D then h else if E d then h-1 else 0

def accept (h : Nat) : Prop := 0 < h

noncomputable def F (D : List Nat) (E : Nat → Prop) (h : Nat) : Seq :=
  Series.count (step D E) accept h

variable {D : List Nat} {E : Nat → Prop}

theorem transfer {cs : List Constraint} {h : Nat} (disj : ∀ d, E d → d ∉ D)
    (recog : ∀ w, (∀ d ∈ w, 0 < d) → (Realize.avoids cs w ↔ Realize.language D E h w)) :
    Enumeration.counts cs = F D E h := by sorry
theorem recurrence (disj : ∀ d, E d → d ∉ D) (h : Nat) :
    Q D (F D E (h+1)) = plus delta (Y E (F D E h)) := by sorry
noncomputable def truncate (A : Nat → Prop) (m : Nat) (f : Seq) : Seq :=
  pieces (letter A f) m

theorem commute (A B : Nat → Prop) (f : Seq) : Y A (Y B f) = Y B (Y A f) := by sorry
theorem injective (D : List Nat) : Function.Injective (Q D) := by sorry
def power (P : Seq → Seq) : Nat → Seq → Seq
  | 0, f => f
  | n+1, f => P (power P n f)

noncomputable def term (D : List Nat) (E : Nat → Prop) (j : Nat) :=
  minus (F D E (j+1)) (F D E j)

theorem fraction (disj : ∀ d, E d → d ∉ D) (j : Nat) (f : Seq) :
    f = term D E j ↔ power (Q D) (j+1) f = power (Y E) j delta := by sorry
def sum (t : Nat → Seq) : Nat → Seq
  | 0 => zero
  | h+1 => plus (sum t h) (t h)

theorem formula {cs : List Constraint} {h : Nat}
    (disj : ∀ d, E d → d ∉ D)
    (recog : ∀ w, (∀ d ∈ w, 0 < d) → (Realize.avoids cs w ↔ Realize.language D E h w))
    (f : Seq) :
    f = Enumeration.counts cs ↔
      ∃ t : Nat → Seq, (∀ j, power (Q D) (j+1) (t j) = power (Y E) j delta) ∧
        f = sum t h := by sorry
theorem realization {N : Nat} (hd : Spectrum.Data D N) (hc : Spectrum.Normalized D N) :
    ∃ E : Nat → Prop, Realize.admissible D N E ∧
      ∀ h, 0 < h → ∃ cs : List Constraint, Realize.legal cs N ∧ Loops.Effective cs ∧
        (∀ A : List Nat, (∀ d ∈ A, 0 < d) → (Alphabet.Safe cs A ↔ A ⊆ D)) ∧
        ∀ f : Seq, f = Enumeration.counts cs ↔
          ∃ t : Nat → Seq, (∀ j, power (Q D) (j+1) (t j) = power (Y E) j delta) ∧
            f = sum t h := by sorry
end PowersGF
