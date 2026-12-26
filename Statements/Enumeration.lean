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
theorem period_pos (N : Nat) : 0 < period N := by sorry
theorem dvd_period {d N : Nat} (hd : 0 < d) (h : d ≤ N) : d ∣ period N := by sorry
def Witness (D : List Nat) (c e : Nat) : Prop := 0 < e % c ∧ ∀ d ∈ D, e % d < e % c ∨ d - e % d < c - e % c
def Criterion (D : List Nat) (N : Nat) : Prop := ∀ c, 0 < c → c ≤ N → c ∉ D → ∃ e, 0 < e ∧ e ≤ period N ∧ Witness D c e
def Normalized (D : List Nat) (N : Nat) : Prop := ∀ c, 0 < c → c ≤ N → c ∉ D → ∃ X, 0 < X ∧ X ≤ period N ∧ X % c = c - 1 ∧ ∀ d ∈ D, X % d < c - 1
def Test.normalize (t : Test) : Test := ⟨t.e + (t.a - 1), 1, t.b + (t.a - 1)⟩
theorem Test.normalize_valid {t : Test} (ht : t.Valid) : t.normalize.Valid := by sorry
theorem Test.pass_iff {t : Test} (ht : t.Valid) {d : Nat} (hd : 0 < d) : t.Pass d ↔ t.b + (t.a - 1) ≤ (t.e + (t.a - 1)) % d := by sorry
theorem Test.normalize_pass {t : Test} (ht : t.Valid) {d : Nat} (hd : 0 < d) : t.normalize.Pass d ↔ t.Pass d := by sorry
theorem Test.eventual {t : Test} (ht : t.Valid) {d : Nat} (hd : t.e + t.a ≤ d) : t.Pass d := by sorry
theorem includes_one {D : List Nat} {L : List Test} (h : Represents D L) : 1 ∈ D := by sorry
theorem passes_outside {D : List Nat} {L : List Test} (h : Represents D L) {c : Nat} (hc : 0 < c) (hm : c ∉ D) : ∃ t ∈ L, t.Pass c := by sorry
theorem tighten {D : List Nat} {L : List Test} (h : Represents D L) {t : Test} (ht : t ∈ L) {c : Nat} (hpass : t.Pass c) : Witness D c t.e := by sorry
theorem criterion_of_represents {D : List Nat} {N : Nat} {L : List Test} (hD : Data D N) (h : Represents D L) : Criterion D N := by sorry
theorem normalized_of_criterion {D : List Nat} {N : Nat} (hD : Data D N) (h : Criterion D N) : Normalized D N := by sorry
theorem cutoff {N d : Nat} (_hN : 0 < N) (hd : 0 < d) : (Test.mk N 1 N).Pass d ↔ N < d := by sorry
theorem cutoff_original {N d : Nat} (hN : 0 < N) (hd : 0 < d) : (Test.mk 1 N 1).Pass d ↔ N < d := by sorry
theorem canonical_representation {D : List Nat} {N : Nat} (hD : Data D N) (h : Normalized D N) : ∃ L, Represents D L ∧ ∀ t ∈ L, t.a = 1 ∧ t.e ≤ period N := by sorry
theorem characterization {D : List Nat} {N : Nat} (hD : Data D N) : (∃ L, Represents D L) ↔ Criterion D N := by sorry
theorem normalized_characterization {D : List Nat} {N : Nat} (hD : Data D N) : (∃ L, Represents D L) ↔ Normalized D N := by sorry
def check (D : List Nat) (N : Nat) : Bool := Nat.allLTTR (N + 1) fun c _ => (c == 0) || D.contains c || Nat.anyLTTR (period N + 1) fun X _ => decide (0 < X) && decide (X % c = c - 1) && D.all (fun d => decide (X % d < c - 1))
theorem check_correct {D : List Nat} {N : Nat} (hD : Data D N) : check D N = true ↔ ∃ L, Represents D L := by sorry
theorem common_divisor_closure {D F : List Nat} {N c g : Nat} {L : List Test} (hD : Data D N) (h : Represents D L) (hF : F ⊆ D) (hne : F ≠ []) (hc : 0 < c) (hg : c - 1 ≤ g) (hdvd : ∀ d ∈ F, g ∣ d) (hlcm : c ∣ F.foldr Nat.lcm 1) : c ∈ D := by sorry
theorem lcm_closure {D : List Nat} {N c d₁ d₂ : Nat} {L : List Test} (hD : Data D N) (h : Represents D L) (h₁ : d₁ ∈ D) (h₂ : d₂ ∈ D) (hc : 0 < c) (hg : c - 1 ≤ Nat.gcd d₁ d₂) (hlcm : c ∣ Nat.lcm d₁ d₂) : c ∈ D := by sorry
def DivisorClosed (D : List Nat) : Prop := ∀ d ∈ D, ∀ c, 0 < c → c ∣ d → c ∈ D
theorem divisor_closed {D : List Nat} {N : Nat} {L : List Test} (hD : Data D N) (h : Represents D L) : DivisorClosed D := by sorry
def obstruction : List Nat := [1, 2, 3, 5, 10, 15]
theorem obstruction_data : Data obstruction 15 := by sorry
theorem obstruction_closed : DivisorClosed obstruction := by sorry
theorem obstruction_impossible : ¬ ∃ L, Represents obstruction L := by sorry
theorem counterexample : Data obstruction 15 ∧ DivisorClosed obstruction ∧ ¬ ∃ L, Represents obstruction L := by sorry
theorem essential {D : List Nat} {N : Nat} {L : List Test} (hD : Data D N) (h : Represents D L) : ∃ t ts x, Represents D (t :: ts) ∧ t :: ts ⊆ L ∧ 0 < x ∧ t.Pass x ∧ ∀ s ∈ ts, ¬ s.Pass x := by sorry
theorem canonical_essential {D : List Nat} {N : Nat} (hD : Data D N) (h : ∃ L, Represents D L) : ∃ t ts x, Represents D (t :: ts) ∧ (∀ s ∈ t :: ts, s.a = 1 ∧ s.e ≤ period N) ∧ 0 < x ∧ t.Pass x ∧ ∀ s ∈ ts, ¬ s.Pass x := by sorry
end Spectrum
end
section
namespace Automaton
open Model
theorem long_block {k d D e : Nat} {p : Nat → Nat} (hd : e + k ≤ D) (h : Emb k p d (rot d e)) : Emb k p D (rot D e) := by sorry
theorem clip {m e T : Nat} {p : Nat → Nat} {w : List Nat} (hT : e + m ≤ T) : Emb m p w.sum (blocks e w) ↔ Emb m p (w.map (fun d => min d T)).sum (blocks e (w.map (fun d => min d T))) := by sorry
theorem lift_sublist {m e : Nat} {p : Nat → Nat} {v w : List Nat} (sub : v.Sublist w) (h : Emb m p v.sum (blocks e v)) : Emb m p w.sum (blocks e w) := by sorry
theorem thin {m e : Nat} {p : Nat → Nat} {w : List Nat} (h : Emb m p w.sum (blocks e w)) : ∃ v : List Nat, v.length ≤ m ∧ v.Sublist w ∧ Emb m p v.sum (blocks e v) := by sorry
theorem short_test {m e T : Nat} {p : Nat → Nat} {w : List Nat} (hT : e + m ≤ T) : Emb m p w.sum (blocks e w) ↔ ∃ v : List Nat, v.length ≤ m ∧ v.Sublist (w.map (fun d => min d T)) ∧ Emb m p v.sum (blocks e v) := by sorry
abbrev State := List Nat → Prop
def initial : State := fun v => v = []
def step (M T : Nat) (s : State) (d : Nat) : State := fun v => s v ∨ ∃ u, s u ∧ u.length < M ∧ v = u ++ [min d T]
def run (M T : Nat) (w : List Nat) : State := w.foldl (step M T) initial
theorem start (M T : Nat) : run M T [] = initial := by sorry
theorem advance (M T : Nat) (w : List Nat) (d : Nat) : run M T (w ++ [d]) = step M T (run M T w) d := by sorry
theorem inflationary (M T : Nat) (s : State) (d : Nat) : ∀ v, s v → step M T s d v := by sorry
theorem constant_tail (M T : Nat) (s : State) {d : Nat} (hd : T ≤ d) : step M T s d = step M T s T := by sorry
theorem run_spec (M T : Nat) (w v : List Nat) : run M T w v ↔ v.length ≤ M ∧ v.Sublist (w.map (fun d => min d T)) := by sorry
def words : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | M+1, T => [] :: (List.range (T+1)).flatMap fun d => (words M T).map (d :: ·)
theorem mem_words {M T : Nat} {v : List Nat} : v ∈ words M T ↔ v.length ≤ M ∧ ∀ d ∈ v, d ≤ T := by sorry
def subsets : List (List Nat) → List State
  | [] => [fun _ => False]
  | x :: xs => subsets xs ++ (subsets xs).map (fun s v => v = x ∨ s v)
theorem mem_subsets {s : State} {xs : List (List Nat)} : s ∈ subsets xs ↔ ∀ v, s v → v ∈ xs := by sorry
def states (M T : Nat) := subsets (words M T)
theorem finite_states (M T : Nat) : ∀ w, run M T w ∈ states M T := by sorry
theorem closed {M T : Nat} {s : State} (hs : s ∈ states M T) (d : Nat) : step M T s d ∈ states M T := by sorry
def capacity : Nat → Nat → Nat
  | 0, _ => 1
  | M+1, T => (T+1) * capacity M T + 1
theorem states_length (M T : Nat) : (states M T).length = 2 ^ capacity M T := by sorry
structure Constraint where
  m : Nat
  e : Nat
  p : Nat → Nat
def accepts (cs : List Constraint) (s : State) : Prop := ∀ c ∈ cs, ∀ v, s v → ¬ Emb c.m c.p v.sum (blocks c.e v)
theorem absorbing_rejection (cs : List Constraint) (M T : Nat) (s : State) (d : Nat) (h : ¬ accepts cs s) : ¬ accepts cs (step M T s d) := by sorry
theorem recognizes (cs : List Constraint) (M T : Nat) (h : ∀ c ∈ cs, c.m ≤ M ∧ c.e + c.m ≤ T) (w : List Nat) : accepts cs (run M T w) ↔ ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w) := by sorry
def limits : List Constraint → Nat × Nat
  | [] => (0, 0)
  | c :: cs => (max c.m (limits cs).1, max (c.e + c.m) (limits cs).2)
theorem recognizes_all (cs : List Constraint) (w : List Nat) : accepts cs (run (limits cs).1 (limits cs).2 w) ↔ ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w) := by sorry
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
theorem start (M T : Nat) : run M T [] = initial := by sorry
theorem advance (M T : Nat) (w : List Nat) (d : Nat) : run M T (w ++ [d]) = step M T (run M T w) d := by sorry
theorem inflationary (M T : Nat) (s : State) (d : Nat) : ∀ v, s v → step M T s d v := by sorry
theorem closed {M T : Nat} {s : State} (hs : s ∈ states M T) (d : Nat) : step M T s d ∈ states M T := by sorry
theorem finite_states (M T : Nat) : ∀ w, run M T w ∈ states M T := by sorry
theorem contains_empty (M T : Nat) (w : List Nat) : run M T w [] := by sorry
theorem constant_tail (M T : Nat) (s : State) {d : Nat} (hd : T ≤ d) : step M T s d = step M T s T := by sorry
theorem absorbing_rejection (cs : List Constraint) (M T : Nat) (s : State) (d : Nat) (h : ¬ accepts cs s) : ¬ accepts cs (step M T s d) := by sorry
theorem one_loop {M T : Nat} {s : State} {d : Nat} (h : step M T s d = s) : step M T s 1 = s := by sorry
open Classical in
noncomputable def missing (s : State) (xs : List (List Nat)) := xs.filter fun v => decide (¬ s v)
noncomputable def rank (M T : Nat) (s : State) : Nat := (missing s (Automaton.words M T)).length
theorem rank_drop {M T : Nat} {s : State} {d : Nat} (hs : s ∈ states M T) (hne : step M T s d ≠ s) : rank M T (step M T s d) < rank M T s := by sorry
theorem recognizes (cs : List Constraint) (M T : Nat) (h : ∀ c ∈ cs, c.m ≤ M ∧ c.e + c.m ≤ T) (w : List Nat) (hT : 0 < T) (hw : ∀ d ∈ w, 0 < d) : accepts cs (run M T w) ↔ ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w) := by sorry
def Effective (cs : List Constraint) : Prop := ∃ c ∈ cs, ∃ w : List Nat, (∀ d ∈ w, 0 < d) ∧ Emb c.m c.p w.sum (blocks c.e w)
theorem uniform_word {m e T : Nat} {p : Nat → Nat} {w : List Nat} (hT : e + m ≤ T) (hit : Emb m p w.sum (blocks e w)) : Emb m p (List.replicate w.length T).sum (blocks e (List.replicate w.length T)) := by sorry
theorem repeat_tail {M T : Nat} {s : State} {d : Nat} (hd : T ≤ d) (empty : s []) (loop : step M T s d = s) : ∀ n ≤ M, s (List.replicate n T) := by sorry
theorem no_tail_loop {cs : List Constraint} {M T : Nat} (bounds : ∀ c ∈ cs, c.m ≤ M ∧ c.e + c.m ≤ T) (eff : Effective cs) {s : State} (empty : s []) (safe : accepts cs s) {d : Nat} (hd : T ≤ d) : step M T s d ≠ s := by sorry
theorem reachable_no_tail_loop {cs : List Constraint} {M T : Nat} (bounds : ∀ c ∈ cs, c.m ≤ M ∧ c.e + c.m ≤ T) (eff : Effective cs) {w : List Nat} (safe : accepts cs (run M T w)) {d : Nat} (hd : T ≤ d) : step M T (run M T w) d ≠ run M T w := by sorry
end Loops
end
section
namespace Alphabet
open Model
open Automaton (Constraint)
def Safe (cs : List Constraint) (D : List Nat) : Prop := ∀ w : List Nat, (∀ d ∈ w, d ∈ D) → ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w)
theorem dominates {c d e : Nat} (hc : 0 < c) (hd : 0 < d) (low : e % c ≤ e % d) (high : c - e % c ≤ d - e % d) : Emb c (rot c e) d (rot d e) := by sorry
theorem replace_word {D : List Nat} {N c e : Nat} (hD : Spectrum.Data D N) (hc : 0 < c) (none : ¬ Spectrum.Witness D c e) {m : Nat} {p : Nat → Nat} {w : List Nat} (hw : ∀ d ∈ w, d ∈ c::D) (h : Emb m p w.sum (blocks e w)) : ∃ v : List Nat, (∀ d ∈ v, d ∈ D) ∧ Emb m p v.sum (blocks e v) := by sorry
theorem witness_of_extension {cs : List Constraint} {D : List Nat} {N c : Nat} (hD : Spectrum.Data D N) (hs : Safe cs D) (hc : 0 < c) (hm : ¬ Safe cs (c::D)) : ∃ t ∈ cs, Spectrum.Witness D c t.e := by sorry
theorem criterion_of_maximal {cs : List Constraint} {D : List Nat} {N : Nat} (hD : Spectrum.Data D N) (hs : Safe cs D) (hm : ∀ c : Nat, 0 < c → c ∉ D → ¬ Safe cs (c::D)) : Spectrum.Criterion D N := by sorry
theorem normalized_of_maximal {cs : List Constraint} {D : List Nat} {N : Nat} (hD : Spectrum.Data D N) (hs : Safe cs D) (hm : ∀ c : Nat, 0 < c → c ∉ D → ¬ Safe cs (c::D)) : Spectrum.Normalized D N := by sorry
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
theorem mem_words {step : α → Nat → α} {accept : α → Prop} {s : α} {n k : Nat} {w : List Nat} : w ∈ words step accept s n k ↔ (∀ d ∈ w, 0 < d) ∧ w.sum = n ∧ w.length = k ∧ accept (w.foldl step s) := by sorry
theorem words_nodup (step : α → Nat → α) (accept : α → Prop) (s : α) (n k : Nat) : (words step accept s n k).Nodup := by sorry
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
theorem commute {P Q} (hp : Poly P) (hq : Poly Q) (f : Seq) : P (Q f) = Q (P f) := by sorry
def diff (f : Seq) : Seq := f -ₛ shift 1 0 f
def pieces (f : Nat → Seq) : Nat → Seq
  | 0 => zero
  | t+1 => pieces f t +ₛ shift (t+1) 1 (f (t+1))
def allParts (f : Nat → Seq) : Seq := fun n k => pieces f n n k
open Classical in
noncomputable def start (p : Prop) : Seq := if p then delta else zero
theorem first_part (step : α → Nat → α) (accept : α → Prop) (s : α) : count step accept s = start (accept s) +ₛ allParts (fun d => count step accept (step s d)) := by sorry
theorem geometric (f : Nat → Seq) {T : Nat} (hT : 0 < T) (stable : ∀ d, T ≤ d → f d = f T) : diff (allParts f) = diff (pieces f (T-1)) +ₛ shift T 1 (f T) := by sorry
def System (step : α → Nat → α) (accept : α → Prop) (states : List α) (T : Nat) (F : α → Seq) : Prop := ∀ s ∈ states, diff (F s) = diff (start (accept s)) +ₛ (diff (pieces (fun d => F (step s d)) (T-1)) +ₛ shift T 1 (F (step s T)))
theorem count_system (step : α → Nat → α) (accept : α → Prop) (states : List α) (T : Nat) (hT : 0 < T) (stable : ∀ s ∈ states, ∀ d : Nat, T ≤ d → step s d = step s T) : System step accept states T (count step accept) := by sorry
theorem system_unique (step : α → Nat → α) (accept : α → Prop) (states : List α) (T : Nat) (hT : 0 < T) (closed : ∀ s ∈ states, ∀ d : Nat, 0 < d → step s d ∈ states) (stable : ∀ s ∈ states, ∀ d : Nat, T ≤ d → step s d = step s T) (F : α → Seq) (sys : System step accept states T F) : ∀ s ∈ states, F s = count step accept s := by sorry
theorem system_rational (step : α → Nat → α) (accept : α → Prop) (states : List α) (T : Nat) (hT : 0 < T) (closed : ∀ s ∈ states, ∀ d : Nat, 0 < d → step s d ∈ states) (F : α → Seq) (sys : System step accept states T F) : ∀ s ∈ states, Rational (F s) := by sorry
theorem rational (step : α → Nat → α) (accept : α → Prop) (states : List α) (T : Nat) (hT : 0 < T) (closed : ∀ s ∈ states, ∀ d : Nat, 0 < d → step s d ∈ states) (stable : ∀ s ∈ states, ∀ d : Nat, T ≤ d → step s d = step s T) (s : α) (hs : s ∈ states) : Rational (count step accept s) := by sorry
theorem normal_injective {P} (hp : Normal P) : Function.Injective P := by sorry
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
theorem cycles_congr {n : Nat} {p q : Nat → Nat} (h : ∀ e i, i < n → power p e i = power q e i) : cycles n p = cycles n q := by sorry
theorem cycles_blocks {w : List Nat} (hw : ∀ d ∈ w, 0 < d) : cycles w.sum (blocks 1 w) = w.length := by sorry
theorem cycles_of_representation {n : Nat} {p : Nat → Nat} {w : List Nat} (hn : w.sum = n) (hw : ∀ d ∈ w, 0 < d) (h : ∀ e i, i < n → power p e i = blocks e w i) : cycles n p = w.length := by sorry
def oneLine (n : Nat) (p : Nat → Nat) : List Nat := (List.range n).map p
theorem oneLine_eq {n : Nat} {p q : Nat → Nat} : oneLine n p = oneLine n q ↔ ∀ i, i < n → p i = q i := by sorry
def base (n : Nat) (p : Nat → Nat) : Prop := Permutes n p ∧ Avoids312 n p ∧ ¬ HeightAtLeastThree n p
def avoids (cs : List Constraint) (n : Nat) (p : Nat → Nat) : Prop := ∀ c ∈ cs, ¬ Emb c.m c.p n (power p c.e)
def size (cs : List Constraint) : Nat := (limits cs).1
def cutoff (cs : List Constraint) : Nat := max 1 (limits cs).2
theorem cutoff_pos (cs : List Constraint) : 0 < cutoff cs := by sorry
theorem bounds (cs : List Constraint) : ∀ c ∈ cs, c.m ≤ size cs ∧ c.e + c.m ≤ cutoff cs := by sorry
noncomputable def accepted (cs : List Constraint) (n k : Nat) : List (List Nat) := Series.words (Loops.step (size cs) (cutoff cs)) (Loops.accepts cs) Loops.initial n k
theorem mem_accepted {cs : List Constraint} {n k : Nat} {w : List Nat} : w ∈ accepted cs n k ↔ (∀ d ∈ w, 0 < d) ∧ w.sum = n ∧ w.length = k ∧ ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w) := by sorry
noncomputable def enumerate (cs : List Constraint) (n k : Nat) : List (List Nat) := (accepted cs n k).map (fun w => oneLine n (blocks 1 w))
theorem mem_enumerate {cs : List Constraint} {n k : Nat} {v : List Nat} : v ∈ enumerate cs n k ↔ ∃ p, base n p ∧ cycles n p = k ∧ avoids cs n p ∧ oneLine n p = v := by sorry
theorem enumerate_nodup (cs : List Constraint) (n k : Nat) : (enumerate cs n k).Nodup := by sorry
noncomputable def counts (cs : List Constraint) : Series.Seq := fun n k => ((enumerate cs n k).length : Int)
theorem transfer (cs : List Constraint) : counts cs = Series.count (Loops.step (size cs) (cutoff cs)) (Loops.accepts cs) Loops.initial := by sorry
theorem rational (cs : List Constraint) : Series.Rational (counts cs) := by sorry
universe u
variable {ι : Type u}
def avoidsAll (m e : ι → Nat) (pat : ι → Nat → Nat) (n : Nat) (p : Nat → Nat) : Prop := ∀ i, ¬ Emb (m i) (pat i) n (power p (e i))
open Classical in
noncomputable def family (m e : ι → Nat) (pat : ι → Nat → Nat) (n k : Nat) : List (List Nat) := (enumerate [] n k).filter fun v => decide (∃ p, base n p ∧ cycles n p = k ∧ avoidsAll m e pat n p ∧ oneLine n p = v)
theorem mem_family {m e : ι → Nat} {pat : ι → Nat → Nat} {n k : Nat} {v : List Nat} : v ∈ family m e pat n k ↔ ∃ p, base n p ∧ cycles n p = k ∧ avoidsAll m e pat n p ∧ oneLine n p = v := by sorry
theorem family_nodup (m e : ι → Nat) (pat : ι → Nat → Nat) (n k : Nat) : (family m e pat n k).Nodup := by sorry
def constraints (m e : ι → Nat) (pat : ι → Nat → Nat) (is : List ι) : List Constraint := is.map fun i => ⟨m i,e i,pat i⟩
theorem finite_family (m e : ι → Nat) (pat : ι → Nat → Nat) : ∃ is : List ι, ∀ n k, (family m e pat n k).Perm (enumerate (constraints m e pat is) n k) := by sorry
noncomputable def familyCounts (m e : ι → Nat) (pat : ι → Nat → Nat) : Series.Seq := fun n k => ((family m e pat n k).length : Int)
theorem family_rational (m e : ι → Nat) (pat : ι → Nat → Nat) : Series.Rational (familyCounts m e pat) := by sorry
end Enumeration
end
section
namespace Realize
open Model Spectrum
open Automaton (Constraint)
open Compact (Hit)
open Classical in
noncomputable def count (P : Nat → Prop) (w : List Nat) : Nat := (w.filter fun d => decide (P d)).length
open Classical in
theorem count_cons (P : Nat → Prop) (d : Nat) (w : List Nat) : count P (d :: w) = if P d then count P w + 1 else count P w := by sorry
theorem count_zero {P : Nat → Prop} {w : List Nat} : count P w = 0 ↔ ∀ d ∈ w, ¬ P d := by sorry
theorem count_congr {P Q : Nat → Prop} {w : List Nat} (he : ∀ d ∈ w, P d ↔ Q d) : count P w = count Q w := by sorry
theorem repeated_hit (P : Nat → Prop) (h : Nat) (w : List Nat) : Hit (List.replicate h P) w ↔ h ≤ count P w := by sorry
def repeated (t : Test) (h : Nat) : Constraint :=
  let shape := List.replicate h (t.a + t.b)
  ⟨shape.sum, t.normalize.e, Forced.pat shape⟩
def family (t : Test) (ts : List Test) (h : Nat) : List Constraint := repeated t h :: ts.map (fun s => repeated s 1)
def valid (c : Constraint) : Prop := 0 < c.e ∧ 0 < c.m ∧ Boundary.Permutes c.m c.p
def avoids (cs : List Constraint) (w : List Nat) : Prop := ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w)
theorem repeated_valid {t : Test} {h : Nat} (ht : t.Valid) (hh : 0 < h) : valid (repeated t h) := by sorry
theorem repeated_iff {t : Test} {w : List Nat} (ht : t.Valid) (hw : ∀ d ∈ w, 0 < d) (h : Nat) : Emb (repeated t h).m (repeated t h).p w.sum (blocks (repeated t h).e w) ↔ h ≤ count t.Pass w := by sorry
theorem family_iff {t : Test} {ts : List Test} {w : List Nat} (ht : ∀ s ∈ t :: ts, s.Valid) (hw : ∀ d ∈ w, 0 < d) (h : Nat) : avoids (family t ts h) w ↔ count t.Pass w < h ∧ ∀ s ∈ ts, ∀ d ∈ w, ¬ s.Pass d := by sorry
def exceptional (t : Test) (ts : List Test) (d : Nat) : Prop := 0 < d ∧ t.Pass d ∧ ∀ s ∈ ts, ¬ s.Pass d
def language (D : List Nat) (E : Nat → Prop) (h : Nat) (w : List Nat) : Prop := (∀ d ∈ w, d ∈ D ∨ E d) ∧ count E w < h
theorem recognizes {D w : List Nat} {t : Test} {ts : List Test} (hr : Represents D (t :: ts)) (hw : ∀ d ∈ w, 0 < d) (h : Nat) : avoids (family t ts h) w ↔ language D (exceptional t ts) h w := by sorry
def admissible (D : List Nat) (N : Nat) (E : Nat → Prop) : Prop := (∃ d, E d) ∧ (∀ d, E d → 0 < d ∧ d ∉ D) ∧ ((∀ d, E d ↔ 0 < d ∧ d ∉ D) ∨ (∀ d, E d → d ≤ period N))
def legal (cs : List Constraint) (N : Nat) : Prop := cs ≠ [] ∧ ∀ c ∈ cs, valid c ∧ c.e ≤ period N
theorem uniform {D : List Nat} {N : Nat} (hD : Data D N) (h : ∃ L, Represents D L) : ∃ E : Nat → Prop, admissible D N E ∧ ∀ h, 0 < h → ∃ cs : List Constraint, legal cs N ∧ ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ language D E h w) := by sorry
theorem realize {D : List Nat} {N h : Nat} (hD : Data D N) (hC : Normalized D N) (hh : 0 < h) : ∃ (cs : List Constraint) (E : Nat → Prop), legal cs N ∧ admissible D N E ∧ ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ language D E h w) := by sorry
theorem one {D : List Nat} {N : Nat} (hD : Data D N) (hC : Normalized D N) : ∃ cs : List Constraint, legal cs N ∧ ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ ∀ d ∈ w, d ∈ D) := by sorry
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
theorem word_parse (D w : List Nat) : (parse D w).word = w := by sorry
theorem parse_word {D : List Nat} {E : Nat → Prop} {N : Nat} (hE : admissible D N E) {R : Gaps} (hr : R.fits D E) : parse D R.word = R := by sorry
theorem parse_spec {D w : List Nat} {E : Nat → Prop} {N : Nat} (hE : admissible D N E) (hw : ∀ d ∈ w, d ∈ D ∨ E d) : (parse D w).fits D E ∧ (parse D w).rest.length = count E w := by sorry
theorem Gaps.letters {R : Gaps} {D : List Nat} {E : Nat → Prop} (hr : R.fits D E) :
    ∀ d ∈ R.word, d ∈ D ∨ E d := by sorry
theorem Gaps.positive {R : Gaps} {D : List Nat} {E : Nat → Prop} {N : Nat} (hD : Data D N) (hE : admissible D N E) (hr : R.fits D E) : ∀ d ∈ R.word, 0 < d := by sorry
theorem Gaps.statistic {R : Gaps} {D : List Nat} {E : Nat → Prop} {N : Nat} (hE : admissible D N E) (hr : R.fits D E) : count E R.word = R.rest.length := by sorry
theorem Gaps.weights (R : Gaps) : R.word.sum = R.front.sum + (R.rest.map fun z => z.1 + z.2.sum).sum ∧ R.word.length = R.front.length + (R.rest.map fun z => 1 + z.2.length).sum := by sorry
theorem factorization {D w : List Nat} {N h : Nat} {E : Nat → Prop} (hE : admissible D N E) : language D E h w ↔ ∃ R : Gaps, R.fits D E ∧ R.rest.length < h ∧ R.word = w ∧ ∀ S : Gaps, S.fits D E → S.word = w → S = R := by sorry
theorem effective {D : List Nat} {N h : Nat} {E : Nat → Prop} {cs : List Constraint} (hE : admissible D N E) (hh : 0 < h) (hs : ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ language D E h w)) : Loops.Effective cs := by sorry
theorem safe_iff {D F : List Nat} {N h : Nat} {E : Nat → Prop} {cs : List Constraint} (hE : admissible D N E) (hh : 0 < h) (hs : ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ language D E h w)) (hF : ∀ d ∈ F, 0 < d) : Alphabet.Safe cs F ↔ F ⊆ D := by sorry
theorem maximal_safe {D : List Nat} {N h : Nat} {E : Nat → Prop} {cs : List Constraint} (hD : Data D N) (hE : admissible D N E) (hh : 0 < h) (hs : ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ language D E h w)) : D ≠ [] ∧ (∀ d ∈ D, 0 < d) ∧ Alphabet.Safe cs D ∧ ∀ F : List Nat, (∀ d ∈ F, 0 < d) → Alphabet.Safe cs F → D ⊆ F → F ⊆ D := by sorry
theorem spectrum {D : List Nat} {N : Nat} (hD : Data D N) (hC : Normalized D N) : ∃ E : Nat → Prop, admissible D N E ∧ ∀ h, 0 < h → ∃ cs : List Constraint, legal cs N ∧ Loops.Effective cs ∧ (∀ F : List Nat, (∀ d ∈ F, 0 < d) → (Alphabet.Safe cs F ↔ F ⊆ D)) ∧ ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ language D E h w) := by sorry
theorem maximal_iff {D : List Nat} {N : Nat} (hD : Data D N) : Normalized D N ↔ ∃ cs : List Constraint, legal cs N ∧ Loops.Effective cs ∧ Alphabet.Safe cs D ∧ ∀ c, 0 < c → c ∉ D → ¬ Alphabet.Safe cs (c :: D) := by sorry
noncomputable def gapList (cs : List Constraint) (D : List Nat) (n k : Nat) : List Gaps := (Enumeration.accepted cs n k).map (parse D)
theorem gaps_nodup (cs : List Constraint) (D : List Nat) (n k : Nat) : (gapList cs D n k).Nodup := by sorry
theorem gaps_mem {D : List Nat} {N h n k : Nat} {E : Nat → Prop} {cs : List Constraint} {R : Gaps} (hD : Data D N) (hE : admissible D N E) (hs : ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ language D E h w)) : R ∈ gapList cs D n k ↔ R.fits D E ∧ R.rest.length < h ∧ R.front.sum + (R.rest.map fun z => z.1 + z.2.sum).sum = n ∧ R.front.length + (R.rest.map fun z => 1 + z.2.length).sum = k := by sorry
theorem gaps_count (cs : List Constraint) (D : List Nat) (n k : Nat) : Enumeration.counts cs n k = ((gapList cs D n k).length : Int) := by sorry
end Realize
end
section
namespace Examples
open Model
theorem full_identity {w : List Nat} {e : Nat} (pos : ∀ d ∈ w, 0 < d) : Emb w.sum id w.sum (blocks e w) ↔ Landau.order w ∣ e := by sorry
theorem baseline (m : Nat) : Landau.g m ≤ Delay.H m := by sorry
theorem six (e : Nat) : Emb 6 (Forced.pat [2,4]) 7 (blocks e [3,4]) ↔ (¬ 3 ∣ e) ∧ e%4 = 3 := by sorry
theorem first_seven : Emb 6 (Forced.pat [2,4]) 7 (blocks 7 [3,4]) ∧ ∀ e, 0 < e → e < 7 → ¬ Emb 6 (Forced.pat [2,4]) 7 (blocks e [3,4]) := by sorry
set_option maxRecDepth 4096 in
theorem first_179 : Emb 15 (Forced.pat [3,4,5,3]) 71 (blocks 179 [3,4,5,59]) ∧ ∀ e, 0 < e → e < 179 → ¬ Emb 15 (Forced.pat [3,4,5,3]) 71 (blocks e [3,4,5,59]) := by sorry
theorem example_alphabets (d : Nat) (hd : 0 < d) : (10%d < 2 ↔ d ∈ [1,2,3,5,9,10]) ∧ (10%d < 2 ∧ 5%d ≥ 2 ↔ d ∈ [3,9,10]) ∧ (10%d < 2 ∧ 5%d < 2 ↔ d ∈ [1,2,5]) := by sorry
theorem no_finite_queries : ¬ ∃ f : (Nat → Prop) → List Nat, (∃ Q : List Nat, ∀ S, (∀ i ∈ Q, ¬ S i) → f S = f (fun _ => False)) ∧ (∀ S, (∀ i, S i → 0 < i) → (∀ i ∈ f S, S i) ∧ ∀ (n : Nat) (p : Nat → Nat), Enumeration.base n p → ((∀ i, S i → ¬ Emb 2 (Forced.peak 2) n (power p i)) ↔ (∀ i ∈ f S, ¬ Emb 2 (Forced.peak 2) n (power p i)))) := by sorry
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
theorem exact_chain {w : List Nat} (hw : ∀ d ∈ w, 0 < d) : avoids (family t [u] 2) w ↔ language [1,2,5] exceptional 2 w := by sorry
theorem unique_cuts {w : List Nat} (hw : ∀ d ∈ w, 0 < d) : avoids (family t [u] 2) w ↔ ∃ R : Gaps, R.fits [1,2,5] exceptional ∧ R.rest.length < 2 ∧ R.word = w ∧ ∀ S : Gaps, S.fits [1,2,5] exceptional → S.word = w → S = R := by sorry
theorem not_hereditary : Emb 3 (blocks 1 [3]) 5 (blocks 1 [5]) ∧ ¬ Emb 3 (Forced.peak 3) 5 (power (blocks 1 [5]) 5) ∧ Emb 3 (Forced.peak 3) 3 (power (blocks 1 [3]) 5) := by sorry
end Mixed
end
section
namespace Paths
open Loops (State Constraint step states rank accepts initial)
def Loop (M T : Nat) (s : State) (d : Nat) : Prop := 0 < d ∧ step M T s d = s
def Stays (M T : Nat) (s : State) (l : List Nat) : Prop := ∀ d ∈ l, Loop M T s d
def Edge (M T : Nat) (s t : State) (d : Nat) : Prop := 0 < d ∧ step M T s d = t ∧ t ≠ s
theorem edge_tail {M T : Nat} (ht : 0 < T) (s t : State) {d : Nat} (hd : T ≤ d) : Edge M T s t d ↔ Edge M T s t T := by sorry
theorem tail_dichotomy {M T : Nat} (ht : 0 < T) (s t : State) : (∀ d, T ≤ d → Edge M T s t d) ∨ (∀ d, T ≤ d → ¬ Edge M T s t d) := by sorry
theorem loop_one {M T : Nat} {s : State} {d : Nat} (h : Loop M T s d) : Loop M T s 1 := by sorry
theorem loop_bound {cs : List Constraint} {M T : Nat} (bounds : ∀ c ∈ cs, c.m ≤ M ∧ c.e + c.m ≤ T) (eff : Loops.Effective cs) {s : State} (empty : s []) (safe : accepts cs s) {d : Nat} (h : Loop M T s d) : d < T := by sorry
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
theorem push_word (xs : List Nat) (q : Trace) : (push xs q).word = xs ++ q.word := by sorry
theorem push_append (u v : List Nat) (q : Trace) : push (u ++ v) q = push u (push v q) := by sorry
theorem conservation (q : Trace) : q.word.sum = q.weight ∧ q.word.length = q.parts := by sorry
variable {M T : Nat} {s : State} {q : Trace}
theorem push_valid (hv : Valid M T s q) {xs : List Nat} (hx : Stays M T s xs) : Valid M T s (push xs q) := by sorry
theorem positive (hv : Valid M T s q) : ∀ d ∈ q.word, 0 < d := by sorry
theorem rank_bound (hv : Valid M T s q) (hs : s ∈ states M T) : q.route.length + rank M T (finish s q) ≤ rank M T s := by sorry
theorem visits (hv : Valid M T s q) (hs : s ∈ states M T) : ∀ t ∈ q.route, t ∈ states M T ∧ rank M T t < rank M T s := by sorry
theorem no_repeat (hv : Valid M T s q) (hs : s ∈ states M T) : (s :: q.route).Nodup := by sorry
end Trace
variable {M T : Nat} {s : State} {q : Trace}
theorem endpoint (hv : q.Valid M T s) : q.word.foldl (step M T) s = q.finish s := by sorry
theorem all_safe {cs : List Constraint} (hv : q.Valid M T s) (ha : accepts cs (q.finish s)) : ∀ u ∈ s :: q.route, accepts cs u := by sorry
open Classical in
noncomputable def compress (M T : Nat) (s : State) : List Nat → Trace
  | [] => .stop []
  | d :: w =>
    if step M T s d = s then (compress M T s w).push [d]
    else .go [] d (step M T s d) (compress M T (step M T s d) w)
theorem decompress (M T : Nat) (s : State) (w : List Nat) : (compress M T s w).word = w := by sorry
theorem compress_valid (M T : Nat) (s : State) {w : List Nat} (hw : ∀ d ∈ w, 0 < d) : (compress M T s w).Valid M T s := by sorry
theorem recompress (hv : q.Valid M T s) : compress M T s q.word = q := by sorry
theorem unique (M T : Nat) (s : State) (w : List Nat) (hw : ∀ d ∈ w, 0 < d) : ∃ q : Trace, q.Valid M T s ∧ q.word = w ∧ ∀ r : Trace, r.Valid M T s → r.word = w → r = q := by sorry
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
theorem edge_exists {s t : State} (ht : 0 < T) : (∃ d, Edge M T s t d) ↔ ∃ d, d ≤ T ∧ Edge M T s t d := by sorry
open Classical in
noncomputable def skeletons (M T : Nat) (cs : List Constraint) (s : State) : List (List State) := (dedup (upTo (states M T) (rank M T s))).filter fun ts => decide (Skeleton M T cs s ts)
theorem skeletons_nodup (M T : Nat) (cs : List Constraint) (s : State) : (skeletons M T cs s).Nodup := by sorry
theorem mem_skeletons {cs : List Constraint} {ts : List State} : ts ∈ skeletons M T cs s ↔ (ts.length ≤ rank M T s ∧ ∀ t ∈ ts, t ∈ states M T) ∧ Skeleton M T cs s ts := by sorry
theorem finish_iff {cs : List Constraint} (hv : q.Valid M T s) : Skeleton M T cs s q.route ↔ accepts cs (q.finish s) := by sorry
theorem covers {cs : List Constraint} (hv : q.Valid M T s) (hs : s ∈ states M T) (ha : accepts cs (q.finish s)) : q.route ∈ skeletons M T cs s := by sorry
open Classical in
noncomputable def stays (M T : Nat) (s : State) (n k : Nat) : List (List Nat) := (dedup (upTo (List.range (n+1)) k)).filter fun l => decide (Stays M T s l ∧ l.sum ≤ n)
theorem mem_stays {n k : Nat} {l : List Nat} : l ∈ stays M T s n k ↔ Stays M T s l ∧ l.sum ≤ n ∧ l.length ≤ k := by sorry
theorem stays_nodup (M T : Nat) (s : State) (n k : Nat) : (stays M T s n k).Nodup := by sorry
open Classical in
noncomputable def exits (M T : Nat) (s t : State) (l : List Nat) (n k : Nat) : List Nat := (List.range (n+1)).filter fun d => decide (Edge M T s t d ∧ l.sum + d ≤ n ∧ l.length + 1 ≤ k)
theorem mem_exits {t : State} {l : List Nat} {n k d : Nat} : d ∈ exits M T s t l n k ↔ Edge M T s t d ∧ l.sum + d ≤ n ∧ l.length + 1 ≤ k := by sorry
open Classical in
noncomputable def last (M T : Nat) (s : State) (n k : Nat) : List (List Nat) := (stays M T s n k).filter fun l => decide (l.sum = n ∧ l.length = k)
theorem mem_last {l : List Nat} {n k : Nat} : l ∈ last M T s n k ↔ Stays M T s l ∧ l.sum = n ∧ l.length = k := by sorry
noncomputable def expand (M T : Nat) (s : State) :
    List State → Nat → Nat → List Trace
  | [], n, k => (last M T s n k).map Trace.stop
  | t :: ts, n, k =>
    (stays M T s n k).flatMap fun l =>
      (exits M T s t l n k).flatMap fun d =>
        (expand M T t ts (n-(l.sum+d)) (k-(l.length+1))).map (Trace.go l d t)
theorem mem_expand {ts : List State} {n k : Nat} : q ∈ expand M T s ts n k ↔ q.Valid M T s ∧ q.route = ts ∧ q.weight = n ∧ q.parts = k := by sorry
theorem expand_nodup (M T : Nat) (s : State) (ts : List State) (n k : Nat) : (expand M T s ts n k).Nodup := by sorry
theorem coefficient_step (M T : Nat) (s t : State) (ts : List State) (n k : Nat) : (expand M T s (t::ts) n k).length = ((stays M T s n k).map fun l => ((exits M T s t l n k).map fun d => (expand M T t ts (n-(l.sum+d)) (k-(l.length+1))).length).sum).sum := by sorry
theorem coefficient_stop (M T : Nat) (s : State) (n k : Nat) : (expand M T s [] n k).length = (last M T s n k).length := by sorry
noncomputable def paths (M T : Nat) (cs : List Constraint) (s : State) (n k : Nat) : List Trace := (skeletons M T cs s).flatMap fun ts => expand M T s ts n k
theorem paths_nodup (M T : Nat) (cs : List Constraint) (s : State) (n k : Nat) : (paths M T cs s n k).Nodup := by sorry
theorem mem_paths {cs : List Constraint} {n k : Nat} (hs : s ∈ states M T) : q ∈ paths M T cs s n k ↔ q.Valid M T s ∧ accepts cs (q.finish s) ∧ q.weight = n ∧ q.parts = k := by sorry
theorem words_nodup (M T : Nat) (cs : List Constraint) (s : State) (n k : Nat) (hs : s ∈ states M T) : ((paths M T cs s n k).map Trace.word).Nodup := by sorry
theorem path_bijection (M T : Nat) (cs : List Constraint) (s : State) (n k : Nat) (hs : s ∈ states M T) : ((paths M T cs s n k).map Trace.word).Perm (Series.words (step M T) (accepts cs) s n k) := by sorry
theorem expansion (cs : List Constraint) (n k : Nat) :
    Enumeration.counts cs n k =
    let M := Enumeration.size cs
    let T := Enumeration.cutoff cs
    (((skeletons M T cs initial).map fun ts =>
      (expand M T initial ts n k).length).sum : Int) := by sorry
theorem skeleton_witness {cs : List Constraint} {ts : List State} (h : Skeleton M T cs s ts) : ∃ q : Trace, q.Valid M T s ∧ q.route = ts ∧ accepts cs (q.finish s) ∧ q.parts = ts.length := by sorry
theorem skeleton_nonzero {cs : List Constraint} {ts : List State} (h : ts ∈ skeletons M T cs s) : ∃ n, 0 < (expand M T s ts n ts.length).length := by sorry
theorem reachable {cs : List Constraint} {ts : List State} (h : ts ∈ skeletons M T cs initial) : ∀ t ∈ initial :: ts, ∃ w : List Nat, (∀ d ∈ w, 0 < d) ∧ Loops.run M T w = t ∧ accepts cs t := by sorry
open Classical in
noncomputable def labels (M T : Nat) (s : State) (n : Nat) : List Nat := (List.range (n+1)).filter fun d => decide (Loop M T s d)
theorem mem_labels {n d : Nat} : d ∈ labels M T s n ↔ d ≤ n ∧ Loop M T s d := by sorry
theorem last_zero (M T : Nat) (s : State) (n : Nat) : (last M T s n 0).length = if n = 0 then 1 else 0 := by sorry
theorem geometric_factor (M T : Nat) (s : State) (n k : Nat) : (last M T s n (k+1)).length = ((labels M T s n).map fun d => (last M T s (n-d) k).length).sum := by sorry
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
theorem loop_positive (h : LoopSet cs D) : Positive D := by sorry
theorem loop_bounded (eff : Effective cs) (h : LoopSet cs D) : ∀ d ∈ D, d < cutoff cs := by sorry
theorem data (eff : Effective cs) (ne : D ≠ []) (h : LoopSet cs D) : ∃ N, Spectrum.Data D N ∧ N < cutoff cs := by sorry
theorem loop_list (eff : Effective cs) {w : List Nat} (ok : accepts cs (run (size cs) (cutoff cs) w)) : ∃ E : List Nat, ∀ d, d ∈ E ↔ 0 < d ∧ step (size cs) (cutoff cs) (run (size cs) (cutoff cs) w) d = run (size cs) (cutoff cs) w := by sorry
theorem safe_to_loop (eff : Effective cs) (pos : Positive D) (safe : Safe cs D) : ∃ E, LoopSet cs E ∧ D ⊆ E := by sorry
theorem loop_safe (h : LoopSet cs D) : Safe cs D := by sorry
theorem maximal_iff (eff : Effective cs) : MaxSafe cs D ↔ MaxLoop cs D := by sorry
theorem extend_safe (eff : Effective cs) (ne : D ≠ []) (pos : Positive D) (safe : Safe cs D) : ∃ E : List Nat, D ⊆ E ∧ MaxSafe cs E := by sorry
theorem extend (eff : Effective cs) (ne : D ≠ []) (loops : LoopSet cs D) : ∃ E : List Nat, D ⊆ E ∧ MaxLoop cs E := by sorry
theorem cannot_add (h : MaxSafe cs D) : ∀ d : Nat, 0 < d → d ∉ D → ¬ Safe cs (d :: D) := by sorry
theorem normalized_of_max_loop (eff : Effective cs) (h : MaxLoop cs D) : ∃ N, Spectrum.Data D N ∧ N < cutoff cs ∧ Spectrum.Normalized D N := by sorry
end Maximal
end
section
namespace PowerTests
open Model
end PowerTests
end
