module
public import Std
@[expose] public section
namespace Landau
def order : List Nat → Nat
  | [] => 1
  | d :: l => Nat.lcm d (order l)
def Achieved (n a : Nat) := ∃ l : List Nat, (∀ d ∈ l, 2 ≤ d) ∧ l.sum ≤ n ∧ order l = a
theorem maximum (n : Nat) : ∃ a, Achieved n a ∧ ∀ b, Achieved n b → b ≤ a := by sorry
noncomputable def g (n : Nat) := Classical.choose (maximum n)
end Landau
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
open Model
namespace FiniteTests
def products : Nat → Nat → List Nat
  | 0, _ => [1]
  | t+1, m => 1 :: (List.range m).flatMap fun i =>
    (products t (m-(i+1))).map fun p => (i+1)*p
def P (m : Nat) := (products m m).max (by cases m <;> simp [products])
end FiniteTests
open Model
namespace Delay
def Bound (m t : Nat) : Prop := ∀ (n : Nat) (q p : Nat → Nat), Boundary.Permutes m q → Boundary.Permutes n p → Boundary.Avoids312 n p → ¬ Boundary.HeightAtLeastThree n p → (∃ e, 0 < e ∧ Emb m q n (power p e)) → ∃ e, 0 < e ∧ e ≤ t ∧ Emb m q n (power p e)
theorem minimum (m : Nat) : ∃ t, Bound m t ∧ ∀ s, Bound m s → t ≤ s := by sorry
noncomputable def H (m : Nat) := Classical.choose (minimum m)
end Delay
namespace PrefixScan
open Model


def Cut (m : Nat) (p : Nat → Nat) (k : Nat) : Prop :=
  k ≤ m ∧ ∀ i j, i < k → k ≤ j → j < m → p i < p j

def Feasible (m : Nat) (p : Nat → Nat) (d e k : Nat) : Prop :=
  Cut m p k ∧ Emb k p d (rot d e)

def Furthest (m : Nat) (p : Nat → Nat) (d e k : Nat) : Prop :=
  Feasible m p d e k ∧ ∀ j, Feasible m p d e j → j ≤ k

end PrefixScan
namespace Profiles
open Model

def parts : Nat → Nat → Nat → List (List Nat)
  | 0, s, _ => if s = 0 then [[]] else []
  | fuel+1, s, k =>
    if s = 0 then [[]] else
    (List.range' k (s+1-k)).flatMap fun i =>
      (parts fuel (s-i) i).map (List.cons i)

theorem contains {xs : List Nat} {s k f : Nat} (sum : xs.sum = s)
    (bound : ∀ i ∈ xs, k ≤ i) (sorted : xs.Pairwise (· ≤ ·))
    (pos : 0 < k) (fuel : s ≤ f) : xs ∈ parts f s k := by sorry
theorem canonical {xs : List Nat} (pos : ∀ i ∈ xs, 0 < i) :
    ∃ ys ∈ parts xs.sum xs.sum 1, ys.Perm xs := by sorry
theorem order_perm {xs ys : List Nat} (p : xs.Perm ys) :
    Landau.order xs = Landau.order ys := by sorry
def verify (m g p : Nat) (v w : List Nat) : Bool :=
  (v.all (fun i => 0 < i)) && v.sum == m && Landau.order v == g &&
  (w.all (fun i => 0 < i)) && w.sum == m && w.prod == p &&
  (parts m m 1).all (fun l => decide (Landau.order l ≤ g ∧ l.prod ≤ p))

theorem certified {m g p : Nat} {v w : List Nat} (cert : verify m g p v w) :
    Landau.g m = g ∧ FiniteTests.P m = p := by sorry
end Profiles
namespace Rows
theorem bounds1 : Landau.g 1 = 1 ∧ FiniteTests.P 1 = 1 := by sorry
theorem bounds2 : Landau.g 2 = 2 ∧ FiniteTests.P 2 = 2 := by sorry
theorem bounds3 : Landau.g 3 = 3 ∧ FiniteTests.P 3 = 3 := by sorry
theorem bounds4 : Landau.g 4 = 4 ∧ FiniteTests.P 4 = 4 := by sorry
theorem bounds5 : Landau.g 5 = 6 ∧ FiniteTests.P 5 = 6 := by sorry
theorem bounds6 : Landau.g 6 = 6 ∧ FiniteTests.P 6 = 9 := by sorry
theorem bounds7 : Landau.g 7 = 12 ∧ FiniteTests.P 7 = 12 := by sorry
theorem bounds8 : Landau.g 8 = 15 ∧ FiniteTests.P 8 = 18 := by sorry
theorem bounds9 : Landau.g 9 = 20 ∧ FiniteTests.P 9 = 27 := by sorry
theorem bounds10 : Landau.g 10 = 30 ∧ FiniteTests.P 10 = 36 := by sorry
theorem bounds11 : Landau.g 11 = 30 ∧ FiniteTests.P 11 = 54 := by sorry
theorem bounds12 : Landau.g 12 = 60 ∧ FiniteTests.P 12 = 81 := by sorry
theorem bounds13 : Landau.g 13 = 60 ∧ FiniteTests.P 13 = 108 := by sorry
theorem bounds14 : Landau.g 14 = 84 ∧ FiniteTests.P 14 = 162 := by sorry
theorem bounds15 : Landau.g 15 = 105 ∧ FiniteTests.P 15 = 243 := by sorry
end Rows
namespace ScanCheck
open Model

def testShape (k : Nat) (p : Nat → Nat) (a : Nat) : Bool :=
  (List.range k).all fun i => (List.range k).all fun j =>
    decide (p i < p j ↔ ((i < a ∧ j < a ∧ i < j) ∨ (a ≤ i ∧ j < a) ∨
                           (a ≤ i ∧ a ≤ j ∧ i < j)))

def fits (k : Nat) (p : Nat → Nat) (d e : Nat) : Bool :=
  (List.range (k+1)).any fun a =>
    decide (a ≤ d - e%d ∧ k-a ≤ e%d) && testShape k p a

theorem exact_fit {k d e : Nat} {p : Nat → Nat} (hd : 0 < d) :
    fits k p d e ↔ Emb k p d (rot d e) := by sorry
def allowed (m : Nat) (p : Nat → Nat) (i : Nat) : Bool :=
  (List.range i).all fun a =>
    (List.range' i (m-i)).all fun b => decide (p a < p b)

theorem cut_test {m : Nat} {p : Nat → Nat} {k : Nat} (h : k ≤ m) :
    allowed m p k ↔ PrefixScan.Cut m p k := by sorry
def best (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => if f (k+1) then k+1 else best f k

theorem best_spec {f : Nat → Bool} (h : f 0) (m : Nat) :
    best f m ≤ m ∧ f (best f m) ∧ ∀ t, t ≤ m → f t → t ≤ best f m := by sorry
def advance (m : Nat) (p : Nat → Nat) (d e : Nat) : Nat :=
  best (fun k => decide (k ≤ d) && allowed m p k && fits k p d e) m

theorem longest {m d e : Nat} {p : Nat → Nat} (hd : 0 < d) :
    PrefixScan.Furthest m p d e (advance m p d e) := by sorry
def run (e : Nat) : List Nat → Nat → (Nat → Nat) → Bool
  | [], m, _ => m == 0
  | d :: w, m, p =>
    let k := advance m p d e
    run e w (m-k) (fun i => p (k+i))

theorem run_spec (e : Nat) (w : List Nat) (m : Nat) (p : Nat → Nat)
    (h : ∀ d ∈ w, 0 < d) : run e w m p ↔ Emb m p w.sum (blocks e w) := by sorry
def perm (m : Nat) (p : Nat → Nat) : Bool :=
  (List.range m).all fun i =>
    decide (p i < m) &&
    ((List.range m).all fun j => decide (p i = p j → i = j)) &&
    ((List.range m).any fun j => p j == i)

theorem perm_spec {m : Nat} {p : Nat → Nat} (hp : perm m p) :
    Boundary.Permutes m p := by sorry
def first (m : Nat) (p : Nat → Nat) (w : List Nat) (t : Nat) : Bool :=
  decide (0 < t) && perm m p && w.all (fun d => 0 < d) && run t w m p &&
    (List.range' 1 (t-1)).all (fun e => !(run e w m p))

theorem lower {m t : Nat} {p : Nat → Nat} {w : List Nat}
    (ok : first m p w t) : t ≤ Delay.H m := by sorry
end ScanCheck
namespace Certificates
theorem lower1 : 1 ≤ Delay.H 1 := by sorry
theorem lower2 : 2 ≤ Delay.H 2 := by sorry
theorem lower3 : 3 ≤ Delay.H 3 := by sorry
theorem lower4 : 4 ≤ Delay.H 4 := by sorry
theorem lower5 : 6 ≤ Delay.H 5 := by sorry
theorem lower6 : 7 ≤ Delay.H 6 := by sorry
theorem lower7 : 12 ≤ Delay.H 7 := by sorry
theorem lower8 : 17 ≤ Delay.H 8 := by sorry
theorem lower9 : 23 ≤ Delay.H 9 := by sorry
theorem lower10 : 35 ≤ Delay.H 10 := by sorry
theorem lower11 : 47 ≤ Delay.H 11 := by sorry
theorem lower12 : 68 ≤ Delay.H 12 := by sorry
theorem lower13 : 92 ≤ Delay.H 13 := by sorry
theorem lower14 : 119 ≤ Delay.H 14 := by sorry
theorem lower15 : 179 ≤ Delay.H 15 := by sorry
end Certificates
