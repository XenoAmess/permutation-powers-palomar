module
public import Std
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
namespace Boundary
def Permutes (n : Nat) (p : Nat → Nat) : Prop := (∀ i, i < n → p i < n) ∧ (∀ i j, i < n → j < n → p i = p j → i = j) ∧ (∀ j, j < n → ∃ i, i < n ∧ p i = j)
def Avoids312 (n : Nat) (p : Nat → Nat) : Prop := ¬ ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p b < p c ∧ p c < p a
def HeightAtLeastThree (n : Nat) (p : Nat → Nat) : Prop := ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p c < p b ∧ p b < p a
end Boundary
namespace FiniteTests
def products : Nat → Nat → List Nat
  | 0, _ => [1]
  | t+1, m => 1 :: (List.range m).flatMap fun i =>
    (products t (m-(i+1))).map fun p => (i+1)*p

def P (m : Nat) := (products m m).max (by cases m <;> simp [products])

end FiniteTests
namespace Batches
open Model Boundary FiniteTests

theorem cycle {d : Nat} (h : 0 < d) :
    Permutes d (blocks 1 [d]) ∧ Avoids312 d (blocks 1 [d]) ∧
    ¬ HeightAtLeastThree d (blocks 1 [d]) ∧
    ∀ e, (∀ i, i < d → Model.power (blocks 1 [d]) e i = i) ↔ d ∣ e := by sorry
def listed (l : List Nat) (r : List (Nat × Nat)) (e : Nat) :=
  e ∈ l ∨ ∃ a ∈ r, ∃ j, e = a.1+a.2*j

def finiteList (m : Nat) (l : List Nat) (r : List (Nat × Nat)) :=
  l ++ r.flatMap fun a => (List.range (P m)).map fun j => a.1+a.2*j

theorem entries (m : Nat) (l : List Nat) (r : List (Nat × Nat)) (e : Nat) :
    e ∈ finiteList m l r ↔ e ∈ l ∨ ∃ a ∈ r, ∃ j < P m, e = a.1+a.2*j := by sorry
theorem finite_union (m : Nat) (l : List Nat) (r : List (Nat × Nat)) :
    (∀ e ∈ finiteList m l r, listed l r e) ∧
    ∀ n p σ, Permutes n p → Avoids312 n p → ¬ HeightAtLeastThree n p →
      ((∀ e, listed l r e → ¬ Emb m σ n (Model.power p e)) ↔
        ∀ e ∈ finiteList m l r, ¬ Emb m σ n (Model.power p e)) := by sorry
theorem split (E : Nat → Prop) (t b : Nat) (hb : 0 < b)
    (per : ∀ e, t ≤ e → (E (e+b) ↔ E e)) :
    ∃ l r, ∀ e, E e ↔ listed l r e := by sorry
theorem periodic (E : Nat → Prop) (t b : Nat) (hb : 0 < b)
    (per : ∀ e, t ≤ e → (E (e+b) ↔ E e)) (m : Nat) :
    ∃ w : List Nat, (∀ e ∈ w, E e) ∧
      ∀ n p σ, Permutes n p → Avoids312 n p → ¬ HeightAtLeastThree n p →
      ((∀ e, E e → ¬ Emb m σ n (Model.power p e)) ↔ ∀ e ∈ w, ¬ Emb m σ n (Model.power p e)) := by sorry
end Batches
