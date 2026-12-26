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
section
namespace Boundary
def Permutes (n : Nat) (p : Nat → Nat) : Prop := (∀ i, i < n → p i < n) ∧ (∀ i j, i < n → j < n → p i = p j → i = j) ∧ (∀ j, j < n → ∃ i, i < n ∧ p i = j)
def power (p : Nat → Nat) : Nat → Nat → Nat
  | 0, i => i
  | e + 1, i => p (power p e i)
def Avoids312 (n : Nat) (p : Nat → Nat) : Prop := ¬ ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p b < p c ∧ p c < p a
def HeightAtMostThree (n : Nat) (p : Nat → Nat) : Prop := ¬ ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧ p d < p c ∧ p c < p b ∧ p b < p a
def HeightAtLeastThree (n : Nat) (p : Nat → Nat) : Prop := ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p c < p b ∧ p b < p a
end Boundary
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
namespace Transfer
open Model Landau
def Clear (ds : List Nat) (x : Nat) : Prop := ∀ d ∈ ds, ¬ d ∣ x
def Run (ds : List Nat) (b y : Nat) : Prop := Clear ds (b+y) ∧ ∀ j, j < y → ¬ Clear ds (b+j)
def First (m A e : Nat) : Prop := ∃ (n : Nat) (q p : Nat → Nat), Boundary.Permutes m q ∧ Boundary.Permutes n p ∧ Boundary.Avoids312 n p ∧ ¬ Boundary.HeightAtLeastThree n p ∧ A ≤ e ∧ Emb m q n (power p e) ∧ ∀ f, A ≤ f → f < e → ¬ Emb m q n (power p f)
end Transfer
end
namespace Transfer
open Landau

theorem representative {P : Nat} (hp : 0 < P) (a : Nat) :
    ∃ z, 0 < z ∧ z ≤ P ∧ z % P = a % P ∧
      ∀ u, 0 < u → u ≤ P → u % P = a % P → u = z := by sorry
theorem prescribed {ds w : List Nat} {P Q R b y z : Nat}
    (hd : ∀ d ∈ ds, 1 < d) (hw : ∀ d ∈ w, 0 < d) (hQ : 0 < Q)
    (hL : order w = Q*R) (hdv : ∀ d ∈ ds, d ∣ P) (hr : P ≤ R)
    (hc : ∀ d ∈ ds, Nat.Coprime d R) (run : Run ds b y)
    (hz : 0 < z) (hb : z ≤ P) (eq : z % P = R*b%P) :
    First (w.sum+2*ds.length) 1 (Q*z+order w*y) ∧
    order w*y + Q*z ≤ Delay.H (w.sum+2*ds.length) ∧
    order w*y < order w*y + Q*z := by sorry
end Transfer
