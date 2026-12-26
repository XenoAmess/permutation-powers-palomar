module
public import Std
@[expose] public section
namespace Landau
def order : List Nat → Nat
  | [] => 1
  | d :: l => Nat.lcm d (order l)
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
end Boundary
namespace PrefixScan
open Model


def Cut (m : Nat) (p : Nat → Nat) (k : Nat) : Prop :=
  k ≤ m ∧ ∀ i j, i < k → k ≤ j → j < m → p i < p j

theorem cut_iff {m k : Nat} {p : Nat → Nat} (hp : Boundary.Permutes m p) (hk : k ≤ m) :
    Cut m p k ↔ ∀ i, i < m → (i < k ↔ p i < k) := by sorry
def Feasible (m : Nat) (p : Nat → Nat) (d e k : Nat) : Prop :=
  Cut m p k ∧ Emb k p d (rot d e)

def Furthest (m : Nat) (p : Nat → Nat) (d e k : Nat) : Prop :=
  Feasible m p d e k ∧ ∀ j, Feasible m p d e j → j ≤ k

theorem exists_furthest (m : Nat) (p : Nat → Nat) (d e : Nat) :
    ∃ k, Furthest m p d e k := by sorry
theorem discard {m a b n : Nat} {p q : Nat → Nat} (h : a ≤ b)
    (occ : Emb (m-a) (fun i => p (a+i)) n q) :
    Emb (m-b) (fun i => p (b+i)) n q := by sorry
theorem advance {m k d e n : Nat} {p q : Nat → Nat} (h : Furthest m p d e k) :
    Emb m p (d+n) (join d (rot d e) q) ↔ Emb (m-k) (fun i => p (k+i)) n q := by sorry
def Accept (e : Nat) : List Nat → Nat → (Nat → Nat) → Prop
  | [], m, _ => m = 0
  | d :: w, m, p =>
    ∃ k, Furthest m p d e k ∧ Accept e w (m-k) (fun i => p (k+i))

theorem correct (e : Nat) (w : List Nat) (m : Nat) (p : Nat → Nat) :
    Accept e w m p ↔ Emb m p w.sum (blocks e w) := by sorry
end PrefixScan
namespace Masks
open Model


abbrev Piece := Nat × Nat × Nat

def ok (u : Piece) (e : Nat) : Prop :=
  let k := u.1
  let d := u.2.1
  let b := u.2.2
  if b = 0 then k ≤ e % d ∨ k ≤ d - e % d
  else b ≤ e % d ∧ k - b ≤ d - e % d

def valid (t : Nat) (u : Piece) : Prop :=
  0 < u.1 ∧ u.1 ≤ u.2.1 ∧ u.2.1 ≤ t + u.1 ∧ u.2.2 < u.1 ∧ ok u t

theorem cap {k d e t b : Nat} (hk : 0 < k) (he : e ≤ t) :
    ok (k,min d (t+k),b) e ↔ ok (k,d,b) e := by sorry
theorem piece {k d t : Nat} {p : Nat → Nat} (hk : 0 < k)
    (h : Emb k p d (rot d t)) :
    ∃ b, valid t (k,min d (t+k),b) ∧
      ∀ e, e ≤ t → ok (k,min d (t+k),b) e → Emb k p d (rot d e) := by sorry
theorem first_cover {m t : Nat} {w : List Nat} {p : Nat → Nat}
    (ht : 0 < t) (hit : Emb m p w.sum (blocks t w))
    (early : ∀ z, 0 < z → z < t → ¬ Emb m p w.sum (blocks z w)) :
    ∃ ys : List Piece, (ys.map Prod.fst).sum = m ∧ t ≤ (ys.map Prod.fst).prod ∧
      (∀ u ∈ ys, valid t u) ∧ ∀ z, 0 < z → z < t → ∃ u ∈ ys, ¬ ok u z := by sorry
def dominates (t : Nat) (u v : Piece) : Prop :=
  ∀ z, 0 < z → z < t → ¬ ok v z → ¬ ok u z

def maximal (t : Nat) (u : Piece) : Prop :=
  valid t u ∧ ∀ v, valid t v → v.1 = u.1 → dominates t v u → dominates t u v

theorem retain {t : Nat} {u : Piece} (hu : valid t u) :
    ∃ v, maximal t v ∧ v.1 = u.1 ∧ dominates t v u := by sorry
def cover (t : Nat) (sizes : List Nat) (need : Nat → Prop) : Prop :=
  ∃ ys : List Piece, (ys.map Prod.fst).Perm sizes ∧ (∀ u ∈ ys, maximal t u) ∧
    ∀ z, need z → ∃ u ∈ ys, ¬ ok u z

theorem upper {m t : Nat} {w : List Nat} {p : Nat → Nat}
    (ht : 0 < t) (hit : Emb m p w.sum (blocks t w))
    (early : ∀ z, 0 < z → z < t → ¬ Emb m p w.sum (blocks z w)) :
    ∃ sizes : List Nat, sizes.sum = m ∧ t ≤ sizes.prod ∧ (∀ k ∈ sizes, 0 < k) ∧
      cover t sizes (fun z => 0 < z ∧ z < t) := by sorry
theorem branch {t z : Nat} {sizes : List Nat} {need : Nat → Prop} (hn : need z) :
    cover t sizes need ↔ ∃ u : Piece, u.1 ∈ sizes ∧ maximal t u ∧ ¬ ok u z ∧
      cover t (sizes.erase u.1) (fun j => need j ∧ ok u j) := by sorry
end Masks
