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
namespace Profiles
open Model

def parts : Nat → Nat → Nat → List (List Nat)
  | 0, s, _ => if s = 0 then [[]] else []
  | fuel+1, s, k =>
    if s = 0 then [[]] else
    (List.range' k (s+1-k)).flatMap fun i =>
      (parts fuel (s-i) i).map (List.cons i)

end Profiles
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

def dominates (t : Nat) (u v : Piece) : Prop :=
  ∀ z, 0 < z → z < t → ¬ ok v z → ¬ ok u z

def maximal (t : Nat) (u : Piece) : Prop :=
  valid t u ∧ ∀ v, valid t v → v.1 = u.1 → dominates t v u → dominates t u v

def cover (t : Nat) (sizes : List Nat) (need : Nat → Prop) : Prop :=
  ∃ ys : List Piece, (ys.map Prod.fst).Perm sizes ∧ (∀ u ∈ ys, maximal t u) ∧
    ∀ z, need z → ∃ u ∈ ys, ¬ ok u z

end Masks
namespace Exclude
open Model


def band (a n : Nat) := (2^n - 1) <<< a

def base (k d b : Nat) :=
  if b = 0 then (2^(d-k+1)-1) ||| band k (d-k)
  else band b (d-k+1)

def repeatMask : Nat → Nat × Nat → Nat
  | 0, p => p.2
  | n+1, p => repeatMask n (p.1+p.1, p.2 ||| (p.2 <<< p.1))

def mask (k d b : Nat) := repeatMask 8 (d,base k d b)

def options (k z : Nat) : List Nat :=
  ((List.range' k z).flatMap fun d => (List.range k).map fun b => mask k d b).filter
    (fun h => !(h.testBit z))

def cache : Nat → Nat → List Nat
  | 0, z => options 0 z
  | k+1, 0 => options (k+1) 0
  | k+1, z+1 => options (k+1) (z+1)

theorem cache_eq (k z : Nat) : cache k z = options k z := by sorry
def largest (xs : List Nat) : Nat := xs.foldr max 0

def pivot (xs : List Nat) (v : Nat) : Nat :=
  let s := v - v % (2^(max 1 (largest xs-1)))
  (s ^^^ (s-1)).log2

def test (B : Nat) : Nat → List Nat → Nat → Bool
  | 0, _, v => decide (v < 2^(B+1) ∨ 1 < v % 2^(B+1))
  | n+1, xs, v =>
    if v < 2^(B+1) then true else
    let z := pivot xs v
    decide (0 < z ∧ z ≤ B ∧ largest xs ≤ z+1) && v.testBit z &&
      xs.eraseDups.all (fun k => (cache k z).all
        fun h => test B n (xs.erase k) (v &&& h))

def exclude (B : Nat) (xs : List Nat) :=
  test B xs.length xs (2^(xs.prod+1)-1)

def check (m B : Nat) :=
  (Profiles.parts m m 1).all fun xs =>
    if xs.prod ≤ B then true else decide (xs.prod ≤ 255) && exclude B xs


theorem band_spec (a n i : Nat) :
    (band a n).testBit i ↔ a ≤ i ∧ i < a+n := by sorry
theorem base_spec {k d b : Nat} (hk : k ≤ d) (hb : b < k) (i : Nat) :
    (base k d b).testBit i ↔ i < d ∧ Masks.ok (k,d,b) i := by sorry
theorem mask_spec {k d b i : Nat} (hk : k ≤ d) (hb : b < k) (hi : i ≤ 255) :
    (mask k d b).testBit i ↔ Masks.ok (k,d,b) i := by sorry
theorem branches {k d b z : Nat} (hk : k ≤ d) (hb : b < k) (hz : z ≤ 255)
    (large : k ≤ z+1) (bad : ¬ Masks.ok (k,d,b) z) : mask k d b ∈ options k z := by sorry
theorem largest_bound {xs : List Nat} {k : Nat} (h : k ∈ xs) : k ≤ largest xs := by sorry
theorem sound {B t fuel v : Nat} {xs : List Nat} {need : Nat → Prop}
    (bt : B < t) (lim : t ≤ 255) (bit : v.testBit t)
    (req : ∀ z, 0 < z → z ≤ B → v.testBit z → need z)
    (size : xs.length ≤ fuel) (cert : test B fuel xs v) : ¬ Masks.cover t xs need := by sorry
theorem profile {m B t : Nat} {w : List Nat} {p : Nat → Nat}
    (ht : 0 < t) (hit : Emb m p w.sum (blocks t w))
    (early : ∀ z, 0 < z → z < t → ¬ Emb m p w.sum (blocks z w)) (cert : check m B) :
    t ≤ B := by sorry
theorem upper {m B : Nat} (cert : check m B) : Delay.H m ≤ B := by sorry
def profiles (m B : Nat) := (Profiles.parts m m 1).filter (fun l => B < l.prod)

theorem assemble {m B : Nat} {ls : List (List Nat)} (eq : profiles m B = ls)
    (h : ∀ l ∈ ls, l.prod ≤ 255 ∧ exclude B l) : check m B := by sorry
end Exclude
namespace TableOne


theorem row1 : Landau.g 1 = 1 ∧ Delay.H 1 = 1 ∧ FiniteTests.P 1 = 1 := by sorry
theorem row2 : Landau.g 2 = 2 ∧ Delay.H 2 = 2 ∧ FiniteTests.P 2 = 2 := by sorry
theorem row3 : Landau.g 3 = 3 ∧ Delay.H 3 = 3 ∧ FiniteTests.P 3 = 3 := by sorry
theorem row4 : Landau.g 4 = 4 ∧ Delay.H 4 = 4 ∧ FiniteTests.P 4 = 4 := by sorry
theorem row5 : Landau.g 5 = 6 ∧ Delay.H 5 = 6 ∧ FiniteTests.P 5 = 6 := by sorry
theorem row6 : Landau.g 6 = 6 ∧ Delay.H 6 = 7 ∧ FiniteTests.P 6 = 9 := by sorry
theorem row7 : Landau.g 7 = 12 ∧ Delay.H 7 = 12 ∧ FiniteTests.P 7 = 12 := by sorry
theorem row8 : Landau.g 8 = 15 ∧ Delay.H 8 = 17 ∧ FiniteTests.P 8 = 18 := by sorry
theorem row9 : Landau.g 9 = 20 ∧ Delay.H 9 = 23 ∧ FiniteTests.P 9 = 27 := by sorry
theorem row10 : Landau.g 10 = 30 ∧ Delay.H 10 = 35 ∧ FiniteTests.P 10 = 36 := by sorry
theorem row11 : Landau.g 11 = 30 ∧ Delay.H 11 = 47 ∧ FiniteTests.P 11 = 54 := by sorry
theorem row12 : Landau.g 12 = 60 ∧ Delay.H 12 = 68 ∧ FiniteTests.P 12 = 81 := by sorry
theorem row13 : Landau.g 13 = 60 ∧ Delay.H 13 = 92 ∧ FiniteTests.P 13 = 108 := by sorry
theorem row14 : Landau.g 14 = 84 ∧ Delay.H 14 = 119 ∧ FiniteTests.P 14 = 162 := by sorry
theorem row15 : Landau.g 15 = 105 ∧ Delay.H 15 = 179 ∧ FiniteTests.P 15 = 243 := by sorry
theorem candidates :
    (∀ e : Nat, 0 < e → e ≤ 179 →
      (2 ≤ e%3 ∧ 3 ≤ e%4 ∧ 4 ≤ e%5 ↔ e = 59 ∨ e = 119 ∨ e = 179)) ∧
    59%59 = 0 ∧ 119%59 = 1 ∧ 179%59 = 2 := by sorry
end TableOne
