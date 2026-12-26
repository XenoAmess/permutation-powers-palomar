module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
noncomputable section
namespace IntervalSieve
open Finset

def points (N R a : ℕ) := (range N).filter (fun i => i%R = a%R)

abbrev Test := ℕ × Finset ℕ

def good : List Test → ℕ → Prop
  | [], _ => True
  | (p,B)::l, R => 0 < p ∧ R.Coprime p ∧ (∀ b ∈ B, b < p) ∧ good l (R*p) ∧ good l R

def wt : List Test → ℕ
  | [] => 0
  | (_,B)::l => B.card + wt l

def freq (d : Test) : ℝ := d.2.card / (d.1 : ℝ)

def hit (i : ℕ) (d : Test) : ℝ := if i%d.1 ∈ d.2 then 1 else 0

def cut (f : Test → ℝ) : List Test → ℕ → ℝ
  | [], _ => 1
  | _::_, 0 => 1
  | d::l, s+1 => cut f l (s+1) - f d * cut f l s

def total (N R a : ℕ) (l : List Test) (s : ℕ) : ℝ :=
  ∑ i ∈ points N R a, cut (hit i) l s

def main (N R : ℕ) (l : List Test) (s : ℕ) : ℝ :=
  (N : ℝ) / R * cut freq l s

def join {R p : ℕ} (cp : R.Coprime p) (a b : ℕ) :=
  (Nat.chineseRemainder cp a b).val

def V (f : Test → ℝ) : List Test → ℝ
  | [] => 1
  | d::l => (1 - f d) * V f l

def mass : List Test → ℝ
  | [] => 0
  | d::l => freq d + mass l

def valid (f : Test → ℝ) (l : List Test) := ∀ d ∈ l, 0 ≤ f d ∧ f d ≤ 1

def Safe (l : List Test) (i : ℕ) := ∀ d ∈ l, i % d.1 ∉ d.2

open Classical in
noncomputable def count (N R a : ℕ) (l : List Test) := ((points N R a).filter (Safe l)).card

end IntervalSieve

namespace LargeClasses
open IntervalSieve Finset

def thin (l : List Test) (R : ℕ) := l.filter (fun d => decide (R.Coprime d.1))

def removed (R : ℕ) : List Test → ℕ
  | [] => 1
  | d::l => if R.Coprime d.1 then removed R l else d.1 * removed R l

open Classical in
def lost (N : ℕ) (l : List Test) : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | (R,a)::w => (points N R a).filter (Safe l) ∪ lost N l w

end LargeClasses
namespace PrimeBudget
open Real Finset

def K (m : ℕ) := ⌈√((m:ℝ)*log m)⌉₊
def S (m : ℕ) := ⌈10*((m:ℝ)/K m + 1)⌉₊

def Outside (q : ℕ) (U : Finset ℕ) (r : ℕ) : Prop :=
  0 < r ∧ ∀ p : ℕ, p.Prime → (p ∣ r ↔ p ∣ q ∧ p ∉ U)

def Settled (m : ℕ) (qs : List ℕ) (U : Finset ℕ) : Prop :=
  ∀ q ∈ qs, ∀ r, Outside q U r → r = 1 ∨ 16*m^2 < r

def level (m p : ℕ) := Nat.log p (2*m) + 1

def M (m : ℕ) (U : Finset ℕ) := ∏ p ∈ U, p^(level m p + 1)

end PrimeBudget

namespace FixedResidue
open PrimeBudget Finset

def q (B d : ℕ) := d / d.gcd B

def G (B p : ℕ) := p^(B.factorization p)

theorem positive {d : ℕ} (B : ℕ) (hd : 0 < d) : 0 < q B d := by sorry
theorem active {p B d n : ℕ} (hp : p.Prime) (hb : 0 < B) (hd : 0 < d)
    (hn : 0 < n) (h : p^n ∣ q B d) : G B p * p^n ∣ d := by sorry
theorem decompose {p B : ℕ} (hp : p.Prime) (hb : 0 < B) :
    ∃ c, B = G B p * c ∧ p.Coprime c := by sorry
theorem common {p B d D n A i j x : ℕ} (hp : p.Prime) (hb : 0 < B) (hd : 0 < d) (hD : 0 < D)
    (hn : 0 < n) (h : p^n ∣ q B d) (H : p^n ∣ q B D)
    (hi : A+B*i ≡ x [MOD d]) (hj : A+B*j ≡ x [MOD D]) : i ≡ j [MOD p^n] := by sorry
def Clean (m A B p t : ℕ) : Prop :=
  ∀ i, i ≡ t [MOD p^(level m p+1)] →
    ∀ d, 0 < d → p^(level m p+1) ∣ q B d →
      ∀ x, x < 2*m → ¬ A+B*i ≡ x [MOD d]

theorem lift {m B p : ℕ} (hp : p.Prime) (hm : 0 < m) (hb : 0 < B) (A j : ℕ) :
    ∃ t, t ≡ j [MOD p^level m p] ∧ Clean m A B p t := by sorry
theorem prescribe {m B : ℕ} {U : Finset ℕ}
    (hp : ∀ p ∈ U, Nat.Prime p) (hm : 0 < m) (hb : 0 < B) (A j : ℕ) :
    ∃ a, a < M m U ∧ ∀ t p, p ∈ U →
      (a + M m U*t ≡ j [MOD p^level m p]) ∧ Clean m A B p (a+M m U*t) := by sorry
theorem join {Q i j : ℕ} (hq : 0 < Q)
    (h : ∀ p ∈ Q.primeFactors, i ≡ j [MOD p^(Q.factorization p)]) :
    i ≡ j [MOD Q] := by sorry
theorem protect {A B x d i j m : ℕ} {U : Finset ℕ}
    (hd : 0 < d) (hx : x < 2*m) (ho : ¬ A+B*j ≡ x [MOD d])
    (pre : ∀ p ∈ U, (i ≡ j [MOD p^level m p]) ∧ Clean m A B p i)
    (all : (q B d).primeFactors ⊆ U) :
    ¬ A+B*i ≡ x [MOD d] := by sorry
def residual (B d : ℕ) (U : Finset ℕ) :=
  ∏ p ∈ (q B d).primeFactors \ U, p


theorem support {B d : ℕ} (hd : 0 < d) {U : Finset ℕ} :
    residual B d U ∣ q B d ∧ Outside (q B d) U (residual B d U) := by sorry
theorem unit {p m : ℕ} {U : Finset ℕ} (pr : ∀ p ∈ U, Nat.Prime p)
    (hp : p.Prime) (h : p ∉ U) : p.Coprime (M m U) := by sorry
theorem coprime {B d m : ℕ} {U : Finset ℕ} (pr : ∀ p ∈ U, Nat.Prime p) :
    (residual B d U).Coprime (M m U) := by sorry
theorem supported {B d : ℕ} {U : Finset ℕ} (hd : 0 < d)
    (one : residual B d U = 1) : (q B d).primeFactors ⊆ U := by sorry
theorem coincidence {A B x d i j : ℕ} (hd : 0 < d)
    (hi : A+B*i ≡ x [MOD d]) (hj : A+B*j ≡ x [MOD d]) :
    i ≡ j [MOD q B d] := by sorry
theorem one_class {A B d x a m : ℕ} {U : Finset ℕ} (pr : ∀ p ∈ U, Nat.Prime p) (hd : 0 < d) :
    ∃ b, ∀ t, A+B*(a+M m U*t) ≡ x [MOD d] → t ≡ b [MOD residual B d U] := by sorry
theorem one_projection {A B x p m a : ℕ} {U : Finset ℕ}
    (pr : ∀ p ∈ U, Nat.Prime p) (hb : 0 < B) (hp : p.Prime) (nu : p ∉ U) :
    ∃ b, b < p ∧ ∀ d, 0 < d → p ∣ q B d → ∀ t, A+B*(a+M m U*t) ≡ x [MOD d] →
      t % p = b := by sorry
end FixedResidue

namespace Cluster
open FixedResidue PrimeBudget IntervalSieve Finset

def palette (m : ℕ) (f : ℕ → ℕ → ℕ) (p : ℕ) :=
  (Icc (m + 1 - K m / 4) (m + K m / 4 - 1)).image (f p)

theorem few (m : ℕ) (f : ℕ → ℕ → ℕ) (p : ℕ) :
    2*(palette m f p).card ≤ K m := by sorry
def add (p b : ℕ) : List Test → List Test
  | [] => [(p,{b})]
  | (u,S)::l => if p = u then (u,insert b S)::l else (u,S)::add p b l

def merges : List (ℕ × ℕ) → List Test
  | [] => []
  | (p,b)::l => add p b (merges l)

def fits (m : ℕ) (f : ℕ → ℕ → ℕ) (d : Test) :=
  Nat.Prime d.1 ∧ K m < d.1 ∧ d.2 ⊆ palette m f d.1 ∧ ∀ b ∈ d.2, b < d.1

def fitsOne (m : ℕ) (f : ℕ → ℕ → ℕ) (d : ℕ × ℕ) :=
  Nat.Prime d.1 ∧ K m < d.1 ∧ d.2 ∈ palette m f d.1 ∧ d.2 < d.1

theorem projects (p b : ℕ) (l : List Test) :
    (add p b l).map Prod.fst = if p ∈ l.map Prod.fst then l.map Prod.fst
      else (l.map Prod.fst).concat p := by sorry
theorem weight (p b : ℕ) (l : List Test) :
    wt (add p b l) ≤ wt l + 1 := by sorry
theorem avoid {p b i : ℕ} {l : List Test} (h : Safe (add p b l) i) :
    i % p ≠ b ∧ Safe l i := by sorry
theorem fit_add {m : ℕ} {f : ℕ → ℕ → ℕ} {p b : ℕ} {l : List Test}
    (h : fitsOne m f (p,b)) (hl : ∀ d ∈ l, fits m f d) :
    ∀ d ∈ add p b l, fits m f d := by sorry
theorem collect {m : ℕ} {f : ℕ → ℕ → ℕ} {w : List (ℕ × ℕ)}
    (h : ∀ d ∈ w, fitsOne m f d) :
    wt (merges w) ≤ w.length ∧ ((merges w).map Prod.fst).Nodup ∧
    (∀ d ∈ merges w, fits m f d) ∧
    ∀ i, Safe (merges w) i → ∀ d ∈ w, i%d.1 ≠ d.2 := by sorry
theorem total_mass {m : ℕ} (hm : 256 ≤ m) {f : ℕ → ℕ → ℕ} {l : List Test}
    (fit : ∀ d ∈ l, fits m f d) : mass l ≤ (wt l:ℝ)/K m := by sorry
theorem survive {m : ℕ} (hm : 256 ≤ m) {f : ℕ → ℕ → ℕ} {w z : List (ℕ × ℕ)}
    (h : ∀ d ∈ w, fitsOne m f d) (cost : w.length ≤ m)
    (big : ∀ d ∈ z, 16*m^2 < d.1) (num : z.length ≤ m) :
    ∃ i, i < (m+1)^(2*S m+5) ∧ (∀ d ∈ w, i%d.1 ≠ d.2) ∧
      ∀ d ∈ z, i%d.1 ≠ d.2%d.1 := by sorry
end Cluster

namespace ArithmeticWindow
open PrimeBudget FixedResidue Cluster Finset

abbrev Piece := ℕ × List ℕ

def Success (xs : List Piece) (y : ℕ) := ∀ b ∈ xs, ∀ a ∈ b.2, y%b.1 ≠ a%b.1

def size (xs : List Piece) := (xs.map fun b => b.2.length+1).sum

def centered (b : Piece) := 0 < b.1 ∧
  ∀ a ∈ b.2, a < b.1 ∧ (a ≤ b.2.length ∨ b.1-a ≤ b.2.length)

def bigs (m B : ℕ) : List Piece → List ℕ
  | [] => []
  | b::l => if K m < 4*(b.2.length+1) then q B b.1 :: bigs m B l else bigs m B l

theorem bill (m B : ℕ) (xs : List Piece) : (bigs m B xs).length*K m ≤ 4*size xs := by sorry
def encode (m : ℕ) (b : Piece) (a : ℕ) :=
  if a ≤ b.2.length then m+a else m-(b.1-a)

theorem shifted {m a : ℕ} {b : Piece} (h : centered b) (len : b.2.length < m)
    (ha : a ∈ b.2) :
    encode m b a < 2*m ∧ encode m b a ≤ m+b.2.length ∧ m ≤ encode m b a+b.2.length ∧
    ∀ y, m+y ≡ encode m b a [MOD b.1] ↔ y ≡ a [MOD b.1] := by sorry
def represents (m A B a : ℕ) (U : Finset ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ p, p.Prime → p ∉ U → ∀ x, f p x < p ∧
    ∀ d, 0 < d → p ∣ q B d → ∀ t, m+A+B*(a+M m U*t) ≡ x [MOD d] → t%p = f p x

theorem projection {m A B a : ℕ} {U : Finset ℕ} (hb : 0 < B)
    (pr : ∀ p ∈ U, Nat.Prime p) : ∃ f, represents m A B a U f := by sorry
def ok (w z : List (ℕ × ℕ)) (t : ℕ) :=
  (∀ d ∈ w, t%d.1 ≠ d.2) ∧ ∀ d ∈ z, t%d.1 ≠ d.2%d.1

def Plan (m A B a : ℕ) (U : Finset ℕ) (f : ℕ → ℕ → ℕ) (xs : List Piece) :=
  ∃ w z : List (ℕ × ℕ), w.length + z.length ≤ size xs ∧
    (∀ d ∈ w, fitsOne m f d) ∧ (∀ d ∈ z, 16*m^2 < d.1) ∧
    ∀ t, ok w z t → Success xs (A+B*(a+M m U*t))

theorem piece {m A B a j : ℕ} {U : Finset ℕ} {b : Piece} {f : ℕ → ℕ → ℕ}
    (h : centered b) (len : b.2.length < m) (source : ∀ x ∈ b.2, (A+B*j)%b.1 ≠ x%b.1)
    (base : (K m).primesLE ⊆ U) (pr : ∀ p ∈ U, Nat.Prime p)
    (fixed : ∀ t p, p ∈ U → (a+M m U*t ≡ j [MOD p^level m p]) ∧
      Clean m (m+A) B p (a+M m U*t)) (proj : represents m A B a U f)
    (sat : K m < 4*(b.2.length+1) → ∀ r, Outside (q B b.1) U r → r=1 ∨ 16*m^2 < r) :
    Plan m A B a U f [b] := by sorry
theorem assemble {m A B a j : ℕ} {U : Finset ℕ} {xs : List Piece} {f : ℕ → ℕ → ℕ}
    (h : ∀ b ∈ xs, centered b) (len : size xs ≤ m) (source : Success xs (A+B*j))
    (base : (K m).primesLE ⊆ U) (pr : ∀ p ∈ U, Nat.Prime p)
    (fixed : ∀ t p, p ∈ U → (a+M m U*t ≡ j [MOD p^level m p]) ∧
      Clean m (m+A) B p (a+M m U*t)) (proj : represents m A B a U f)
    (sat : Settled m (bigs m B xs) U) : Plan m A B a U f xs := by sorry
theorem first {m A B j : ℕ} {xs : List Piece} (hm : 256 ≤ m) (hb : 0 < B)
    (h : ∀ b ∈ xs, centered b) (len : size xs ≤ m) (source : Success xs (A+B*j)) :
    ∃ i : ℕ, (i:ℝ) < Real.exp (700*√((m:ℝ)*Real.log m)) ∧ Success xs (A+B*i) := by sorry
end ArithmeticWindow
