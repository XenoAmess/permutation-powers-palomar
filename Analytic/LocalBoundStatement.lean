module
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
@[expose] public section
section
namespace Landau
def order : List Nat → Nat
  | [] => 1
  | d :: l => Nat.lcm d (order l)
def Achieved (n a : Nat) := ∃ l : List Nat, (∀ d ∈ l, 2 ≤ d) ∧ @List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat _)) l ≤ n ∧ order l = a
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
namespace Boundary
def Permutes (n : Nat) (p : Nat → Nat) : Prop := (∀ i, i < n → p i < n) ∧ (∀ i j, i < n → j < n → p i = p j → i = j) ∧ (∀ j, j < n → ∃ i, i < n ∧ p i = j)
def Avoids312 (n : Nat) (p : Nat → Nat) : Prop := ¬ ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p b < p c ∧ p c < p a
def HeightAtLeastThree (n : Nat) (p : Nat → Nat) : Prop := ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p c < p b ∧ p b < p a
end Boundary
section
open Model
namespace Delay
def Bound (m t : Nat) : Prop := ∀ (n : Nat) (q p : Nat → Nat), Boundary.Permutes m q → Boundary.Permutes n p → Boundary.Avoids312 n p → ¬ Boundary.HeightAtLeastThree n p → (∃ e, 0 < e ∧ Emb m q n (power p e)) → ∃ e, 0 < e ∧ e ≤ t ∧ Emb m q n (power p e)
theorem minimum (m : Nat) : ∃ t, Bound m t ∧ ∀ s, Bound m s → t ≤ s := by sorry
noncomputable def H (m : Nat) := Classical.choose (minimum m)
end Delay
end
namespace Transfer
def Prime (p : Nat) := 1 < p ∧ ∀ d, ¬ p ∣ d → d.Coprime p
end Transfer
namespace Primorial
open Transfer Classical

noncomputable def primes (x : Nat) : List Nat :=
  (List.range (x+1)).filter (fun p => decide (Transfer.Prime p))

noncomputable def P (x : Nat) := @List.prod Nat instMulNat (@One.ofOfNat1 Nat (instOfNatNat _)) (primes x)

def Gap (x y : Nat) : Prop :=
  ∃ b, 0 < b ∧ ∀ j, j < y → ¬ Nat.Coprime (b+j) (P x)

def Cover (x y : Nat) : Prop :=
  ∃ r : Nat → Nat, ∀ j, j < y → ∃ p, p ≤ x ∧ Transfer.Prime p ∧ p ∣ r p + j

def Window (x t : Nat) := ∀ b, 0 < b → ∃ j, j < t ∧ (b+j).Coprime (P x)

theorem least (x : Nat) :
    ∃ t, Window x t ∧ ∀ u, Window x u → t ≤ u := by sorry
noncomputable def J (x : Nat) := Classical.choose (least x)
noncomputable def Y (x : Nat) := J x - 1

end Primorial
noncomputable section
namespace Benefit

def D (ℓ : ℕ → ℝ) (N : ℕ) (ρ : ℝ) (t : ℕ) :=
  ℓ t - ℓ N - ρ * Real.log ((t : ℝ) / N)

end Benefit
namespace Gain
open Filter Real
open Landau (g)
def Local := ∃ C : ℝ, ∀ᶠ t : ℕ in atTop, ∃ (cost : ℕ → ℝ) (N : ℕ) (ρ : ℝ),
  0 < N ∧ 0 < ρ ∧ cost 1 = 0 ∧ (∀ j : ℕ, cost (g j) ≤ j) ∧
  (∀ j : ℕ, 0 < j → 0 ≤ Benefit.D cost N ρ j) ∧
  Benefit.D cost N ρ (g t) + t - cost (g t) ≤ C * ρ

end Gain
namespace OrderCost
open Finset Landau

def part (a p : ℕ) := if a.factorization p = 0 then 0 else p ^ a.factorization p
def cost (a : ℕ) := ∑ p ∈ a.primeFactors, part a p

end OrderCost
namespace ShortPrimes
open Finset Chebyshev Filter Real Topology

def ErrorBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    |Chebyshev.psi x - x| ≤ C * x / Real.log x ^ (45 : ℕ)

def gap (x : ℝ) := x/(log x)^4

def Supply : Prop := ∀ᶠ x : ℝ in atTop, ∃ s t : Finset ℕ,
  200 * log x ≤ s.card ∧ 200 * log x ≤ t.card ∧
  (∀ p ∈ s, Nat.Prime p ∧ x < p ∧ (p:ℝ) ≤ x + gap x) ∧
  (∀ p ∈ t, Nat.Prime p ∧ x - 2 * gap x < p ∧ (p:ℝ) < x)

end ShortPrimes
namespace Champion
open Finset Real OrderCost Landau Filter Topology

def score (r : ℝ) (j : ℕ) := r*log j - cost j

def good (t : ℕ) := (Icc 1 (g t)).filter (fun i => cost i ≤ t)

def Cross (t k : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ (∀ i ∈ good t, score r i ≤ score r k) ∧
    ∃ i ∈ good t, score r i = score r k

def Best (r : ℝ) (a : ℕ) : Prop := 0 < a ∧ ∀ j : ℕ, 0 < j → score r j ≤ score r a

theorem one (t : ℕ) : 1 ∈ good t := by sorry
theorem mem {t i : ℕ} : i ∈ good t ↔ 0 < i ∧ cost i ≤ t := by sorry
theorem over {t k : ℕ} (hk : g t < k) : t < cost k := by sorry
theorem crossing {t k : ℕ} (hk : g t < k) : ∃ r, Cross t k r := by sorry
theorem small : Tendsto (fun n : ℕ => log (g n)/n) atTop (𝓝 0) := by sorry
theorem cutoff (r : ℝ) : ∃ B : ℕ, ∀ n : ℕ, B ≤ n → r*log (g n) < n := by sorry
theorem capped {t k B : ℕ} {r c : ℝ} (hk : g t < k) (e : Cross t k r) (u : r ≤ c)
    (h : ∀ n : ℕ, B ≤ n → c*log (g n) < n) : cost k < B := by sorry
theorem least_cross (t : ℕ) : ∃ (k : ℕ) (r : ℝ), g t < k ∧ Cross t k r ∧
    ∀ (j : ℕ) (s : ℝ), g t < j → Cross t j s → r ≤ s := by sorry
theorem pair (t : ℕ) :
    ∃ (k a : ℕ) (r : ℝ), a < k ∧ 0 < r ∧ Best r a ∧ Best r k ∧ cost a ≤ t ∧
      t < cost k ∧ ∀ j, a < j → score r a = score r j → t < cost j := by sorry
end Champion
namespace Increments
open Finset OrderCost Champion Real Landau

def bump (p e : ℕ) := if e = 0 then p else p^e * (p-1)

theorem mono {p : ℕ} (hp : Nat.Prime p) : Monotone (bump p) := by sorry
theorem fac {a p : ℕ} (ha : 0 < a) (hp : Nat.Prime p) :
    (a*p).factorization p = a.factorization p + 1 := by sorry
theorem other {a p q : ℕ} (ha : 0 < a) (hp : Nat.Prime p) (h : q ≠ p) :
    (a*p).factorization q = a.factorization q := by sorry
theorem change_cost {a p : ℕ} (ha : 0 < a) (hp : Nat.Prime p) :
    cost (a*p) = cost a + bump p (a.factorization p) := by sorry
theorem change_score {a p : ℕ} (ha : 0 < a) (hp : Nat.Prime p) (r : ℝ) :
    score r (a*p) = score r a + r*log p - bump p (a.factorization p) := by sorry
theorem occurs {a p : ℕ} (h : 0 < a.factorization p) :
    ∃ b : ℕ, 0 < b ∧ a = b*p := by sorry
theorem add_lower {r : ℝ} {a p : ℕ} (ha : Best r a) (hp : Nat.Prime p) :
    r*log p ≤ bump p (a.factorization p) := by sorry
theorem sub_upper {r : ℝ} {k p : ℕ} (hk : Best r k) (hp : Nat.Prime p)
    (h : 0 < k.factorization p) :
    (bump p (k.factorization p-1):ℝ) ≤ r*log p := by sorry
theorem tied {r : ℝ} {a k : ℕ} (ha : Best r a) (hk : Best r k) (h : a < k) :
    ∃ p : ℕ, p.Prime ∧ (bump p (a.factorization p):ℝ) = r*log p ∧
      score r a = score r (a*p) := by sorry
theorem price_log {r : ℝ} {p : ℕ} (hr : 2 ≤ r) (pp : p.Prime)
    (h : (p:ℝ) ≤ r*log p) : log p ≤ 2 * log r := by sorry
theorem center (R : ℝ) : ∀ᶠ t : ℕ in Filter.atTop, ∃ (a : ℕ) (r : ℝ), R < r ∧ 2 < r ∧
    Best r a ∧ cost a ≤ t ∧ (t:ℝ) - cost a ≤ 2*r*log r := by sorry
end Increments
namespace Exchange
open Finset OrderCost Champion Real Landau Increments

def Up (r : ℝ) (p : ℕ) : Prop :=
  Nat.Prime p ∧ r*log p < p ∧ (p:ℝ) - r*log p ≤ r/log r ∧
  9*(r*log r) ≤ 10*(p:ℝ) ∧ 10*(p:ℝ) ≤ 12*(r*log r)

def Down (r : ℝ) (q : ℕ) : Prop :=
  Nat.Prime q ∧ 3 ≤ q ∧ (q:ℝ)^2-q < r*log q ∧
  r*log q < (q:ℝ)^2*(q-1) ∧ r*log q - ((q:ℝ)^2-q) ≤ r/log r ∧
  4*(r*log r) ≤ 10*(q:ℝ)^2 ∧ 10*(q:ℝ)^2 ≤ 6*(r*log r)

def Stock : Prop := ∀ᶠ r : ℝ in Filter.atTop, ∃ s t : Finset ℕ,
  20*log r ≤ s.card ∧ 20*log r ≤ t.card ∧ (∀ p ∈ s, Up r p) ∧ (∀ q ∈ t, Down r q)

theorem one_step {q : ℕ} (hq : q.Prime) :
    (bump q 1:ℝ) = (q:ℝ)^2 - q := by sorry
theorem up_exp {r : ℝ} {a p : ℕ} (h : Best r a) (hp : Up r p) :
    a.factorization p = 0 := by sorry
theorem down_exp {r : ℝ} {a q : ℕ} (h : Best r a) (hq : Down r q) :
    a.factorization q = 2 := by sorry
theorem log_gain {r : ℝ} {p q u : ℕ} (hp : Up r p) (hq : Down r q) (hu : Down r u) :
    1/4 ≤ log p-log q-log u ∧ log p-log q-log u ≤ 3 := by sorry
theorem step {r : ℝ} {p q u x : ℕ}
    (hp : Up r p) (hq : Down r q) (hu : Down r u)
    (e : q ≠ u) (xp : x.factorization p = 0)
    (xq : x.factorization q = 2) (xu : x.factorization u = 2) :
    ∃ y : ℕ, 0 < y ∧ log x + 1/4 ≤ log y ∧ log y ≤ log x + 3 ∧
      score r x - score r y ≤ 3 * (r/log r) ∧
      ∀ j, j ≠ p → j ≠ q → j ≠ u → y.factorization j = x.factorization j := by sorry
end Exchange
namespace Crossing
open Finset OrderCost Champion Real Landau Increments Exchange

def Ready (r : ℝ) (x k : ℕ) : Prop := ∃ s t : Finset ℕ,
    k ≤ s.card ∧ 2*k ≤ t.card ∧
    (∀ p ∈ s, Up r p ∧ x.factorization p = 0) ∧
    (∀ q ∈ t, Down r q ∧ x.factorization q = 2)

theorem advance {r : ℝ} {x k : ℕ} (h : Ready r x (k+1)) :
    ∃ y : ℕ, 0 < y ∧ log x + 1/4 ≤ log y ∧ log y ≤ log x + 3 ∧
      score r x - score r y ≤ 3*(r/log r) ∧ Ready r y k := by sorry
theorem walk {r : ℝ} {a n : ℕ} (rp : 0 < r) (lr : 0 < log r) (ha : Best r a)
    {k x : ℕ} (hx : 0 < x) (c : cost x ≤ n) (h : Ready r x k)
    (far : (n:ℝ) + score r a < r*(log x + k/4)) :
    (n:ℝ) + score r x - r*log (g n) ≤ 3*r + k*(3*(r/log r)) := by sorry
def ell (a : ℕ) : ℝ := cost a

def Bound (t : ℕ) : Prop :=
  ∃ (a : ℕ) (r : ℝ), 0 < a ∧ 0 < r ∧ cost a ≤ t ∧ Best r a ∧
    (∀ j : ℕ, 0 < j → 0 ≤ Benefit.D ell a r j) ∧
    Benefit.D ell a r (g t) + t - ell (g t) ≤ 33*r

theorem exact_bound (supply : Stock) : ∀ᶠ n in Filter.atTop, Bound n := by sorry
theorem local_bound (supply : Stock) : Gain.Local := by sorry
end Crossing
namespace Threshold
open Real ShortPrimes Exchange Filter Topology

theorem logs : ∀ᶠ r : ℝ in atTop, 100 ≤ r ∧ 100 ≤ log r ∧ log (log r) + 1 ≤ log r/20 := by sorry
theorem upper_root {r : ℝ} (a : 100 ≤ r) (b : 100 ≤ log r)
    (c : log (log r) + 1 ≤ log r/20) :
    ∃ u : ℝ, r*log r ≤ u ∧ u ≤ 11*(r*log r)/10 ∧ u = r*log u := by sorry
theorem lower_root {r : ℝ} (a : 100 ≤ r) (b : 100 ≤ log r)
    (c : log (log r) + 1 ≤ log r/20) :
    ∃ v : ℝ, 0 < v ∧ 9*(r*log r)/20 ≤ v^2 ∧ v^2 ≤ 11*(r*log r)/20 ∧
      v^2 - v = r*log v := by sorry
end Threshold
namespace Available
open Real ShortPrimes Exchange Threshold Filter

theorem width {L x : ℝ} (l : 100 ≤ L) (p : 0 < x) (h : L ≤ 2 * log x) :
    0 < gap x ∧ gap x ≤ x/100 ∧ 100*L^2 ≤ log x ^ 4 := by sorry
theorem up {r u : ℝ} {p : ℕ} (a : 100 ≤ r) (b : 100 ≤ log r)
    (l : r*log r ≤ u) (m : u ≤ 11*(r*log r)/10) (e : u = r*log u)
    (pp : Nat.Prime p) (lo : u < p) (hi : (p:ℝ) ≤ u + gap u) : Up r p := by sorry
theorem down {r v : ℝ} {q : ℕ} (a : 100 ≤ r) (b : 100 ≤ log r)
    (p : 0 < v) (l : 9*(r*log r)/20 ≤ v^2) (m : v^2 ≤ 11*(r*log r)/20)
    (e : v^2 - v = r*log v)
    (qp : Nat.Prime q) (lo : v - 2 * gap v < q) (hi : (q:ℝ) < v) : Down r q := by sorry
theorem stock (h : Supply) : Stock := by sorry
theorem comparison (h : Supply) : Gain.Local := by sorry
end Available
