module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace PrimeBudget
open Real Finset

theorem counting {k : ℕ} (hk : 1 < k) :
    (Nat.primeCounting k : ℝ) * log k ≤ 8*k := by sorry
def K (m : ℕ) := ⌈√((m:ℝ)*log m)⌉₊
def S (m : ℕ) := ⌈10*((m:ℝ)/K m + 1)⌉₊

theorem sizes {m : ℕ} (hm : 256 ≤ m) :
    1 ≤ log m ∧ 16 ≤ K m ∧ m ≤ (K m)^2 ∧
    (m:ℝ)*log m ≤ (K m:ℝ)^2 ∧ (K m:ℝ) ≤ 2*√((m:ℝ)*log m) := by sorry
theorem four {m r : ℕ} (hm : 256 ≤ m) (hr : 0 < r) (small : r ≤ 16*m^2)
    (big : ∀ p ∈ r.primeFactors, K m < p) : r.primeFactors.card ≤ 4 := by sorry
theorem budget {m u : ℕ} (hm : 256 ≤ m)
    (h : u*K m ≤ (K m).primeCounting*K m + 16*m) :
    (u:ℝ)*log m ≤ 32*K m := by sorry
theorem modulus {m : ℕ} {U : Finset ℕ} {f : ℕ → ℕ} (hm : 256 ≤ m)
    (h : U.card*K m ≤ (K m).primeCounting*K m + 16*m)
    (small : ∀ p ∈ U, p ≤ 16*m^2)
    (bound : ∀ p ∈ U, 0 < f p ∧ f p ≤ 2*m*p^2) :
    log ((∏ p ∈ U, f p : ℕ) : ℝ) ≤ 256*K m := by sorry
theorem depth {m : ℕ} (hm : 256 ≤ m) :
    10 * ((m:ℝ)/K m + 1) ≤ (S m:ℝ) ∧
    log (((m+1)^(2*S m+5):ℕ):ℝ) ≤ 94 * K m := by sorry
theorem combine {m M : ℕ} (hm : 256 ≤ m) (mp : 0 < M)
    (hmul : log (M:ℝ) ≤ 256*K m) :
    ((M*(m+1)^(2*S m+5):ℕ):ℝ) ≤ exp (700*√((m:ℝ)*log m)) := by sorry
def Outside (q : ℕ) (U : Finset ℕ) (r : ℕ) : Prop :=
  0 < r ∧ ∀ p : ℕ, p.Prime → (p ∣ r ↔ p ∣ q ∧ p ∉ U)

def Settled (m : ℕ) (qs : List ℕ) (U : Finset ℕ) : Prop :=
  ∀ q ∈ qs, ∀ r, Outside q U r → r = 1 ∨ 16*m^2 < r

theorem enlarge {m : ℕ} (hm : 256 ≤ m) (qs : List ℕ) (U : Finset ℕ)
    (base : (K m).primesLE ⊆ U) :
    ∃ V : Finset ℕ, U ⊆ V ∧ V.card ≤ U.card + 4*qs.length ∧
      (∀ p ∈ V, p ∉ U → Nat.Prime p ∧ p ≤ 16*m^2) ∧ Settled m qs V := by sorry
def level (m p : ℕ) := Nat.log p (2*m) + 1

def M (m : ℕ) (U : Finset ℕ) := ∏ p ∈ U, p^(level m p + 1)

theorem power {m p : ℕ} (hp : p.Prime) (hm : 0 < m) :
    2*m < p^(level m p) ∧ p^(level m p + 1) ≤ 2*m*p^2 ∧
      ∀ i, 2*m < p^i → level m p ≤ i := by sorry
theorem select {m : ℕ} (hm : 256 ≤ m) (qs : List ℕ) (len : qs.length * K m ≤ 4*m) :
    ∃ U : Finset ℕ, (K m).primesLE ⊆ U ∧ (∀ p ∈ U, Nat.Prime p ∧ p ≤ 16*m^2) ∧
      U.card*K m ≤ (K m).primeCounting*K m + 16*m ∧ Settled m qs U ∧
      0 < M m U ∧ log (M m U : ℝ) ≤ 256*K m ∧
      ((M m U*(m+1)^(2*S m+5):ℕ):ℝ) ≤ exp (700*√((m:ℝ)*log m)) := by sorry
end PrimeBudget
