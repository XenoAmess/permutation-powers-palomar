module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace Benefit

def D (ℓ : ℕ → ℝ) (N : ℕ) (ρ : ℝ) (t : ℕ) :=
  ℓ t - ℓ N - ρ * Real.log ((t : ℝ) / N)

theorem compare {ℓ : ℕ → ℝ} {N a b : ℕ} {ρ C n m : ℝ}
    (Npos : 0 < N) (ap : 0 < a) (bp : 0 < b) (rp : 0 < ρ)
    (one : ℓ 1 = 0) (bound : ℓ b ≤ m)
    (lower : ∀ t, 0 < t → 0 ≤ D ℓ N ρ t)
    (upper : D ℓ N ρ a + n - ℓ a ≤ C*ρ) :
    n ≤ ρ * (Real.log a + C) ∧
    Real.log ((b : ℝ)/a) ≤ C + (m-n)/ρ := by
  have h₁ := lower 1 (by decide)
  have h₂ := lower b bp
  have A : (a : ℝ) ≠ 0 := by positivity
  have B : (b : ℝ) ≠ 0 := by positivity
  have M : (N : ℝ) ≠ 0 := by positivity
  unfold D at h₁ h₂ upper
  rw [one,Nat.cast_one,Real.log_div one_ne_zero M,Real.log_one] at h₁
  rw [Real.log_div A M] at upper
  rw [Real.log_div B M] at h₂
  constructor
  · linarith
  · rw [Real.log_div B A,← sub_le_iff_le_add',le_div_iff₀ rp]
    linarith

theorem factor {a b : ℕ} {ρ C K n m : ℝ}
    (ap : 0 < a) (bp : 0 < b) (rp : 0 < ρ) (np : 0 < n) (nm : n ≤ m)
    (c₁ : n ≤ ρ * (Real.log a + C))
    (c₂ : Real.log ((b : ℝ)/a) ≤ C + (m-n)/ρ)
    (small : (m-n) * (Real.log a + C) ≤ K * n) :
    (b : ℝ) ≤ Real.exp (C + K) * a := by
  have h : (m-n)/ρ ≤ K := by
    rw [div_le_iff₀ rp, ← mul_le_mul_iff_left₀ np]
    have u := mul_le_mul_of_nonneg_left c₁ (sub_nonneg.mpr nm)
    have v := mul_le_mul_of_nonneg_left small rp.le
    linarith
  apply (div_le_iff₀ (show 0 < (a : ℝ) by positivity)).mp
  rw [← Real.log_le_iff_le_exp (by positivity)]
  exact c₂.trans (add_le_add_right h _)

theorem room {P n r a : ℕ} {X : ℝ}
    (pp : 0 < P) (np : 0 < n) (ap : 0 < a)
    (prod : 16 * Real.log P ≤ 5*X)
    (count : 16 * r * Real.log n ≤ 9*X)
    (landau : 7*X ≤ 8 * Real.log a) : P * n^r ≤ a := by
  have : ((P * n^r : ℕ) : ℝ) ≤ a := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Nat.cast_mul,Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity),Real.log_pow]
    linarith
  exact_mod_cast this

theorem small_step {X L n m S : ℝ}
    (xp : 0 < X) (lp : 0 < L) (eq : X^2 = m*L)
    (half : m ≤ 2*n) (nm : n ≤ m)
    (step : (m-n)*L ≤ 2*X) (size : S ≤ 2*X) :
    (m-n)*S ≤ 8*n := by
  apply (mul_le_mul_iff_left₀ lp).mp
  have h := mul_le_mul_of_nonneg_left size (sub_nonneg.mpr nm)
  have h' := mul_le_mul_of_nonneg_left h lp.le
  have u := mul_le_mul_of_nonneg_left step xp.le
  have v := mul_le_mul_of_nonneg_left half lp.le
  linarith

theorem ratio {a b y H : ℕ} {C : ℝ}
    (bp : 0 < b)
    (comp : (b : ℝ) ≤ Real.exp C * a)
    (gain : a*y < H) :
    Real.exp (-C) * y < (H : ℝ)/b := by
  rw [lt_div_iff₀ (by positivity), Real.exp_neg]
  have h := mul_le_mul_of_nonneg_left comp
    (show 0 ≤ (Real.exp C)⁻¹ * y by positivity)
  refine h.trans_lt ?_
  rw [show (Real.exp C)⁻¹ * y * (Real.exp C * a) = (a : ℝ) * y by
    rw [mul_mul_mul_comm,inv_mul_cancel₀ (Real.exp_pos C).ne',one_mul,mul_comm]]
  exact_mod_cast gain

end Benefit
