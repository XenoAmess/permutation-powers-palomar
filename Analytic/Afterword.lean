module
public import PrimeInputs
@[expose] public section
noncomputable section
namespace Afterword
open Real Iterated Filter Topology

theorem bounds : ∀ᶠ m in atTop, X m ≤ target m ∧ target m ≤ (m:ℝ)^2 := by
  have mt : Tendsto (fun m : ℕ => M m) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp Inputs.log_m)
  filter_upwards [size,logs,mt.eventually_ge_atTop 1] with m b l k
  obtain ⟨h1,h2,h3,h4,_⟩ := b
  have xp : 0 < X m := by linarith
  have mp : (0:ℝ) < m := by linarith
  have lp : 0 < L m := l.1.trans_le l.2.1
  have lg : 0 < log m := by linarith
  have lm : L m ≤ log m := by unfold L; linarith [log_le_sub_one_of_pos lg]
  have mm : M m ≤ L m := by unfold M; linarith [log_le_sub_one_of_pos lp]
  have xx : X m ≤ m := by
    have sq : X m ^ 2 = m*log m := Real.sq_sqrt (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h4 mp.le]
  unfold target
  rw [le_div_iff₀ lp,div_le_iff₀ lp,sq]
  constructor
  · exact (mul_le_mul_of_nonneg_left lm xp.le).trans
      (le_mul_of_one_le_right (by positivity) k)
  · exact mul_le_mul (mul_le_mul xx h4 lg.le mp.le) mm l.2.2.2.1.le (by positivity)

theorem unbounded : Tendsto target atTop atTop :=
  tendsto_atTop_mono' atTop (bounds.mono fun _ h => h.1) large

theorem logarithmic : Tendsto (fun m => log (target m) / X m) atTop (𝓝 0) := by
  have u := Inputs.small.const_mul 2
  rw [mul_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · filter_upwards [bounds,size] with m b s
    exact div_nonneg (log_nonneg (by linarith [b.1,s.1])) (by linarith [s.1])
  · filter_upwards [bounds,size] with m b s
    have xp : 0 < X m := by linarith [s.1]
    have mp : (0:ℝ) < m := by linarith [s.2.1]
    have sq : X m ^ 2 = m*log m := Real.sq_sqrt (by
      have : 0 < log m := by linarith [s.2.2.1]
      positivity)
    have t := Real.log_le_log (xp.trans_le b.1) b.2
    rw [Real.log_pow] at t
    norm_num at t
    refine (div_le_div_of_nonneg_right t xp.le).trans (le_of_eq ?_)
    field_simp
    nlinarith

end Afterword
