module
public import Assembled
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
@[expose] public section
noncomputable section
namespace PrimeMass
open Finset Real Filter Topology Chebyshev

def mass (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, (p:ℝ)
def weighted (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, (p:ℝ) * log p

theorem partial_sum (n : ℕ) :
    weighted n = n * theta n - ∑ i ∈ range n, theta i := by
  have ht (i : ℕ) (hi : i ∈ range n) :
      theta i = ∑ p ∈ n.primesLE, if p ≤ i then log p else 0 := by
    rw [theta_eq_sum_primesLE_log,← sum_filter]
    congr 1
    ext p
    simp only [mem_filter,Nat.mem_primesLE]
    have := mem_range.mp hi
    grind
  rw [sum_congr rfl ht, sum_comm, theta_eq_sum_primesLE_log, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h := (Nat.mem_primesLE.mp hp).1
  have e : (range n).filter (fun i => p ≤ i) = Ico p n := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico,and_comm]
  rw [← sum_filter,e,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub h]
  ring

theorem error_limit :
    Tendsto (fun n : ℕ => ((∑ i ∈ range n, theta i) - ∑ i ∈ range n, (i:ℝ)) / (n:ℝ)^2)
      atTop (𝓝 0) := by
  let f := fun i : ℕ => |theta i / (i:ℝ) - 1|
  have h : Tendsto f atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (Assembled.theta.sub_const 1).abs
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simp only [Function.comp_def]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ h.cesaro
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)^2),div_le_iff₀ (by positivity),
    show (n:ℝ)⁻¹ * (∑ i ∈ range n, f i) * (n:ℝ)^2 = n * ∑ i ∈ range n, f i by field_simp,
    ← sum_sub_distrib, mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i hi => ?_)
  by_cases hz : i = 0
  · rw [hz,Nat.cast_zero,theta_eq_zero_of_le_one (by norm_num),sub_zero,abs_zero]
    exact mul_nonneg hn'.le (abs_nonneg _)
  have hi' : (0:ℝ) < i := by positivity
  have hle : (i:ℝ) ≤ n := by exact_mod_cast (mem_range.mp hi).le
  apply le_trans _ (mul_le_mul_of_nonneg_right hle (show 0 ≤ f i from abs_nonneg _))
  unfold f
  rw [div_sub_one (by positivity),abs_div,abs_of_pos hi']
  exact le_of_eq (by field_simp)
theorem triangle (n : ℕ) :
    (∑ i ∈ range n, (i:ℝ)) * 2 = n * ((n:ℝ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_mul,ih,Nat.cast_succ]
    ring

theorem weighted_limit : Tendsto (fun n : ℕ => weighted n/(n:ℝ)^2) atTop (𝓝 (1/2)) := by
  have inv := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have lim := Assembled.theta.sub (error_limit.add ((inv.const_sub 1).div_const 2))
  norm_num at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [partial_sum,show ∑ i ∈ range n, (i:ℝ) = n * ((n:ℝ)-1)/2 by linarith [triangle n]]
  field_simp
  ring

theorem estimate {n : ℕ} (hn : 0 < n) :
    weighted n ≤ mass n * log n ∧
    mass n * log n ≤ weighted n + n.primeCounting * (n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold weighted mass
  rw [sum_mul]
  constructor
  · refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨a,b⟩ := Nat.mem_primesLE.mp hp
    exact log_le_log (by exact_mod_cast b.pos) (by exact_mod_cast a)
  · rw [← Nat.primesLE_card_eq_primeCounting,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hp' : (0:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    have h := log_le_sub_one_of_pos (div_pos hn' hp')
    rw [log_div hn'.ne' hp'.ne'] at h
    have e := mul_le_mul_of_nonneg_left h hp'.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp'.ne'] at e
    linarith
theorem count_small : Tendsto (fun n : ℕ => (n.primeCounting:ℝ)/n) atTop (𝓝 0) := by
  have h := Assembled.count.mul (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have pos : (1:ℝ) < n := by exact_mod_cast hn
  have p := log_pos pos
  change (n.primeCounting:ℝ) * log n / n * (log n)⁻¹ = _
  field_simp

theorem limit : Tendsto (fun n : ℕ => mass n * log n / (n:ℝ)^2) atTop (𝓝 (1/2)) := by
  have h := weighted_limit.add count_small
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' weighted_limit h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (estimate hn).1 (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    apply le_trans (div_le_div_of_nonneg_right (estimate hn).2 (sq_nonneg _))
    exact le_of_eq (by field_simp)
end PrimeMass
