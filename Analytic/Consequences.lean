module
public import Available
@[expose] public section
noncomputable section
namespace Consequences
open Real Landau OrderCost Primorial Gain Inputs Iterated Filter Topology Crossing

theorem estimates : Estimates := by
  exact ⟨prime_product Assembled.prime_number, prime_count Assembled.prime_number, Inputs.order CutOrder.law⟩

theorem combined :
    Tendsto (fun m => log ((P (x m)*(n m)^(r m):ℕ):ℝ) / X m) atTop (𝓝 (3/4)) := by
  have h := estimates.1.add (estimates.2.1.mul shifted_log)
  norm_num at h
  apply h.congr'
  filter_upwards [size, shifted.eventually_gt_atTop 0] with m b np
  have p : (0:ℝ) < P (x m) := by exact_mod_cast Gain.positive _
  have e : 0 < log m := by linarith [b.2.2.1]
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul p.ne' (by positivity),Real.log_pow]
  field_simp

theorem finite_gain : ∀ᶠ m in atTop,
    m = n m + 2*r m ∧ P (x m)*(n m)^(r m) ≤ g (n m) ∧
    g (n m)*Y (x m) < Delay.H m := by
  filter_upwards [basic estimates] with m h
  obtain ⟨np,e,_,_,gain⟩ := h
  refine ⟨e,gain,?_⟩
  have u := Primorial.gain np gain
  change g (n m)*Y (x m) < Delay.H (n m + 2*r m) at u
  rwa [← e] at u

theorem rho_size {t : ℕ} {ρ : ℝ} (p : 0 < (t:ℝ)) (q : 0 < log t) (rp : 0 < ρ)
    (u : (t:ℝ) ≤ ρ * (log (g t)+33)) (v : log (g t)+33 ≤ 2 * X t) :
    √((t:ℝ)/log t) ≤ 2*ρ := by
  have w := u.trans (mul_le_mul_of_nonneg_left v rp.le)
  have e : X t ^ 2 = t*log t := Real.sq_sqrt (by positivity)
  have xp : 0 < X t := by unfold X; positivity
  have idn : √((t:ℝ)/log t) = t / X t := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [div_pow,e]
    field_simp
  rw [idn,div_le_iff₀ xp]
  linarith

theorem comparisons (h : ∀ᶠ n in atTop, Bound n) :
    ∀ᶠ m in atTop, ∃ a : ℕ, ∃ ρ : ℝ, 0 < a ∧ 0 < ρ ∧
      (∀ j : ℕ, 0 < j → 0 ≤ Benefit.D ell a ρ j) ∧
      Benefit.D ell a ρ (g (n m)) + n m - ell (g (n m)) ≤ 33*ρ ∧
      (n m:ℝ) ≤ ρ * (log (g (n m)) + 33) ∧
      log ((g m:ℝ)/g (n m)) ≤ 33+((m:ℝ) - n m)/ρ ∧
      √((n m:ℝ)/log (n m)) ≤ 2*ρ ∧ (m:ℝ) - n m ≤ 8*ρ ∧
      (g m:ℝ) ≤ exp 41 * g (n m) := by
  have law : Tendsto (fun m => log (g m)/X m) atTop (𝓝 1) := CutOrder.law
  have ub : ∀ᶠ t : ℕ in atTop, log (g t)+33 ≤ 2 * X t := by
    filter_upwards [large.eventually_ge_atTop 66,
      law.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<3/2))] with t p q
    linarith [(div_lt_iff₀ (show 0 < X t by linarith)).mp q]
  filter_upwards [basic estimates,size,shifted.eventually h,large.eventually_ge_atTop 66,
      estimates.2.2.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<3/2)),shifted.eventually ub,
      shifted.eventually size] with m g0 info cond bc hlog small_bound nsize
  obtain ⟨np,e,b,step,_⟩ := g0
  obtain ⟨a,ρ,p,rp,_,_,bnd,up⟩ := cond
  have mm : (n m:ℝ) ≤ m := by exact_mod_cast (by omega : n m ≤ m)
  have pn : 0 < (n m:ℝ) := by positivity
  have px : 0 < X m := by linarith [info.1]
  have v := Benefit.compare p (g_pos _) (g_pos _) rp (by simp [ell,cost_one])
    (show ell (g m) ≤ m by unfold ell; exact_mod_cast cost_g m) bnd up
  have bound : log (g (n m)) + 33 ≤ 2 * X m := by linarith [(div_lt_iff₀ px).mp hlog]
  have small := Benefit.small_step px (show 0 < log m by linarith [info.2.2.1])
    (Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ)*log m)) (by exact_mod_cast b) mm step bound
  have comp := Benefit.factor (g_pos _) (g_pos _) rp pn mm v.1 v.2 small
  have d : (m:ℝ)-n m ≤ 8*ρ := by
    apply (mul_le_mul_iff_left₀ pn).mp
    nlinarith [mul_le_mul_of_nonneg_left v.1 (sub_nonneg.mpr mm),
      mul_le_mul_of_nonneg_left small rp.le]
  norm_num at comp
  exact ⟨a,ρ,p,rp,bnd,up,v.1,v.2,rho_size pn (by linarith [nsize.2.2.1]) rp v.1 small_bound,d,comp⟩

end Consequences
