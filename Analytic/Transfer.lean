module
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Transfer
open Polynomial Filter Topology
open scoped PowerSeries


theorem contract {a b : ℕ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (lt : r < 1)
    (hb : Tendsto b atTop (𝓝 0))
    (e : ∀ᶠ n in atTop, ‖a (n+1)-z‖ ≤ r*‖a n-z‖ + ‖b n‖) :
    Tendsto a atTop (𝓝 z) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have t : Tendsto (fun n => ‖b n‖) atTop (𝓝 0) := by simpa using hb.norm
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (e.and (t.eventually (gt_mem_nhds (show 0 < (1-r)*(ε/2) by
      exact mul_pos (sub_pos.mpr lt) (by positivity)))))
  have bound (k : ℕ) : ‖a (N+k)-z‖ ≤ ε/2 + r^k*‖a N-z‖ := by
    induction k with
    | zero => simp;positivity
    | succ k ih =>
      obtain ⟨h,g⟩ := hN (N+k) (by omega)
      change ‖b (N+k)‖ < (1-r)*(ε/2) at g
      refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left ih hr) g.le).trans ?_)
      rw [pow_succ]
      exact le_of_eq (by ring)
  have q := (tendsto_pow_atTop_nhds_zero_of_lt_one hr lt).mul_const ‖a N-z‖
  rw [zero_mul] at q
  obtain ⟨K,hK⟩ := eventually_atTop.1 (q.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))
  refine ⟨N+K,fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hh := bound (n-N)
  rw [Nat.add_sub_of_le (by omega : N ≤ n)] at hh
  have h : r^(n-N)*‖a N-z‖ < ε/2 := hK (n-N) (by omega)
  exact hh.trans_lt (by linarith)

def Limit (A : ℂ⟦X⟧) (d : ℕ) (c : ℂ) :=
  Tendsto (fun n : ℕ => PowerSeries.coeff n A / (n:ℂ)^d) atTop (𝓝 c)

theorem linear {A : ℂ⟦X⟧} {d : ℕ} {c z : ℂ} (hz : 1 < ‖z‖)
    (t : Limit (A * ↑(X - C z : ℂ[X])) d c) : Limit A d (c/(1-z)) := by
  have nz : z ≠ 0 := by intro he; norm_num [he] at hz
  have n1 : 1-z ≠ 0 := sub_ne_zero.mpr (by intro he; simp [← he] at hz)
  let a := fun n : ℕ => PowerSeries.coeff n A / (n:ℂ)^d
  let q := fun n : ℕ => ((n:ℂ)/(n+1:ℂ))^d
  let w := c/(1-z)
  let B := A * ↑(X - C z : ℂ[X])
  let v := fun n : ℕ => PowerSeries.coeff (n+1) B / (n+1:ℂ)^d
  have tv : Tendsto v atTop (𝓝 c) := by
    unfold Limit at t
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      t.comp (tendsto_add_atTop_nat 1)
  have tq : Tendsto q atTop (𝓝 1) := by
    simpa [q] using (tendsto_natCast_div_add_atTop (1:ℂ)).pow d
  have Z : (1*w-c)/z-w = 0 := by unfold w;field_simp;ring
  have tb := ((tq.mul_const w |>.sub tv).div_const z).sub_const w
  rw [Z] at tb
  apply contract (r:=‖z‖⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hz) tb
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have cf : PowerSeries.coeff (n+1) B =
      PowerSeries.coeff n A - PowerSeries.coeff (n+1) A * z := by
    have h := PowerSeries.coeff_mul_X_pow A 1 n
    rw [pow_one] at h
    simp only [B,Polynomial.coe_sub,Polynomial.coe_X,Polynomial.coe_C,
      mul_sub,map_sub,h,PowerSeries.coeff_mul_C]
  have eq : a (n+1) - w = q n * (a n-w)/z + ((q n*w-v n)/z-w) := by
    have ns : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [a,q,v,Nat.cast_add,Nat.cast_one,cf,div_pow]
    field_simp
    ring
  have le : ‖q n‖ ≤ 1 := by
    simp only [q,norm_pow,norm_div,Complex.norm_natCast,
      show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by simpa using Complex.norm_natCast (n+1)]
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  change ‖a (n+1)-w‖ ≤ ‖z‖⁻¹ * ‖a n-w‖ + ‖(q n*w-v n)/z-w‖
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_div,norm_mul,div_eq_mul_inv,mul_comm _ ‖z‖⁻¹]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) le) (by positivity)

def Stable (Q : ℂ[X]) := ∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0

theorem divide (Q : ℂ[X]) (hQ : Stable Q) {A : ℂ⟦X⟧} {d : ℕ} {c : ℂ}
    (t : Limit (A * ↑Q) d c) : Limit A d (c/Q.eval 1) := by
  have h0 : Q ≠ 0 := by intro e; exact hQ 1 (by simp) (by simp [e])
  by_cases deg : Q.natDegree = 0
  · have eq := eq_C_of_natDegree_eq_zero deg
    have ne : Q.coeff 0 ≠ 0 := by intro h; exact h0 (eq.trans (by simp [h]))
    rw [eq,eval_C]
    rw [eq,coe_C] at t
    unfold Limit at *
    apply (t.div_const (Q.coeff 0)).congr'
    filter_upwards with n
    rw [PowerSeries.coeff_mul_C,div_right_comm,mul_div_cancel_right₀ _ ne]
  have deg' : Q.degree ≠ 0 := by
    intro e
    exact deg (by simp [natDegree,e])
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root Q deg'
  have hz' : 1 < ‖z‖ := lt_of_not_ge (fun le => hQ z le hz)
  obtain ⟨R,e⟩ := dvd_iff_isRoot.mpr hz
  have nr : R ≠ 0 := by intro h;exact h0 (by rw [e,h,mul_zero])
  have sd : R.natDegree < Q.natDegree := by
    rw [e,natDegree_mul (X_sub_C_ne_zero z) nr,natDegree_X_sub_C];omega
  have sr : Stable R := by
    intro y hy ey
    exact hQ y hy (by rw [e,eval_mul,ey,mul_zero])
  rw [e,coe_mul,← mul_assoc] at t
  have res := linear hz' (divide R sr t)
  rw [e,eval_mul,eval_sub,eval_X,eval_C,mul_comm,div_mul_eq_div_div]
  exact res
termination_by Q.natDegree


theorem polynomial (P : ℂ[X]) (d : ℕ) (le : P.natDegree ≤ d) :
    Tendsto (fun n : ℕ => P.eval (n:ℂ)/(n:ℂ)^d) atTop (𝓝 (P.coeff d)) := by
  have e (n : ℕ) : P.eval (n:ℂ)/(n:ℂ)^d =
      (∑ i ∈ Finset.range d, P.coeff i * (n:ℂ)^i / (n:ℂ)^d) +
      P.coeff d * (n:ℂ)^d / (n:ℂ)^d := by
    rw [← Finset.sum_div,← add_div,← Finset.sum_range_succ,eval_eq_sum_range' (by omega : P.natDegree < d+1)]
  have t0 : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp tendsto_natCast_atTop_cobounded
  have ti (i : ℕ) (hi : i ∈ Finset.range d) :
      Tendsto (fun n : ℕ => P.coeff i * (n:ℂ)^i / (n:ℂ)^d) atTop (𝓝 0) := by
    have lt := Finset.mem_range.mp hi
    have t := (t0.pow (d-i)).const_mul (P.coeff i)
    rw [zero_pow (show d-i ≠ 0 by omega),mul_zero] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [inv_pow,pow_sub₀ _ n0 lt.le]
    field_simp
  have t := tendsto_finsetSum (Finset.range d) ti
  rw [Finset.sum_const_zero] at t
  have r := t.add_const (P.coeff d)
  rw [zero_add] at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [e,mul_div_cancel_right₀ _ (pow_ne_zero _ n0)]

theorem eventual {K : Type*} [Field K] [CharZero K] {A : K⟦X⟧} {P : K[X]} {h : ℕ}
    (e : A * (1-PowerSeries.X : K⟦X⟧)^h = (P : K⟦X⟧)) {n : ℕ} (hn : P.natDegree < n) :
    PowerSeries.coeff n A = (P.hilbertPoly h).eval (n:K) := by
  rw [← coeff_mul_invOneSubPow_eq_hilbertPoly_eval h hn,← e,
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,mul_assoc,Units.inv_val,mul_one]

theorem top_coeff {K : Type*} [Field K] [CharZero K] (P : K[X]) (d : ℕ) :
    (P.hilbertPoly (d+1)).coeff d = P.eval 1 / (d.factorial : K) := by
  rw [hilbertPoly_succ,finsetSum_coeff,eval_eq_sum,sum_def]
  simp only [AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,coeff_preHilbertPoly_self,
    ← Finset.sum_mul,one_pow,mul_one,div_eq_mul_inv]

theorem degree_bound {K : Type*} [Field K] [CharZero K] (P : K[X]) (d : ℕ) :
    (P.hilbertPoly (d+1)).natDegree ≤ d := by
  rw [hilbertPoly_succ]
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply le_trans (natDegree_smul_le _ _)
  rw [natDegree_preHilbertPoly]

theorem precise {K : Type*} [Field K] [CharZero K] {P : K[X]} (hp : P.eval 1 ≠ 0) (d : ℕ) :
    (P.hilbertPoly (d+1)).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (degree_bound _ _)
  rw [top_coeff]
  exact div_ne_zero hp (by exact_mod_cast d.factorial_ne_zero)

theorem asymptotic {A : ℂ⟦X⟧} {P Q : ℂ[X]} {d : ℕ} (hq : Stable Q)
    (e : A * (Q : ℂ⟦X⟧) * (1-PowerSeries.X : ℂ⟦X⟧)^(d+1) = (P : ℂ⟦X⟧)) :
    Limit A d (P.eval 1 / Q.eval 1 / (d.factorial : ℂ)) := by
  rw [div_right_comm]
  apply divide Q hq
  unfold Limit
  rw [← top_coeff]
  apply (polynomial _ _ (degree_bound P d)).congr'
  filter_upwards [eventually_gt_atTop P.natDegree] with n hn
  rw [eventual e hn]
end Transfer
