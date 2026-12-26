module
public import Crossing
public import ShortPrimes
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
noncomputable section
namespace Threshold
open Real ShortPrimes Exchange Filter Topology

theorem logs : ∀ᶠ r : ℝ in atTop, 100 ≤ r ∧ 100 ≤ log r ∧ log (log r) + 1 ≤ log r/20 := by
  have h : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h' := (h.comp tendsto_log_atTop).add tendsto_log_atTop.inv_tendsto_atTop
  rw [add_zero] at h'
  filter_upwards [eventually_ge_atTop 100,tendsto_log_atTop.eventually_ge_atTop 100,
    h'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/20))] with r a b c
  refine ⟨a,b,?_⟩
  change log (log r)/log r + (log r)⁻¹ < 1/20 at c
  rw [← one_div,← add_div,div_lt_iff₀ (by linarith : 0 < log r)] at c
  linarith

theorem upper_root {r : ℝ} (a : 100 ≤ r) (b : 100 ≤ log r)
    (c : log (log r) + 1 ≤ log r/20) :
    ∃ u : ℝ, r*log r ≤ u ∧ u ≤ 11*(r*log r)/10 ∧ u = r*log u := by
  have rp : 0 < r := by linarith
  have lp : 0 < log r := by linarith
  let H := r*log r
  have hp : 0 < H := mul_pos rp lp
  let z := 11*H/10
  have ez : H ≤ z := by unfold z; linarith
  let f := fun x : ℝ => x - r*log x
  have cont : ContinuousOn f (Set.Icc H z) :=
    continuousOn_id.sub (continuousOn_const.mul (Real.continuousOn_log.mono
      fun x hx => (hp.trans_le hx.1).ne'))
  have l : f H ≤ 0 := sub_nonpos.mpr (mul_le_mul_of_nonneg_left
    (log_le_log rp (show r ≤ H by unfold H; nlinarith)) rp.le)
  have v : 0 ≤ f z := by
    have q : log z = log (11/10) + (log r + log (log r)) := by
      rw [show z = (11/10)*H by unfold z; ring,Real.log_mul (by norm_num) hp.ne']
      unfold H
      rw [Real.log_mul rp.ne' lp.ne']
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 11/10)
    have e : log z ≤ 11*log r/10 := by linarith
    unfold f
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left e rp.le).trans_eq (by unfold z H; ring))
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ez cont (show (0:ℝ) ∈ Set.Icc (f H) (f z) from ⟨l,v⟩)
  exact ⟨u,hu.1,hu.2,sub_eq_zero.mp he⟩

theorem lower_root {r : ℝ} (a : 100 ≤ r) (b : 100 ≤ log r)
    (c : log (log r) + 1 ≤ log r/20) :
    ∃ v : ℝ, 0 < v ∧ 9*(r*log r)/20 ≤ v^2 ∧ v^2 ≤ 11*(r*log r)/20 ∧
      v^2 - v = r*log v := by
  have rp : 0 < r := by linarith
  have lp : 0 < log r := by linarith
  let H := r*log r
  have hh : 10000 ≤ H := by unfold H; nlinarith
  have hp : 0 < H := by linarith
  let x := √(9*H/20)
  let y := √(11*H/20)
  have xp : 0 < x := by unfold x; positivity
  have yp : 0 < y := by unfold y; positivity
  have xx : x^2 = 9*H/20 := Real.sq_sqrt (by positivity)
  have yy : y^2 = 11*H/20 := Real.sq_sqrt (by positivity)
  have le : x ≤ y := by nlinarith
  let f := fun z : ℝ => z^2-z-r*log z
  have cont : ContinuousOn f (Set.Icc x y) :=
    ((continuousOn_id.pow 2).sub continuousOn_id).sub (continuousOn_const.mul
      (Real.continuousOn_log.mono fun z hz => (xp.trans_le hz.1).ne'))
  have l : f x ≤ 0 := by
    have q := log_le_log rp (show r ≤ x^2 by rw [xx]; unfold H; nlinarith)
    rw [log_pow,Nat.cast_ofNat] at q
    unfold f
    have w := mul_le_mul_of_nonneg_left q rp.le
    unfold H at xx hh
    nlinarith
  have v : 0 ≤ f y := by
    have q := log_le_log (sq_pos_of_pos yp) (show y^2 ≤ H by linarith)
    rw [log_pow,Nat.cast_ofNat,show H = r*log r by rfl,log_mul rp.ne' lp.ne'] at q
    have w : 40*y ≤ H := by nlinarith [show 10000*H ≤ H^2 by nlinarith]
    have k := mul_le_mul_of_nonneg_left (show 40*log y ≤ 21*log r by linarith) rp.le
    unfold f
    unfold H at w yy
    linarith
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc le cont (show (0:ℝ) ∈ Set.Icc (f x) (f y) from ⟨l,v⟩)
  have m := hu.1
  have n := hu.2
  exact ⟨u,xp.trans_le m,by change 9*H/20 ≤ u^2; nlinarith,
    by change u^2 ≤ 11*H/20; nlinarith,sub_eq_zero.mp he⟩

end Threshold
