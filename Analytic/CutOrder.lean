module
public import OrderBounds
@[expose] public section
noncomputable section
namespace CutOrder
open Real Inputs Iterated Filter Topology PrimeMass OrderBounds Chebyshev

def cut (c : ℝ) (m : ℕ) := ⌊c*X m⌋₊

theorem grows {c : ℝ} (hc : 0 < c) : Tendsto (cut c) atTop atTop :=
  tendsto_nat_floor_atTop.comp (large.const_mul_atTop hc)

theorem positive {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m in atTop, 0 < (cut c m:ℝ) ∧ 0 < X m ∧ 0 < log m ∧ 0 < (m:ℝ) ∧
      0 < log (cut c m) := by
  filter_upwards [size, (grows hc).eventually_gt_atTop 1] with m h p
  have q : (1:ℝ) < cut c m := by exact_mod_cast p
  exact ⟨by linarith,by linarith [h.1],by linarith [h.2.2.1],
    by linarith [h.2.1],log_pos q⟩

theorem ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m => (cut c m:ℝ)/X m) atTop (𝓝 c) := by
  have h := (tendsto_const_nhds (x:=c)).sub large.inv_tendsto_atTop
  rw [sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [size] with m b
    have p : 0 < X m := by linarith [b.1]
    rw [Pi.inv_apply,sub_le_iff_le_add,← one_div,← add_div,le_div_iff₀ p]
    exact (Nat.lt_floor_add_one (c*X m)).le
  · filter_upwards [size] with m b
    have p : 0 < X m := by linarith [b.1]
    rw [div_le_iff₀ p]
    exact Nat.floor_le (by positivity)

theorem logratio_cut {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m => log (cut c m)/log m) atTop (𝓝 (1/2)) := by
  have h := logratio hc ((positive hc).mono fun m b => ⟨b.1,b.2.1⟩) (ratio hc)
  have q : Tendsto (fun m : ℕ => log (log m)/log m) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_m
  have v := h.add ((q.const_add 1).div_const 2)
  norm_num at v
  apply v.congr'
  filter_upwards [positive hc] with m b
  obtain ⟨_,_,p,z,_⟩ := b
  rw [X,Real.log_sqrt (by positivity),Real.log_mul z.ne' p.ne']
  field_simp
  ring

theorem main_cut {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m => theta (cut c m)/X m) atTop (𝓝 c) := by
  have h := (Assembled.theta.comp (grows hc)).mul (ratio hc)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [positive hc] with m b
  have v := b.1
  simp only [Function.comp_def]
  field_simp

theorem price {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m => mass (cut c m)/m) atTop (𝓝 (c^2)) := by
  have h := ((PrimeMass.limit.comp (grows hc)).mul ((ratio hc).pow 2)).div (logratio_cut hc)
    (by norm_num)
  rw [show (1:ℝ)/2 * c^2 / (1/2) = c^2 by ring] at h
  apply h.congr'
  filter_upwards [positive hc] with m b
  obtain ⟨p,r,q,t,v⟩ := b
  have eq : X m ^ 2 = m*log m := Real.sq_sqrt (by positivity)
  simp only [Function.comp_def,Pi.div_apply]
  field_simp
  rw [eq]
  ring

theorem below {b : ℝ} (hb : b < 1) :
    ∀ᶠ m in atTop, b < log (Landau.g m)/X m := by
  obtain ⟨c, hc, hc'⟩ := exists_between (max_lt hb (show (0:ℝ)<1 by norm_num))
  obtain ⟨bc, pc⟩ := max_lt_iff.mp hc
  have e : c^2 < 1 := by nlinarith
  filter_upwards [(price pc).eventually (gt_mem_nhds e),
    (main_cut pc).eventually (lt_mem_nhds bc),positive pc] with m p q r
  have h := (div_lt_iff₀ r.2.2.2.1).mp p
  rw [one_mul] at h
  exact q.trans_le (div_le_div_of_nonneg_right (lower h.le) r.2.1.le)
theorem small_error :
    Tendsto (fun m => (Nat.sqrt (cut 1 m):ℝ) * (2 * log m) / X m) atTop (𝓝 0) := by
  have h : Tendsto (fun m => log (cut 1 m) / √(cut 1 m:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (grows zero_lt_one))
  have u := (((h.mul (ratio zero_lt_one)).const_mul 2).div
    (logratio_cut zero_lt_one) (by norm_num))
  norm_num at u
  refine squeeze_zero' ?_ ?_ u
  · filter_upwards [positive zero_lt_one] with m p
    obtain ⟨_,a,b,_⟩ := p
    positivity
  filter_upwards [positive zero_lt_one] with m p
  obtain ⟨a,b,c,d,e⟩ := p
  have q : (Nat.sqrt (cut 1 m):ℝ) ≤ √(cut 1 m:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' (cut 1 m)
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ 2 * log m)) b.le)
  apply le_of_eq
  simp only [Pi.div_apply]
  field_simp
  rw [Real.sq_sqrt a.le]

theorem remainder :
    Tendsto (fun m => log (cut 1 m)/(cut 1 m:ℝ) * (m - mass (cut 1 m)) / X m)
      atTop (𝓝 0) := by
  have h := ((logratio_cut zero_lt_one).mul ((price zero_lt_one).const_sub 1)).div
    (ratio zero_lt_one) one_ne_zero
  norm_num at h
  apply h.congr'
  filter_upwards [positive zero_lt_one] with m p
  obtain ⟨a,b,c,d,e⟩ := p
  have eq : X m ^ 2 = m*log m := Real.sq_sqrt (by positivity)
  simp only [Pi.div_apply]
  field_simp
  rw [eq]
  ring

theorem above {b : ℝ} (hb : 1 < b) :
    ∀ᶠ m in atTop, log (Landau.g m)/X m < b := by
  have h := ((main_cut zero_lt_one).add remainder).add small_error
  rw [add_zero,add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hb),positive zero_lt_one,size,
    (log_m.comp (grows zero_lt_one)).eventually_ge_atTop 2] with m g p r l
  obtain ⟨a,x,c,d,_⟩ := p
  have le : cut 1 m ≤ m := by
    have eq : X m ^ 2 = m*log m := Real.sq_sqrt (by positivity)
    have z : X m ≤ m := by nlinarith [mul_le_mul_of_nonneg_left r.2.2.2.1 d.le]
    have t : (cut 1 m:ℝ) ≤ m := (Nat.floor_le (show 0 ≤ 1 * X m by positivity)).trans
      (by rwa [one_mul])
    exact_mod_cast t
  have u := div_le_div_of_nonneg_right (upper l (by exact_mod_cast a) le) x.le
  rw [add_div,add_div] at u
  exact u.trans_lt g

theorem law : OrderLaw := tendsto_order.2 ⟨fun _ h => below h,fun _ h => above h⟩

end CutOrder
