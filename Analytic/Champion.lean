module
public import CutOrder
@[expose] public section
noncomputable section
namespace Champion
open Finset Real OrderCost Landau Filter Topology

def score (r : ℝ) (j : ℕ) := r*log j - cost j

def good (t : ℕ) := (Icc 1 (g t)).filter (fun i => cost i ≤ t)

def Cross (t k : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ (∀ i ∈ good t, score r i ≤ score r k) ∧
    ∃ i ∈ good t, score r i = score r k

def Best (r : ℝ) (a : ℕ) : Prop := 0 < a ∧ ∀ j : ℕ, 0 < j → score r j ≤ score r a

theorem one (t : ℕ) : 1 ∈ good t := mem_filter.mpr
  ⟨mem_Icc.mpr ⟨le_rfl,g_pos t⟩,by rw [cost_one]; omega⟩

theorem mem {t i : ℕ} : i ∈ good t ↔ 0 < i ∧ cost i ≤ t := by
  rw [good,mem_filter,mem_Icc]
  exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,le_g_of_cost p.1.ne' p.2⟩,p.2⟩⟩

theorem over {t k : ℕ} (hk : g t < k) : t < cost k := by
  have kp := (g_pos t).trans hk
  exact lt_of_not_ge fun h => hk.not_ge (le_g_of_cost kp.ne' h)

theorem crossing {t k : ℕ} (hk : g t < k) : ∃ r, Cross t k r := by
  let f (i : ℕ) := ((cost k:ℝ) - cost i)/(log k - log i)
  have h (i) (hi : i ∈ good t) : 0 < log k - log i := by
    obtain ⟨p,b⟩ := mem.mp hi
    exact sub_pos.mpr (log_lt_log (by exact_mod_cast p)
      (by exact_mod_cast (le_g_of_cost p.ne' b).trans_lt hk))
  obtain ⟨i,hi,hm⟩ := exists_max_image (good t) f ⟨1,one t⟩
  have he : f i * (log k - log i) = (cost k:ℝ) - cost i :=
    div_mul_cancel₀ _ (h _ hi).ne'
  refine ⟨f i,div_pos (sub_pos.mpr ?_) (h _ hi),?_,i,hi,?_⟩
  · exact_mod_cast (mem.mp hi).2.trans_lt (over hk)
  · intro j hj
    have m := (div_le_iff₀ (h j hj)).mp (hm j hj)
    unfold score
    linarith
  · unfold score
    linarith

theorem small : Tendsto (fun n : ℕ => log (g n)/n) atTop (𝓝 0) := by
  have h := (show Tendsto _ _ _ from (show Tendsto (fun n => log (g n)/Iterated.X n)
    atTop (𝓝 1) from CutOrder.law)).mul Inputs.small
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [Iterated.size] with m hm
  have hp : 0 < Iterated.X m := by linarith [hm.1]
  field_simp

theorem cutoff (r : ℝ) : ∃ B : ℕ, ∀ n : ℕ, B ≤ n → r*log (g n) < n := by
  have h := small.const_mul r
  rw [mul_zero] at h
  apply eventually_atTop.mp
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n hn hp
  rw [← mul_div_assoc,div_lt_iff₀ (show (0:ℝ)<n by exact_mod_cast hp),one_mul] at hn
  exact hn

theorem capped {t k B : ℕ} {r c : ℝ} (hk : g t < k) (e : Cross t k r) (u : r ≤ c)
    (h : ∀ n : ℕ, B ≤ n → c*log (g n) < n) : cost k < B := by
  have p := (g_pos t).trans hk
  by_contra! big
  have v := e.2.1 1 (one t)
  simp only [score, Nat.cast_one, log_one, cost_one, Nat.cast_zero,mul_zero,sub_zero] at v
  have z := log_le_log (by exact_mod_cast p : 0 < (k:ℝ))
    (show (k:ℝ) ≤ g (cost k) by exact_mod_cast le_g_of_cost p.ne' le_rfl)
  have m := mul_le_mul_of_nonneg_left z e.1.le
  have l := mul_le_mul_of_nonneg_right u (log_nonneg
    (show (1:ℝ) ≤ g (cost k) by exact_mod_cast g_pos _))
  linarith [h _ big]

theorem least_cross (t : ℕ) : ∃ (k : ℕ) (r : ℝ), g t < k ∧ Cross t k r ∧
    ∀ (j : ℕ) (s : ℝ), g t < j → Cross t j s → r ≤ s := by
  classical
  have e (k : ℕ) : ∃ r, g t < k → Cross t k r := by
    by_cases hk : g t < k
    · obtain ⟨r,h⟩ := crossing hk
      exact ⟨r,fun _ => h⟩
    · exact ⟨0,fun z => (hk z).elim⟩
  choose f hf using e
  let k₀ := g t+1
  have hk : g t < k₀ := Nat.lt_succ_self _
  obtain ⟨B,hB⟩ := cutoff (f k₀)
  have finite {j : ℕ} {s : ℝ} (hj : g t < j) (h : Cross t j s) (u : s ≤ f k₀) :
      j ∈ Ioc (g t) (g B) :=
    mem_Ioc.mpr ⟨hj,le_g_of_cost ((g_pos _).trans hj).ne' (capped hj h u hB).le⟩
  have hw := finite hk (hf k₀ hk) le_rfl
  obtain ⟨k,hk',hm⟩ := exists_min_image _ f ⟨k₀,hw⟩
  have gt := (mem_Ioc.mp hk').1
  refine ⟨k, f k, gt, hf k gt, ?_⟩
  intro j s hj hs
  by_cases h : s ≤ f k₀
  · refine (hm j (finite hj hs h)).trans ?_
    obtain ⟨i,hi,eq⟩ := (hf j hj).2.2
    have w := hs.2.1 i hi
    have z : log i < log j := by
      have ip := (mem.mp hi).1
      exact log_lt_log (by exact_mod_cast ip) (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hi).1).2.trans_lt hj)
    unfold score at eq w
    by_contra! bad
    nlinarith
  · exact (hm k₀ hw).trans (not_le.mp h).le

theorem pair (t : ℕ) :
    ∃ (k a : ℕ) (r : ℝ), a < k ∧ 0 < r ∧ Best r a ∧ Best r k ∧ cost a ≤ t ∧
      t < cost k ∧ ∀ j, a < j → score r a = score r j → t < cost j := by
  classical
  obtain ⟨k,r,hk,hc,least⟩ := least_cross t
  have pk := (g_pos t).trans hk
  have bk : Best r k := by
    refine ⟨pk, ?_⟩
    intro j pj
    by_cases b : g t < j
    · obtain ⟨s,hs⟩ := crossing b
      obtain ⟨i,hi,eq⟩ := hs.2.2
      refine le_trans ?_ (hc.2.1 i hi)
      have z := least j s b hs
      have w := (mem_Icc.mp (mem_filter.mp hi).1).2.trans_lt b
      have v : log i < log j :=
        log_lt_log (by exact_mod_cast (mem.mp hi).1) (by exact_mod_cast w)
      unfold score at eq ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr v.le)]
    by_cases g1 : cost j ≤ t
    · exact hc.2.1 j (mem.mpr ⟨pj,g1⟩)
    refine le_trans ?_ (hc.2.1 (g t) (mem.mpr ⟨g_pos _,cost_g _⟩))
    exact sub_le_sub (mul_le_mul_of_nonneg_left (log_le_log
      (by exact_mod_cast pj) (by exact_mod_cast le_of_not_gt b)) hc.1.le)
      (by exact_mod_cast (cost_g t).trans (le_of_not_ge g1))
  let s := (good t).filter (fun j => score r j = score r k)
  have sn : s.Nonempty := by
    obtain ⟨i,p,q⟩ := hc.2.2
    exact ⟨i,mem_filter.mpr ⟨p,q⟩⟩
  obtain ⟨a,ha,hm⟩ := exists_max_image _ id sn
  obtain ⟨m,eq⟩ := mem_filter.mp ha
  obtain ⟨pa,c⟩ := mem.mp m
  refine ⟨k,a,r,(le_g_of_cost pa.ne' c).trans_lt hk,hc.1,⟨pa,?_⟩,bk,c,over hk,?_⟩
  · exact fun j hj => (bk.2 _ hj).trans_eq eq.symm
  · intro j ja e
    by_contra! h
    exact ja.not_ge (hm _ (mem_filter.mpr ⟨mem.mpr ⟨pa.trans ja,h⟩,e.symm.trans eq⟩))

end Champion
