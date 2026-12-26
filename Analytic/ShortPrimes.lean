module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace ShortPrimes
open Finset Chebyshev Filter Real Topology

def ErrorBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    |Chebyshev.psi x - x| ≤ C * x / Real.log x ^ (45 : ℕ)

def gap (x : ℝ) := x/(log x)^4

def Supply : Prop := ∀ᶠ x : ℝ in atTop, ∃ s t : Finset ℕ,
  200 * log x ≤ s.card ∧ 200 * log x ≤ t.card ∧
  (∀ p ∈ s, Nat.Prime p ∧ x < p ∧ (p:ℝ) ≤ x + gap x) ∧
  (∀ p ∈ t, Nat.Prime p ∧ x - 2 * gap x < p ∧ (p:ℝ) < x)

theorem slow (k : ℝ) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, k * log x ^ n ≤ √x := by
  have h := (isLittleO_log_rpow_rpow_atTop (n:ℝ)
    (show (0:ℝ)<1/2 by norm_num)).tendsto_div_nhds_zero.const_mul k
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with x e p
  simp only [Real.rpow_natCast,← Real.sqrt_eq_rpow] at e
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity),one_mul] at e
  exact e.le

theorem theta_estimate (h : ErrorBound) :
    ∀ᶠ x : ℝ in atTop, |theta x - x| ≤ x/log x ^ 6 := by
  obtain ⟨C,hC,est⟩ := h
  filter_upwards [slow 4 7, eventually_ge_atTop 3,
    tendsto_log_atTop.eventually_ge_atTop (max 1 (2*C))] with x e hx p
  obtain ⟨l,g⟩ := max_le_iff.mp p
  have px : 0 < x := by linarith
  have pl : 0 < log x := by linarith
  have u : |psi x - x| ≤ x/log x ^ 6 / 2 := by
    apply le_trans (est x hx)
    have a : 2*C ≤ log x ^ 39 := g.trans (le_self_pow₀ l (by decide))
    rw [show (45:ℕ) = 6 + 39 by decide,pow_add]
    field_simp
    linarith
  have v : |psi x - theta x| ≤ x/log x ^ 6 / 2 := by
    apply le_trans (abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x))
    have w := mul_le_mul_of_nonneg_left e (sqrt_nonneg x)
    rw [← sq, Real.sq_sqrt px.le] at w
    field_simp
    linarith
  rw [abs_le] at u v ⊢
  constructor <;> linarith

theorem uniform (h : ErrorBound) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x/2 ≤ y → y ≤ 2*x →
      |theta y-y| ≤ gap x/4 := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (theta_estimate h)
  filter_upwards [eventually_ge_atTop (max 4 (2*b)),
    tendsto_log_atTop.eventually_ge_atTop 32] with x hp l
  intro y a c
  obtain ⟨p,q⟩ := max_le_iff.mp hp
  have hy : 0 < y := by linarith
  have lp : 0 < log x := by linarith
  have lo : log x/2 ≤ log y := by
    have e := log_le_log (show 0 < x by linarith)
      (show x ≤ y^2 by nlinarith)
    rw [log_pow,Nat.cast_ofNat] at e
    linarith
  have ly : 0 < log y := by linarith
  refine (hb y (by linarith)).trans ?_
  have z : 8 * log x ^ 4 ≤ log y ^ 6 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) lo 6)
    nlinarith [mul_le_mul_of_nonneg_right (show 512 ≤ log x^2 by nlinarith)
      (by positivity : 0 ≤ log x^4)]
  unfold gap
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left z (show 0 ≤ x by linarith),
    mul_le_mul_of_nonneg_right c (show 0 ≤ log x^4 by positivity)]

theorem interval {x a b : ℝ} (hx : 4 ≤ x) (hl : 2 ≤ log x)
    (hz : 800 * log x ^ 6 ≤ x)
    (h : ∀ y : ℝ, x/2 ≤ y → y ≤ 2*x → |theta y-y| ≤ gap x/4)
    (pa : x/2 ≤ a) (pb : b ≤ 2*x) (len : b-a = gap x) :
    ∃ s : Finset ℕ, 200*log x ≤ s.card ∧ ∀ p ∈ s, Nat.Prime p ∧ a < p ∧ (p:ℝ) ≤ b := by
  have xp : 0 < x := by linarith
  have lp : 0 < log x := by linarith
  have gp : 0 < gap x := by unfold gap; positivity
  have ab : a < b := by linarith
  have ap : 0 < a := by linarith
  let s := Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊
  have hs (p) (m : p ∈ s) : Nat.Prime p ∧ a < p ∧ (p:ℝ) ≤ b := by
    obtain ⟨u,v⟩ := mem_sdiff.mp m
    obtain ⟨y,pp⟩ := Nat.mem_primesLE.mp u
    refine ⟨pp,lt_of_not_ge (fun e => v ?_), (Nat.le_floor_iff (by linarith : 0 ≤ b)).mp y⟩
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor e,pp⟩
  refine ⟨s,?_,hs⟩
  have w : ∑ p ∈ s, log p = theta b - theta a := by
    have f := Nat.primesLE_mono (Nat.floor_mono ab.le)
    rw [theta_eq_sum_primesLE,theta_eq_sum_primesLE]
    exact eq_sub_of_add_eq (sum_sdiff f)
  have z : theta b - theta a ≤ s.card * (2 * log x) := by
    rw [← w,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p m => ?_
    obtain ⟨_,pl,ph⟩ := hs p m
    have e : log p ≤ log (x^2) := log_le_log (by linarith) (by nlinarith)
    rwa [log_pow,Nat.cast_ofNat] at e
  have u := abs_le.mp (h b (by linarith) pb)
  have v := abs_le.mp (h a pa (by linarith))
  have g : 800 * (log x)^2 ≤ gap x := by
    rw [gap,le_div_iff₀ (by positivity)]
    linarith
  rw [← mul_le_mul_iff_left₀ (show 0 < 2 * log x by positivity)]
  linarith

theorem supply (h : ErrorBound) : Supply := by
  filter_upwards [uniform h, eventually_ge_atTop 4,
    tendsto_log_atTop.eventually_ge_atTop 2,slow 800 6] with x u hx hl hs
  have p : 0 < x := by linarith
  have gp : 0 < gap x := by unfold gap; positivity
  have gz : gap x ≤ x/4 := by
    rw [gap, div_le_iff₀ (by positivity)]
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 4
    nlinarith [mul_le_mul_of_nonneg_left q p.le]
  have hz : 800 * log x ^ 6 ≤ x := hs.trans (by nlinarith [Real.sq_sqrt p.le])
  obtain ⟨s,sc,sp⟩ := interval (a:=x) (b:=x+gap x) hx hl hz u
    (by linarith) (by linarith) (by ring)
  obtain ⟨t,tc,tp⟩ := interval (a:=x-2*gap x) (b:=x-gap x) hx hl hz u
    (by linarith) (by linarith) (by ring)
  refine ⟨s,t,sc,tc,sp,?_⟩
  intro i hi
  obtain ⟨pi,lo,up⟩ := tp i hi
  exact ⟨pi,lo,by linarith⟩

end ShortPrimes
