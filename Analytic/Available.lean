module
public import Threshold
@[expose] public section
noncomputable section
namespace Available
open Real ShortPrimes Exchange Threshold Filter

theorem width {L x : ℝ} (l : 100 ≤ L) (p : 0 < x) (h : L ≤ 2 * log x) :
    0 < gap x ∧ gap x ≤ x/100 ∧ 100*L^2 ≤ log x ^ 4 := by
  have lp : 0 < log x := by linarith
  have z : 100*L^2 ≤ log x ^ 4 := by
    have a : L^2 ≤ 4*log x^2 := by nlinarith
    have b : 400 ≤ log x^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg (log x))]
  refine ⟨by unfold gap; positivity,?_,z⟩
  rw [gap,div_le_iff₀ (by positivity)]
  have m : 100 ≤ log x^4 := by nlinarith
  nlinarith

theorem up {r u : ℝ} {p : ℕ} (a : 100 ≤ r) (b : 100 ≤ log r)
    (l : r*log r ≤ u) (m : u ≤ 11*(r*log r)/10) (e : u = r*log u)
    (pp : Nat.Prime p) (lo : u < p) (hi : (p:ℝ) ≤ u + gap u) : Up r p := by
  have rp : 0 < r := by linarith
  have lr : 0 < log r := by linarith
  have ur : r < u := by nlinarith
  have pu := rp.trans ur
  have pr := pu.trans lo
  have hlog := log_le_log rp ur.le
  obtain ⟨g,w,z⟩ := width b pu (by linarith)
  refine ⟨pp,?_,?_,by linarith,by linarith⟩
  · have q := log_le_sub_one_of_pos (div_pos pr pu)
    rw [log_div pr.ne' pu.ne'] at q
    have f := mul_le_mul_of_nonneg_right q pu.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ pu.ne'] at f
    have pos := log_lt_log pu lo
    nlinarith [mul_pos (sub_pos.mpr ur) (sub_pos.mpr pos)]
  · have t := mul_le_mul_of_nonneg_left (log_le_log pu lo.le) rp.le
    have k : gap u ≤ r/log r := by
      rw [gap,div_le_div_iff₀ (pow_pos (show 0 < log u by linarith) 4) lr]
      nlinarith [mul_le_mul_of_nonneg_right m lr.le,mul_le_mul_of_nonneg_left z rp.le,
        mul_pos rp (sq_pos_of_pos lr)]
    linarith

theorem down {r v : ℝ} {q : ℕ} (a : 100 ≤ r) (b : 100 ≤ log r)
    (p : 0 < v) (l : 9*(r*log r)/20 ≤ v^2) (m : v^2 ≤ 11*(r*log r)/20)
    (e : v^2 - v = r*log v)
    (qp : Nat.Prime q) (lo : v - 2 * gap v < q) (hi : (q:ℝ) < v) : Down r q := by
  have rp : 0 < r := by linarith
  have lr : 0 < log r := by linarith
  have qr : (0:ℝ) < q := by exact_mod_cast qp.pos
  have hv : r ≤ v^2 := by nlinarith
  have hl := log_le_log rp hv
  rw [log_pow,Nat.cast_ofNat] at hl
  have lv : 0 < log v := by linarith
  obtain ⟨g,w,z⟩ := width b p hl
  have x : 98*v < 100*(q:ℝ) := by linarith
  have sq : 4*(r*log r) ≤ 10*(q:ℝ)^2 := by
    have y := pow_le_pow_left₀ (show 0 ≤ 98*v by positivity) x.le 2
    nlinarith
  have sq' : 10*(q:ℝ)^2 ≤ 6*(r*log r) := by nlinarith
  have q3 : (3:ℝ) ≤ q := by nlinarith
  have pl := log_lt_log qr hi
  have right := mul_le_mul_of_nonneg_left pl.le rp.le
  refine ⟨qp,by exact_mod_cast q3,?_,?_,?_,sq,sq'⟩
  · have t := log_le_sub_one_of_pos (div_pos p qr)
    rw [log_div p.ne' qr.ne'] at t
    have j := mul_le_mul_of_nonneg_right t qr.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ qr.ne'] at j
    have small : r < (q:ℝ)^2 := by nlinarith
    have k : r*(log v - log q) < (q:ℝ)*(v-q) := by
      apply lt_of_mul_lt_mul_right _ qr.le
      nlinarith [mul_lt_mul_of_pos_right small (sub_pos.mpr hi),
        mul_le_mul_of_nonneg_left j rp.le]
    nlinarith [mul_pos (sub_pos.mpr hi) (show 0 < v-1 by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ (q:ℝ)-1 by linarith) (sq_nonneg (q:ℝ))]
  · have k : 4*v*gap v ≤ r/log r := by
      rw [gap,← mul_div_assoc,div_le_div_iff₀ (by positivity) lr]
      nlinarith [mul_le_mul_of_nonneg_right m lr.le,mul_le_mul_of_nonneg_left z rp.le,
        mul_pos rp (sq_pos_of_pos lr)]
    nlinarith [mul_lt_mul_of_pos_left (show v-(q:ℝ) < 2 * gap v by linarith) p,
      sq_nonneg (v-(q:ℝ))]

theorem stock (h : Supply) : Stock := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp h
  filter_upwards [logs,eventually_ge_atTop B,eventually_ge_atTop (B^2)] with r g R R'
  obtain ⟨a,b,c⟩ := g
  obtain ⟨u,l,m,e⟩ := upper_root a b c
  obtain ⟨v,p,i,j,f⟩ := lower_root a b c
  have ru : r ≤ u := by nlinarith
  have rv : r ≤ v^2 := by nlinarith
  have bv : B ≤ v := by nlinarith
  obtain ⟨s,_,sc,_,hs,_⟩ := hB u (R.trans ru)
  obtain ⟨_,t,_,tc,_,ht⟩ := hB v bv
  have lp := log_le_log (show 0 < r by linarith) ru
  have lq := log_le_log (show 0 < r by linarith) rv
  rw [log_pow,Nat.cast_ofNat] at lq
  refine ⟨s,t,by linarith,by linarith,?_,?_⟩
  · intro d hd
    obtain ⟨pp,lo,hi⟩ := hs d hd
    exact up a b l m e pp lo hi
  · intro d hd
    obtain ⟨pp,lo,hi⟩ := ht d hd
    exact down a b p i j f pp lo hi

theorem comparison (h : Supply) : Gain.Local := by
  exact Crossing.local_bound (stock h)

end Available
