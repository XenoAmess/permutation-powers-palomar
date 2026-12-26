module
public import Exchange
@[expose] public section
noncomputable section
namespace Crossing
open Finset OrderCost Champion Real Landau Increments Exchange

def Ready (r : ℝ) (x k : ℕ) : Prop := ∃ s t : Finset ℕ,
    k ≤ s.card ∧ 2*k ≤ t.card ∧
    (∀ p ∈ s, Up r p ∧ x.factorization p = 0) ∧
    (∀ q ∈ t, Down r q ∧ x.factorization q = 2)

theorem advance {r : ℝ} {x k : ℕ} (h : Ready r x (k+1)) :
    ∃ y : ℕ, 0 < y ∧ log x + 1/4 ≤ log y ∧ log y ≤ log x + 3 ∧
      score r x - score r y ≤ 3*(r/log r) ∧ Ready r y k := by
  obtain ⟨s,t,sc,tc,ps,qt⟩ := h
  obtain ⟨p,mp⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨q,mq⟩ := card_pos.mp (show 0 < t.card by omega)
  have hq := card_erase_of_mem mq
  obtain ⟨u,mu⟩ := card_pos.mp (show 0 < (t.erase q).card by omega)
  obtain ⟨eq,ut⟩ := mem_erase.mp mu
  obtain ⟨hp,xp⟩ := ps p mp
  obtain ⟨h1,xq⟩ := qt q mq
  obtain ⟨h2,xu⟩ := qt u ut
  obtain ⟨y,yp,lo,hi,c,keep⟩ := step hp h1 h2 eq.symm xp xq xu
  refine ⟨y,yp,lo,hi,c,s.erase p,(t.erase q).erase u,?_,?_,?_,?_⟩
  · rw [card_erase_of_mem mp]; omega
  · rw [card_erase_of_mem mu,hq]; omega
  · intro j hj
    obtain ⟨jp,js⟩ := mem_erase.mp hj
    obtain ⟨pj,xj⟩ := ps j js
    have jq : j ≠ q := fun h => by subst j; omega
    have ju : j ≠ u := fun h => by subst j; omega
    exact ⟨pj,(keep j jp jq ju).trans xj⟩
  · intro j hj
    obtain ⟨ju,jt⟩ := mem_erase.mp hj
    obtain ⟨jq,jt'⟩ := mem_erase.mp jt
    obtain ⟨pj,xj⟩ := qt j jt'
    have jp : j ≠ p := fun h => by subst j; omega
    exact ⟨pj,(keep j jp jq ju).trans xj⟩

theorem walk {r : ℝ} {a n : ℕ} (rp : 0 < r) (lr : 0 < log r) (ha : Best r a)
    {k x : ℕ} (hx : 0 < x) (c : cost x ≤ n) (h : Ready r x k)
    (far : (n:ℝ) + score r a < r*(log x + k/4)) :
    (n:ℝ) + score r x - r*log (g n) ≤ 3*r + k*(3*(r/log r)) := by
  induction k generalizing x with
  | zero =>
    have u := ha.2 x hx
    have v : (cost x:ℝ) ≤ n := by exact_mod_cast c
    rw [Nat.cast_zero,zero_div,add_zero] at far
    unfold score at u far
    linarith
  | succ k ih =>
    obtain ⟨y,yp,lo,hi,u,hy⟩ := advance h
    rw [Nat.cast_succ] at far ⊢
    by_cases yc : cost y ≤ n
    · have z : (n:ℝ) + score r a < r*(log y + k/4) := far.trans_le
        (mul_le_mul_of_nonneg_left (by linarith) rp.le)
      have b := ih yp yc hy z
      linarith
    · have z : (n:ℝ) < cost y := by exact_mod_cast (not_le.mp yc)
      have b := log_le_log (by exact_mod_cast hx : (0:ℝ)<x)
        (show (x:ℝ) ≤ g n by exact_mod_cast le_g_of_cost hx.ne' c)
      have w := mul_le_mul_of_nonneg_left (hi.trans (add_le_add_left b _)) rp.le
      have t : 0 ≤ (k:ℝ)*(3*(r/log r)) := by positivity
      unfold score at u ⊢
      linarith

def ell (a : ℕ) : ℝ := cost a

def Bound (t : ℕ) : Prop :=
  ∃ (a : ℕ) (r : ℝ), 0 < a ∧ 0 < r ∧ cost a ≤ t ∧ Best r a ∧
    (∀ j : ℕ, 0 < j → 0 ≤ Benefit.D ell a r j) ∧
    Benefit.D ell a r (g t) + t - ell (g t) ≤ 33*r

theorem exact_bound (supply : Stock) : ∀ᶠ n in Filter.atTop, Bound n := by
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp supply
  filter_upwards [center (max R (exp 1))] with n h
  obtain ⟨a,r,b,p,ha,c,tail⟩ := h
  obtain ⟨big,l⟩ := max_lt_iff.mp b
  have rp : 0 < r := by linarith
  have e := (Real.lt_log_iff_exp_lt rp).mpr l
  have lr : 0 < log r := by linarith
  obtain ⟨s,t,sc,tc,hs,ht⟩ := hR r big.le
  let k := ⌈8*log r⌉₊+1
  have size : 8*log r < (k:ℝ) ∧ (k:ℝ) ≤ 10*log r := by
    unfold k
    rw [Nat.cast_add,Nat.cast_one]
    constructor
    · linarith [Nat.le_ceil (8*log r)]
    · linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*log r)]
  have ready : Ready r a k := by
    refine ⟨s,t,?_,?_,fun i hi => ⟨hs i hi,up_exp ha (hs i hi)⟩,
      fun i hi => ⟨ht i hi,down_exp ha (ht i hi)⟩⟩
    · exact_mod_cast (show (k:ℝ) ≤ s.card by linarith)
    · exact_mod_cast (show 2*(k:ℝ) ≤ t.card by linarith)
  have far : (n:ℝ) + score r a < r*(log a + k/4) := by
    unfold score
    nlinarith [mul_lt_mul_of_pos_left size.1 rp]
  have bnd := walk rp lr ha ha.1 c ready far
  have val : 3*r + (k:ℝ)*(3*(r/log r)) ≤ 33*r := by
    have v := mul_le_mul_of_nonneg_right size.2 (by positivity : 0 ≤ 3*(r/log r))
    rw [show 10*log r*(3*(r/log r)) = 30*r by field_simp; ring] at v
    linarith
  refine ⟨a,r,ha.1,rp,c,ha,?_,?_⟩
  · intro j hj
    have top := ha.2 j hj
    unfold score at top
    unfold Benefit.D ell
    rw [log_div (by exact_mod_cast hj.ne') (by exact_mod_cast ha.1.ne')]
    linarith
  · unfold Benefit.D ell
    rw [log_div (by exact_mod_cast (g_pos n).ne') (by exact_mod_cast ha.1.ne')]
    unfold score at bnd
    linarith

theorem local_bound (supply : Stock) : Gain.Local := by
  refine ⟨33,(exact_bound supply).mono ?_⟩
  rintro n ⟨a,r,p,q,_,_,lo,up⟩
  refine ⟨ell,a,r,p,q,by simp [ell,cost_one],?_,lo,up⟩
  intro j
  unfold ell
  exact_mod_cast cost_g j

end Crossing
