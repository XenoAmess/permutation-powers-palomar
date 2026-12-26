module
public import Champion
@[expose] public section
noncomputable section
namespace Increments
open Finset OrderCost Champion Real Landau

def bump (p e : ℕ) := if e = 0 then p else p^e * (p-1)

theorem mono {p : ℕ} (hp : Nat.Prime p) : Monotone (bump p) := by
  have q := hp.two_le
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero =>
    simp only [bump,ite_true,zero_add,one_ne_zero,ite_false,pow_one]
    exact Nat.le_mul_of_pos_right _ (by omega)
  | succ i =>
    simp only [bump,Nat.succ_ne_zero,ite_false]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))

theorem fac {a p : ℕ} (ha : 0 < a) (hp : Nat.Prime p) :
    (a*p).factorization p = a.factorization p + 1 := by
  rw [Nat.factorization_mul ha.ne' hp.ne_zero,hp.factorization,add_apply,
    Finsupp.single_eq_same]

theorem other {a p q : ℕ} (ha : 0 < a) (hp : Nat.Prime p) (h : q ≠ p) :
    (a*p).factorization q = a.factorization q := by
  rw [Nat.factorization_mul ha.ne' hp.ne_zero,hp.factorization,add_apply,
    Finsupp.single_eq_of_ne h,add_zero]

theorem change_cost {a p : ℕ} (ha : 0 < a) (hp : Nat.Prime p) :
    cost (a*p) = cost a + bump p (a.factorization p) := by
  let s := insert p (a.primeFactors ∪ (a*p).primeFactors)
  have eg (q : ℕ) : part (a*p) q = part a q +
      (if q = p then bump p (a.factorization p) else 0) := by
    by_cases e : q = p
    · subst q
      rw [ite_eq_left rfl,part,fac ha hp,ite_eq_right (Nat.succ_ne_zero _),part,bump]
      by_cases h : a.factorization p = 0
      · simp [h]
      rw [ite_eq_right h,ite_eq_right h,pow_succ,Nat.mul_sub,Nat.mul_one]
      have u := Nat.le_mul_of_pos_right (p^a.factorization p) hp.pos
      omega
    · rw [ite_eq_right e,add_zero,part,part,other ha hp e]
  rw [cost_eq (a:=a*p) (s:=s) (by unfold s; grind),
    cost_eq (a:=a) (s:=s) (by unfold s; grind), sum_congr rfl (fun q _ => eg q),
    sum_add_distrib]
  simp [s]

theorem change_score {a p : ℕ} (ha : 0 < a) (hp : Nat.Prime p) (r : ℝ) :
    score r (a*p) = score r a + r*log p - bump p (a.factorization p) := by
  unfold score
  rw [change_cost ha hp, Nat.cast_add,Nat.cast_mul, log_mul (by positivity)
    (by exact_mod_cast hp.ne_zero)]
  ring

theorem occurs {a p : ℕ} (h : 0 < a.factorization p) :
    ∃ b : ℕ, 0 < b ∧ a = b*p := by
  have m : p ∈ a.primeFactors := Finsupp.mem_support_iff.mpr h.ne'
  obtain ⟨_,d,z⟩ := Nat.mem_primeFactors.mp m
  obtain ⟨b,hb⟩ := d
  rw [mul_comm] at hb
  exact ⟨b,Nat.pos_of_ne_zero fun e => z (by rw [hb,e,zero_mul]),hb⟩

theorem add_lower {r : ℝ} {a p : ℕ} (ha : Best r a) (hp : Nat.Prime p) :
    r*log p ≤ bump p (a.factorization p) := by
  have h := ha.2 _ (Nat.mul_pos ha.1 hp.pos)
  rw [change_score ha.1 hp] at h
  linarith

theorem sub_upper {r : ℝ} {k p : ℕ} (hk : Best r k) (hp : Nat.Prime p)
    (h : 0 < k.factorization p) :
    (bump p (k.factorization p-1):ℝ) ≤ r*log p := by
  obtain ⟨b,hb,e⟩ := occurs h
  subst k
  rw [fac hb hp, Nat.add_sub_cancel]
  have u := hk.2 b hb
  rw [change_score hb hp] at u
  linarith

theorem tied {r : ℝ} {a k : ℕ} (ha : Best r a) (hk : Best r k) (h : a < k) :
    ∃ p : ℕ, p.Prime ∧ (bump p (a.factorization p):ℝ) = r*log p ∧
      score r a = score r (a*p) := by
  have m : ¬ k.factorization ≤ a.factorization := by
    rw [Nat.factorization_le_iff_dvd hk.1.ne' ha.1.ne']
    exact fun hd => h.not_ge (Nat.le_of_dvd ha.1 hd)
  have e : ∃ p, a.factorization p < k.factorization p := by
    by_contra! g
    exact m g
  obtain ⟨p,hp⟩ := e
  have ep : 0 < k.factorization p := by omega
  have pp := Nat.prime_of_mem_primeFactors
    (show p ∈ k.primeFactors from Finsupp.mem_support_iff.mpr ep.ne')
  have eq : (bump p (a.factorization p):ℝ) = r*log p :=
    le_antisymm (le_trans (by exact_mod_cast mono pp (show a.factorization p ≤ k.factorization p-1 by omega))
      (sub_upper hk pp ep)) (add_lower ha pp)
  exact ⟨p,pp,eq,by rw [change_score ha.1 pp,eq,add_sub_cancel_right]⟩

theorem price_log {r : ℝ} {p : ℕ} (hr : 2 ≤ r) (pp : p.Prime)
    (h : (p:ℝ) ≤ r*log p) : log p ≤ 2 * log r := by
  have rp : 0 < r := by linarith
  have pr : (0:ℝ) < p := by exact_mod_cast pp.pos
  by_contra! bad
  have le : r^2 ≤ (p:ℝ) := by
    apply (log_le_log_iff (by positivity) pr).mp
    rw [Real.log_pow,Nat.cast_ofNat]
    exact bad.le
  have a := Real.log_le_sub_one_of_pos (div_pos rp (by norm_num : (0:ℝ)<2))
  rw [Real.log_div rp.ne' (by norm_num)] at a
  have a2 := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num)
  have z : 2 * log r < r := by linarith
  have b := Real.log_le_sub_one_of_pos (div_pos pr (sq_pos_of_pos rp))
  rw [Real.log_div pr.ne' (by positivity),Real.log_pow,Nat.cast_ofNat] at b
  have c := mul_le_mul_of_nonneg_left b (sq_nonneg r)
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ (by positivity : r^2 ≠ 0)] at c
  have k := mul_lt_mul_of_pos_left z (sq_pos_of_pos rp)
  have q := mul_le_mul_of_nonneg_left h rp.le
  nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ r-1 by linarith)]

theorem center (R : ℝ) : ∀ᶠ t : ℕ in Filter.atTop, ∃ (a : ℕ) (r : ℝ), R < r ∧ 2 < r ∧
    Best r a ∧ cost a ≤ t ∧ (t:ℝ) - cost a ≤ 2*r*log r := by
  obtain ⟨B,b⟩ := cutoff (max R 2)
  filter_upwards [Filter.eventually_ge_atTop B] with t h
  obtain ⟨k,a,r,ak,rp,ha,hk,c,d,maximal⟩ := pair t
  have large : max R 2 < r := by
    have u := b (cost k) (h.trans d.le)
    have v := hk.2 1 (by decide)
    simp only [score, Nat.cast_one, log_one, cost_one, Nat.cast_zero, mul_zero,sub_zero] at v
    have w := log_le_log (by exact_mod_cast hk.1 : (0:ℝ)<k)
      (show (k:ℝ) ≤ g (cost k) by exact_mod_cast le_g_of_cost hk.1.ne' le_rfl)
    by_contra! bad
    have m := mul_le_mul_of_nonneg_left w rp.le
    have l := mul_le_mul_of_nonneg_right bad (log_nonneg
      (show (1:ℝ) ≤ g (cost k) by exact_mod_cast g_pos _))
    linarith
  obtain ⟨u,v⟩ := max_lt_iff.mp large
  obtain ⟨p,pp,eq,e⟩ := tied ha hk ak
  have low : (p:ℝ) ≤ r*log p := by
    rw [← eq]
    exact_mod_cast (show p ≤ bump p (a.factorization p) from
      le_trans (by simp [bump] : p ≤ bump p 0) (mono pp (Nat.zero_le _)))
  have m := maximal (a*p) (by simpa using (Nat.mul_lt_mul_of_pos_left pp.one_lt ha.1)) e
  rw [change_cost ha.1 pp] at m
  have t' : (t:ℝ) < cost a + (bump p (a.factorization p):ℝ) := by exact_mod_cast m
  refine ⟨a,r,u,v,ha,c,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (price_log v.le pp low) rp.le]

end Increments
