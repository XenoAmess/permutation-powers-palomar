module
public import OrderCost
public import PrimeMass
@[expose] public section
noncomputable section
namespace OrderBounds
open Finset Landau OrderCost PrimeMass Chebyshev Real

theorem lower {n m : ℕ} (h : mass n ≤ m) : theta n ≤ log (g m) := by
  have e : (cost (primorial n):ℝ) = mass n := by
    unfold cost mass
    rw [Nat.cast_sum, primeFactors_primorial]
    refine sum_congr rfl fun p hp => ?_
    have hq : p ∈ (primorial n).primeFactors := by rwa [primeFactors_primorial]
    obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    rw [part_eq hq,Nat.factorization_eq_one_of_squarefree (squarefree_primorial n) pp hd,pow_one]
  have hc : cost (primorial n) ≤ m := by exact_mod_cast e.trans_le h
  rw [theta_eq_log_primorial,Nat.floor_natCast]
  exact log_le_log (by exact_mod_cast primorial_pos n)
    (by exact_mod_cast le_g_of_cost (primorial_pos n).ne' hc)

theorem decreasing {x y : ℝ} (hx : 0 < x) (h : 1 ≤ log x) (xy : x ≤ y) :
    log y * x ≤ log x * y := by
  have hy := hx.trans_le xy
  have p := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at p
  have q := mul_le_mul_of_nonneg_right p hx.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne'] at q
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr xy)]

theorem entry {a p n m : ℕ} (hn : 2 ≤ log n) (hpos : 0 < n) (hnm : n ≤ m)
    (hc : cost a ≤ m) (hp : p.Prime) :
    log (part a p) ≤ log n / n * (part a p : ℝ) +
      (if p ≤ n then log p - log n / n * (p:ℝ) else 0) +
      (if p*p ≤ n then 2 * log m else 0) := by
  have np : (0:ℝ) < n := by exact_mod_cast hpos
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have nm : (n:ℝ) ≤ m := by exact_mod_cast hnm
  have lm := log_le_log np nm
  have nz := div_nonneg (show 0 ≤ log n by linarith) np.le
  have lp := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.pos)
  by_cases small : p*p ≤ n
  · have pn : p ≤ n := (Nat.le_mul_of_pos_right _ hp.pos).trans small
    rw [ite_eq_left pn,ite_eq_left small]
    have v : log n / n * (p:ℝ) ≤ log n := by
      rw [div_mul_eq_mul_div,div_le_iff₀ np]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast pn) (by linarith)
    have u : log (part a p) ≤ log m := by
      by_cases pa : p ∈ a.primeFactors
      · have le : part a p ≤ cost a :=
          single_le_sum (f:=part a) (fun _ _ => Nat.zero_le _) pa
        exact log_le_log (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (part_ge pa))
          (by exact_mod_cast le.trans hc)
      · have e : a.factorization p = 0 := Finsupp.notMem_support_iff.mp pa
        rw [part,ite_eq_left e,Nat.cast_zero,log_zero]
        linarith
    linarith [mul_nonneg nz (Nat.cast_nonneg (α:=ℝ) (part a p))]
  rw [ite_eq_right small,add_zero]
  have big : (n:ℝ) ≤ (p:ℝ)^2 := by
    rw [sq]
    exact_mod_cast (not_le.mp small).le
  have lp' : 1 ≤ log p := by
    have h := log_le_log np big
    rw [log_pow,Nat.cast_ofNat] at h
    linarith
  have nonneg : 0 ≤ (if p ≤ n then log p - log n / n * (p:ℝ) else 0) := by
    split
    · rename_i pn
      rw [sub_nonneg, div_mul_eq_mul_div,div_le_iff₀ np]
      exact decreasing pp lp' (by exact_mod_cast pn)
    · exact le_rfl
  by_cases pa : p ∈ a.primeFactors
  · rw [part_eq pa]
    by_cases high : n ≤ p ^ a.factorization p
    · apply le_add_of_le_of_nonneg _ nonneg
      rw [div_mul_eq_mul_div,le_div_iff₀ np]
      exact decreasing np (by linarith) (by exact_mod_cast high)
    have pe : a.factorization p ≠ 0 := Finsupp.mem_support_iff.mp pa
    have one : a.factorization p = 1 := by
      by_contra he
      have z := Nat.pow_le_pow_right hp.pos (show 2 ≤ a.factorization p by omega)
      rw [sq] at z
      omega
    rw [one,pow_one] at high ⊢
    rw [ite_eq_left (by omega : p ≤ n)]
    linarith
  · have e : a.factorization p = 0 := Finsupp.notMem_support_iff.mp pa
    rw [part,ite_eq_left e,Nat.cast_zero,log_zero,mul_zero,zero_add]
    exact nonneg

theorem upper {n m : ℕ} (hn : 2 ≤ log n) (hpos : 0 < n) (hnm : n ≤ m) :
    log (g m) ≤ theta n + log n / n * (m - mass n) + (Nat.sqrt n:ℝ) * (2 * log m) := by
  let a := g m
  let s := a.primeFactors ∪ n.primesLE
  have allp : ∀ p ∈ s, Nat.Prime p := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact Nat.prime_of_mem_primeFactors h
    · exact (Nat.mem_primesLE.mp h).2
  have sub : a.primeFactors ⊆ s := subset_union_left
  have sumlog : log (g m) = ∑ p ∈ s, log (part a p) := by
    have zz : ∀ p ∈ a.primeFactors, (part a p:ℝ) ≠ 0 := by
      intro p hp
      exact_mod_cast (show part a p ≠ 0 by have := part_ge hp; omega)
    have e : (∑ p ∈ a.primeFactors, log (part a p)) = log (g m) := by
      rw [← Real.log_prod zz,← Nat.cast_prod,prod_part (g_pos m).ne']
    rw [← e]
    apply sum_subset sub
    intro p _ h
    have z : a.factorization p = 0 := Finsupp.notMem_support_iff.mp h
    rw [part,ite_eq_left z,Nat.cast_zero,log_zero]
  rw [sumlog]
  refine le_trans (sum_le_sum (fun p hp => entry hn hpos hnm (cost_g m) (allp p hp))) ?_
  have np : (0:ℝ) < n := by exact_mod_cast hpos
  have lm : (0:ℝ) ≤ log m := log_nonneg (by exact_mod_cast hpos.trans_le hnm)
  have fil : s.filter (fun p => p ≤ n) = n.primesLE := by
    ext p
    rw [mem_filter]
    exact ⟨fun h => Nat.mem_primesLE.mpr ⟨h.2,allp p h.1⟩,
      fun h => ⟨mem_union_right _ h,(Nat.mem_primesLE.mp h).1⟩⟩
  have cf : #(s.filter (fun p => p*p ≤ n)) ≤ Nat.sqrt n := by
    have u : s.filter (fun p => p*p ≤ n) ⊆ Icc 1 (Nat.sqrt n) := by
      intro p hp
      obtain ⟨hp,v⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(allp _ hp).pos,Nat.le_sqrt.mpr v⟩
    simpa using card_le_card u
  have cs : (∑ p ∈ s, (part a p:ℝ)) ≤ m := by
    rw [← Nat.cast_sum,← cost_eq sub]
    exact_mod_cast cost_g m
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,fil,sum_sub_distrib,← mul_sum,
    ← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,theta_eq_sum_primesLE_log]
  unfold mass
  have x := mul_le_mul_of_nonneg_left cs (div_nonneg (show 0 ≤ log n by linarith) np.le)
  have y := mul_le_mul_of_nonneg_right
    (show (#(s.filter (fun p => p*p ≤ n)):ℝ) ≤ Nat.sqrt n by exact_mod_cast cf)
    (show 0 ≤ 2 * log m by linarith)
  change _ ≤ _ + _ * ((m:ℝ) - _) + _
  unfold a at x
  linarith
end OrderBounds
