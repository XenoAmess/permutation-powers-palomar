module
public import PowerTests
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace OrderCost
open Finset Landau

def part (a p : ℕ) := if a.factorization p = 0 then 0 else p ^ a.factorization p
def cost (a : ℕ) := ∑ p ∈ a.primeFactors, part a p

theorem part_eq {a p : ℕ} (hp : p ∈ a.primeFactors) :
    part a p = p ^ a.factorization p :=
  ite_eq_right (Finsupp.mem_support_iff.mp hp)

theorem part_ge {a p : ℕ} (hp : p ∈ a.primeFactors) : 2 ≤ part a p := by
  rw [part_eq hp]
  have e : a.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  have h := (Nat.prime_of_mem_primeFactors hp).two_le
  exact h.trans (Nat.le_self_pow e _)

theorem prod_part {a : ℕ} (ha : a ≠ 0) :
    ∏ p ∈ a.primeFactors, part a p = a := by
  rw [prod_congr rfl (fun p hp => part_eq hp)]
  exact (Nat.prod_primeFactors_pow_factorization ha).symm

theorem cost_one : cost 1 = 0 := by simp [cost]

theorem cost_eq {a : ℕ} {s : Finset ℕ} (hs : a.primeFactors ⊆ s) :
    cost a = ∑ p ∈ s, part a p := by
  apply sum_subset hs
  intro p _ h
  exact ite_eq_left (Finsupp.notMem_support_iff.mp h)

theorem cost_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    cost (a.lcm b) ≤ cost a + cost b := by
  let s := (a.lcm b).primeFactors ∪ a.primeFactors ∪ b.primeFactors
  rw [cost_eq (s:=s) (by unfold s; grind), cost_eq (a:=a) (s:=s) (by unfold s; grind),
    cost_eq (a:=b) (s:=s) (by unfold s; grind), ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  unfold part
  rw [Nat.factorization_lcm ha hb, Finsupp.sup_apply]
  rcases le_total (a.factorization p) (b.factorization p) with h|h
  · rw [sup_eq_right.mpr h]
    exact Nat.le_add_left _ _
  · rw [sup_eq_left.mpr h]
    exact Nat.le_add_right _ _

theorem sum_le_product {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ p ∈ s, 2 ≤ f p) :
    ∑ p ∈ s, f p ≤ ∏ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [sum_insert hp, prod_insert hp]
    by_cases hs : s = ∅
    · simp [hs]
    have h := hf p (mem_insert_self _ _)
    have h' := ih (fun i hi => hf i (mem_insert_of_mem hi))
    obtain ⟨q,hq⟩ := ne_empty_iff_nonempty.mp hs
    have u : 2 ≤ ∑ i ∈ s, f i :=
      (hf q (mem_insert_of_mem hq)).trans (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hq)
    nlinarith

theorem cost_le {a : ℕ} (ha : a ≠ 0) : cost a ≤ a := by
  exact (sum_le_product (fun _ hp => part_ge (a:=a) hp)).trans_eq (prod_part ha)

theorem bound {l : List ℕ} (h : ∀ a ∈ l, 2 ≤ a) : cost (order l) ≤ l.sum := by
  induction l with
  | nil => simp [order,cost_one]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
    have ht : 0 < order l := order_pos (fun b hb => by have := hl b hb; omega)
    rw [order,List.sum_cons]
    exact (cost_lcm (by omega) ht.ne').trans (Nat.add_le_add (cost_le (by omega)) (ih hl))

theorem cost_g (n : ℕ) : cost (g n) ≤ n := by
  obtain ⟨l, hl, h, e⟩ := g_spec n
  rw [← e]
  exact (bound hl).trans h

theorem le_g_of_cost {a n : ℕ} (ha : a ≠ 0) (hc : cost a ≤ n) : a ≤ g n := by
  let l := a.primeFactors.toList.map (part a)
  have ht : ∀ i ∈ l, 2 ≤ i := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    exact part_ge (mem_toList.mp hp)
  have hs : l.sum ≤ n := by
    simpa only [l, Finset.sum_map_toList, cost] using hc
  have ho : 0 < order l := order_pos (fun i hi => by have := ht i hi; omega)
  refine le_trans (Nat.le_of_dvd ho ?_) (le_g ht hs)
  apply (Nat.factorization_le_iff_dvd ha ho.ne').mp
  intro p
  by_cases hp : p ∈ a.primeFactors
  · have hd : p ^ a.factorization p ∣ order l := by
      rw [← part_eq hp]
      exact (order_spec l _).mp dvd_rfl _ (List.mem_map.mpr ⟨p,mem_toList.mpr hp,rfl⟩)
    have pp := Nat.prime_of_mem_primeFactors hp
    have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ pp.ne_zero) ho.ne').mpr hd p
    simpa only [pp.factorization_pow, Finsupp.single_eq_same] using h
  · have e : a.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [e]
    exact Nat.zero_le _

theorem maximum (n : ℕ) : IsGreatest {a : ℕ | 0 < a ∧ cost a ≤ n} (g n) :=
  ⟨⟨g_pos n,cost_g n⟩, fun _ h => le_g_of_cost h.1.ne' h.2⟩

end OrderCost
