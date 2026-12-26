module
public import PowerTests
public import PrimeBudget
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section
noncomputable section
namespace Middle
open Finset

def pieces (n : ℕ) := n.primesLE.toList.map (fun p => p^(Nat.log p n))

theorem costs (n : ℕ) :
    (∀ d ∈ pieces n, 2 ≤ d) ∧ (pieces n).sum ≤ n.primeCounting*n := by
  have bounds (d) (hd : d ∈ pieces n) : 2 ≤ d ∧ d ≤ n := by
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hd
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp (Finset.mem_toList.mp mem)
    have pos := pr.pos.trans_le le
    have lp : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le pr.one_lt (by simpa)
    have u := Nat.pow_le_pow_right pr.pos lp
    rw [pow_one] at u
    exact ⟨pr.two_le.trans u,Nat.pow_log_le_self p pos.ne'⟩
  refine ⟨fun d h => (bounds d h).1,?_⟩
  have aux (l : List ℕ) (h : ∀ d ∈ l, d ≤ n) : l.sum ≤ l.length*n := by
    induction l with
    | nil => simp
    | cons d l ih =>
      obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
      rw [List.sum_cons,List.length_cons,add_mul,one_mul,add_comm]
      exact Nat.add_le_add (ih b) a
  simpa only [pieces,List.length_map,Finset.length_toList,Nat.primesLE_card_eq_primeCounting]
    using aux (pieces n) (fun d h => (bounds d h).2)

theorem divides_order {n d : ℕ} (pos : 0 < d)
    (bound : ∀ p : ℕ, p.Prime → d.factorization p ≤ Nat.log p n) :
    d ∣ Landau.order (pieces n) := by
  have ord := Landau.order_pos (l:=pieces n) (fun x hx => Nat.lt_of_lt_of_le (by decide) ((costs n).1 x hx))
  apply (Nat.factorization_prime_le_iff_dvd pos.ne' ord.ne').mp
  intro p hp
  by_cases h : p ≤ n
  · have mem : p^(Nat.log p n) ∈ pieces n :=
      List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Nat.mem_primesLE.mpr ⟨h,hp⟩), rfl⟩
    have dv := (Landau.order_spec _ _).mp (Nat.dvd_refl (Landau.order (pieces n))) _ mem
    exact (bound p hp).trans ((hp.pow_dvd_iff_le_factorization ord.ne').mp dv)
  have := bound p hp
  have small := Nat.log_lt_of_lt_pow' (by decide : 1 ≠ 0) (by simpa using (show n < p by omega) : n < p^1)
  omega

theorem lcm (n t : ℕ) :
    Landau.order (pieces n) ∣ t ↔ ∀ d, 0 < d → d ≤ n → d ∣ t := by
  constructor
  · intro u d hd le
    apply dvd_trans _ u
    apply divides_order hd
    intro p hp
    exact Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hd
      ((hp.pow_dvd_iff_le_factorization hd.ne').mpr le_rfl)).trans le)
  · intro h
    apply (Landau.order_spec _ _).mpr
    intro d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp (Finset.mem_toList.mp hp)
    exact h _ (Nat.pow_pos pr.pos) (Nat.pow_log_le_self p (pr.pos.trans_le le).ne')

theorem divides {n k : ℕ} (le : k ≤ n) :
    n.choose k ∣ Landau.order (pieces n) :=
  divides_order (Nat.choose_pos le) (fun _ _ => Nat.factorization_choose_le_log)

theorem lower {n m : ℕ} (room : n.primeCounting*n ≤ m) :
    2^n ≤ (n+1)*Landau.g m := by
  have dv := divides (k:=n/2) (n:=n) (by omega)
  obtain ⟨t,u⟩ := costs n
  have pos := Landau.order_pos fun x hx => Nat.lt_of_lt_of_le (by decide) (t x hx)
  have bound := (Nat.le_of_dvd pos dv).trans (Landau.le_g t (u.trans room))
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _i ∈ range (n+1), Landau.g m :=
      sum_le_sum fun i _ => (Nat.choose_le_middle i n).trans bound
    _ = _ := by simp


theorem dyadic (n : ℕ) :
    (∏ p ∈ (n+n).primesLE \ n.primesLE,p) ∣ (n+n).choose n ∧ (n+n).choose n ≤ 4^n := by
  constructor
  · have sub : (n+n).primesLE \ n.primesLE ⊆ ((n+n).choose n).primeFactors := by
      intro p hp
      obtain ⟨h,u⟩ := mem_sdiff.mp hp
      obtain ⟨_,pr⟩ := Nat.mem_primesLE.mp h
      have gt : n < p := by
        by_contra! le
        exact u (Nat.mem_primesLE.mpr ⟨le,pr⟩)
      exact Nat.mem_primeFactors.mpr ⟨pr,pr.dvd_choose_add gt gt (Nat.mem_primesLE.mp h).1,
        Nat.choose_ne_zero (by omega)⟩
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ (fun x => x) sub) (Nat.prod_primeFactors_dvd _)
  · have eq : 2^(n+n) = 4^n := by rw [← two_mul,pow_mul];rfl
    exact (Nat.choose_le_two_pow _ _).trans_eq eq

open Real in
theorem at_scale {m : ℕ} (hm : 2^56 ≤ m) :
    let n := PrimeBudget.K m / 16
    n.primeCounting*n ≤ m ∧ 2^n ≤ (n+1)*Landau.g m := by
  let n := PrimeBudget.K m / 16
  suffices t : n.primeCounting*n ≤ m from ⟨t,lower t⟩
  have h : (2:ℝ)^56 ≤ m := by exact_mod_cast hm
  have lm := (PrimeBudget.sizes (m:=m) (by omega)).1
  have z : (m:ℝ) ≤ (m:ℝ)*log m := le_mul_of_one_le_right (by positivity) lm
  let X := √((m:ℝ)*log m)
  have sq : X^2 = m*log m := Real.sq_sqrt (by linarith)
  have xp : 0 ≤ X := sqrt_nonneg _
  have xbig : 2^28 ≤ X := by nlinarith
  have aa : 16*(n:ℝ) ≤ PrimeBudget.K m := by exact_mod_cast (show 16*n ≤ PrimeBudget.K m by unfold n;omega)
  have bb : (PrimeBudget.K m:ℝ) ≤ 16*((n:ℝ)+1) := by
    exact_mod_cast (show PrimeBudget.K m ≤ 16*(n+1) by unfold n;omega)
  have hi : (PrimeBudget.K m:ℝ) ≤ 2*X := (PrimeBudget.sizes (m:=m) (by omega)).2.2.2.2
  have lo : X ≤ PrimeBudget.K m := Nat.le_ceil _
  have ge : (64:ℝ)^3 ≤ n := by linarith
  have hn : 64^3 ≤ n := by exact_mod_cast ge
  have f : X ≤ (n:ℝ)^2 := by nlinarith
  have g : (m:ℝ) ≤ (n:ℝ)^4 := by nlinarith
  have logn := Real.log_le_log (show (0:ℝ)<m by linarith) g
  rw [Real.log_pow] at logn
  norm_num at logn
  have u := PrimeBudget.counting (k:=n) (by omega)
  have c := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) n)
  have b := mul_le_mul_of_nonneg_left logn (Nat.cast_nonneg (α:=ℝ) m)
  have sqn : 64*(n:ℝ)^2 ≤ X^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have ok : (n.primeCounting:ℝ)*n ≤ m := by
    apply (mul_le_mul_iff_left₀ (show 0 < log (n:ℝ) by linarith)).mp
    linarith [sq_nonneg (n:ℝ)]
  exact_mod_cast ok

end Middle
