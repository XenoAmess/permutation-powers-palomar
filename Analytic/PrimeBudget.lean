module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace PrimeBudget
open Real Finset

theorem counting {k : ℕ} (hk : 1 < k) :
    (Nat.primeCounting k : ℝ) * log k ≤ 8*k := by
  have h : (1:ℝ) < k := by exact_mod_cast hk
  have pos : (0:ℝ) < k := by linarith
  have r := Chebyshev.pi_le_log4_mul_div h
  rw [Nat.floor_natCast] at r
  have t := log_pos h
  have eq := Real.log_sqrt pos.le
  have w := mul_le_mul_of_nonneg_right r t.le
  rw [add_mul,eq,show log 4 * k / (log k / 2) * log k = 2 * log 4 * k by field_simp] at w
  have u := Real.log_le_sub_one_of_pos (sqrt_pos_of_pos pos)
  have v := mul_le_mul_of_nonneg_left u (sqrt_nonneg (k:ℝ))
  have z := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)) pos.le
  rw [eq] at v
  nlinarith [Real.sq_sqrt pos.le,Real.sqrt_nonneg (k:ℝ)]


def K (m : ℕ) := ⌈√((m:ℝ)*log m)⌉₊
def S (m : ℕ) := ⌈10*((m:ℝ)/K m + 1)⌉₊

theorem sizes {m : ℕ} (hm : 256 ≤ m) :
    1 ≤ log m ∧ 16 ≤ K m ∧ m ≤ (K m)^2 ∧
    (m:ℝ)*log m ≤ (K m:ℝ)^2 ∧ (K m:ℝ) ≤ 2*√((m:ℝ)*log m) := by
  have h : (256:ℝ) ≤ m := by exact_mod_cast hm
  have lo : 1/2 ≤ Real.log 2 := by
    have q := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at q
    linarith
  have lm : 1 ≤ log m := by
    have t := Real.log_le_log (show (0:ℝ)<2^2 by norm_num) (show (2:ℝ)^2 ≤ m by linarith)
    rw [Real.log_pow] at t
    norm_num at t
    linarith
  have pre := Nat.le_ceil (√((m:ℝ)*log m))
  have v : (m:ℝ) ≤ (m:ℝ)*log m := le_mul_of_one_le_right (by positivity) lm
  have pos : 0 ≤ (m:ℝ)*log m := by linarith
  have u : (m:ℝ)*log m ≤ (K m:ℝ)^2 := by
    unfold K
    nlinarith [Real.sq_sqrt pos, Real.sqrt_nonneg ((m:ℝ)*log m)]
  have b : 16 ≤ √((m:ℝ)*log m) := by nlinarith [Real.sq_sqrt pos,Real.sqrt_nonneg ((m:ℝ)*log m)]
  refine ⟨lm,?_,?_,u,?_⟩
  · exact_mod_cast b.trans pre
  · exact_mod_cast v.trans u
  · unfold K
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg ((m:ℝ)*log m))]

theorem four {m r : ℕ} (hm : 256 ≤ m) (hr : 0 < r) (small : r ≤ 16*m^2)
    (big : ∀ p ∈ r.primeFactors, K m < p) : r.primeFactors.card ≤ 4 := by
  obtain ⟨_,hk,hs,_⟩ := sizes hm
  have up := Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)
  by_contra! h
  have u : (K m + 1)^5 ≤ r := calc
    _ ≤ (K m + 1)^r.primeFactors.card := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ∏ _p ∈ r.primeFactors, (K m + 1) := by simp
    _ ≤ ∏ p ∈ r.primeFactors, p := Finset.prod_le_prod (fun p hp => big p hp)
    _ ≤ _ := up
  have v := Nat.pow_le_pow_left hs 2
  have w := Nat.mul_le_mul hk v
  have hlt : (K m)^5 < (K m+1)^5 := by gcongr; omega
  nlinarith


theorem budget {m u : ℕ} (hm : 256 ≤ m)
    (h : u*K m ≤ (K m).primeCounting*K m + 16*m) :
    (u:ℝ)*log m ≤ 32*K m := by
  obtain ⟨lm,hk,hs,u',_⟩ := sizes hm
  have pos : (0:ℝ) < K m := by exact_mod_cast (show 0 < K m by omega)
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have z : (m:ℝ) ≤ (K m:ℝ)^2 := by exact_mod_cast hs
  have v := log_le_log mp z
  rw [Real.log_pow] at v
  norm_num at v
  have a := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) (K m).primeCounting)
  have b := counting (k:=K m) (by omega)
  have c : ((K m).primeCounting : ℝ) * log m ≤ 16*K m := by linarith
  have e : (u:ℝ)*K m ≤ ((K m).primeCounting:ℝ)*K m + 16*m := by exact_mod_cast h
  apply (mul_le_mul_iff_left₀ pos).mp
  linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ log m by linarith),mul_le_mul_of_nonneg_right c pos.le]

theorem modulus {m : ℕ} {U : Finset ℕ} {f : ℕ → ℕ} (hm : 256 ≤ m)
    (h : U.card*K m ≤ (K m).primeCounting*K m + 16*m)
    (small : ∀ p ∈ U, p ≤ 16*m^2)
    (bound : ∀ p ∈ U, 0 < f p ∧ f p ≤ 2*m*p^2) :
    log ((∏ p ∈ U, f p : ℕ) : ℝ) ≤ 256*K m := by
  have hp : ∀ p ∈ U, (f p:ℝ) ≠ 0 := fun p a => by exact_mod_cast (bound p a).1.ne'
  rw [Nat.cast_prod,Real.log_prod hp]
  have t : ∀ p ∈ U, log (f p:ℝ) ≤ 8 * log m := by
    intro p a
    have v : p ≤ m^3 := (small p a).trans (by nlinarith [Nat.mul_le_mul_right (m^2) (show 16 ≤ m by omega)])
    have w : 2*m ≤ m^2 := by nlinarith
    have q : f p ≤ m^8 := (bound p a).2.trans (by
      have := Nat.mul_le_mul w (Nat.pow_le_pow_left v 2)
      nlinarith)
    have r := log_le_log (show 0 < (f p:ℝ) by exact_mod_cast (bound p a).1)
      (show (f p:ℝ) ≤ (m:ℝ)^8 by exact_mod_cast q)
    rw [Real.log_pow] at r
    norm_num at r
    exact r
  refine (Finset.sum_le_sum t).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith [budget hm h]


theorem depth {m : ℕ} (hm : 256 ≤ m) :
    10 * ((m:ℝ)/K m + 1) ≤ (S m:ℝ) ∧
    log (((m+1)^(2*S m+5):ℕ):ℝ) ≤ 94 * K m := by
  refine ⟨Nat.le_ceil _,?_⟩
  obtain ⟨lm,hk,_,u,_⟩ := sizes hm
  have kp : (0:ℝ) < K m := by exact_mod_cast (show 0 < K m by omega)
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have lm' : log m ≤ K m := by
    have le := log_le_sub_one_of_pos mp
    nlinarith [mul_le_mul_of_nonneg_right le (show 0 ≤ log m by linarith)]
  have z : (m:ℝ)+1 ≤ (m:ℝ)^2 := by
    have : (256:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have t := log_le_log (show (0:ℝ)<m+1 by positivity) z
  rw [Real.log_pow] at t
  norm_num at t
  have upper : (S m:ℝ) ≤ 10*((m:ℝ)/K m+1)+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have small : (m:ℝ) / K m * log m ≤ K m := by
    rw [div_mul_eq_mul_div,div_le_iff₀ kp];linarith
  have w := mul_le_mul_of_nonneg_right upper (show 0 ≤ log m by linarith)
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left t (show 0 ≤ 2*(S m:ℝ)+5 by positivity)]

theorem combine {m M : ℕ} (hm : 256 ≤ m) (mp : 0 < M)
    (hmul : log (M:ℝ) ≤ 256*K m) :
    ((M*(m+1)^(2*S m+5):ℕ):ℝ) ≤ exp (700*√((m:ℝ)*log m)) := by
  rw [← Real.log_le_iff_le_exp (by positivity),Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  linarith [(sizes hm).2.2.2.2,(depth hm).2]


def Outside (q : ℕ) (U : Finset ℕ) (r : ℕ) : Prop :=
  0 < r ∧ ∀ p : ℕ, p.Prime → (p ∣ r ↔ p ∣ q ∧ p ∉ U)

def Settled (m : ℕ) (qs : List ℕ) (U : Finset ℕ) : Prop :=
  ∀ q ∈ qs, ∀ r, Outside q U r → r = 1 ∨ 16*m^2 < r

theorem enlarge {m : ℕ} (hm : 256 ≤ m) (qs : List ℕ) (U : Finset ℕ)
    (base : (K m).primesLE ⊆ U) :
    ∃ V : Finset ℕ, U ⊆ V ∧ V.card ≤ U.card + 4*qs.length ∧
      (∀ p ∈ V, p ∉ U → Nat.Prime p ∧ p ≤ 16*m^2) ∧ Settled m qs V := by
  by_cases done : Settled m qs U
  · exact ⟨U,Finset.Subset.refl _,by omega,fun _ hp n => (n hp).elim,done⟩
  unfold Settled at done
  push Not at done
  obtain ⟨q,hq,r,hr,ne,small⟩ := done
  have card : r.primeFactors.card ≤ 4 := by
    apply four hm hr.1 small
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra! h
    exact ((hr.2 p pr).mp dv).2 (base (Nat.mem_primesLE.mpr ⟨h,pr⟩))
  let W := U ∪ r.primeFactors
  have sub : U ⊆ W := Finset.subset_union_left
  have le : W.card ≤ U.card + 4 := (card_union_le _ _).trans (Nat.add_le_add_left card _)
  obtain ⟨V,sv,num,fresh,sat⟩ := enlarge hm (qs.erase q) W (base.trans sub)
  refine ⟨V,sub.trans sv,?_,?_,?_⟩
  · rw [List.length_erase_of_mem hq] at num
    have : qs ≠ [] := List.ne_nil_of_mem hq
    have := List.length_pos_iff.mpr this
    omega
  · intro p hp hn
    by_cases h : p ∈ W
    · obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp ((mem_union.mp h).resolve_left hn)
      exact ⟨pr,(Nat.le_of_dvd hr.1 dv).trans small⟩
    exact fresh p hp h
  · intro t ht d hd
    by_cases e : t = q
    · subst t
      left
      by_contra dn
      obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd dn
      obtain ⟨pq,pv⟩ := (hd.2 p pr).mp dv
      have pd := (hr.2 p pr).mpr ⟨pq,fun h => pv (sv (sub h))⟩
      exact pv (sv (mem_union.mpr (.inr (Nat.mem_primeFactors.mpr ⟨pr,pd,hr.1.ne'⟩))))
    exact sat t ((List.mem_erase_of_ne e).mpr ht) d hd
termination_by qs.length
decreasing_by
  rw [List.length_erase_of_mem hq]
  have := List.length_pos_iff.mpr (List.ne_nil_of_mem hq)
  omega


def level (m p : ℕ) := Nat.log p (2*m) + 1

def M (m : ℕ) (U : Finset ℕ) := ∏ p ∈ U, p^(level m p + 1)

theorem power {m p : ℕ} (hp : p.Prime) (hm : 0 < m) :
    2*m < p^(level m p) ∧ p^(level m p + 1) ≤ 2*m*p^2 ∧
      ∀ i, 2*m < p^i → level m p ≤ i := by
  have mp : 2*m ≠ 0 := by omega
  refine ⟨Nat.lt_pow_succ_log_self hp.one_lt _,?_,fun i hi => Nat.log_lt_of_lt_pow mp hi⟩
  unfold level
  rw [Nat.add_assoc,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self p mp)

theorem select {m : ℕ} (hm : 256 ≤ m) (qs : List ℕ) (len : qs.length * K m ≤ 4*m) :
    ∃ U : Finset ℕ, (K m).primesLE ⊆ U ∧ (∀ p ∈ U, Nat.Prime p ∧ p ≤ 16*m^2) ∧
      U.card*K m ≤ (K m).primeCounting*K m + 16*m ∧ Settled m qs U ∧
      0 < M m U ∧ log (M m U : ℝ) ≤ 256*K m ∧
      ((M m U*(m+1)^(2*S m+5):ℕ):ℝ) ≤ exp (700*√((m:ℝ)*log m)) := by
  obtain ⟨U,base,num,fresh,sat⟩ := enlarge hm qs _ (Finset.Subset.refl _)
  have h : U.card * K m ≤ (K m).primeCounting*K m + 16*m := by
    rw [Nat.primesLE_card_eq_primeCounting] at num
    linarith [Nat.mul_le_mul_right (K m) num]
  have pr (p) (hp : p ∈ U) : p.Prime ∧ p ≤ 16*m^2 := by
    by_cases small : p ∈ (K m).primesLE
    · obtain ⟨l,prime⟩ := Nat.mem_primesLE.mp small
      refine ⟨prime,l.trans ?_⟩
      have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have y : √((m:ℝ)*log m) ≤ m := by
        apply Real.sqrt_le_iff.mpr
        exact ⟨mp.le,by nlinarith [Real.log_le_sub_one_of_pos mp]⟩
      have z : (K m:ℝ) ≤ 2*m := by linarith [(sizes hm).2.2.2.2]
      have u : K m ≤ 2*m := by exact_mod_cast z
      nlinarith
    exact fresh p hp small
  have pos (p) (hp : p ∈ U) : 0 < p^(level m p+1) := Nat.pow_pos (pr _ hp).1.pos
  have b : 0 < M m U := Finset.prod_pos pos
  have c : log (M m U:ℝ) ≤ 256*K m :=
    modulus (f:=fun p => p^(level m p+1)) hm h (fun _ hp => (pr _ hp).2)
      fun p hp => ⟨pos p hp,(power (pr p hp).1 (by omega : 0 < m)).2.1⟩
  exact ⟨U,base,pr,h,sat,b,c,combine hm b c⟩

end PrimeBudget
