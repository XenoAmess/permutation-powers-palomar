module
public import IntervalSieve

@[expose] public section
noncomputable section

namespace LargeClasses
open IntervalSieve Finset

def thin (l : List Test) (R : ℕ) := l.filter (fun d => decide (R.Coprime d.1))

def removed (R : ℕ) : List Test → ℕ
  | [] => 1
  | d::l => if R.Coprime d.1 then removed R l else d.1 * removed R l

theorem dvd {l : List Test} (pr : ∀ d ∈ l, Nat.Prime d.1)
    (pw : l.Pairwise fun x y => x.1.Coprime y.1) (R : ℕ) :
    removed R l ∣ R := by
  have cp : ∀ (v : List Test) (p : ℕ), (∀ d ∈ v, Nat.Coprime p d.1) →
      Nat.Coprime p (removed R v) := by
    intro v p h
    induction v with
    | nil => simp [removed]
    | cons d v ih =>
      have t := ih fun x hx => h _ (List.mem_cons_of_mem _ hx)
      rw [removed]
      split
      · exact t
      · exact (h _ List.mem_cons_self).mul_right t
  induction l with
  | nil => simp [removed]
  | cons d l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp pw
    have t := ih (fun _ h => pr _ (List.mem_cons_of_mem _ h)) tail
    rw [removed]
    split
    · exact t
    · rename_i h
      have dv : d.1 ∣ R := by
        by_contra hn
        exact h (((pr d List.mem_cons_self).coprime_iff_not_dvd).mpr hn).symm
      exact (cp _ _ head).mul_dvd_of_dvd_of_dvd dv t

theorem prod_bound {l : List Test} (big : ∀ d ∈ l, 4 ≤ d.1)
    (half : ∀ d ∈ l, freq d ≤ 1/2) (R : ℕ) :
    (V freq (thin l R))^2 ≤ removed R l * (V freq l)^2 := by
  induction l with
  | nil => simp [thin,V,removed]
  | cons d l ih =>
    have t := ih (fun _ h => big _ (List.mem_cons_of_mem _ h))
      (fun _ h => half _ (List.mem_cons_of_mem _ h))
    by_cases co : R.Coprime d.1
    · simp only [thin,List.filter_cons,decide_eq_true_eq,ite_eq_left co,removed,V,mul_pow] at t ⊢
      rw [mul_left_comm ((removed R l):ℝ)]
      exact mul_le_mul_of_nonneg_left t (by positivity)
    · simp only [thin,List.filter_cons,decide_eq_true_eq,co,↓reduceIte,removed,V,mul_pow,Nat.cast_mul] at t ⊢
      have b : (4:ℝ) ≤ d.1 := by exact_mod_cast big _ List.mem_cons_self
      have u : 1 ≤ (d.1:ℝ) * (1-freq d)^2 := by
        have v := half _ List.mem_cons_self
        nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg (1-freq d))]
      have z := mul_le_mul_of_nonneg_right u
        (show 0 ≤ ((removed R l):ℝ) * (V freq l)^2 by positivity)
      exact t.trans (by linarith)


theorem thin_budget (l : List Test) (R : ℕ) :
    wt (thin l R) ≤ wt l ∧ mass (thin l R) ≤ mass l := by
  induction l with
  | nil => simp [thin,wt,mass]
  | cons d l ih =>
    obtain ⟨p,B⟩ := d
    have hz : 0 ≤ freq (p,B) := by unfold freq; positivity
    simp only [thin,List.filter_cons] at ih ⊢
    split <;> simp only [wt,mass] <;> constructor
    all_goals first | omega | linarith [ih.2]

theorem cost {l : List Test} {R s m : ℕ} {L : ℝ} (hm : 0 < m) (size : 16*m^2 < R)
    (pr : ∀ d ∈ l, Nat.Prime d.1 ∧ 4 ≤ d.1 ∧ ∀ b ∈ d.2, b < d.1)
    (pw : l.Pairwise fun x y => x.1.Coprime y.1)
    (half : ∀ d ∈ l, freq d ≤ 1/2)
    (budget : wt l ≤ m) (sum : mass l ≤ L) (depth : 10 * (L+1) ≤ s)
    (N a : ℕ) :
    (count N R a l : ℝ) ≤ 9*(N:ℝ)*V freq l/(32*m) + ((m : ℝ)+1)^s := by
  classical
  have hr : 0 < R := by omega
  have subset : thin l R ⊆ l := fun _ h => (List.mem_filter.mp h).1
  have t : count N R a l ≤ count N R a (thin l R) := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨h,u⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h,fun d hd => u d (subset hd)⟩
  have valid' : ∀ d ∈ thin l R, 0 < d.1 ∧ ∀ b ∈ d.2, b < d.1 :=
    fun d hd => ⟨(pr d (subset hd)).1.pos,(pr d (subset hd)).2.2⟩
  have co : ∀ d ∈ thin l R, R.Coprime d.1 :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have w := (uniform hr valid' co (List.Pairwise.filter _ pw)
    (fun _ h => half _ (subset h)) ((thin_budget l R).1.trans budget)
    ((thin_budget l R).2.trans sum) depth N a).2
  have sq := prod_bound (fun d h => (pr d h).2.1) half R
  have u : (removed R l:ℝ) ≤ R := by
    exact_mod_cast Nat.le_of_dvd hr (dvd (fun d h => (pr d h).1) pw R)
  have small : (16:ℝ)*m^2 ≤ R := by exact_mod_cast size.le
  have v : 0 ≤ V freq l := (Real.exp_pos _).le.trans (lower half)
  have key : (4:ℝ)*m*V freq (thin l R) ≤ R * V freq l := by
    apply le_of_sq_le_sq _ (by positivity)
    have v₁ := sq.trans (mul_le_mul_of_nonneg_right u (sq_nonneg _))
    have v₂ := mul_le_mul_of_nonneg_right small (sq_nonneg (V freq (thin l R)))
    have v₃ := mul_le_mul_of_nonneg_left v₁ (Nat.cast_nonneg (α:=ℝ) R)
    linarith
  refine (Nat.cast_le.mpr t).trans (w.trans (add_le_add_left ?_ _))
  field_simp
  linarith [mul_le_mul_of_nonneg_left key (Nat.cast_nonneg (α:=ℝ) N)]


theorem margin {l : List Test} {s m : ℕ} {L : ℝ}
    (hm : 0 < m) (half : ∀ d ∈ l, freq d ≤ 1/2)
    (sum : mass l ≤ L) (depth : 10*(L+1) ≤ s) :
    ((m:ℝ)+1)*((m:ℝ)+1)^s <
    19/32 * ((m:ℝ)+1)^(2*s+5) * V freq l := by
  have b : (2:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show 2 ≤ m+1 by omega)
  have lo : 1/2 ≤ Real.log 2 := by
    have q := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at q
    linarith
  have exp : Real.exp (2*mass l) ≤ ((m:ℝ)+1)^s := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) b s)
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,Real.log_pow]
    linarith [mass_nonneg l,mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) s)]
  have gain : 1 ≤ ((m:ℝ)+1)^s * V freq l := by
    have t := mul_le_mul exp (lower half) (Real.exp_pos _).le (by positivity)
    rwa [← Real.exp_add,show 2*mass l + -2*mass l = 0 by ring,Real.exp_zero] at t
  have surplus : 1 < 19/32 * ((m:ℝ)+1)^4 := by
    linarith [pow_le_pow_left₀ (by norm_num) b 4]
  have step := mul_lt_mul_of_pos_left
    (surplus.trans_le (le_mul_of_one_le_right (by positivity) gain))
    (show 0 < ((m:ℝ)+1)*((m:ℝ)+1)^s by positivity)
  rw [mul_one] at step
  rw [show 2*s+5 = s+s+4+1 by omega,pow_succ,pow_add,pow_add]
  linarith

open Classical in
def lost (N : ℕ) (l : List Test) : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | (R,a)::w => (points N R a).filter (Safe l) ∪ lost N l w

theorem mem_lost {N i : ℕ} {l : List Test} {w : List (ℕ × ℕ)} :
    i ∈ lost N l w ↔ i < N ∧ Safe l i ∧ ∃ d ∈ w, i%d.1 = d.2%d.1 := by
  classical
  induction w with
  | nil => simp [lost]
  | cons d w ih =>
    obtain ⟨R,a⟩ := d
    simp only [lost,mem_union,mem_filter,points,mem_range,ih,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    tauto


theorem union_bound {l : List Test} {N : ℕ} {w : List (ℕ × ℕ)} {u : ℝ}
    (h : ∀ d ∈ w, (count N d.1 d.2 l : ℝ) ≤ u) :
    ((lost N l w).card : ℝ) ≤ w.length * u := by
  classical
  induction w with
  | nil => simp [lost]
  | cons d w ih =>
    obtain ⟨R,a⟩ := d
    have prev := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have one := h _ List.mem_cons_self
    rw [lost,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact le_trans (Nat.cast_le.mpr (card_union_le _ _)) (by
      rw [Nat.cast_add]
      exact add_le_add one prev)

theorem survivor {l : List Test} {s m : ℕ} {L : ℝ}
    (hm : 0 < m)
    (pr : ∀ d ∈ l, Nat.Prime d.1 ∧ 4 ≤ d.1 ∧ ∀ b ∈ d.2, b < d.1)
    (pw : l.Pairwise fun x y => x.1.Coprime y.1)
    (half : ∀ d ∈ l, freq d ≤ 1/2)
    (budget : wt l ≤ m) (sum : mass l ≤ L) (depth : 10 * (L+1) ≤ s)
    {w : List (ℕ × ℕ)} (num : w.length ≤ m) (big : ∀ d ∈ w, 16*m^2 < d.1) :
    ∃ i, i < (m+1)^(2*s+5) ∧ Safe l i ∧ ∀ d ∈ w, i%d.1 ≠ d.2%d.1 := by
  classical
  let N := (m+1)^(2*s+5)
  let E := ((m:ℝ)+1)^s
  have v : 0 ≤ V freq l := (Real.exp_pos _).le.trans (lower half)
  have u := union_bound (w:=w) (fun d hd =>
    cost hm (big d hd) pr pw half budget sum depth N d.2)
  have u' := u.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr num : (w.length:ℝ) ≤ m) (by positivity))
  have v' := (uniform (R:=1) (by decide)
    (fun d hd => ⟨(pr d hd).1.pos,(pr d hd).2.2⟩) (fun _ _ => Nat.coprime_one_left _)
    pw half budget sum depth N 0).1
  rw [Nat.cast_one,div_one] at v'
  have surv : 0 < 19/32 * (N:ℝ) * V freq l - ((m:ℝ)+1)*E := by
    apply sub_pos.mpr
    simpa only [N,E,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using margin hm half sum depth
  have ce : (m:ℝ) * (9*(N:ℝ)*V freq l/(32*m) + E) =
      9/32*(N:ℝ)*V freq l + m * E := by field_simp
  have strict : ((lost N l w).card : ℝ) < count N 1 0 l := by
    unfold E at ce surv
    linarith
  by_contra fail
  apply (not_le.mpr strict)
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨p,safe⟩ := mem_filter.mp hi
  have lt := mem_range.mp (mem_filter.mp p).1
  refine mem_lost.mpr ⟨lt,safe,?_⟩
  by_contra bad
  exact fail ⟨i,lt,safe,fun d hd e => bad ⟨d,hd,e⟩⟩

end LargeClasses
