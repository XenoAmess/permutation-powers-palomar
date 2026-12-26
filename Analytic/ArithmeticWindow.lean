module
public import PrimeBudget
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace IntervalSieve
open Finset

def points (N R a : ℕ) := (range N).filter (fun i => i%R = a%R)

theorem exact_count {R : ℕ} (hr : 0 < R) (N a : ℕ) :
    R * (points N R a).card + N%R = N + (if a%R < N%R then R else 0) := by
  have ha := Nat.mod_lt a hr
  induction N with
  | zero => simp [points]
  | succ N ih =>
    have hn := Nat.mod_lt N hr
    have next : (N+1)%R = if N%R+1 = R then 0 else N%R+1 := by
      rw [← Nat.mod_add_mod]
      split
      · rename_i eq;rw [eq,Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega)]
    have inc : (points (N+1) R a).card =
        (points N R a).card + (if N%R = a%R then 1 else 0) := by
      unfold points
      rw [range_add_one,filter_insert]
      split
      · rw [card_insert_of_notMem (by simp)]
      · rw [Nat.add_zero]
    rw [inc,Nat.mul_add,next]
    split_ifs at * <;> simp only [mul_zero,mul_one] at * <;> omega

theorem rounding {R : ℕ} (hr : 0 < R) (N a : ℕ) :
    |((points N R a).card : ℝ) - N / (R : ℝ)| ≤ 1 := by
  have eq := exact_count hr N a
  have m := Nat.mod_lt N hr
  have h₁ : R * (points N R a).card ≤ N + R := by split at eq <;> omega
  have h₂ : N ≤ R * (points N R a).card + R := by omega
  have u : (R : ℝ) * (points N R a).card ≤ N + (R : ℝ) := by exact_mod_cast h₁
  have v : (N : ℝ) ≤ (R : ℝ) * (points N R a).card + R := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> field_simp <;> linarith

abbrev Test := ℕ × Finset ℕ

def good : List Test → ℕ → Prop
  | [], _ => True
  | (p,B)::l, R => 0 < p ∧ R.Coprime p ∧ (∀ b ∈ B, b < p) ∧ good l (R*p) ∧ good l R

def wt : List Test → ℕ
  | [] => 0
  | (_,B)::l => B.card + wt l

def freq (d : Test) : ℝ := d.2.card / (d.1 : ℝ)

def hit (i : ℕ) (d : Test) : ℝ := if i%d.1 ∈ d.2 then 1 else 0

def cut (f : Test → ℝ) : List Test → ℕ → ℝ
  | [], _ => 1
  | _::_, 0 => 1
  | d::l, s+1 => cut f l (s+1) - f d * cut f l s

def total (N R a : ℕ) (l : List Test) (s : ℕ) : ℝ :=
  ∑ i ∈ points N R a, cut (hit i) l s

def main (N R : ℕ) (l : List Test) (s : ℕ) : ℝ :=
  (N : ℝ) / R * cut freq l s

def join {R p : ℕ} (cp : R.Coprime p) (a b : ℕ) :=
  (Nat.chineseRemainder cp a b).val

theorem split_class {R p : ℕ} (cp : R.Coprime p) (N a b : ℕ) (hb : b < p) :
    (points N R a).filter (fun i => i%p = b) = points N (R*p) (join cp a b) := by
  ext i
  obtain ⟨u,v⟩ := (Nat.chineseRemainder cp a b).property
  change join cp a b % R = a%R at u
  change join cp a b % p = b%p at v
  rw [Nat.mod_eq_of_lt hb] at v
  simp only [points,mem_filter,mem_range,and_assoc]
  apply and_congr_right
  intro _
  change _ ↔ i ≡ join cp a b [MOD R*p]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul cp]
  simp only [Nat.ModEq,u,v]

theorem expand {R p : ℕ} {B : Finset ℕ} (cp : R.Coprime p) (small : ∀ b ∈ B, b < p)
    (N a : ℕ) (l : List Test) (s : ℕ) :
    total N R a ((p,B)::l) (s+1) =
      total N R a l (s+1) - ∑ b ∈ B, total N (R*p) (join cp a b) l s := by
  simp only [total,cut,sum_sub_distrib]
  congr 1
  have eq : ∀ b ∈ B, (∑ i ∈ points N (R*p) (join cp a b), cut (hit i) l s) =
      ∑ i ∈ points N R a, if i%p = b then cut (hit i) l s else 0 := by
    intro b hb
    rw [← split_class cp N a b (small b hb),sum_filter]
  rw [sum_congr rfl eq,sum_comm]
  apply sum_congr rfl
  intro i _
  simp [hit,ite_mul]

theorem expand_main (N R p : ℕ) (B : Finset ℕ) (l : List Test) (s : ℕ) :
    main N R ((p,B)::l) (s+1) =
      main N R l (s+1) - ∑ _b ∈ B, main N (R*p) l s := by
  simp only [main,cut,freq,sum_const,nsmul_eq_mul,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem estimate {l : List Test} {R : ℕ} (h : good l R) (hr : 0 < R)
    (N a s : ℕ) : |total N R a l s - main N R l s| ≤ ((wt l : ℝ)+1)^s := by
  induction l generalizing R a s with
  | nil => simpa [total,main,cut,wt] using rounding hr N a
  | cons d l ih =>
    obtain ⟨p,B⟩ := d
    obtain ⟨hp,cp,hb,hj,ht⟩ := h
    cases s with
    | zero => simpa [total,main,cut] using rounding hr N a
    | succ s =>
      rw [expand cp hb,expand_main]
      have step : |∑ b ∈ B, (total N (R*p) (join cp a b) l s - main N (R*p) l s)| ≤
          B.card * ((wt l : ℝ)+1)^s := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_le_sum fun b _ => ih hj (Nat.mul_pos hr hp) _ s
      rw [sum_sub_distrib] at step
      have first := ih ht hr a (s+1)
      rw [sub_sub_sub_comm]
      refine (abs_sub _ _).trans ((add_le_add first step).trans ?_)
      rw [wt,Nat.cast_add,pow_succ,pow_succ]
      have u : ((wt l : ℝ)+1)^s ≤ ((B.card : ℝ)+wt l+1)^s :=
        pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) B.card]) s
      have v := mul_le_mul_of_nonneg_right u
        (show 0 ≤ (B.card : ℝ)+wt l+1 by positivity)
      linarith


def V (f : Test → ℝ) : List Test → ℝ
  | [] => 1
  | d::l => (1 - f d) * V f l

def mass : List Test → ℝ
  | [] => 0
  | d::l => freq d + mass l

def valid (f : Test → ℝ) (l : List Test) := ∀ d ∈ l, 0 ≤ f d ∧ f d ≤ 1

theorem product_bounds {f : Test → ℝ} {l} (h : valid f l) : 0 ≤ V f l ∧ V f l ≤ 1 := by
  induction l with
  | nil => simp [V]
  | cons d l ih =>
    obtain ⟨hd,h₁⟩ := h d List.mem_cons_self
    obtain ⟨h₂,h₃⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    rw [V]
    exact ⟨mul_nonneg (by linarith) h₂,by nlinarith⟩

theorem alternating {f : Test → ℝ} {l} (h : valid f l) (s : ℕ) :
    (s%2=0 → V f l ≤ cut f l s) ∧ (s%2=1 → cut f l s ≤ V f l) := by
  induction l generalizing s with
  | nil => simp [V,cut]
  | cons d l ih =>
    have t : valid f l := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have u := (h _ List.mem_cons_self).1
    cases s with
    | zero => simpa [cut] using (product_bounds h).2
    | succ s =>
      rw [V,cut]
      constructor
      · intro k
        have r := (ih t (s+1)).1 k
        have w := mul_le_mul_of_nonneg_left ((ih t s).2 (by omega)) u
        linarith
      · intro k
        have r := (ih t (s+1)).2 k
        have w := mul_le_mul_of_nonneg_left ((ih t s).1 (by omega)) u
        linarith

theorem mass_nonneg (l : List Test) : 0 ≤ mass l := by
  induction l with
  | nil => simp [mass]
  | cons d l ih => rw [mass]; exact add_nonneg (by unfold freq; positivity) ih

theorem adjacent (l : List Test) (s : ℕ) :
    |cut freq l (s+1) - cut freq l s| * 2^(s+1) ≤ Real.exp (2 * mass l) := by
  induction l generalizing s with
  | nil => simp [cut,mass]
  | cons d l ih =>
    have hz : 0 ≤ freq d := by unfold freq;positivity
    have bound : Real.exp (2 * mass l) * (1 + 2*freq d) ≤ Real.exp (2 * mass (d::l)) := by
      rw [mass,add_comm (freq d),mul_add (2:ℝ),Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2*freq d)]) (Real.exp_pos _).le
    apply le_trans _ bound
    have t : ∀ v, cut freq v 0 = 1 := by intro v; cases v <;> simp [cut]
    cases s with
    | zero =>
      simp only [cut,t]
      have u := ih 0
      rw [t] at u
      calc
        _ ≤ (|cut freq l 1 - 1| + |freq d|) * 2 := by
          simp only [Nat.zero_add,pow_one]
          rw [mul_one,sub_right_comm]
          exact mul_le_mul_of_nonneg_right (abs_sub _ _) (by norm_num)
        _ ≤ _ := by
          rw [abs_of_nonneg hz]
          have em : 1 ≤ Real.exp (2 * mass l) := by
            apply Real.one_le_exp_iff.mpr
            linarith [mass_nonneg l]
          norm_num at u
          nlinarith
    | succ s =>
      simp only [cut]
      rw [sub_sub_sub_comm,← mul_sub]
      have v := mul_le_mul_of_nonneg_right (abs_sub
        (cut freq l (s+1+1) - cut freq l (s+1)) (freq d * (cut freq l (s+1) - cut freq l s)))
        (show (0:ℝ) ≤ 2^(s+1+1) by positivity)
      apply v.trans
      rw [abs_mul,abs_of_nonneg hz]
      have w := mul_le_mul_of_nonneg_left (ih s) hz
      have u := ih (s+1)
      rw [pow_succ] at u ⊢
      linarith


theorem lower {l : List Test} (half : ∀ d ∈ l, freq d ≤ 1/2) :
    Real.exp (-2*mass l) ≤ V freq l := by
  induction l with
  | nil => simp [mass,V]
  | cons d l ih =>
    have h := half d List.mem_cons_self
    have p : 0 ≤ freq d := by unfold freq; positivity
    rw [mass,mul_add,Real.exp_add,V]
    refine mul_le_mul ?_ (ih fun e he => half e (List.mem_cons_of_mem _ he))
      (Real.exp_pos _).le (by linarith)
    rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have u := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * freq d))
      (show 0 ≤ 1 - freq d by linarith)
    nlinarith

theorem narrow {l : List Test} {s : ℕ} (half : ∀ d ∈ l, freq d ≤ 1/2)
    (deep : 10 * (mass l + 1) ≤ (s:ℝ) + 1) :
    |cut freq l (s+1) - cut freq l s| ≤ V freq l / 8 := by
  have lo : 1/2 ≤ Real.log 2 := by
    have q := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at q
    linarith
  have hi : Real.log 8 ≤ 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]
  have h : Real.exp (2 * mass l) * 8 ≤ Real.exp (-2 * mass l) * 2^(s+1) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity) (by norm_num),
      Real.log_exp,Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow]
    push_cast
    have u := mul_le_mul_of_nonneg_left lo (show 0 ≤ (s:ℝ)+1 by positivity)
    linarith [mass_nonneg l]
  have t := (mul_le_mul_of_nonneg_right (adjacent l s) (show (0:ℝ) ≤ 8 by norm_num)).trans
    (h.trans (mul_le_mul_of_nonneg_right (lower half) (by positivity)))
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8)]
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 2^(s+1) by positivity)).mp
  linarith


def Safe (l : List Test) (i : ℕ) := ∀ d ∈ l, i % d.1 ∉ d.2

open Classical in
noncomputable def count (N R a : ℕ) (l : List Test) := ((points N R a).filter (Safe l)).card

open Classical in
theorem indicator (i : ℕ) (l : List Test) :
    V (hit i) l = if Safe l i then 1 else 0 := by
  induction l with
  | nil => simp [V,Safe]
  | cons d l ih =>
    rw [V,ih]
    by_cases h : i % d.1 ∈ d.2 <;> simp [Safe,hit,h]

theorem pointwise (N R a : ℕ) (l : List Test) (s : ℕ) :
    (s%2=0 → (count N R a l : ℝ) ≤ total N R a l s) ∧
    (s%2=1 → total N R a l s ≤ (count N R a l : ℝ)) := by
  classical
  have t : (count N R a l : ℝ) = ∑ i ∈ points N R a, V (hit i) l := by
    simp only [indicator,count,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h (i : ℕ) : valid (hit i) l := by
    intro d _
    unfold hit
    split <;> norm_num
  rw [t,total]
  exact ⟨fun he => sum_le_sum fun i _ => (alternating (h i) s).1 he,
    fun ho => sum_le_sum fun i _ => (alternating (h i) s).2 ho⟩

theorem sieve {l : List Test} {R s : ℕ} (h : good l R) (hr : 0 < R)
    (half : ∀ d ∈ l, freq d ≤ 1/2) (deep : 10 * (mass l + 1) ≤ (s:ℝ) + 1)
    (N a : ℕ) :
    7/8 * (N / (R:ℝ)) * V freq l - ((wt l : ℝ)+1)^(s+1) ≤ count N R a l ∧
    (count N R a l : ℝ) ≤ 9/8 * (N / (R:ℝ)) * V freq l + ((wt l : ℝ)+1)^(s+1) := by
  have ok : valid freq l := by
    intro d hd
    exact ⟨by unfold freq;positivity, (half _ hd).trans (by norm_num)⟩
  have gap := abs_le.mp (narrow half deep)
  have u := abs_le.mp (estimate h hr N a (s+1))
  have v := abs_le.mp ((estimate h hr N a s).trans
    (show ((wt l : ℝ)+1)^s ≤ ((wt l : ℝ)+1)^(s+1) from
      pow_le_pow_right₀ (by simp) (by omega)))
  have nn : 0 ≤ N/(R:ℝ) := by positivity
  have lo := mul_le_mul_of_nonneg_left gap.1 nn
  have hi := mul_le_mul_of_nonneg_left gap.2 nn
  unfold main at u v
  by_cases even : s%2=0
  · have e := (pointwise N R a l s).1 even
    have o := (pointwise N R a l (s+1)).2 (by omega)
    have top := mul_le_mul_of_nonneg_left ((alternating ok s).1 even) nn
    have bot := mul_le_mul_of_nonneg_left ((alternating ok (s+1)).2 (by omega)) nn
    constructor <;> linarith
  · have e := (pointwise N R a l (s+1)).1 (by omega)
    have o := (pointwise N R a l s).2 (by omega)
    have top := mul_le_mul_of_nonneg_left ((alternating ok (s+1)).1 (by omega)) nn
    have bot := mul_le_mul_of_nonneg_left ((alternating ok s).2 (by omega)) nn
    constructor <;> linarith

theorem admissible {l : List Test} {R : ℕ}
    (pr : ∀ d ∈ l, 0 < d.1 ∧ ∀ b ∈ d.2, b < d.1)
    (co : ∀ d ∈ l, R.Coprime d.1)
    (pw : l.Pairwise fun x y => x.1.Coprime y.1) : good l R := by
  induction l generalizing R with
  | nil => trivial
  | cons d l ih =>
    obtain ⟨p,B⟩ := d
    obtain ⟨hp,small⟩ := pr _ List.mem_cons_self
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp pw
    have pre := fun d (h : d ∈ l) => pr d (List.mem_cons_of_mem _ h)
    have rem := fun d (h : d ∈ l) => co d (List.mem_cons_of_mem _ h)
    exact ⟨hp,co _ List.mem_cons_self,small,ih pre
      (fun d hd => (rem d hd).mul_left (head d hd)) tail,ih pre rem tail⟩

theorem uniform {l : List Test} {R s m : ℕ} {L : ℝ}
    (hr : 0 < R) (pr : ∀ d ∈ l, 0 < d.1 ∧ ∀ b ∈ d.2, b < d.1)
    (co : ∀ d ∈ l, R.Coprime d.1)
    (pw : l.Pairwise fun x y => x.1.Coprime y.1)
    (half : ∀ d ∈ l, freq d ≤ 1/2)
    (budget : wt l ≤ m) (sum : mass l ≤ L) (depth : 10 * (L+1) ≤ s)
    (N a : ℕ) :
    7/8 * (N / (R:ℝ)) * V freq l - ((m : ℝ)+1)^s ≤ count N R a l ∧
    (count N R a l : ℝ) ≤ 9/8 * (N / (R:ℝ)) * V freq l + ((m : ℝ)+1)^s := by
  have hl := (mass_nonneg l).trans sum
  cases s with
  | zero => simp only [Nat.cast_zero] at depth;linarith
  | succ s =>
    rw [Nat.cast_succ] at depth
    have e : ((wt l : ℝ)+1)^(s+1) ≤ ((m:ℝ)+1)^(s+1) := by
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right budget 1) _
    obtain ⟨u,v⟩ := sieve (admissible pr co pw) hr half (s:=s) (by linarith) N a
    constructor <;> linarith

end IntervalSieve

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

namespace FixedResidue
open PrimeBudget Finset

def q (B d : ℕ) := d / d.gcd B

def G (B p : ℕ) := p^(B.factorization p)

theorem positive {d : ℕ} (B : ℕ) (hd : 0 < d) : 0 < q B d :=
  Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d B)) (Nat.gcd_pos_of_pos_left B hd)

theorem active {p B d n : ℕ} (hp : p.Prime) (hb : 0 < B) (hd : 0 < d)
    (hn : 0 < n) (h : p^n ∣ q B d) : G B p * p^n ∣ d := by
  have v := (hp.pow_dvd_iff_le_factorization (positive B hd).ne').mp h
  rw [q,Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hd.ne' hb.ne',Finsupp.tsub_apply,Finsupp.inf_apply] at v
  rw [G,← pow_add,hp.pow_dvd_iff_le_factorization hd.ne']
  omega

theorem decompose {p B : ℕ} (hp : p.Prime) (hb : 0 < B) :
    ∃ c, B = G B p * c ∧ p.Coprime c := by
  have dv : G B p ∣ B := (hp.pow_dvd_iff_le_factorization hb.ne').mpr le_rfl
  obtain ⟨c,eq⟩ := dv
  refine ⟨c,eq,hp.coprime_iff_not_dvd.mpr ?_⟩
  intro h
  have hi : p^(B.factorization p + 1) ∣ B := by
    rw [pow_succ]
    exact dvd_trans (Nat.mul_dvd_mul_left (G B p) h) (dvd_of_eq eq.symm)
  have := (hp.pow_dvd_iff_le_factorization hb.ne').mp hi
  omega


theorem common {p B d D n A i j x : ℕ} (hp : p.Prime) (hb : 0 < B) (hd : 0 < d) (hD : 0 < D)
    (hn : 0 < n) (h : p^n ∣ q B d) (H : p^n ∣ q B D)
    (hi : A+B*i ≡ x [MOD d]) (hj : A+B*j ≡ x [MOD D]) : i ≡ j [MOD p^n] := by
  have u := ((Nat.ModEq.of_dvd (active hp hb hd hn h) hi).trans
    (Nat.ModEq.of_dvd (active hp hb hD hn H) hj).symm).add_left_cancel' A
  obtain ⟨c,eq,co⟩ := decompose hp hb
  have v : G B p * (c*i) ≡ G B p * (c*j) [MOD G B p * p^n] := by
    rw [← mul_assoc,← mul_assoc,← eq];exact u
  have pos : 0 < G B p := Nat.pow_pos hp.pos
  exact Nat.ModEq.cancel_left_of_coprime (co.pow_left _)
    (Nat.ModEq.mul_left_cancel' pos.ne' v)

def Clean (m A B p t : ℕ) : Prop :=
  ∀ i, i ≡ t [MOD p^(level m p+1)] →
    ∀ d, 0 < d → p^(level m p+1) ∣ q B d →
      ∀ x, x < 2*m → ¬ A+B*i ≡ x [MOD d]

theorem lift {m B p : ℕ} (hp : p.Prime) (hm : 0 < m) (hb : 0 < B) (A j : ℕ) :
    ∃ t, t ≡ j [MOD p^level m p] ∧ Clean m A B p t := by
  by_cases safe : Clean m A B p j
  · exact ⟨j,Nat.ModEq.refl _,safe⟩
  let u := p^level m p
  have big : 2*m < u := (power hp hm).1
  have pos : 0 < u := by omega
  have pv : u ∣ p^(level m p+1) := by rw [pow_succ];exact dvd_mul_right _ _
  have sh : j+u ≡ j [MOD u] := by simp [Nat.ModEq]
  refine ⟨j+u,sh,?_⟩
  intro i ei d hd dv x hx hi
  unfold Clean at safe
  push Not at safe
  obtain ⟨k,ek,D,hD,Dv,y,hy,hk⟩ := safe
  have co : i ≡ k [MOD u] := ((ei.of_dvd pv).trans sh).trans (ek.of_dvd pv).symm
  have ae := (co.mul_left B).add_left A
  have eq : x ≡ y [MOD u] := by
    have ud : u ∣ d := dvd_trans (dvd_trans pv dv) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d B))
    have uD : u ∣ D := dvd_trans (dvd_trans pv Dv) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left D B))
    exact ((hi.of_dvd ud).symm.trans ae).trans (hk.of_dvd uD)
  have same : x = y := by
    change x%u = y%u at eq
    rwa [Nat.mod_eq_of_lt (by omega : x < u),Nat.mod_eq_of_lt (by omega : y < u)] at eq
  subst y
  have fail := (ei.symm.trans (common hp hb hd hD (Nat.succ_pos _) dv Dv hi hk)).trans ek
  have z : u ≡ 0 [MOD p^(level m p+1)] :=
    Nat.ModEq.add_left_cancel' j (by simpa using fail)
  have dd := Nat.dvd_of_mod_eq_zero (show u % p^(level m p+1) = 0 by simpa [Nat.ModEq] using z)
  have le := Nat.le_of_dvd pos dd
  rw [pow_succ] at le
  have z' := Nat.mul_lt_mul_of_pos_left hp.one_lt pos
  rw [Nat.mul_one] at z'
  exact Nat.not_le_of_gt z' le

theorem prescribe {m B : ℕ} {U : Finset ℕ}
    (hp : ∀ p ∈ U, Nat.Prime p) (hm : 0 < m) (hb : 0 < B) (A j : ℕ) :
    ∃ a, a < M m U ∧ ∀ t p, p ∈ U →
      (a + M m U*t ≡ j [MOD p^level m p]) ∧ Clean m A B p (a+M m U*t) := by
  classical
  have ex : ∀ p : ℕ, ∃ a, p ∈ U → (a ≡ j [MOD p^level m p] ∧ Clean m A B p a) := by
    intro p
    by_cases h : p ∈ U
    · obtain ⟨a,e,z⟩ := lift (hp p h) hm hb A j
      exact ⟨a,fun _ => ⟨e,z⟩⟩
    exact ⟨0,fun a => (h a).elim⟩
  choose f hf using ex
  let g := fun p => p^(level m p+1)
  have pos (p) (e : p ∈ U) : g p ≠ 0 := (Nat.pow_pos (hp p e).pos).ne'
  have pw : Set.Pairwise (U : Set ℕ) (Function.onFun Nat.Coprime g) := by
    intro p h q k ne
    exact (((Nat.coprime_primes (hp p h) (hp q k)).mpr ne).pow_left _).pow_right _
  let a := Nat.chineseRemainderOfFinset f g U pos pw
  refine ⟨a.val,Nat.chineseRemainderOfFinset_lt_prod f g pos pw,?_⟩
  intro t p mem
  have dv : g p ∣ M m U := Finset.dvd_prod_of_mem g mem
  have c : a.val + M m U*t ≡ a.val [MOD g p] := by
    simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv t)]
  have e := c.trans (a.property p mem)
  obtain ⟨b,w⟩ := hf p mem
  refine ⟨(e.of_dvd (by unfold g;rw [pow_succ];exact dvd_mul_right _ _)).trans b,?_⟩
  exact fun i h => w i (h.trans e)


theorem join {Q i j : ℕ} (hq : 0 < Q)
    (h : ∀ p ∈ Q.primeFactors, i ≡ j [MOD p^(Q.factorization p)]) :
    i ≡ j [MOD Q] := by
  have aux (a b : ℕ) (lt : a < b)
      (e : ∀ p ∈ Q.primeFactors, a ≡ b [MOD p^(Q.factorization p)]) :
      a ≡ b [MOD Q] := by
    apply (Nat.modEq_iff_dvd' lt.le).mpr
    apply (Nat.factorization_prime_le_iff_dvd hq.ne' (by omega)).mp
    intro p hp
    by_cases d : p ∣ Q
    · apply (hp.pow_dvd_iff_le_factorization (by omega : b-a ≠ 0)).mp
      exact (e p (Nat.mem_primeFactors.mpr ⟨hp,d,hq.ne'⟩)).dvd'
    simp [Nat.factorization_eq_zero_of_not_dvd d]
  rcases lt_trichotomy i j with lt|eq|gt
  · exact aux i j lt h
  · exact eq ▸ Nat.ModEq.refl _
  · exact (aux j i gt (fun p a => (h p a).symm)).symm

theorem protect {A B x d i j m : ℕ} {U : Finset ℕ}
    (hd : 0 < d) (hx : x < 2*m) (ho : ¬ A+B*j ≡ x [MOD d])
    (pre : ∀ p ∈ U, (i ≡ j [MOD p^level m p]) ∧ Clean m A B p i)
    (all : (q B d).primeFactors ⊆ U) :
    ¬ A+B*i ≡ x [MOD d] := by
  intro hit
  have e : i ≡ j [MOD q B d] := by
    apply join (positive B hd)
    intro p h
    obtain ⟨eq,clean⟩ := pre p (all h)
    by_cases k : (q B d).factorization p ≤ level m p
    · exact eq.of_dvd (pow_dvd_pow p k)
    have dv := ((Nat.mem_primeFactors.mp h).1.pow_dvd_iff_le_factorization
      (positive B hd).ne').mpr (show level m p + 1 ≤ (q B d).factorization p by omega)
    exact (clean i (Nat.ModEq.refl _) d hd dv x hx hit).elim
  have lifted : A+B*i ≡ A+B*j [MOD d] := by
    let g := d.gcd B
    have eq := e.mul_left' g
    have h1 : g * q B d = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    rw [h1] at eq
    have eq' := eq.mul_left (B/g)
    rw [← mul_assoc,← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right d B)] at eq'
    exact eq'.add_left _
  exact ho (lifted.symm.trans hit)

def residual (B d : ℕ) (U : Finset ℕ) :=
  ∏ p ∈ (q B d).primeFactors \ U, p


theorem support {B d : ℕ} (hd : 0 < d) {U : Finset ℕ} :
    residual B d U ∣ q B d ∧ Outside (q B d) U (residual B d U) := by
  have sub : (q B d).primeFactors \ U ⊆ (q B d).primeFactors := sdiff_subset
  have dv : residual B d U ∣ q B d := by
    apply dvd_trans _ (Nat.prod_primeFactors_dvd _)
    exact Finset.prod_dvd_prod_of_subset _ _ (fun i => i) sub
  refine ⟨dv,Nat.pos_of_dvd_of_pos dv (positive _ hd),?_⟩
  intro p hp
  constructor
  · intro h
    refine ⟨dvd_trans h dv,?_⟩
    intro hU
    apply (hp.coprime_iff_not_dvd.mp ?_) h
    apply Nat.coprime_prod_right_iff.mpr
    intro b hb
    obtain ⟨prime,nu⟩ := mem_sdiff.mp hb
    exact (Nat.coprime_primes hp (Nat.mem_primeFactors.mp prime).1).mpr (by
      intro e; exact nu (e ▸ hU))
  · rintro ⟨dv,n⟩
    have u := Nat.mem_primeFactors.mpr ⟨hp,dv,(positive _ hd).ne'⟩
    exact Finset.dvd_prod_of_mem (fun x => x) (mem_sdiff.mpr ⟨u,n⟩)

theorem unit {p m : ℕ} {U : Finset ℕ} (pr : ∀ p ∈ U, Nat.Prime p)
    (hp : p.Prime) (h : p ∉ U) : p.Coprime (M m U) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro b hb
  exact ((Nat.coprime_primes hp (pr b hb)).mpr (fun e => h (e ▸ hb))).pow_right _

theorem coprime {B d m : ℕ} {U : Finset ℕ} (pr : ∀ p ∈ U, Nat.Prime p) :
    (residual B d U).Coprime (M m U) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p h
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  exact unit pr (Nat.mem_primeFactors.mp u).1 v

theorem supported {B d : ℕ} {U : Finset ℕ} (hd : 0 < d)
    (one : residual B d U = 1) : (q B d).primeFactors ⊆ U := by
  intro p hp
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  by_contra n
  have h := ((support (B:=B) (U:=U) hd).2.2 p pr).mpr ⟨dv,n⟩
  rw [one] at h
  exact pr.ne_one (Nat.eq_one_of_dvd_one h)


theorem coincidence {A B x d i j : ℕ} (hd : 0 < d)
    (hi : A+B*i ≡ x [MOD d]) (hj : A+B*j ≡ x [MOD d]) :
    i ≡ j [MOD q B d] := by
  have h := (hi.trans hj.symm).add_left_cancel' A
  have g := Nat.gcd_pos_of_pos_left B hd
  apply Nat.ModEq.cancel_left_of_coprime (Nat.coprime_div_gcd_div_gcd g)
  apply Nat.ModEq.mul_left_cancel' g.ne'
  rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left d B),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right d B)]
  exact h

theorem one_class {A B d x a m : ℕ} {U : Finset ℕ} (pr : ∀ p ∈ U, Nat.Prime p) (hd : 0 < d) :
    ∃ b, ∀ t, A+B*(a+M m U*t) ≡ x [MOD d] → t ≡ b [MOD residual B d U] := by
  by_cases hit : ∃ t, A+B*(a+M m U*t) ≡ x [MOD d]
  · obtain ⟨b,hb⟩ := hit
    refine ⟨b,fun t ht => ?_⟩
    have e := coincidence hd ht hb
    exact Nat.ModEq.cancel_left_of_coprime (coprime pr)
      ((e.of_dvd (support hd).1).add_left_cancel' a)
  exact ⟨0,fun t h => (hit ⟨t,h⟩).elim⟩

theorem one_projection {A B x p m a : ℕ} {U : Finset ℕ}
    (pr : ∀ p ∈ U, Nat.Prime p) (hb : 0 < B) (hp : p.Prime) (nu : p ∉ U) :
    ∃ b, b < p ∧ ∀ d, 0 < d → p ∣ q B d → ∀ t, A+B*(a+M m U*t) ≡ x [MOD d] →
      t % p = b := by
  by_cases hit : ∃ d, 0 < d ∧ p ∣ q B d ∧ ∃ t, A+B*(a+M m U*t) ≡ x [MOD d]
  · obtain ⟨D,hD,H,v,w⟩ := hit
    refine ⟨v%p,Nat.mod_lt _ hp.pos,?_⟩
    intro d hd h t e
    have c := common hp hb hd hD (n:=1) (by decide) (by simpa) (by simpa) e w
    rw [pow_one] at c
    exact Nat.ModEq.cancel_left_of_coprime (unit pr hp nu) (c.add_left_cancel' a)
  exact ⟨0,hp.pos,fun d hd dv t h => (hit ⟨d,hd,dv,t,h⟩).elim⟩

end FixedResidue

namespace Cluster
open FixedResidue PrimeBudget IntervalSieve Finset

def palette (m : ℕ) (f : ℕ → ℕ → ℕ) (p : ℕ) :=
  (Icc (m + 1 - K m / 4) (m + K m / 4 - 1)).image (f p)

theorem few (m : ℕ) (f : ℕ → ℕ → ℕ) (p : ℕ) :
    2*(palette m f p).card ≤ K m := by
  have h := Finset.card_image_le (f:=f p) (s:=Icc (m+1-K m/4) (m+K m/4-1))
  rw [Nat.card_Icc] at h
  unfold palette
  by_cases b : m = 0
  · subst m;simp [K]
  omega

def add (p b : ℕ) : List Test → List Test
  | [] => [(p,{b})]
  | (u,S)::l => if p = u then (u,insert b S)::l else (u,S)::add p b l

def merges : List (ℕ × ℕ) → List Test
  | [] => []
  | (p,b)::l => add p b (merges l)

def fits (m : ℕ) (f : ℕ → ℕ → ℕ) (d : Test) :=
  Nat.Prime d.1 ∧ K m < d.1 ∧ d.2 ⊆ palette m f d.1 ∧ ∀ b ∈ d.2, b < d.1

def fitsOne (m : ℕ) (f : ℕ → ℕ → ℕ) (d : ℕ × ℕ) :=
  Nat.Prime d.1 ∧ K m < d.1 ∧ d.2 ∈ palette m f d.1 ∧ d.2 < d.1

theorem projects (p b : ℕ) (l : List Test) :
    (add p b l).map Prod.fst = if p ∈ l.map Prod.fst then l.map Prod.fst
      else (l.map Prod.fst).concat p := by
  induction l with
  | nil => simp [add]
  | cons d l ih =>
    obtain ⟨u,S⟩ := d
    by_cases h : p = u
    · simp [add,h]
    simp [add,h,ih]
    split <;> simp_all

theorem weight (p b : ℕ) (l : List Test) :
    wt (add p b l) ≤ wt l + 1 := by
  induction l with
  | nil => simp [add,wt]
  | cons d l ih =>
    obtain ⟨u,S⟩ := d
    rw [add]
    split <;> simp only [wt]
    · have := Finset.card_insert_le b S;omega
    omega

theorem avoid {p b i : ℕ} {l : List Test} (h : Safe (add p b l) i) :
    i % p ≠ b ∧ Safe l i := by
  induction l with
  | nil => simpa [Safe,add] using h
  | cons d l ih =>
    obtain ⟨u,S⟩ := d
    by_cases e : p = u
    · subst u
      simp only [Safe,add,↓reduceIte,List.forall_mem_cons,mem_insert] at h ⊢
      tauto
    rw [add,ite_eq_right e] at h
    obtain ⟨bad,s⟩ := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    exact ⟨bad, List.forall_mem_cons.mpr ⟨h _ List.mem_cons_self,s⟩⟩


theorem fit_add {m : ℕ} {f : ℕ → ℕ → ℕ} {p b : ℕ} {l : List Test}
    (h : fitsOne m f (p,b)) (hl : ∀ d ∈ l, fits m f d) :
    ∀ d ∈ add p b l, fits m f d := by
  obtain ⟨hp,hk,hs,hb⟩ := h
  induction l with
  | nil =>
    simp only [add,List.forall_mem_singleton]
    exact ⟨hp,hk,singleton_subset_iff.mpr hs,by simpa⟩
  | cons d l ih =>
    obtain ⟨u,S⟩ := d
    obtain ⟨g,t⟩ := List.forall_mem_cons.mp hl
    rw [add]
    split
    · rename_i e;subst u
      obtain ⟨_,_,sub,le⟩ := g
      refine List.forall_mem_cons.mpr ⟨⟨hp,hk,insert_subset hs sub,?_⟩,t⟩
      intro x hx
      rcases mem_insert.mp hx with rfl|e
      · exact hb
      exact le _ e
    exact List.forall_mem_cons.mpr ⟨g,ih t⟩

theorem collect {m : ℕ} {f : ℕ → ℕ → ℕ} {w : List (ℕ × ℕ)}
    (h : ∀ d ∈ w, fitsOne m f d) :
    wt (merges w) ≤ w.length ∧ ((merges w).map Prod.fst).Nodup ∧
    (∀ d ∈ merges w, fits m f d) ∧
    ∀ i, Safe (merges w) i → ∀ d ∈ w, i%d.1 ≠ d.2 := by
  induction w with
  | nil => simp [merges,wt]
  | cons d w ih =>
    obtain ⟨p,b⟩ := d
    obtain ⟨e,hs⟩ := List.forall_mem_cons.mp h
    obtain ⟨u,v,t,a⟩ := ih hs
    rw [merges]
    refine ⟨(weight _ _ _).trans (by simp;omega),?_,fit_add e t,?_⟩
    · rw [projects];split
      · exact v
      · rename_i h
        rw [List.concat_eq_append,List.nodup_append]
        refine ⟨v,by simp,?_⟩
        intro x hx y hy eq
        have := List.mem_singleton.mp hy
        subst x;subst y;exact h hx
    · intro i hi
      obtain ⟨first,rem⟩ := avoid hi
      exact List.forall_mem_cons.mpr ⟨first,a i rem⟩

theorem total_mass {m : ℕ} (hm : 256 ≤ m) {f : ℕ → ℕ → ℕ} {l : List Test}
    (fit : ∀ d ∈ l, fits m f d) : mass l ≤ (wt l:ℝ)/K m := by
  induction l with
  | nil => simp [mass,wt]
  | cons d l ih =>
    obtain ⟨p,S⟩ := d
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp fit
    rw [wt,mass,Nat.cast_add,add_div]
    have pos : 0 < K m := by have := (sizes hm).2.1;omega
    exact add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (Nat.cast_le.mpr u.2.1.le)) (ih v)


theorem survive {m : ℕ} (hm : 256 ≤ m) {f : ℕ → ℕ → ℕ} {w z : List (ℕ × ℕ)}
    (h : ∀ d ∈ w, fitsOne m f d) (cost : w.length ≤ m)
    (big : ∀ d ∈ z, 16*m^2 < d.1) (num : z.length ≤ m) :
    ∃ i, i < (m+1)^(2*S m+5) ∧ (∀ d ∈ w, i%d.1 ≠ d.2) ∧
      ∀ d ∈ z, i%d.1 ≠ d.2%d.1 := by
  obtain ⟨u,nodup,fit,avoidall⟩ := collect h
  have pre : ∀ d ∈ merges w, d.1.Prime ∧ 4 ≤ d.1 ∧ ∀ b ∈ d.2, b < d.1 := by
    intro d hd
    obtain ⟨pr,hk,_,le⟩ := fit d hd
    exact ⟨pr,by have := (sizes hm).2.1;omega,le⟩
  have pw : (merges w).Pairwise (fun x y => x.1.Coprime y.1) := by
    have nd : (merges w).Pairwise (fun x y => x.1 ≠ y.1) := List.pairwise_map.mp nodup
    exact nd.imp_of_mem (fun u v ne => (Nat.coprime_primes (fit _ u).1 (fit _ v).1).mpr ne)
  have half : ∀ d ∈ merges w, freq d ≤ 1/2 := by
    intro d hd
    obtain ⟨pr,hk,sub,_⟩ := fit d hd
    have pos : (0:ℝ) < d.1 := by exact_mod_cast pr.pos
    unfold freq
    rw [div_le_iff₀ pos]
    have eq : 2*d.2.card ≤ d.1 := by
      have r := card_le_card sub
      have := few m f d.1
      omega
    linarith [show (2:ℝ) * d.2.card ≤ d.1 by exact_mod_cast eq]
  have a := (total_mass hm fit).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (u.trans cost)) (Nat.cast_nonneg (K m)))
  obtain ⟨i,hi,h1,h2⟩ := LargeClasses.survivor (by omega : 0 < m) pre pw half (u.trans cost)
    a (depth hm).1 num big
  exact ⟨i,hi,avoidall _ h1,h2⟩

end Cluster

namespace ArithmeticWindow
open PrimeBudget FixedResidue Cluster Finset

abbrev Piece := ℕ × List ℕ

def Success (xs : List Piece) (y : ℕ) := ∀ b ∈ xs, ∀ a ∈ b.2, y%b.1 ≠ a%b.1

def size (xs : List Piece) := (xs.map fun b => b.2.length+1).sum

def centered (b : Piece) := 0 < b.1 ∧
  ∀ a ∈ b.2, a < b.1 ∧ (a ≤ b.2.length ∨ b.1-a ≤ b.2.length)

def bigs (m B : ℕ) : List Piece → List ℕ
  | [] => []
  | b::l => if K m < 4*(b.2.length+1) then q B b.1 :: bigs m B l else bigs m B l

theorem bill (m B : ℕ) (xs : List Piece) : (bigs m B xs).length*K m ≤ 4*size xs := by
  induction xs with
  | nil => simp [bigs,size]
  | cons b l ih =>
    rw [bigs,show size (b::l) = b.2.length+1+size l by simp [size]]
    split
    · rw [List.length_cons,add_mul,one_mul];omega
    omega

def encode (m : ℕ) (b : Piece) (a : ℕ) :=
  if a ≤ b.2.length then m+a else m-(b.1-a)

theorem shifted {m a : ℕ} {b : Piece} (h : centered b) (len : b.2.length < m)
    (ha : a ∈ b.2) :
    encode m b a < 2*m ∧ encode m b a ≤ m+b.2.length ∧ m ≤ encode m b a+b.2.length ∧
    ∀ y, m+y ≡ encode m b a [MOD b.1] ↔ y ≡ a [MOD b.1] := by
  obtain ⟨small,hx⟩ := h.2 a ha
  have eq : m+a ≡ encode m b a [MOD b.1] := by
    unfold encode
    split
    · exact Nat.ModEq.refl _
    · change (m+a)%b.1 = (m-(b.1-a))%b.1
      rw [show m+a = m-(b.1-a)+b.1 by omega,Nat.add_mod_right]
  refine ⟨?_,?_,?_,fun y => ⟨fun u => (u.trans eq.symm).add_left_cancel' m,
    fun u => (u.add_left m).trans eq⟩⟩
  all_goals unfold encode;split <;> omega

def represents (m A B a : ℕ) (U : Finset ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ p, p.Prime → p ∉ U → ∀ x, f p x < p ∧
    ∀ d, 0 < d → p ∣ q B d → ∀ t, m+A+B*(a+M m U*t) ≡ x [MOD d] → t%p = f p x

theorem projection {m A B a : ℕ} {U : Finset ℕ} (hb : 0 < B)
    (pr : ∀ p ∈ U, Nat.Prime p) : ∃ f, represents m A B a U f := by
  classical
  have aux : ∀ p x : ℕ, ∃ b, p.Prime → p ∉ U → b < p ∧
      ∀ d, 0 < d → p ∣ q B d → ∀ t, m+A+B*(a+M m U*t) ≡ x [MOD d] → t%p = b := by
    intro p x
    by_cases h : p.Prime ∧ p ∉ U
    · obtain ⟨b,u⟩ := one_projection (m:=m) (x:=x) (A:=m+A) (a:=a) pr hb h.1 h.2
      exact ⟨b,fun _ _ => u⟩
    exact ⟨0,fun v n => (h ⟨v,n⟩).elim⟩
  choose f hf using aux
  exact ⟨f,fun p hp nu x => hf p x hp nu⟩


def ok (w z : List (ℕ × ℕ)) (t : ℕ) :=
  (∀ d ∈ w, t%d.1 ≠ d.2) ∧ ∀ d ∈ z, t%d.1 ≠ d.2%d.1

def Plan (m A B a : ℕ) (U : Finset ℕ) (f : ℕ → ℕ → ℕ) (xs : List Piece) :=
  ∃ w z : List (ℕ × ℕ), w.length + z.length ≤ size xs ∧
    (∀ d ∈ w, fitsOne m f d) ∧ (∀ d ∈ z, 16*m^2 < d.1) ∧
    ∀ t, ok w z t → Success xs (A+B*(a+M m U*t))

theorem piece {m A B a j : ℕ} {U : Finset ℕ} {b : Piece} {f : ℕ → ℕ → ℕ}
    (h : centered b) (len : b.2.length < m) (source : ∀ x ∈ b.2, (A+B*j)%b.1 ≠ x%b.1)
    (base : (K m).primesLE ⊆ U) (pr : ∀ p ∈ U, Nat.Prime p)
    (fixed : ∀ t p, p ∈ U → (a+M m U*t ≡ j [MOD p^level m p]) ∧
      Clean m (m+A) B p (a+M m U*t)) (proj : represents m A B a U f)
    (sat : K m < 4*(b.2.length+1) → ∀ r, Outside (q B b.1) U r → r=1 ∨ 16*m^2 < r) :
    Plan m A B a U f [b] := by
  let r := residual B b.1 U
  have sup : Outside (q B b.1) U r := (support h.1).2
  have lift_hit (t x) (hx : x ∈ b.2)
      (e : (A+B*(a+M m U*t))%b.1 = x%b.1) :
      m+A+B*(a+M m U*t) ≡ encode m b x [MOD b.1] := by
    rw [add_assoc]
    exact ((shifted h len hx).2.2.2 _).mpr e
  by_cases one : r = 1
  · refine ⟨[],[],by simp,by simp,by simp,?_⟩
    intro t _
    refine List.forall_mem_singleton.mpr ?_
    intro x hx e
    have bad : ¬ m+A+B*j ≡ encode m b x [MOD b.1] := by
      rw [add_assoc]
      exact fun y => source x hx (((shifted h len hx).2.2.2 _).mp y)
    exact protect h.1 (shifted h len hx).1 bad (fixed t) (supported h.1 one) (lift_hit t x hx e)
  by_cases large : K m < 4*(b.2.length+1)
  · have big := (sat large r sup).resolve_left one
    have aux (x : ℕ) := one_class (B:=B) (A:=m+A) (a:=a) (m:=m) (x:=encode m b x) pr h.1
    choose g hg using aux
    refine ⟨[],b.2.map (fun x => (r,g x)),by simp [size],by simp,?_,?_⟩
    · simpa using (show ∀ _x ∈ b.2, 16*m^2 < r from fun _ _ => big)
    intro t pass
    refine List.forall_mem_singleton.mpr ?_
    intro x hx e
    exact pass.2 (r,g x) (List.mem_map.mpr ⟨x,hx,rfl⟩) (hg x t (lift_hit t x hx e))
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨pd,nu⟩ := (sup.2 p hp).mp dv
  have high : K m < p := Nat.lt_of_not_ge fun le => nu (base (Nat.mem_primesLE.mpr ⟨le,hp⟩))
  refine ⟨b.2.map (fun x => (p,f p (encode m b x))),[],by simp [size],?_,by simp,?_⟩
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    have hs := shifted h len hx
    refine ⟨hp,high,?_,(proj p hp nu _).1⟩
    exact mem_image.mpr ⟨encode m b x,mem_Icc.mpr (by constructor <;> omega),rfl⟩
  · intro t pass
    refine List.forall_mem_singleton.mpr ?_
    intro x hx e
    exact pass.1 (p,f p (encode m b x)) (List.mem_map.mpr ⟨x,hx,rfl⟩)
      ((proj p hp nu _).2 _ h.1 pd _ (lift_hit t x hx e))


theorem assemble {m A B a j : ℕ} {U : Finset ℕ} {xs : List Piece} {f : ℕ → ℕ → ℕ}
    (h : ∀ b ∈ xs, centered b) (len : size xs ≤ m) (source : Success xs (A+B*j))
    (base : (K m).primesLE ⊆ U) (pr : ∀ p ∈ U, Nat.Prime p)
    (fixed : ∀ t p, p ∈ U → (a+M m U*t ≡ j [MOD p^level m p]) ∧
      Clean m (m+A) B p (a+M m U*t)) (proj : represents m A B a U f)
    (sat : Settled m (bigs m B xs) U) : Plan m A B a U f xs := by
  induction xs with
  | nil => exact ⟨[],[],by simp,by simp,by simp,by simp [Success]⟩
  | cons b l ih =>
    have eq : size (b::l) = b.2.length+1+size l := by simp [size]
    have rem : Settled m (bigs m B l) U := by
      intro d hd
      apply sat d
      rw [bigs];split <;> simp [hd]
    obtain ⟨w,z,le,hw,hz,good⟩ := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
      (by omega) (fun _ e => source _ (List.mem_cons_of_mem _ e)) rem
    obtain ⟨v,y,c,hv,hy,g⟩ := piece (h b List.mem_cons_self) (by omega)
      (source _ List.mem_cons_self) base pr fixed proj (fun large =>
        sat _ (by rw [bigs,ite_eq_left large];exact List.mem_cons_self))
    refine ⟨v++w,y++z,?_,List.forall_mem_append.mpr ⟨hv,hw⟩,
      List.forall_mem_append.mpr ⟨hy,hz⟩,?_⟩
    · simp [size] at c
      simp only [List.length_append]
      omega
    intro t ht
    obtain ⟨x1,x2⟩ := List.forall_mem_append.mp ht.1
    obtain ⟨y1,y2⟩ := List.forall_mem_append.mp ht.2
    exact List.forall_mem_cons.mpr ⟨g t ⟨x1,y1⟩ b List.mem_cons_self,good t ⟨x2,y2⟩⟩

theorem first {m A B j : ℕ} {xs : List Piece} (hm : 256 ≤ m) (hb : 0 < B)
    (h : ∀ b ∈ xs, centered b) (len : size xs ≤ m) (source : Success xs (A+B*j)) :
    ∃ i : ℕ, (i:ℝ) < Real.exp (700*√((m:ℝ)*Real.log m)) ∧ Success xs (A+B*i) := by
  obtain ⟨U,base,pr,_,sat,mp,_,bound⟩ := PrimeBudget.select hm (bigs m B xs)
    ((bill m B xs).trans (Nat.mul_le_mul_left 4 len))
  have hp : ∀ p ∈ U, Nat.Prime p := fun _ e => (pr _ e).1
  obtain ⟨a,ha,fix⟩ := prescribe hp (by omega : 0 < m) hb (m+A) j
  obtain ⟨f,hf⟩ := projection (m:=m) (A:=A) (a:=a) hb hp
  obtain ⟨w,z,c,fit,large,ok'⟩ := assemble h len source base hp fix hf sat
  obtain ⟨t,ht,p,q⟩ := survive hm fit (by omega) large (by omega)
  refine ⟨a+M m U*t,?_,ok' t ⟨p,q⟩⟩
  have lt := Nat.mul_le_mul_left (M m U) ht
  rw [Nat.mul_succ] at lt
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) bound

end ArithmeticWindow
