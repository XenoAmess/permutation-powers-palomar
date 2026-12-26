module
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
