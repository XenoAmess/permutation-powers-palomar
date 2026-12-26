module
public import PowerTests
public import Factors

@[expose] public section
noncomputable section
namespace Ordinary
open scoped PowerSeries
open Classical Series Factors

def val (f : Series.Seq) (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n+1), (f n k : ℝ)
def series (f : Series.Seq) : ℝ⟦X⟧ := PowerSeries.mk (val f)
def Proper (f : Series.Seq) := ∀ n k, n < k → f n k = 0

variable {α : Type} (step : α → ℕ → α) (acc : α → Prop)

theorem proper (s : α) : Proper (count step acc s) := by
  intro n k lt
  have h : words step acc s n k = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨p,e,l,haccept⟩ := mem_words.mp hw
    have a : w.length ≤ w.sum := by
      clear e l hw haccept
      induction w with
      | nil => simp
      | cons d w ih =>
        rw [List.forall_mem_cons] at p
        simp only [List.length_cons,List.sum_cons]
        have hdp := p.1
        have hl := ih p.2
        omega
    omega
  simp [Series.count,h]

theorem plus_val (f g : Series.Seq) (n : ℕ) :
    val (Series.plus f g) n = val f n + val g n := by
  simp [val,Series.plus,Finset.sum_add_distrib]

theorem shift_val {f : Series.Seq} (a : Proper f) {d n : ℕ} (hd : 0 < d) (le : d ≤ n) :
    val (shift d 1 f) n = val f (n-d) := by
  unfold val
  rw [Finset.sum_range_succ']
  simp [shift,le]
  apply Eq.symm
  apply Finset.sum_subset
  · exact Finset.range_mono (by omega)
  · intro k _ h
    rw [Finset.mem_range] at h
    rw [a _ _ (by omega),Int.cast_zero]


theorem val_range {f : Series.Seq} (a : Proper f) {n m : ℕ} (le : n ≤ m) :
    (∑ k ∈ Finset.range (m+1), (f n k : ℝ)) = val f n := by
  unfold val
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hk
  rw [Finset.mem_range] at hk
  rw [a _ _ (by omega),Int.cast_zero]

theorem shift_ordinary {f : Series.Seq} (a : Proper f) {d : ℕ} (hd : 0 < d) :
    series (shift d 1 f) = series f * PowerSeries.X^d := by
  ext n
  simp only [series,PowerSeries.coeff_mul_X_pow',PowerSeries.coeff_mk]
  split
  next h => exact shift_val a hd h
  next h => simp [val,shift,h]

theorem diff_ordinary {f : Series.Seq} (a : Proper f) :
    series (diff f) = series f * (1-PowerSeries.X) := by
  ext n
  rw [mul_sub,mul_one,← pow_one PowerSeries.X,map_sub,PowerSeries.coeff_mul_X_pow']
  simp only [series,diff,Series.minus,val,PowerSeries.coeff_mk,Int.cast_sub,Finset.sum_sub_distrib]
  split
  next h =>
    simp only [shift,h,zero_le, and_self,↓reduceIte,Nat.sub_zero]
    exact congrArg (_- ·) (val_range a (show n-1 ≤ n by omega))
  next h => simp [shift,h]

theorem proper_parts {f : ℕ → Series.Seq} (a : ∀ i, Proper (f i)) (m : ℕ) :
    Proper (pieces f m) := by
  induction m with
  | zero => intro n k _; rfl
  | succ m ih =>
    intro n k lt
    rw [pieces,Series.plus,ih n k lt,zero_add,shift]
    split
    · exact a _ _ _ (by omega)
    · rfl

theorem plus_series (f g : Series.Seq) :
    series (Series.plus f g) = series f + series g := by
  ext n
  simp [series,plus_val]

theorem sum_pieces {f : ℕ → Series.Seq} (a : ∀ i, Proper (f i)) (m : ℕ) :
    series (pieces f m) = ∑ d ∈ Finset.Icc 1 m, series (f d) * PowerSeries.X^d := by
  induction m with
  | zero =>
    ext n
    simp [series,pieces,val,Series.zero]
  | succ m ih =>
    rw [pieces,plus_series,ih,shift_ordinary (a _) (by omega),
      Finset.sum_Icc_succ_top (by omega)]

theorem all {f : ℕ → Series.Seq} (a : ∀ i, Proper (f i)) {T : ℕ}
    (ht : 0 < T) (stable : ∀ d, T ≤ d → f d = f T) :
    series (allParts f) = (∑ d ∈ Finset.Icc 1 (T-1), series (f d) * PowerSeries.X^d) +
      series (f T) * PowerSeries.X^T * (1-PowerSeries.X : ℝ⟦X⟧)⁻¹ := by
  have p : Proper (allParts f) := fun n k lt => proper_parts a n n k lt
  have q := congrArg series (Series.geometric f ht stable)
  rw [diff_ordinary p,plus_series,diff_ordinary (proper_parts a _),sum_pieces a,
    shift_ordinary (a T) ht] at q
  have c := congrArg (fun x : ℝ⟦X⟧ => x*(1-PowerSeries.X : ℝ⟦X⟧)⁻¹) q
  simpa only [add_mul,mul_assoc, PowerSeries.mul_inv_cancel (1-PowerSeries.X : ℝ⟦X⟧) (by simp),mul_one] using c

theorem start_series (p : Prop) :
    series (start p) = if p then 1 else 0 := by
  by_cases b : p
  · ext n
    simp only [series,start,b,↓reduceIte,val,delta,PowerSeries.coeff_mk,PowerSeries.coeff_one]
    by_cases e : n = 0 <;> simp [e]
  · ext n
    simp [series,start,b,val,Series.zero]

def F (s : α) := series (count step acc s)

theorem first (s : α) {T : ℕ} (ht : 0 < T) (stable : ∀ d, T ≤ d → step s d = step s T) :
    F step acc s = (if acc s then 1 else 0) +
      ((∑ d ∈ Finset.Icc 1 (T-1), F step acc (step s d) * PowerSeries.X^d) +
      F step acc (step s T) * PowerSeries.X^T * (1-PowerSeries.X : ℝ⟦X⟧)⁻¹) := by
  unfold F
  conv_lhs => rw [first_part,plus_series,start_series]
  rw [all (fun i => proper step acc (step s i)) ht (fun d hd => by rw [stable d hd])]

def keys (s : α) (T : ℕ) (t : α) :=
  (Finset.Icc 1 (T-1)).filter (fun d => step s d = t)

def W (s : α) (T : ℕ) (t : α) :=
  Factors.edge (keys step s T t) T (step s T = t)

theorem grouped (s : α) {T : ℕ} (ht : 0 < T) (stable : ∀ d, T ≤ d → step s d = step s T)
    (S : Finset α) (covers : ∀ d, 1 ≤ d → d ≤ T → step s d ∈ S) :
    F step acc s = (if acc s then 1 else 0) + ∑ t ∈ S, F step acc t * W step s T t := by
  rw [first step acc s ht stable]
  have a : ∑ t ∈ S, F step acc t * alphabet (keys step s T t) =
      ∑ d ∈ Finset.Icc 1 (T-1), F step acc (step s d) * PowerSeries.X^d := by
    simp only [alphabet,keys,Finset.mul_sum,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    have h := Finset.mem_Icc.mp hd
    simp [covers d h.1 (by omega)]
  have b := covers T ht le_rfl
  simp only [W,Factors.edge,mul_add,Finset.sum_add_distrib,a,mul_ite,mul_zero]
  simp [b,mul_assoc]

theorem no_zero (s : α) (T : ℕ) (t : α) : 0 ∉ keys step s T t := by simp [keys]

theorem no_words (s : α) (dead : ∀ w : List ℕ, (∀ d ∈ w, 0 < d) → ¬acc (w.foldl step s)) :
    F step acc s = 0 := by
  have nil (n k : ℕ) : words step acc s n k = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨p,_,_,g⟩ := mem_words.mp hw
    exact dead w p g
  ext n
  simp [F,series,val,count,nil]

theorem zero_weight {s t : α} {T : ℕ} (ht : 0 < T)
    (none : ∀ d, 1 ≤ d → d ≤ T → step s d ≠ t) : W step s T t = 0 := by
  have e : keys step s T t = ∅ := by
    ext d
    simp only [keys,Finset.mem_filter,Finset.mem_Icc,Finset.notMem_empty,iff_false]
    exact fun h => none d h.1.1 (by omega) h.2
  simp [W,Factors.edge,e,none T ht le_rfl,alphabet]

theorem decompose (s : α) {T : ℕ} (ht : 0 < T) (stable : ∀ d, T ≤ d → step s d = step s T)
    (S : Finset α) (covers : ∀ d, 1 ≤ d → d ≤ T → step s d ∈ S)
    (safe : acc s) (hs : s ∈ S) (nonloop : step s T ≠ s) :
    F step acc s = loops (keys step s T s) *
      (1 + ∑ t ∈ S.erase s, F step acc t * W step s T t) := by
  have eq := grouped step acc s ht stable S covers
  rw [← Finset.add_sum_erase _ _ hs] at eq
  have z : W step s T s = alphabet (keys step s T s) := by
    simp [W,Factors.edge,nonloop]
  simp only [z,safe,↓reduceIte] at eq
  have g : 1 + ∑ t ∈ S.erase s, F step acc t * W step s T t =
      (1-alphabet (keys step s T s))*F step acc s := by
    rw [sub_mul,one_mul,mul_comm (alphabet _),eq_sub_iff_add_eq]
    exact (by rw [add_assoc,add_comm (∑ t ∈ S.erase s, F step acc t * W step s T t)]; exact eq.symm)
  rw [g,← mul_assoc,loops_id (no_zero step s T s),one_mul]
end Ordinary
