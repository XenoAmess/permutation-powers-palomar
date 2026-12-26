module
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section

namespace Rates

def L (D : Finset ℕ) (x : ℝ) := ∑ d ∈ D, x^d

def Q (D : Finset ℕ) (x : ℝ) := 1 - L D x

def terms (D E : Finset ℕ) (h : ℕ) : ℝ → ℝ :=
  ∑ j ∈ Finset.range h, (L E)^j / (Q D)^(j+1)


private theorem an (D : Finset ℕ) (r : ℝ) : AnalyticAt ℝ (L D) r := by
  unfold L
  induction D using Finset.induction_on with
  | empty => simp; exact analyticAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (analyticAt_id.pow i).add ih

theorem increasing {D : Finset ℕ} (one : 1 ∈ D) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    L D x < L D y := by
  exact Finset.sum_lt_sum (fun _ _ => pow_le_pow_left₀ hx h.le _)
    ⟨1,one,by simpa using h⟩

theorem root {D : Finset ℕ} (one : 1 ∈ D) (pos : ∀ d ∈ D, 0 < d) (card : 2 ≤ D.card) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ L D r = 1 ∧ ∀ s : ℝ, 0 < s → L D s = 1 → s = r := by
  have c : Continuous (L D) := continuous_iff_continuousAt.mpr fun x => (an D x).continuousAt
  have z : L D 0 = 0 := Finset.sum_eq_zero fun i hi => zero_pow (pos i hi).ne'
  have o : 1 < L D 1 := by
    simp only [L,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show 1 < D.card by omega)
  obtain ⟨r,hr,v⟩ := intermediate_value_Ioo (show (0:ℝ) ≤ 1 by norm_num) c.continuousOn
    (show 1 ∈ Set.Ioo (L D 0) (L D 1) from ⟨by rw [z];norm_num,o⟩)
  refine ⟨r,hr.1,hr.2,v,?_⟩
  intro s hs e
  rcases lt_trichotomy s r with lt|eq|gt
  · exact False.elim ((increasing one hs.le lt).ne (e.trans v.symm))
  · exact eq
  · exact False.elim ((increasing one hr.1.le gt).ne (v.trans e.symm))

theorem strict {D E : Finset ℕ} (sub : D ⊂ E)
    {r s : ℝ} (hr : 0 < r) (a : L D r = 1) (b : L E s = 1) : s < r := by
  have ne : (E \ D).Nonempty := Finset.sdiff_nonempty.mpr sub.2
  have bigger : L D r < L E r := by
    unfold L
    rw [← Finset.sum_sdiff sub.1 (f:=fun i => r^i)]
    exact lt_add_of_pos_left _ (Finset.sum_pos (fun i _ => pow_pos hr i) ne)
  apply lt_of_not_ge
  intro h
  have le : L E r ≤ L E s := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hr.le h i
  exact bigger.not_ge (by rwa [a,← b])

theorem disk {D : Finset ℕ} (one : 1 ∈ D) {r : ℝ} (val : L D r ≤ 1)
    {z : ℂ} (small : ‖z‖ ≤ r) (hz : (∑ d ∈ D, z^d) = 1) : z = (r:ℂ) := by
  have re : (∑ d ∈ D, (z^d).re) = 1 := by rw [← Complex.re_sum,hz]; rfl
  have le (d : ℕ) (_ : d ∈ D) : (z^d).re ≤ r^d :=
    (Complex.re_le_norm _).trans (by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) small d)
  have eq : z.re = r := by
    refine le_antisymm ((Complex.re_le_norm _).trans small) (le_of_not_gt ?_)
    intro h
    have lt := Finset.sum_lt_sum le ⟨1,one,by simpa using h⟩
    rw [re] at lt
    exact val.not_gt lt
  have im : z.im = 0 := Complex.abs_re_eq_norm.mp (by
    rw [eq,abs_of_nonneg ((norm_nonneg _).trans small)]
    exact le_antisymm (eq ▸ Complex.re_le_norm z) small)
  exact Complex.ext eq im

theorem simple {D : Finset ℕ} (one : 1 ∈ D) {r : ℝ} (hr : 0 < r) (e : L D r = 1) :
    meromorphicOrderAt (Q D) r = 1 := by
  let a := ∑ i ∈ D, (i:ℝ)*r^(i-1)
  have pos : 0 < a := Finset.sum_pos' (fun i _ => by positivity) ⟨1,one,by simp⟩
  have h : HasDerivAt (L D) a r :=
    HasDerivAt.fun_sum (u:=D) (A:=fun i x => x^i) (A':=fun i => (i:ℝ)*r^(i-1))
       (fun i _ => hasDerivAt_pow i r)
  have der : HasDerivAt (Q D) (-a) r := h.const_sub 1
  have q : AnalyticAt ℝ (Q D) r := analyticAt_const.sub (an D r)
  rw [q.meromorphicOrderAt_eq,q.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (show Q D r = 0 by simp [Q,e]) (by rw [der.deriv];exact neg_ne_zero.mpr pos.ne')]
  rfl


theorem order {D E : Finset ℕ} (one : 1 ∈ D) (ne : E.Nonempty) {r : ℝ} (hr : 0 < r)
    (e : L D r = 1) {h : ℕ} (hh : 0 < h) :
    meromorphicOrderAt (terms D E h) r = (↑(-(h:ℤ)) : WithTop ℤ) := by
  have q : AnalyticAt ℝ (Q D) r := analyticAt_const.sub (an D r)
  have a := an E r
  have v : 0 < L E r := Finset.sum_pos (fun i _ => pow_pos hr i) ne
  have unit : meromorphicOrderAt (L E) r = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero a.meromorphicAt).mp
      ⟨_,v.ne',a.continuousAt.continuousWithinAt.tendsto⟩
  have ord (j : ℕ) : meromorphicOrderAt ((L E)^j / (Q D)^(j+1)) r =
      (↑(-((j+1:ℕ):ℤ)) : WithTop ℤ) := by
    rw [meromorphicOrderAt_div (a.pow j).meromorphicAt (q.pow (j+1)).meromorphicAt,
      meromorphicOrderAt_pow a.meromorphicAt,meromorphicOrderAt_pow q.meromorphicAt,
      unit,simple one hr e]
    simp
  have mero (j : ℕ) : MeromorphicAt (terms D E j) r := by
    induction j with
    | zero => simp [terms];fun_prop
    | succ j ih =>
      unfold terms
      rw [Finset.sum_range_succ]
      exact ih.add ((a.pow j).meromorphicAt.div (q.pow (j+1)).meromorphicAt)
  induction h with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simpa [terms] using ord 0
    | succ i =>
      have old := ih (by omega)
      have eq : terms D E (i+1+1) = terms D E (i+1) + (L E)^(i+1) / (Q D)^(i+1+1) :=
        Finset.sum_range_succ _ _
      rw [eq,meromorphicOrderAt_add_eq_right_of_lt (mero (i+1)),ord]
      rw [ord,old,WithTop.coe_lt_coe]
      omega

end Rates
