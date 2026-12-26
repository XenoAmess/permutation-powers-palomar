module
public import Shape
public import Mathlib.RingTheory.PowerSeries.Inverse
@[expose] public section
noncomputable section
namespace Factors
open Polynomial Rates Shape
open scoped PowerSeries
open Classical

def letters (D : Finset ℕ) (r : ℝ) : ℝ[X] := ∑ d ∈ D, (C r*X)^d

def slope (D : Finset ℕ) (r : ℝ) : ℝ[X] :=
  ∑ d ∈ D, C (r^d) * ∑ i ∈ Finset.range d, X^i

variable {D : Finset ℕ} {r : ℝ}

theorem eval (D : Finset ℕ) (r : ℝ) : (letters D r).eval 1 = L D r := by
  simp [letters,L,eval_finsetSum]

theorem factor (e : L D r = 1) : 1 - letters D r = slope D r * (1-X) := by
  have eq : (1 : ℝ[X]) = ∑ d ∈ D, C (r^d) := by
    rw [← _root_.map_sum]
    change (1 : ℝ[X]) = C (L D r)
    rw [e,_root_.map_one]
  unfold letters slope
  nth_rw 1 [eq]
  rw [Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_assoc,geom_sum_mul_neg,mul_pow,← _root_.map_pow]
  ring

theorem slope_pos (hr : 0 < r) (one : 1 ∈ D) : 0 < (slope D r).eval 1 := by
  simp only [slope,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,Finset.sum_const,
    nsmul_eq_mul,mul_one,Finset.card_range]
  exact Finset.sum_pos' (fun i _ => by positivity) ⟨1,one,by simpa⟩

theorem root (hr : 0 < r) (one : 1 ∈ D) (le : L D r ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (zero : ((1-letters D r).map Complex.ofRealHom).eval z = 0) :
    z = 1 ∧ L D r = 1 := by
  have g : (∑ d ∈ D, ((r:ℂ)*z)^d) = 1 := by
    rw [eval_map] at zero
    apply Eq.symm
    simpa [letters,eval₂_finsetSum,eval₂_pow,eval₂_mul,sub_eq_zero] using zero
  have sm : ‖(r:ℂ)*z‖ ≤ r := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hz
  have u := Rates.disk one le sm g
  have a : z = 1 := mul_left_cancel₀ (show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne')
    (u.trans (mul_one _).symm)
  rw [a,mul_one] at g
  refine ⟨a,?_⟩
  unfold L
  exact_mod_cast g


theorem clear_slope (hr : 0 < r) (one : 1 ∈ D) (e : L D r = 1) :
    Clear r (slope D r) := by
  constructor
  · intro z hz h
    have g : ((1-letters D r).map Complex.ofRealHom).eval z = 0 := by
      rw [factor e,Polynomial.map_mul,eval_mul,h,zero_mul]
    have b := (root hr one e.le hz g).1
    subst z
    rw [eval_map] at h
    exact (slope_pos hr one).ne' (by simpa using h)
  · intro hr1
    subst r
    have card : D.card = 1 := by simpa [L] using e
    have eq := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr one)
      (show D.card ≤ ({1} : Finset ℕ).card by simp [card])
    rw [← eq]
    simp [slope]

theorem clear_subcritical (hr : 0 < r) (one : D.Nonempty → 1 ∈ D) (lt : L D r < 1) :
    Clear r (1-letters D r) := by
  rcases D.eq_empty_or_nonempty with h|h
  · subst D
    simpa [letters] using Clear.one r
  refine ⟨fun z hz g => lt.ne (root hr (one h) lt.le hz g).2,?_⟩
  intro e
  subst r
  have c : 1 ≤ (D.card:ℝ) := by exact_mod_cast h.card_pos
  have t : (D.card:ℝ) < 1 := by simpa [L] using lt
  exact (t.not_ge c).elim

theorem loop {A : ℝ⟦X⟧} (hr : 0 < r) (one : D.Nonempty → 1 ∈ D)
    (le : L D r ≤ 1)
    (e : A * ((1-letters D r : ℝ[X]) : ℝ⟦X⟧) = 1) :
    Form r (if L D r = 1 then 1 else 0) A := by
  split
  next h =>
    have a := one (Finset.ne_empty_iff_nonempty.mp (by intro he; simp [he,L] at h))
    refine ⟨1,slope D r,clear_slope hr a h,?_,?_⟩
    · rw [eval_one]; exact div_pos one_pos (slope_pos hr a)
    · rw [factor h,coe_mul,coe_sub,coe_one,coe_X,← mul_assoc] at e
      rw [pow_one,coe_one,e]
  next h =>
    refine ⟨1,1-letters D r,clear_subcritical hr one (lt_of_le_of_ne le h),?_,?_⟩
    · rw [eval_one,eval_sub,eval_one,eval]
      exact div_pos one_pos (sub_pos.mpr (lt_of_le_of_ne le h))
    · rw [coe_one,pow_zero,mul_one,e]

theorem clear_linear (hr : 0 < r) (lt : r < 1) : Clear r (1-C r*X) := by
  simpa [letters] using clear_subcritical (D:={1}) hr (by simp) (by simpa [L])

theorem tail {A : ℝ⟦X⟧} {T : ℕ} (hr : 0 < r) (le : r ≤ 1)
    (e : A * ((1-C r*X : ℝ[X]) : ℝ⟦X⟧) =
      ((letters D r * (1-C r*X) + (C r*X)^T : ℝ[X]) : ℝ⟦X⟧)) :
    Form r (if r = 1 then 1 else 0) A := by
  let P := letters D r * (1-C r*X) + (C r*X)^T
  have v : 0 < P.eval 1 := by
    simp only [P,eval_add,eval_mul,eval_sub,eval_pow,eval_C,eval_X,eval_one,mul_one,eval]
    exact add_pos_of_nonneg_of_pos (mul_nonneg
      (Finset.sum_nonneg fun i _ => (pow_pos hr i).le) (sub_nonneg.mpr le)) (pow_pos hr T)
  split
  next h =>
    refine ⟨P,1,Clear.one r,by simpa using v,?_⟩
    rw [coe_one,mul_one,pow_one]
    change A * _ = ↑P at e
    rw [show 1 - C r * X = (1 - X : ℝ[X]) by simp [h],coe_sub,coe_one,coe_X] at e
    exact e
  next h =>
    have lt := lt_of_le_of_ne le h
    refine ⟨P,1-C r*X,clear_linear hr lt,?_,?_⟩
    · apply div_pos v
      simpa using sub_pos.mpr lt
    · rw [pow_zero,mul_one]
      exact e

theorem finite (D : Finset ℕ) (hr : 0 < r) (ne : D.Nonempty) :
    Form r 0 (letters D r : ℝ⟦X⟧) := by
  apply poly
  rw [eval]
  exact Finset.sum_pos (fun i _ => pow_pos hr i) ne


def alphabet (D : Finset ℕ) : ℝ⟦X⟧ := ∑ d ∈ D, PowerSeries.X^d
def loops (D : Finset ℕ) : ℝ⟦X⟧ := (1-alphabet D)⁻¹
def edge (D : Finset ℕ) (T : ℕ) (inf : Prop) : ℝ⟦X⟧ :=
  alphabet D + if inf then PowerSeries.X^T * (1-PowerSeries.X : ℝ⟦X⟧)⁻¹ else 0

theorem rescale (D : Finset ℕ) (r : ℝ) :
    PowerSeries.rescale r (alphabet D) = (letters D r : ℝ⟦X⟧) := by
  change _ = Polynomial.coeToPowerSeries.ringHom (letters D r)
  simp only [letters,alphabet,_root_.map_sum,_root_.map_pow,PowerSeries.rescale_X,
    _root_.map_mul,Polynomial.coeToPowerSeries.ringHom_apply,coe_C,coe_X]

theorem loops_id (zero : 0 ∉ D) : loops D * (1-alphabet D) = 1 := by
  apply PowerSeries.inv_mul_cancel
  have e : PowerSeries.constantCoeff (alphabet D) = 0 := by
    rw [alphabet,_root_.map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [_root_.map_pow,PowerSeries.constantCoeff_X,zero_pow]
    intro g
    exact zero (g ▸ hi)
  rw [_root_.map_sub,_root_.map_one,e,sub_zero]
  exact one_ne_zero

theorem loop_form (hr : 0 < r) (zero : 0 ∉ D) (one : D.Nonempty → 1 ∈ D)
    (le : L D r ≤ 1) :
    Form r (if L D r = 1 then 1 else 0) (PowerSeries.rescale r (loops D)) := by
  apply loop hr one le
  have e := congrArg (PowerSeries.rescale r) (loops_id zero)
  simpa only [_root_.map_mul,_root_.map_sub,_root_.map_one,rescale,coe_sub,coe_one] using e

theorem edge_form {T : ℕ} {inf : Prop} (hr : 0 < r) (le : r ≤ 1) (ne : D.Nonempty ∨ inf) :
    Form r (if r = 1 ∧ inf then 1 else 0) (PowerSeries.rescale r (edge D T inf)) := by
  by_cases b : inf
  · simp only [b,and_true]
    apply tail (D:=D) (T:=T) hr le
    have e : edge D T True * (1-PowerSeries.X) =
        alphabet D * (1-PowerSeries.X) + PowerSeries.X^T := by
      simp only [edge,↓reduceIte,add_mul,mul_assoc]
      rw [PowerSeries.inv_mul_cancel _ (by simp),mul_one]
    have g := congrArg (PowerSeries.rescale r) e
    simpa only [_root_.map_mul,_root_.map_sub,_root_.map_one,_root_.map_add,
      _root_.map_pow,rescale,PowerSeries.rescale_X,coe_mul,coe_C,coe_pow,coe_sub,coe_X,coe_one,coe_add]
      using g
  · simpa [edge,b,rescale] using finite D hr (ne.resolve_right b)

theorem paths {ι σ ε : Type*} {paths : Finset ι} (states : ι → Finset σ)
    (edges : ι → Finset ε) (D : σ → Finset ℕ) (E : ε → Finset ℕ) (T : ℕ)
    (inf : ε → Prop) (hr : 0 < r) (le : r ≤ 1)
    (zero : ∀ q, 0 ∉ D q)
    (one : ∀ q, (D q).Nonempty → 1 ∈ D q) (val : ∀ q, L (D q) r ≤ 1)
    (ne : ∀ b, (E b).Nonempty ∨ inf b) {h : ℕ}
    (height : IsGreatest
      ((fun i => (∑ q ∈ states i, if L (D q) r = 1 then 1 else 0) +
        ∑ b ∈ edges i, if r = 1 ∧ inf b then 1 else 0) '' (paths : Set ι)) h) :
    Form r h (PowerSeries.rescale r (∑ i ∈ paths,
      (∏ q ∈ states i, loops (D q)) * (∏ b ∈ edges i, edge (E b) T (inf b)))) := by
  simp only [_root_.map_sum,_root_.map_mul,_root_.map_prod]
  exact Shape.sum (g:=fun i => (∑ q ∈ states i, if L (D q) r = 1 then 1 else 0) +
      ∑ b ∈ edges i, if r = 1 ∧ inf b then 1 else 0)
    (fun i _ => multiply (product (fun q _ => loop_form hr (zero q) (one q) (val q)))
      (product (fun b _ => edge_form hr le (ne b))))
    (fun i hi => height.2 ⟨i,hi,rfl⟩) height.1

def realize (D E : Finset ℕ) (T : ℕ) (inf : Prop) (h : ℕ) :=
  ∑ j ∈ Finset.range h, (edge E T inf)^j * (loops D)^(j+1)

theorem power {A : ℝ⟦X⟧} {k : ℕ} (u : Form r k A) (n : ℕ) :
    Form r (n*k) (A^n) := by
  induction n with
  | zero => simpa using (poly (r:=r) (P:=1) (by simp))
  | succ n ih => rw [pow_succ,Nat.succ_mul];exact multiply ih u

theorem realized {E : Finset ℕ} {T : ℕ} {inf : Prop} (hr : 0 < r) (lt : r < 1)
    (zero : 0 ∉ D) (one : 1 ∈ D) (e : L D r = 1) (ne : E.Nonempty ∨ inf) (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun n : ℕ =>
      r^n * PowerSeries.coeff n (realize D E T inf (h+1)) / (n:ℝ)^h)
      Filter.atTop (nhds c) := by
  apply growth
  simp only [realize,_root_.map_sum,_root_.map_mul,_root_.map_pow]
  apply Shape.sum (g:=fun j => j+1)
  · intro j _
    have a := loop_form hr zero (fun _ => one) e.le
    have b := edge_form (T:=T) hr lt.le ne
    simpa [e,lt.ne] using multiply (power b j) (power a (j+1))
  · intro j hj
    exact Finset.mem_range.mp hj
  · exact ⟨h,Finset.mem_range.mpr (by omega),rfl⟩
end Factors
