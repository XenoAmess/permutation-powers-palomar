module
public import Rates
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace RealizePole
open Rates
open Classical

def termsJ (D : Finset ℕ) (J : ℝ → ℝ) (h : ℕ) : ℝ → ℝ :=
  ∑ j ∈ Finset.range h, J^j / (Q D)^(j+1)

private theorem polynomial (D : Finset ℕ) (r : ℝ) : AnalyticAt ℝ (L D) r := by
  unfold L
  induction D using Finset.induction_on with
  | empty => simp; exact analyticAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (analyticAt_id.pow i).add ih

theorem orderJ {D : Finset ℕ} {J : ℝ → ℝ} (one : 1 ∈ D) {r : ℝ} (hr : 0 < r)
    (a : AnalyticAt ℝ J r) (v : 0 < J r)
    (e : L D r = 1) {h : ℕ} (hh : 0 < h) :
    meromorphicOrderAt (termsJ D J h) r = (↑(-(h:ℤ)) : WithTop ℤ) := by
  have q : AnalyticAt ℝ (Q D) r := analyticAt_const.sub (polynomial D r)
  have unit : meromorphicOrderAt J r = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero a.meromorphicAt).mp
      ⟨_,v.ne',a.continuousAt.continuousWithinAt.tendsto⟩
  have ord (j : ℕ) : meromorphicOrderAt (J^j / (Q D)^(j+1)) r =
      (↑(-((j+1:ℕ):ℤ)) : WithTop ℤ) := by
    rw [meromorphicOrderAt_div (a.pow j).meromorphicAt (q.pow (j+1)).meromorphicAt,
      meromorphicOrderAt_pow a.meromorphicAt,meromorphicOrderAt_pow q.meromorphicAt,
      unit,simple one hr e]
    simp
  have mero (j : ℕ) : MeromorphicAt (termsJ D J j) r := by
    induction j with
    | zero => simp [termsJ];fun_prop
    | succ j ih =>
      unfold termsJ
      rw [Finset.sum_range_succ]
      exact ih.add ((a.pow j).meromorphicAt.div (q.pow (j+1)).meromorphicAt)
  induction h with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simpa [termsJ] using ord 0
    | succ i =>
      have old := ih (by omega)
      have eq : termsJ D J (i+1+1) = termsJ D J (i+1) + J^(i+1) / (Q D)^(i+1+1) :=
        Finset.sum_range_succ _ _
      rw [eq,meromorphicOrderAt_add_eq_right_of_lt (mero (i+1)),ord]
      rw [ord,old,WithTop.coe_lt_coe]
      omega


def allowed (D : Finset ℕ) (E : ℕ → Prop) : Prop :=
  (∃ d, E d) ∧ (∀ d, E d → 0 < d ∧ d ∉ D) ∧
    ((∀ d, E d ↔ 0 < d ∧ d ∉ D) ∨ ∃ N, ∀ d, E d → d ≤ N)

def coeff (E : ℕ → Prop) (x : ℝ) (i : ℕ) : ℝ := if E i then x^i else 0

private theorem finiteSum (D : Finset ℕ) (x : ℝ) :
    HasSum (coeff (fun d => d ∈ D) x) (L D x) := by
  have h : HasSum (coeff (fun d => d ∈ D) x) (∑ i ∈ D, coeff (fun d => d ∈ D) x i) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by simp [coeff,hi]
  convert h using 1
  exact Finset.sum_congr rfl fun i hi => by simp [coeff,hi]

theorem analytic {D : Finset ℕ} {E : ℕ → Prop}
    (pos : ∀ d ∈ D, 0 < d) (he : allowed D E) :
    ∃ J : ℝ → ℝ, ∀ x : ℝ, 0 < x → x < 1 →
      HasSum (coeff E x) (J x) ∧ AnalyticAt ℝ J x := by
  rcases he.2.2 with all|⟨N,hn⟩
  · refine ⟨fun x => ((1-x)⁻¹ - 1) - L D x,?_⟩
    intro x hx lt
    constructor
    · have full := hasSum_geometric_of_lt_one hx.le lt
      have base : HasSum (fun i : ℕ => if i = 0 then (1:ℝ) else 0) 1 :=
        hasSum_ite_eq (0:ℕ) (1:ℝ)
      apply ((full.sub base).sub (finiteSum D x)).congr_fun
      intro i
      by_cases a : i = 0
      · subst i
        have h0 : 0 ∉ D := fun h => (Nat.lt_irrefl 0) (pos 0 h)
        simp [coeff,all,h0]
      · have p : 0 < i := by omega
        by_cases b : i ∈ D <;> simp [coeff,all,a,b,p]
    · have q : AnalyticAt ℝ (fun z => 1-z) x := analyticAt_const.sub analyticAt_id
      have h := q.inv (show (1:ℝ)-x ≠ 0 from (sub_pos.mpr lt).ne')
      exact (h.sub analyticAt_const).sub (polynomial D x)
  · let T := (Finset.range (N+1)).filter fun i => E i
    have mem (i) : i ∈ T ↔ E i := by
      simp only [T,Finset.mem_filter,Finset.mem_range]
      exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (hn i h),h⟩⟩
    refine ⟨L T,fun x _ _ => ⟨?_,polynomial T x⟩⟩
    exact (finiteSum T x).congr_fun fun i => by simp only [coeff,mem]

theorem all_orders {D : Finset ℕ} {E : ℕ → Prop}
    (one : 1 ∈ D) (pos : ∀ d ∈ D, 0 < d) (card : 2 ≤ D.card) (he : allowed D E) :
    ∃ (r : ℝ) (J : ℝ → ℝ), 0 < r ∧ r < 1 ∧ L D r = 1 ∧
      (∀ x, 0 < x → x < 1 → HasSum (coeff E x) (J x) ∧ AnalyticAt ℝ J x) ∧
      0 < J r ∧ ∀ h : ℕ, 0 < h →
        meromorphicOrderAt (termsJ D J h) r = (↑(-(h:ℤ)) : WithTop ℤ) := by
  obtain ⟨r,hr,lt,e,_⟩ := Rates.root one pos card
  obtain ⟨J,hJ⟩ := analytic pos he
  obtain ⟨sum,an⟩ := hJ r hr lt
  obtain ⟨i,hi⟩ := he.1
  have v : 0 < J r := by
    have low : 0 < coeff E r i := by simp [coeff,hi,pow_pos hr]
    exact lt_of_lt_of_le low (le_hasSum sum i (fun j _ => by unfold coeff;split <;> positivity))
  exact ⟨r,J,hr,lt,e,hJ,v,fun h hh => orderJ one hr an v e hh⟩

end RealizePole
