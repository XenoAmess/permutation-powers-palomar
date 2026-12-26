module
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MixedPole

def q (z : ℝ) := 1 - (z + z ^ 2 + z ^ 5)
def exc (z : ℝ) := z ^ 3 + z ^ 9 + z ^ 10

theorem root : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ q r = 0 := by
  have hc : Continuous q := by unfold q; fun_prop
  obtain ⟨r,hr,hq⟩ := intermediate_value_Ioo' (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show 0 ∈ Set.Ioo (q 1) (q 0) by norm_num [q, Set.mem_Ioo])
  exact ⟨r,hr.1,hr.2,hq⟩

private theorem unitOrder {f : ℝ → ℝ} {r : ℝ} (h : AnalyticAt ℝ f r) (ne : f r ≠ 0) :
    meromorphicOrderAt f r = 0 :=
  (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero h.meromorphicAt).mp
    ⟨_, ne, h.continuousAt.continuousWithinAt.tendsto⟩

theorem simple {r : ℝ} (hr : 0 < r) (hz : q r = 0) : meromorphicOrderAt q r = 1 := by
  let h := fun z : ℝ => -(1 + z + r + z ^ 4 + z ^ 3 * r + z ^ 2 * r ^ 2 + z * r ^ 3 + r ^ 4)
  have fac : q = (fun z => z - r) * h := by
    funext z
    change q z = (z-r)*h z
    calc
      _ = q z - q r := by rw [hz, sub_zero]
      _ = _ := by unfold q h; ring
  have an : AnalyticAt ℝ h r := by unfold h; fun_prop
  have nz : h r ≠ 0 := by unfold h; exact neg_ne_zero.mpr (by positivity)
  have am : MeromorphicAt (fun z => z-r) r := by
    exact (analyticAt_id.sub analyticAt_const).meromorphicAt
  rw [fac,meromorphicOrderAt_mul am an.meromorphicAt,meromorphicOrderAt_id_sub_const,
    unitOrder an nz,add_zero]

theorem double {r : ℝ} (hr : 0 < r) (hz : q r = 0) :
    meromorphicOrderAt (fun z => 1 / q z + exc z / q z ^ 2) r = ((-2:ℤ) : WithTop ℤ) := by
  have eq : (fun z => 1 / q z + exc z / q z ^ 2) = (q + exc) / q ^ 2 := by
    funext z
    simp only [Pi.div_apply,Pi.add_apply,Pi.pow_apply]
    by_cases h : q z = 0
    · simp [h]
    field_simp
  have f : AnalyticAt ℝ (q + exc) r := by unfold q exc; fun_prop
  have nq : (q + exc) r ≠ 0 := by rw [Pi.add_apply,hz,zero_add]; unfold exc; positivity
  have m : AnalyticAt ℝ q r := by unfold q; fun_prop
  rw [eq,meromorphicOrderAt_div f.meromorphicAt (m.pow 2).meromorphicAt,
      unitOrder f nq,meromorphicOrderAt_pow m.meromorphicAt,simple hr hz]
  norm_num

theorem example_C4 :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 - (r + r^2 + r^5) = 0 ∧
      meromorphicOrderAt (fun z : ℝ =>
        1 / (1 - (z + z^2 + z^5)) + (z^3 + z^9 + z^10) / (1 - (z + z^2 + z^5))^2)
        r = ((-2 : ℤ) : WithTop ℤ) := by
  obtain ⟨r,hr,lt,hz⟩ := root
  exact ⟨r,hr,lt,hz,double hr hz⟩

end MixedPole
