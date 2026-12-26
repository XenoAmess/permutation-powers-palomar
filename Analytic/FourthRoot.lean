module
public import PowerTests
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section
noncomputable section
namespace FourthRoot
open Landau Delay Filter Topology

theorem choose_ratio {m : ℕ} {t : ℝ} (h : 128 ≤ t) (e : t ^ 4 = m) :
    ∃ C : ℕ, 12000000 * (C+1)^4 ≤ m ∧ t ≤ 256*(C:ℝ) := by
  let C := ⌊t/128⌋₊
  have l : (C:ℝ) ≤ t/128 := Nat.floor_le (by linarith)
  have u : t/128 < (C:ℝ)+1 := Nat.lt_floor_add_one _
  have a : 1 ≤ C := Nat.le_floor (by norm_num; linarith)
  have b : 1 ≤ (C:ℝ) := by exact_mod_cast a
  refine ⟨C,?_,by linarith⟩
  have p : 64*((C:ℝ)+1) ≤ t := by linarith
  have q := pow_le_pow_left₀ (by positivity) p 4
  rw [mul_pow,e] at q
  have r : 12000000*((C:ℝ)+1)^4 ≤ m :=
    (mul_le_mul_of_nonneg_right (by norm_num : (12000000:ℝ) ≤ 64^4) (by positivity)).trans q
  exact_mod_cast r

theorem explicit {m : ℕ} (h : 128 ≤ (m:ℝ)^((1:ℝ)/4)) :
    (1/256:ℝ) * (m:ℝ)^((1:ℝ)/4) * g m ≤ H m ∧ H m ≤ FiniteTests.P m := by
  have e : ((m:ℝ)^((1:ℝ)/4))^4 = m := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  obtain ⟨C,a,b⟩ := choose_ratio h e
  have d : (C:ℝ) * g m < H m := by exact_mod_cast PowerTests.quartic C m a
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans d.le, upper m⟩

theorem separation : ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
    c * (m:ℝ)^((1:ℝ)/4) * g m ≤ H m ∧ H m ≤ FiniteTests.P m := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < (1:ℝ)/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact ⟨1/256,by norm_num,(h.eventually_ge_atTop 128).mono fun _ a => explicit a⟩

theorem limit : Tendsto (fun m => (H m:ℝ)/g m) atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  obtain ⟨C,hc⟩ := exists_nat_gt x
  obtain ⟨N,h⟩ := PowerTests.diverges C
  filter_upwards [eventually_ge_atTop N] with m hm
  apply hc.le.trans
  rw [le_div_iff₀ (show (0:ℝ) < g m by exact_mod_cast g_pos m)]
  exact_mod_cast (h m hm).le

end FourthRoot
