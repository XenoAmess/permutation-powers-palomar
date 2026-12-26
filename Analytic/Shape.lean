module
public import Rates
public import Transfer

@[expose] public section
noncomputable section
namespace Shape
open Polynomial Filter Topology
open scoped PowerSeries
open Classical

def Clear (r : ℝ) (Q : ℝ[X]) :=
  Transfer.Stable (Q.map Complex.ofRealHom) ∧ (r = 1 → Q = 1)

def Form (r : ℝ) (h : ℕ) (A : ℝ⟦X⟧) :=
  ∃ P Q : ℝ[X], Clear r Q ∧ 0 < P.eval 1 / Q.eval 1 ∧
    A * (Q : ℝ⟦X⟧) * (1-PowerSeries.X : ℝ⟦X⟧)^h = (P : ℝ⟦X⟧)


variable {r : ℝ} {Q R : ℝ[X]} {h k : ℕ} {A B : ℝ⟦X⟧}

theorem Clear.mul (u : Clear r Q) (v : Clear r R) : Clear r (Q*R) := by
  refine ⟨fun z hz => ?_,fun e => by rw [u.2 e,v.2 e,mul_one]⟩
  rw [Polynomial.map_mul,eval_mul]
  exact mul_ne_zero (u.1 z hz) (v.1 z hz)

private theorem eval_one_map (P : ℝ[X]) :
    (P.map Complex.ofRealHom).eval 1 = ((P.eval 1 : ℝ) : ℂ) := by
  rw [eval_map]
  simp

theorem Clear.ne (u : Clear r Q) : Q.eval 1 ≠ 0 := by
  have g := u.1 1 (by simp)
  rw [eval_one_map] at g
  exact fun e => g (by rw [e,Complex.ofReal_zero])

theorem multiply (a : Form r h A) (b : Form r k B) : Form r (h+k) (A*B) := by
  obtain ⟨P,Q,u,v,e⟩ := a
  obtain ⟨S,R,w,z,g⟩ := b
  refine ⟨P*S,Q*R,u.mul w,?_,?_⟩
  · rw [eval_mul,eval_mul,← div_mul_div_comm]
    exact mul_pos v z
  · rw [coe_mul,coe_mul,← e,← g,pow_add];ring

theorem add (a : Form r h A) (b : Form r k B) (hk : h ≤ k) : Form r k (A+B) := by
  obtain ⟨P,Q,u,v,e⟩ := a
  obtain ⟨S,R,w,z,g⟩ := b
  refine ⟨P*R*(1-X)^(k-h)+S*Q,Q*R,u.mul w,?_,?_⟩
  · rw [eval_add,eval_mul,eval_mul,eval_pow,eval_sub,eval_one,eval_X,eval_mul,
      eval_mul,sub_self,add_div]
    have ev : S.eval 1 * Q.eval 1 / (Q.eval 1 * R.eval 1) = S.eval 1 / R.eval 1 := by
      rw [mul_comm (Q.eval 1),mul_div_mul_right _ _ u.ne]
    rw [ev]
    apply add_pos_of_nonneg_of_pos _ z
    rcases hk.eq_or_lt with he|lt
    · rw [he,Nat.sub_self,pow_zero,mul_one,mul_div_mul_right _ _ w.ne];exact v.le
    · rw [zero_pow (show k-h ≠ 0 by omega),mul_zero,zero_div]
  · rw [coe_mul,coe_add,coe_mul,coe_mul,coe_mul,coe_pow,coe_sub,coe_one,coe_X,← e,← g]
    have pow : (1-PowerSeries.X : ℝ⟦X⟧)^k =
      (1-PowerSeries.X : ℝ⟦X⟧)^h * (1-PowerSeries.X : ℝ⟦X⟧)^(k-h) :=
        (pow_add _ _ _).symm.trans (by rw [Nat.add_sub_of_le hk]) |>.symm
    rw [pow]; ring

private theorem map_poly (P : ℝ[X]) :
    PowerSeries.map Complex.ofRealHom (P : ℝ⟦X⟧) = (P.map Complex.ofRealHom : ℂ⟦X⟧) := by
  ext n
  rw [PowerSeries.coeff_map,coeff_coe,coeff_coe,coeff_map]

theorem growth (a : Form r (h+1) (PowerSeries.rescale r A)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      r^n * PowerSeries.coeff n A / (n:ℝ)^h) atTop (𝓝 c) := by
  obtain ⟨P,Q,u,v,e⟩ := a
  have m := congrArg (PowerSeries.map Complex.ofRealHom) e
  simp only [_root_.map_mul,_root_.map_pow,_root_.map_sub,_root_.map_one,
    PowerSeries.map_X,map_poly] at m
  have t := Transfer.asymptotic u.1 m
  unfold Transfer.Limit at t
  rw [eval_one_map,eval_one_map] at t
  refine ⟨_,div_pos v (show 0 < (h.factorial : ℝ) by positivity),?_⟩
  have rlim := (Complex.continuous_re.tendsto _).comp t
  simpa [Function.comp_def,PowerSeries.coeff_map,PowerSeries.coeff_rescale,
    ← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_div] using rlim

theorem finite (a : Form 1 0 A) :
    ∀ᶠ n in atTop, PowerSeries.coeff n A = 0 := by
  obtain ⟨P,Q,u,_,e⟩ := a
  rw [u.2 rfl,coe_one,mul_one,pow_zero,mul_one] at e
  filter_upwards [eventually_gt_atTop P.natDegree] with n hn
  rw [e,coeff_coe,coeff_eq_zero_of_natDegree_lt hn]

theorem eventually_poly (a : Form 1 (h+1) A) :
    ∃ P : ℝ[X], P.natDegree = h ∧ ∀ᶠ n in atTop, PowerSeries.coeff n A = P.eval (n:ℝ) := by
  obtain ⟨P,Q,u,v,e⟩ := a
  rw [u.2 rfl,coe_one,mul_one] at e
  rw [u.2 rfl,eval_one,div_one] at v
  exact ⟨_,Transfer.precise v.ne' h,(eventually_gt_atTop P.natDegree).mono
    (fun _ hn => Transfer.eventual e hn)⟩

theorem sum_high {ι : Type*} (s : Finset ι) (f : ι → ℝ⟦X⟧) (g : ι → ℕ)
    (a : ∀ i ∈ s, Form r (g i) (f i)) (b : ∀ i ∈ s, g i ≤ h) (c : Form r h B) :
    Form r h ((∑ i ∈ s, f i) + B) := by
  induction s using Finset.induction_on with
  | empty => simpa using c
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_assoc]
    exact add (a i (by simp)) (ih (fun j hj => a j (Finset.mem_insert_of_mem hj))
      (fun j hj => b j (Finset.mem_insert_of_mem hj))) (b i (by simp))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ⟦X⟧} {g : ι → ℕ}
    (a : ∀ i ∈ s, Form r (g i) (f i)) (b : ∀ i ∈ s, g i ≤ h)
    (e : ∃ i ∈ s, g i = h) : Form r h (∑ i ∈ s, f i) := by
  obtain ⟨i,hi,eq⟩ := e
  rw [← Finset.sum_erase_add _ _ hi]
  exact sum_high _ _ g (fun j hj => a j (Finset.mem_of_mem_erase hj))
    (fun j hj => b j (Finset.mem_of_mem_erase hj)) (eq ▸ a i hi)

theorem Clear.one (r : ℝ) : Clear r 1 := by
  refine ⟨fun z _ => ?_,fun _ => rfl⟩
  simp

theorem poly {P : ℝ[X]} (v : 0 < P.eval 1) : Form r 0 (P : ℝ⟦X⟧) := by
  exact ⟨P,1,Clear.one r,by simpa using v,by simp⟩

theorem product {ι : Type*} {s : Finset ι} {f : ι → ℝ⟦X⟧} {g : ι → ℕ}
    (a : ∀ i ∈ s, Form r (g i) (f i)) : Form r (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (poly (r:=r) (P:=1) (by simp))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact multiply (a i (by simp)) (ih (fun j hj => a j (Finset.mem_insert_of_mem hj)))
end Shape
