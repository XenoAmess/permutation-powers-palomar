module
public import Rates
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
noncomputable section
namespace Leading
open Rates Filter Topology

def scale (r : ℝ) (h : ℕ) (f : ℝ → ℝ) (x : ℝ) := (r-x)^h * f x

def Positive (r : ℝ) (h : ℕ) (f : ℝ → ℝ) :=
  MeromorphicAt f r ∧ ∃ c : ℝ, 0 < c ∧ Tendsto (scale r h f) (𝓝[≠] r) (𝓝 c)

theorem regular {r : ℝ} {f : ℝ → ℝ} (ha : AnalyticAt ℝ f r) (hf : 0 < f r) :
    Positive r 0 f := by
  refine ⟨ha.meromorphicAt,f r,hf,?_⟩
  have t : Tendsto f (𝓝[≠] r) (𝓝 (f r)) := ha.continuousAt.continuousWithinAt.tendsto
  simpa [show scale r 0 f = f by ext; simp [scale]] using t

theorem multiply {r : ℝ} {h k : ℕ} {f g : ℝ → ℝ}
    (u : Positive r h f) (v : Positive r k g) : Positive r (h+k) (f*g) := by
  obtain ⟨hf,a,ha,ta⟩ := u
  obtain ⟨hg,b,hb,tb⟩ := v
  refine ⟨hf.mul hg,a*b,mul_pos ha hb,?_⟩
  have eq : scale r (h+k) (f*g) = fun x => scale r h f x * scale r k g x := by
    funext x
    simp only [scale,Pi.mul_apply,pow_add]
    ring
  rw [eq]
  exact ta.mul tb

theorem reciprocal {r a : ℝ} {f : ℝ → ℝ}
    (an : AnalyticAt ℝ f r) (z : f r = 0) (d : HasDerivAt f (-a) r) (pos : 0 < a) :
    Positive r 1 f⁻¹ := by
  refine ⟨an.meromorphicAt.inv,a⁻¹,by positivity,?_⟩
  have t := d.tendsto_slope.neg.inv₀ (by simpa using pos.ne')
  rw [neg_neg] at t
  apply t.congr'
  filter_upwards with x
  simp only [scale,pow_one,Pi.inv_apply,slope_def_field,z,sub_zero,inv_neg,div_eq_mul_inv,inv_inv,mul_inv_rev]
  ring


theorem pole {r : ℝ} {h : ℕ} {f : ℝ → ℝ} (hf : Positive r h f) :
    meromorphicOrderAt f r = (↑(-(h:ℤ)) : WithTop ℤ) := by
  obtain ⟨m,a,ha,ta⟩ := hf
  let u := fun x : ℝ => r-x
  have an : AnalyticAt ℝ u r := analyticAt_const.sub analyticAt_id
  have d : HasDerivAt u (-1) r := (hasDerivAt_id' r).const_sub r
  have e : meromorphicOrderAt u r = 1 := by
    rw [an.meromorphicOrderAt_eq,an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (by simp [u]) (by rw [d.deriv];norm_num)]
    rfl
  have mm : MeromorphicAt (scale r h f) r := (an.meromorphicAt.pow h).mul m
  have z := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero mm).mp ⟨_,ha.ne',ta⟩
  have eq : f =ᶠ[𝓝[≠] r] (scale r h f) / u^h := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have ne : r-x ≠ 0 := sub_ne_zero.mpr (Ne.symm (show x ≠ r from hx))
    simp only [Pi.div_apply,scale,Pi.pow_apply,u]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero _ ne)).symm
  rw [meromorphicOrderAt_congr eq,meromorphicOrderAt_div mm (an.meromorphicAt.pow h),
    z,meromorphicOrderAt_pow an.meromorphicAt,e]
  simp

theorem lift {r : ℝ} {h k : ℕ} {f : ℝ → ℝ} (hk : h ≤ k) (p : Positive r h f) :
    ∃ c : ℝ, 0 ≤ c ∧ (h = k → 0 < c) ∧ Tendsto (scale r k f) (𝓝[≠] r) (𝓝 c) := by
  obtain ⟨_,a,ha,t⟩ := p
  rcases hk.eq_or_lt with e|lt
  · exact ⟨a,ha.le,fun _ => ha,e ▸ t⟩
  have tk : Tendsto (fun x : ℝ => (r-x)^(k-h)) (𝓝[≠] r) (𝓝 0) := by
    simpa [zero_pow (show k-h ≠ 0 by omega)] using
      (tendsto_const_nhds (x:=r) |>.sub (show Tendsto (fun x : ℝ => x) (𝓝[≠] r) (𝓝 r) from nhdsWithin_le_nhds)).pow (k-h)
  refine ⟨0,le_rfl,by omega,?_⟩
  have tm := tk.mul t
  rw [zero_mul] at tm
  apply tm.congr'
  filter_upwards with x
  simp only [scale,← mul_assoc,← pow_add,Nat.sub_add_cancel hk]

theorem maximum {ι : Type*} {s : Finset ι} {r : ℝ} {k : ℕ} {h : ι → ℕ}
    {f : ι → ℝ → ℝ} (p : ∀ i ∈ s, Positive r (h i) (f i)) (le : ∀ i ∈ s, h i ≤ k)
    (eq : ∃ i ∈ s, h i = k) : Positive r k (fun x => ∑ i ∈ s, f i x) := by
  classical
  have ex (i) (hi : i ∈ s) := lift (le i hi) (p i hi)
  choose! a ha ht using ex
  obtain ⟨i,hi,e⟩ := eq
  refine ⟨MeromorphicAt.fun_sum (fun j hj => (p j hj).1),
    ∑ j ∈ s, a j, Finset.sum_pos' ha ⟨i,hi,(ht i hi).1 e⟩,?_⟩
  have t := tendsto_finsetSum (f:=fun j => scale r k (f j)) s (fun j hj => (ht j hj).2)
  apply t.congr'
  filter_upwards with x
  simp only [scale,Finset.mul_sum]

open Classical

def W (E : Finset ℕ) (T : ℕ) (tail : Prop) (x : ℝ) :=
  L E x + if tail then x^T/(1-x) else 0

private theorem poly (D : Finset ℕ) (r : ℝ) : AnalyticAt ℝ (L D) r := by
  unfold L
  induction D using Finset.induction_on with
  | empty => simp; exact analyticAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (analyticAt_id.pow i).add ih

theorem loop {D : Finset ℕ} {r : ℝ} (hr : 0 < r) (one : D.Nonempty → 1 ∈ D)
    (hle : L D r ≤ 1) : Positive r (if L D r = 1 then 1 else 0) (Q D)⁻¹ := by
  have an : AnalyticAt ℝ (Q D) r := analyticAt_const.sub
    (poly D r)
  split
  next e =>
    have h1 := one (Finset.ne_empty_iff_nonempty.mp (by intro he; simp [he,L] at e))
    let a := ∑ i ∈ D, (i:ℝ)*r^(i-1)
    have pos : 0 < a := Finset.sum_pos' (fun i _ => by positivity) ⟨1,h1,by simp⟩
    have d : HasDerivAt (L D) a r :=
      HasDerivAt.fun_sum (u:=D) (A:=fun i x => x^i) (A':=fun i => (i:ℝ)*r^(i-1))
         (fun i _ => hasDerivAt_pow i r)
    exact reciprocal an (by simp [Q,e]) (d.const_sub 1) pos
  next e =>
    have v : 0 < Q D r := sub_pos.mpr (lt_of_le_of_ne hle e)
    exact regular (an.inv v.ne') (inv_pos.mpr v)

theorem edge {E : Finset ℕ} {T : ℕ} {tail : Prop} {r : ℝ} (hr : 0 < r) (le : r ≤ 1)
    (ne : E.Nonempty ∨ tail) : Positive r (if r = 1 ∧ tail then 1 else 0) (W E T tail) := by
  have an : AnalyticAt ℝ (L E) r := poly E r
  have pos (e : E.Nonempty) : 0 < L E r := Finset.sum_pos (fun i _ => pow_pos hr i) e
  by_cases a : tail
  · have ew : W E T tail = fun x => L E x + x^T/(1-x) := by ext; simp [W,a]
    rw [ew]
    have u : AnalyticAt ℝ (fun x : ℝ => 1-x) r := analyticAt_const.sub analyticAt_id
    by_cases b : r = 1
    · subst r
      simp only [a, and_self, ↓reduceIte]
      refine ⟨an.meromorphicAt.add ((analyticAt_id.pow T).meromorphicAt.div u.meromorphicAt),
        1,one_pos,?_⟩
      have v : ContinuousAt (fun x => (1-x)*L E x + x^T) 1 :=
        (u.continuousAt.mul an.continuousAt).add (continuousAt_id.pow T)
      have t : Tendsto (fun x => (1-x)*L E x + x^T) (𝓝[≠] 1) (𝓝 1) := by
        simpa using v.continuousWithinAt (s:={(1:ℝ)}ᶜ) |>.tendsto
      apply t.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hn : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm (show x ≠ 1 from hx))
      simp only [scale,pow_one,mul_add,mul_div_cancel₀ _ hn]
    · have v : 0 < 1-r := sub_pos.mpr (lt_of_le_of_ne le b)
      simp only [b, false_and, ↓reduceIte]
      exact regular (an.add ((analyticAt_id.pow T).div u v.ne'))
        (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (pow_pos hr i).le)
          (div_pos (pow_pos hr T) v))
  · rw [show W E T tail = L E by ext; simp [W,a]]
    simpa [a] using regular an (pos (ne.resolve_right a))

theorem product {ι : Type*} {s : Finset ι} {r : ℝ} {h : ι → ℕ}
    {f : ι → ℝ → ℝ} (p : ∀ i ∈ s, Positive r (h i) (f i)) :
    Positive r (∑ i ∈ s, h i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty]
    exact regular analyticAt_const one_pos
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact multiply (p i (Finset.mem_insert_self i t))
      (ih (fun j hj => p j (Finset.mem_insert_of_mem hj)))

theorem path_order {ι σ ε : Type*} {paths : Finset ι} (states : ι → Finset σ)
    (edges : ι → Finset ε) (D : σ → Finset ℕ) (E : ε → Finset ℕ) (T : ℕ)
    (tail : ε → Prop) {r : ℝ} (hr : 0 < r) (le : r ≤ 1)
    (one : ∀ q, (D q).Nonempty → 1 ∈ D q) (val : ∀ q, L (D q) r ≤ 1)
    (ne : ∀ b, (E b).Nonempty ∨ tail b) {h : ℕ}
    (height : IsGreatest
      ((fun i => (∑ q ∈ states i, if L (D q) r = 1 then 1 else 0) +
        ∑ b ∈ edges i, if r = 1 ∧ tail b then 1 else 0) '' (paths : Set ι)) h) :
    meromorphicOrderAt (fun x => ∑ i ∈ paths,
      (∏ b ∈ edges i, W (E b) T (tail b) x) / (∏ q ∈ states i, Q (D q) x)) r =
      (↑(-(h:ℤ)) : WithTop ℤ) := by
  let g := fun i => (∏ q ∈ states i, (Q (D q))⁻¹) * (∏ b ∈ edges i, W (E b) T (tail b))
  have eq (i) (x : ℝ) : (∏ b ∈ edges i, W (E b) T (tail b) x) /
      (∏ q ∈ states i, Q (D q) x) = g i x := by
    simp only [g,Pi.mul_apply,Finset.prod_apply,Pi.inv_apply,Finset.prod_inv_distrib,
      div_eq_mul_inv,mul_comm]
  simp_rw [eq]
  apply pole
  exact maximum (h:=fun i => (∑ q ∈ states i, if L (D q) r = 1 then 1 else 0) +
      ∑ b ∈ edges i, if r = 1 ∧ tail b then 1 else 0)
    (fun i _ => multiply (product (fun q _ => loop hr (one q) (val q)))
      (product (fun b _ => edge hr le (ne b))))
    (fun i hi => height.2 ⟨i,hi,rfl⟩) height.1
end Leading
