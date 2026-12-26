module
public import Mathlib.Analysis.Calculus.Deriv.Slope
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


end Rates
namespace Leading
open Rates Filter Topology

def scale (r : ℝ) (h : ℕ) (f : ℝ → ℝ) (x : ℝ) := (r-x)^h * f x

def Positive (r : ℝ) (h : ℕ) (f : ℝ → ℝ) :=
  MeromorphicAt f r ∧ ∃ c : ℝ, 0 < c ∧ Tendsto (scale r h f) (𝓝[≠] r) (𝓝 c)

theorem regular {r : ℝ} {f : ℝ → ℝ} (ha : AnalyticAt ℝ f r) (hf : 0 < f r) :
    Positive r 0 f := by sorry
theorem multiply {r : ℝ} {h k : ℕ} {f g : ℝ → ℝ}
    (u : Positive r h f) (v : Positive r k g) : Positive r (h+k) (f*g) := by sorry
theorem reciprocal {r a : ℝ} {f : ℝ → ℝ}
    (an : AnalyticAt ℝ f r) (z : f r = 0) (d : HasDerivAt f (-a) r) (pos : 0 < a) :
    Positive r 1 f⁻¹ := by sorry
theorem pole {r : ℝ} {h : ℕ} {f : ℝ → ℝ} (hf : Positive r h f) :
    meromorphicOrderAt f r = (↑(-(h:ℤ)) : WithTop ℤ) := by sorry
theorem lift {r : ℝ} {h k : ℕ} {f : ℝ → ℝ} (hk : h ≤ k) (p : Positive r h f) :
    ∃ c : ℝ, 0 ≤ c ∧ (h = k → 0 < c) ∧ Tendsto (scale r k f) (𝓝[≠] r) (𝓝 c) := by sorry
theorem maximum {ι : Type*} {s : Finset ι} {r : ℝ} {k : ℕ} {h : ι → ℕ}
    {f : ι → ℝ → ℝ} (p : ∀ i ∈ s, Positive r (h i) (f i)) (le : ∀ i ∈ s, h i ≤ k)
    (eq : ∃ i ∈ s, h i = k) : Positive r k (fun x => ∑ i ∈ s, f i x) := by sorry
open Classical

def W (E : Finset ℕ) (T : ℕ) (tail : Prop) (x : ℝ) :=
  L E x + if tail then x^T/(1-x) else 0

theorem loop {D : Finset ℕ} {r : ℝ} (hr : 0 < r) (one : D.Nonempty → 1 ∈ D)
    (hle : L D r ≤ 1) : Positive r (if L D r = 1 then 1 else 0) (Q D)⁻¹ := by sorry
theorem edge {E : Finset ℕ} {T : ℕ} {tail : Prop} {r : ℝ} (hr : 0 < r) (le : r ≤ 1)
    (ne : E.Nonempty ∨ tail) : Positive r (if r = 1 ∧ tail then 1 else 0) (W E T tail) := by sorry
theorem product {ι : Type*} {s : Finset ι} {r : ℝ} {h : ι → ℕ}
    {f : ι → ℝ → ℝ} (p : ∀ i ∈ s, Positive r (h i) (f i)) :
    Positive r (∑ i ∈ s, h i) (∏ i ∈ s, f i) := by sorry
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
      (↑(-(h:ℤ)) : WithTop ℤ) := by sorry
end Leading
