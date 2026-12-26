module
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Transfer
open Polynomial Filter Topology
open scoped PowerSeries


theorem contract {a b : ℕ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (lt : r < 1)
    (hb : Tendsto b atTop (𝓝 0))
    (e : ∀ᶠ n in atTop, ‖a (n+1)-z‖ ≤ r*‖a n-z‖ + ‖b n‖) :
    Tendsto a atTop (𝓝 z) := by sorry
def Limit (A : ℂ⟦X⟧) (d : ℕ) (c : ℂ) :=
  Tendsto (fun n : ℕ => PowerSeries.coeff n A / (n:ℂ)^d) atTop (𝓝 c)

theorem linear {A : ℂ⟦X⟧} {d : ℕ} {c z : ℂ} (hz : 1 < ‖z‖)
    (t : Limit (A * ↑(X - C z : ℂ[X])) d c) : Limit A d (c/(1-z)) := by sorry
def Stable (Q : ℂ[X]) := ∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0

theorem divide (Q : ℂ[X]) (hQ : Stable Q) {A : ℂ⟦X⟧} {d : ℕ} {c : ℂ}
    (t : Limit (A * ↑Q) d c) : Limit A d (c/Q.eval 1) := by sorry
theorem polynomial (P : ℂ[X]) (d : ℕ) (le : P.natDegree ≤ d) :
    Tendsto (fun n : ℕ => P.eval (n:ℂ)/(n:ℂ)^d) atTop (𝓝 (P.coeff d)) := by sorry
theorem eventual {K : Type*} [Field K] [CharZero K] {A : K⟦X⟧} {P : K[X]} {h : ℕ}
    (e : A * (1-PowerSeries.X : K⟦X⟧)^h = (P : K⟦X⟧)) {n : ℕ} (hn : P.natDegree < n) :
    PowerSeries.coeff n A = (P.hilbertPoly h).eval (n:K) := by sorry
theorem top_coeff {K : Type*} [Field K] [CharZero K] (P : K[X]) (d : ℕ) :
    (P.hilbertPoly (d+1)).coeff d = P.eval 1 / (d.factorial : K) := by sorry
theorem degree_bound {K : Type*} [Field K] [CharZero K] (P : K[X]) (d : ℕ) :
    (P.hilbertPoly (d+1)).natDegree ≤ d := by sorry
theorem precise {K : Type*} [Field K] [CharZero K] {P : K[X]} (hp : P.eval 1 ≠ 0) (d : ℕ) :
    (P.hilbertPoly (d+1)).natDegree = d := by sorry
theorem asymptotic {A : ℂ⟦X⟧} {P Q : ℂ[X]} {d : ℕ} (hq : Stable Q)
    (e : A * (Q : ℂ⟦X⟧) * (1-PowerSeries.X : ℂ⟦X⟧)^(d+1) = (P : ℂ⟦X⟧)) :
    Limit A d (P.eval 1 / Q.eval 1 / (d.factorial : ℂ)) := by sorry
end Transfer
