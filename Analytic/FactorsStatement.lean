module
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp

public import Mathlib.RingTheory.PowerSeries.Inverse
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
namespace Transfer
open Polynomial Filter Topology
open scoped PowerSeries


def Stable (Q : ℂ[X]) := ∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0
end Transfer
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

theorem Clear.mul (u : Clear r Q) (v : Clear r R) : Clear r (Q*R) := by sorry
theorem Clear.ne (u : Clear r Q) : Q.eval 1 ≠ 0 := by sorry
theorem multiply (a : Form r h A) (b : Form r k B) : Form r (h+k) (A*B) := by sorry
theorem add (a : Form r h A) (b : Form r k B) (hk : h ≤ k) : Form r k (A+B) := by sorry
theorem growth (a : Form r (h+1) (PowerSeries.rescale r A)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      r^n * PowerSeries.coeff n A / (n:ℝ)^h) atTop (𝓝 c) := by sorry
theorem finite (a : Form 1 0 A) :
    ∀ᶠ n in atTop, PowerSeries.coeff n A = 0 := by sorry
theorem eventually_poly (a : Form 1 (h+1) A) :
    ∃ P : ℝ[X], P.natDegree = h ∧ ∀ᶠ n in atTop, PowerSeries.coeff n A = P.eval (n:ℝ) := by sorry
theorem sum_high {ι : Type*} (s : Finset ι) (f : ι → ℝ⟦X⟧) (g : ι → ℕ)
    (a : ∀ i ∈ s, Form r (g i) (f i)) (b : ∀ i ∈ s, g i ≤ h) (c : Form r h B) :
    Form r h ((∑ i ∈ s, f i) + B) := by sorry
theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ⟦X⟧} {g : ι → ℕ}
    (a : ∀ i ∈ s, Form r (g i) (f i)) (b : ∀ i ∈ s, g i ≤ h)
    (e : ∃ i ∈ s, g i = h) : Form r h (∑ i ∈ s, f i) := by sorry
theorem Clear.one (r : ℝ) : Clear r 1 := by sorry
theorem poly {P : ℝ[X]} (v : 0 < P.eval 1) : Form r 0 (P : ℝ⟦X⟧) := by sorry
theorem product {ι : Type*} {s : Finset ι} {f : ι → ℝ⟦X⟧} {g : ι → ℕ}
    (a : ∀ i ∈ s, Form r (g i) (f i)) : Form r (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by sorry
end Shape
namespace Factors
open Polynomial Rates Shape
open scoped PowerSeries
open Classical

def letters (D : Finset ℕ) (r : ℝ) : ℝ[X] := ∑ d ∈ D, (C r*X)^d

def slope (D : Finset ℕ) (r : ℝ) : ℝ[X] :=
  ∑ d ∈ D, C (r^d) * ∑ i ∈ Finset.range d, X^i

variable {D : Finset ℕ} {r : ℝ}

theorem eval (D : Finset ℕ) (r : ℝ) : (letters D r).eval 1 = L D r := by sorry
theorem factor (e : L D r = 1) : 1 - letters D r = slope D r * (1-X) := by sorry
theorem slope_pos (hr : 0 < r) (one : 1 ∈ D) : 0 < (slope D r).eval 1 := by sorry
theorem root (hr : 0 < r) (one : 1 ∈ D) (le : L D r ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (zero : ((1-letters D r).map Complex.ofRealHom).eval z = 0) :
    z = 1 ∧ L D r = 1 := by sorry
theorem clear_slope (hr : 0 < r) (one : 1 ∈ D) (e : L D r = 1) :
    Clear r (slope D r) := by sorry
theorem clear_subcritical (hr : 0 < r) (one : D.Nonempty → 1 ∈ D) (lt : L D r < 1) :
    Clear r (1-letters D r) := by sorry
theorem loop {A : ℝ⟦X⟧} (hr : 0 < r) (one : D.Nonempty → 1 ∈ D)
    (le : L D r ≤ 1)
    (e : A * ((1-letters D r : ℝ[X]) : ℝ⟦X⟧) = 1) :
    Form r (if L D r = 1 then 1 else 0) A := by sorry
theorem clear_linear (hr : 0 < r) (lt : r < 1) : Clear r (1-C r*X) := by sorry
theorem tail {A : ℝ⟦X⟧} {T : ℕ} (hr : 0 < r) (le : r ≤ 1)
    (e : A * ((1-C r*X : ℝ[X]) : ℝ⟦X⟧) =
      ((letters D r * (1-C r*X) + (C r*X)^T : ℝ[X]) : ℝ⟦X⟧)) :
    Form r (if r = 1 then 1 else 0) A := by sorry
theorem finite (D : Finset ℕ) (hr : 0 < r) (ne : D.Nonempty) :
    Form r 0 (letters D r : ℝ⟦X⟧) := by sorry
def alphabet (D : Finset ℕ) : ℝ⟦X⟧ := ∑ d ∈ D, PowerSeries.X^d
def loops (D : Finset ℕ) : ℝ⟦X⟧ := (1-alphabet D)⁻¹
def edge (D : Finset ℕ) (T : ℕ) (inf : Prop) : ℝ⟦X⟧ :=
  alphabet D + if inf then PowerSeries.X^T * (1-PowerSeries.X : ℝ⟦X⟧)⁻¹ else 0

theorem rescale (D : Finset ℕ) (r : ℝ) :
    PowerSeries.rescale r (alphabet D) = (letters D r : ℝ⟦X⟧) := by sorry
theorem loops_id (zero : 0 ∉ D) : loops D * (1-alphabet D) = 1 := by sorry
theorem loop_form (hr : 0 < r) (zero : 0 ∉ D) (one : D.Nonempty → 1 ∈ D)
    (le : L D r ≤ 1) :
    Form r (if L D r = 1 then 1 else 0) (PowerSeries.rescale r (loops D)) := by sorry
theorem edge_form {T : ℕ} {inf : Prop} (hr : 0 < r) (le : r ≤ 1) (ne : D.Nonempty ∨ inf) :
    Form r (if r = 1 ∧ inf then 1 else 0) (PowerSeries.rescale r (edge D T inf)) := by sorry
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
      (∏ q ∈ states i, loops (D q)) * (∏ b ∈ edges i, edge (E b) T (inf b)))) := by sorry
def realize (D E : Finset ℕ) (T : ℕ) (inf : Prop) (h : ℕ) :=
  ∑ j ∈ Finset.range h, (edge E T inf)^j * (loops D)^(j+1)

theorem power {A : ℝ⟦X⟧} {k : ℕ} (u : Form r k A) (n : ℕ) :
    Form r (n*k) (A^n) := by sorry
theorem realized {E : Finset ℕ} {T : ℕ} {inf : Prop} (hr : 0 < r) (lt : r < 1)
    (zero : 0 ∉ D) (one : 1 ∈ D) (e : L D r = 1) (ne : E.Nonempty ∨ inf) (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun n : ℕ =>
      r^n * PowerSeries.coeff n (realize D E T inf (h+1)) / (n:ℝ)^h)
      Filter.atTop (nhds c) := by sorry
end Factors
