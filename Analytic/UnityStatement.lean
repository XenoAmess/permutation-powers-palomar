module
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Vandermonde
@[expose] public section
noncomputable section
namespace Unity
open Finset

abbrev Row := ℕ × List ℕ × ℕ × ℕ
def root (d : ℕ) := Complex.exp (2 * Real.pi * Complex.I / d)
def piece (z : ℂ) (c b : ℕ) (s : List ℕ) (j : ℕ) :=
  (s.map fun a => z^(c+b*j) - z^a).prod
def value (xs : List Row) (j : ℕ) :=
  (xs.map fun r => piece (root r.1) r.2.2.1 r.2.2.2 r.2.1 j).prod
def hits (xs : List Row) (j : ℕ) :=
  ∀ r ∈ xs, ∀ a ∈ r.2.1, (r.2.2.1 + r.2.2.2 * j) % r.1 ≠ a % r.1
def budget (xs : List Row) := (xs.map fun r => r.2.1.length + 1).prod
def Span (s : Finset ℂ) (f : ℕ → ℂ) :=
  ∃ v : ℂ → ℂ, ∀ j, f j = ∑ z ∈ s, v z * z^j

theorem primitive {d : ℕ} (h : 0 < d) : IsPrimitiveRoot (root d) d := by sorry
theorem phase {d : ℕ} (h : 0 < d) (i a : ℕ) :
    (root d)^i = (root d)^a ↔ i%d = a%d := by sorry
theorem detects (xs : List Row) (hd : ∀ r ∈ xs, 0 < r.1) (j : ℕ) :
    value xs j ≠ 0 ↔ hits xs j := by sorry
theorem collect {ι : Type} (s : Finset ι) (p v : ι → ℂ) {t : Finset ℂ}
    (h : ∀ i ∈ s, p i ∈ t) :
    Span t (fun j => ∑ i ∈ s, v i * p i ^ j) := by sorry
theorem constant : Span {1} (fun _ => 1) := by sorry
theorem shift {s t : Finset ℂ} {f : ℕ → ℂ} (h : Span s f) (a b : ℂ)
    (ht : ∀ z ∈ s, b*z ∈ t) : Span t (fun j => a*b^j*f j) := by sorry
theorem difference {s : Finset ℂ} {f g : ℕ → ℂ} (h : Span s f) (k : Span s g) :
    Span s (fun j => f j - g j) := by sorry
theorem powers (z : ℂ) (c b : ℕ) (s : List ℕ) :
    Span ((range (s.length+1)).image (fun k => (z^b)^k)) (piece z c b s) := by sorry
theorem multiply {s t : Finset ℂ} {f g : ℕ → ℂ} (h : Span s f) (k : Span t g) :
    ∃ u : Finset ℂ, u.card ≤ s.card * t.card ∧ Span u (fun j => f j * g j) := by sorry
theorem expand (xs : List Row) :
    ∃ s : Finset ℂ, s.card ≤ budget xs ∧ Span s (value xs) := by sorry
theorem coefficients (s : Finset ℂ) (v : ℂ → ℂ)
    (h : ∀ j < s.card, (∑ z ∈ s, v z * z^j) = 0) : ∀ z ∈ s, v z = 0 := by sorry
theorem affine (xs : List Row) (hd : ∀ r ∈ xs, 0 < r.1) (h : ∃ j, hits xs j) :
    ∃ j, j < budget xs ∧ hits xs j := by sorry
end Unity
