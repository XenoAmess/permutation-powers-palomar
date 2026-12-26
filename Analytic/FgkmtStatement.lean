/-
Adapted from lefttosolve2/open-math-agents (Apache-2.0).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Source: https://github.com/lefttosolve2/open-math-agents/blob/b8874927eda292dcb6dfefe1f74c44821ac5c4b3/reductions/Erdos687.erdos_687.variants.fgkmt.R2.lean
Changes: module header, import and declaration names, direct full-coverage
target in place of the statement about the maximum from FormalConjectures.
Compatibility updates for Mathlib v4.37.1.
-/
module
public import Mathlib

@[expose] public def Green46.IsCoveredByResidues (x y : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, Nat.Prime p ∧ m ≡ a p [MOD p]

@[expose] public def FullCover : Prop := ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in Filter.atTop,
  ∃ k : ℕ, b * ((n:ℝ) * Real.log n * Real.log (Real.log (Real.log n)) /
    Real.log (Real.log n)) ≤ k ∧ Green46.IsCoveredByResidues n k

-- Flat 4-hypothesis reduction of Erdos687.erdos_687.variants.fgkmt.
-- Assembles merged reductions R1, R1.H1.R1, R1.H1.R1.H2.R1, R1.H1.R1.H2.R1.H1.R1 and
-- merged proofs R1.H2, R1.H3, R1.H1.R1.H2.R1.H2, R1.H1.R1.H2.R1.H1.R1.H2, R1.H1.R1.H2.R1.H1.R1.H3.
-- Credits to the original authors of the merged components.

namespace OMA.R_Erdos687_erdos_687_variants_fgkmt_R2

open Filter Finset Real

@[expose] public def H1 : Prop :=
  ∀ c : ℝ, 0<c → ∀ᶠ x : ℕ in atTop,
  let X : ℝ := x
  let U := log (log X)
  let y := c*X*log X*log U/U
  let z := X^(log U/(4*U))
  let P := (Ioc (x/2) x).filter Nat.Prime
  let S := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ p ∉ P ∧ log X^20 < p)
  let V := (Ioc x ⌊y⌋₊).filter Nat.Prime
  let M := (V.card:ℝ)*(∏ p ∈ S,(1-1/(p:ℝ)))
  0 < ⌊y⌋₊ ∧ 1 < log X^20 ∧ exp ((log ⌊y⌋₊ / log 2)/(log X^20-1)) ≤ 1+1/128 ∧
  128 ≤ M ∧ 60*c*(X*U/log X) ≤ M ∧ M ≤ 100*c*(X*U/log X)

@[expose] public def H2 : Prop :=
  ∀ K : ℝ, 3≤K → ∃ D : ℝ, 0<D ∧ ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    ∀ (P V : Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ) (C : ℝ),
      P.card ≤ x → U^3 < V.card → V.card ≤ x^100 → 3≤C → C≤K →
      (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ (e.card:ℝ) ≤ √(log X)) →
      (∀ p ∈ P, (∑ e ∈ E p, w p e)=1 ∧ ∀ e ∈ E p, 0≤w p e) →
      (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) ≤ X^(-3/5:ℝ)) →
      (∀ q ∈ V, |(∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e)-C| ≤ 1/U^2) →
      (∀ q ∈ V, ∀ r ∈ V, q<r →
        (∑ p ∈ P, ∑ e ∈ (E p).filter (fun e => q ∈ e ∧ r ∈ e), w p e) ≤ X^(-3/5:ℝ)) →
      ∃ f : ℕ → Finset ℕ, (∀ p ∈ P, f p = ∅ ∨ f p ∈ E p) ∧
        ((V\P.biUnion f).card:ℝ) ≤ D*V.card/U

@[expose] public def H3 : Prop :=
  ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ (B : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) ∧
      ∃ M : ℕ → ℝ,
        (∀ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊, Nat.Coprime q B → ∀ a : (ZMod q)ˣ,
          |(((Finset.Ioc (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card : ℝ) -
            (((Finset.Ioc (x / 2) x).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)| ≤ M q) ∧
        (∑ q ∈ (Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊).filter (fun q => Nat.Coprime q B), M q) ≤
          C * (x : ℝ) * Real.exp (-c₂ * √(Real.log x))

@[expose] public def H4 : Prop :=
  ∀ c c₁ c₂ C d₁ : ℝ, 0 < c → 0 < c₁ → 0 < c₂ → 0 < C → 0 < d₁ →
    ∀ᶠ x : ℕ in Filter.atTop,
      let X : ℝ := x
      let L := Real.log X
      let U := Real.log L
      let y := c * X * L * Real.log U / U
      let r := ⌊L ^ (1 / 5 : ℝ)⌋₊
      let P := (Finset.Ioc (x / 2) x).filter Nat.Prime
      let V := (Finset.Ioc x ⌊y⌋₊).filter Nat.Prime
      let T := Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)
      (1 / 10 : ℝ) * X / L ≤ (P.card : ℝ) →
      ∀ (B : ℕ) (M : ℕ → ℝ) (H : Finset ℕ) (g : ℝ → ℝ),
        (B = 1 ∨ B.Prime) → (B : ℝ) ≤ Real.exp (c₁ * √L) →
        (∀ q ∈ Finset.Icc 1 ⌊X ^ (1 / 3 : ℝ)⌋₊, Nat.Coprime q B → ∀ a : (ZMod q)ˣ,
          |(((Finset.Ioc (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card : ℝ) -
            (P.card : ℝ) / (q.totient : ℝ)| ≤ M q) →
        (∑ q ∈ (Finset.Icc 1 ⌊X ^ (1 / 3 : ℝ)⌋₊).filter (fun q => Nat.Coprime q B), M q) ≤
          C * X * Real.exp (-c₂ * √L) →
        H.card = r → (∀ h ∈ H, h.Prime ∧ r < h ∧ h ≤ 2 * r ^ 2) →
        Measurable g → (∀ u, 0 ≤ g u ∧ g u ≤ 1) → AntitoneOn g (Set.Ici 0) →
        (∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) →
        let γ := ∫ u : ℝ, (g u) ^ 2
        let α := ∫ u : ℝ, g u
        (32 * Real.log r)⁻¹ ≤ γ →
        (∫ u : ℝ, u * (g u) ^ 2) ≤ (1 / 4) * γ →
        (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤ (r : ℝ) ^ (1 / 2 : ℝ) * γ →
        d₁ * Real.log r * γ ≤ α ^ 2 →
        ∃ (w : ℕ → ℤ → ℝ) (A : ℝ), X ^ (-(1 / 20 : ℝ)) ≤ A ∧
          (∀ p ∈ P, (∀ n, 0 ≤ w p n) ∧ (∀ n, n ∉ T → w p n = 0) ∧ (∀ n, w p n ≤ X ^ (1 / 4 : ℝ)) ∧
            |(∑ n ∈ T, w p n) - 2 * y * A| ≤ (1 / U ^ 4) * (2 * y * A)) ∧
          (∀ q ∈ V,
            let M₂ := (B.totient : ℝ) / (B : ℝ) * (P.card : ℝ) * (L / 10) * (α ^ 2 / γ) * A
            |(∑ p ∈ P, ∑ h ∈ H, w p ((q : ℤ) - (h : ℤ) * p)) - M₂| ≤ (1 / U ^ 4) * M₂)

public theorem main : H1 → H2 → H3 → H4 → FullCover := by sorry
end OMA.R_Erdos687_erdos_687_variants_fgkmt_R2
public theorem OMA.coverH1 : OMA.R_Erdos687_erdos_687_variants_fgkmt_R2.H1 := by sorry
public theorem OMA.coverH2 : OMA.R_Erdos687_erdos_687_variants_fgkmt_R2.H2 := by sorry
public theorem OMA.coverH3 : OMA.R_Erdos687_erdos_687_variants_fgkmt_R2.H3 := by sorry
public theorem OMA.coverH4 : OMA.R_Erdos687_erdos_687_variants_fgkmt_R2.H4 := by sorry
