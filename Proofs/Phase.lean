module
public import PowerTests
@[expose] public section
namespace Transfer
open Landau

theorem representative {P : Nat} (hp : 0 < P) (a : Nat) :
    ∃ z, 0 < z ∧ z ≤ P ∧ z % P = a % P ∧
      ∀ u, 0 < u → u ≤ P → u % P = a % P → u = z := by
  have small := Nat.mod_lt a hp
  by_cases h : a % P = 0
  · refine ⟨P, hp, Nat.le_refl _, (Nat.mod_self P).trans h.symm, ?_⟩
    intro u hu le eq
    by_cases lt : u < P
    · rw [Nat.mod_eq_of_lt lt, h] at eq
      omega
    · omega
  · refine ⟨a % P, by omega, by omega, Nat.mod_mod _ _, ?_⟩
    intro u hu le eq
    by_cases lt : u < P
    · exact (Nat.mod_eq_of_lt lt).symm.trans eq
    · have : u = P := by omega
      rw [this, Nat.mod_self] at eq
      exact False.elim (h eq.symm)

theorem prescribed {ds w : List Nat} {P Q R b y z : Nat}
    (hd : ∀ d ∈ ds, 1 < d) (hw : ∀ d ∈ w, 0 < d) (hQ : 0 < Q)
    (hL : order w = Q*R) (hdv : ∀ d ∈ ds, d ∣ P) (hr : P ≤ R)
    (hc : ∀ d ∈ ds, Nat.Coprime d R) (run : Run ds b y)
    (hz : 0 < z) (hb : z ≤ P) (eq : z % P = R*b%P) :
    First (w.sum+2*ds.length) 1 (Q*z+order w*y) ∧
    order w*y + Q*z ≤ Delay.H (w.sum+2*ds.length) ∧
    order w*y < order w*y + Q*z := by
  have matchTests : ∀ j, Clear ds (z+R*j) ↔ Clear ds (b+j) := by
    intro j
    have iff (d : Nat) (mem : d ∈ ds) : d ∣ z+R*j ↔ d ∣ b+j := by
      have same : z%d = R*b%d := by
        rw [← Nat.mod_mod_of_dvd z (hdv d mem),eq,Nat.mod_mod_of_dvd _ (hdv d mem)]
      have fact : (z+R*j)%d = (R*(b+j))%d := by
        rw [Nat.left_distrib, Nat.add_mod z, same,← Nat.add_mod]
      rw [Nat.dvd_iff_mod_eq_zero,fact,← Nat.dvd_iff_mod_eq_zero]
      exact ⟨(hc d mem).dvd_of_dvd_mul_left,fun h => Nat.dvd_mul_left_of_dvd h _⟩
    exact ⟨fun h d m t => h d m ((iff d m).mpr t),fun h d m t => h d m ((iff d m).mp t)⟩
  have pos := Nat.mul_pos hQ hz
  have hi := Nat.mul_le_mul_left Q (Nat.le_trans hb hr)
  have first := embed_run (z:=z) (A:=1) hd hw hQ hL pos (by omega) run matchTests
  exact ⟨first, by have := lower first; omega, by omega⟩

end Transfer
