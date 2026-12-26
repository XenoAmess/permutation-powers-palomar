module
public import ArithmeticWindow

@[expose] public section
noncomputable section
namespace SignedWindow
open ArithmeticWindow Finset

abbrev Rule := ℕ × ℕ × Finset ℤ

def legal (b : Rule) := 0 < b.1 ∧ 0 < b.2.1 ∧ b.2.2.card ≤ b.2.1 ∧
  ∀ z ∈ b.2.2, -(b.2.1 : ℤ) < z ∧ z < (b.2.1 : ℤ)

def passes (l : List Rule) (e : ℕ) :=
  ∀ b ∈ l, ∀ z ∈ b.2.2, (e:ℤ) % b.1 ≠ z % b.1

def residue (d : ℕ) (z : ℤ) := (z % (d:ℤ)).toNat

def pad (k : ℕ) (xs : List ℕ) := xs ++ match xs with
    | [] => []
    | a::_ => List.replicate (k-xs.length) a

def packet (b : Rule) : Piece :=
  (b.1, pad b.2.1 (b.2.2.toList.map (residue b.1)))

theorem reduce {d k : ℕ} {z : ℤ} (hd : 0 < d) (lo : -(k:ℤ) < z) (hi : z < k) :
    residue d z < d ∧ (residue d z ≤ k ∨ d - residue d z ≤ k) ∧
    ∀ e : ℕ, e%d = residue d z%d ↔ (e:ℤ) % d = z % d := by
  have dp : 0 < (d:ℤ) := by omega
  have a := Int.emod_nonneg z dp.ne'
  have b := Int.emod_lt_of_pos z dp
  have lt : residue d z < d := by unfold residue;omega
  refine ⟨lt,?_,?_⟩
  · by_cases ge : d ≤ k
    · omega
    unfold residue
    by_cases hs : 0 ≤ z
    · rw [Int.emod_eq_of_lt hs (by omega)];omega
    · have eq : (z+(d:ℤ))%d = z%d := by rw [Int.add_emod,Int.emod_self,add_zero,Int.emod_emod]
      rw [← eq,Int.emod_eq_of_lt (by omega) (by omega)];omega
  · intro e
    rw [Nat.mod_eq_of_lt lt,← Int.natCast_emod]
    unfold residue
    omega

theorem packet_spec {b : Rule} (h : legal b) :
    centered (packet b) ∧ (packet b).2.length+1 ≤ 2*b.2.1 ∧
      ∀ y, (∀ a ∈ (packet b).2, y % (packet b).1 ≠ a % (packet b).1) ↔
        ∀ z ∈ b.2.2, (y:ℤ) % b.1 ≠ z % b.1 := by
  obtain ⟨hd,hk,le,bnd⟩ := h
  let xs := b.2.2.toList.map (residue b.1)
  have len : xs.length ≤ b.2.1 := by simpa [xs]
  have eq (a : ℕ) : a ∈ (packet b).2 ↔ a ∈ xs := by
    change a ∈ pad b.2.1 xs ↔ _
    unfold pad
    cases xs with
    | nil => simp
    | cons x l =>
      simp only [List.mem_append,List.mem_cons,List.mem_replicate]
      tauto
  have sz : (packet b).2.length ≤ b.2.1 ∧
      (xs ≠ [] → (packet b).2.length = b.2.1) := by
    change (pad b.2.1 xs).length ≤ b.2.1 ∧ (xs ≠ [] → (pad b.2.1 xs).length = b.2.1)
    unfold pad
    generalize hx : xs = t at *
    cases t <;> simp only [List.length_cons,List.length_nil,List.length_append,List.length_replicate] at * <;> grind
  refine ⟨⟨hd,?_⟩,by omega,?_⟩
  · intro a ha
    have ne := List.ne_nil_of_mem ((eq a).mp ha)
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((eq a).mp ha)
    have hs := bnd z (Finset.mem_toList.mp hz)
    have res := reduce hd hs.1 hs.2
    rw [sz.2 ne]
    exact ⟨res.1,res.2.1⟩
  · intro y
    constructor
    · intro h z hz e
      have hs := bnd z hz
      exact h _ ((eq _).mpr (List.mem_map.mpr ⟨z,Finset.mem_toList.mpr hz,rfl⟩))
        (((reduce hd hs.1 hs.2).2.2 y).mpr e)
    · intro h a ha e
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((eq a).mp ha)
      have hs := bnd z (Finset.mem_toList.mp hz)
      exact h z (Finset.mem_toList.mp hz) (((reduce hd hs.1 hs.2).2.2 y).mp e)


theorem pack {l : List Rule} (h : ∀ b ∈ l, legal b) :
    (∀ v ∈ l.map packet, centered v) ∧
    size (l.map packet) ≤ 2*(l.map fun b => b.2.1).sum ∧
    ∀ e, Success (l.map packet) e ↔ passes l e := by
  induction l with
  | nil => simp [size,Success,passes]
  | cons b l ih =>
    obtain ⟨hb,hl⟩ := List.forall_mem_cons.mp h
    obtain ⟨pr,le,iff'⟩ := ih hl
    obtain ⟨p,cost,same⟩ := packet_spec hb
    rw [List.map_cons,List.map_cons,List.sum_cons]
    refine ⟨List.forall_mem_cons.mpr ⟨p,pr⟩,?_,?_⟩
    · rw [show size (packet b :: l.map packet) = (packet b).2.length+1+size (l.map packet) by simp [size]]
      omega
    intro e
    simp only [Success,passes,List.forall_mem_cons] at iff' ⊢
    exact and_congr (same e) (iff' e)

theorem first {m A B j : ℕ} {l : List Rule} (hm : 256 ≤ m) (hb : 0 < B)
    (h : ∀ b ∈ l, legal b) (len : (l.map fun b => b.2.1).sum ≤ m) (hit : passes l (A+B*j)) :
    ∃ i : ℕ, (i:ℝ) < Real.exp (1400*√((m:ℝ)*Real.log m)) ∧ passes l (A+B*i) := by
  obtain ⟨good,sizele,eq⟩ := pack h
  obtain ⟨i,lt,ok⟩ := ArithmeticWindow.first (m:=2*m) (A:=A) (B:=B) (j:=j) (by omega)
    hb good (by omega) ((eq _).mpr hit)
  refine ⟨i,lt_of_lt_of_le lt ?_,(eq _).mp ok⟩
  apply Real.exp_le_exp.mpr
  push_cast
  have pos : (256:ℝ) ≤ m := by exact_mod_cast hm
  have le := Real.log_le_log (show (0:ℝ)<2*m by linarith) (show (2:ℝ)*m ≤ (m:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at le
  norm_num at le
  have u : 2*m*Real.log (2*m:ℝ) ≤ 4*((m:ℝ)*Real.log m) := by
    linarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) m)]
  have a := Real.sqrt_le_sqrt u
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at a
  have b : Real.sqrt 4 = 2 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [b] at a
  linarith

end SignedWindow
