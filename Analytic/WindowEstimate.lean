module
public import ArithmeticWindow
public import PowerTests

@[expose] public section
noncomputable section
namespace WindowEstimate
open Model

def AP (m t : ℕ) : Prop :=
  ∀ (n : ℕ) (σ p : ℕ → ℕ), Boundary.Permutes m σ →
    Boundary.Permutes n p → Boundary.Avoids312 n p → ¬ Boundary.HeightAtLeastThree n p →
    ∀ A B : ℕ, 0 < A → 0 < B →
    (∃ j, Emb m σ n (power p (A+B*j))) →
    ∃ i, i < t ∧ Emb m σ n (power p (A+B*i))

theorem least (m : ℕ) : ∃ t, AP m t ∧ ∀ v, AP m v → t ≤ v := by
  classical
  have ex : ∃ t, AP m t := by
    refine ⟨FiniteTests.P m,?_⟩
    intro n σ p _ hp h3 h2 A B _ _ h
    obtain ⟨j,hj⟩ := h
    by_contra fail
    exact ((FiniteTests.progression A B hp h3 h2).mpr
      (fun i hi hit => fail ⟨i,hi,hit⟩)) j hj
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ => Nat.find_min' ex⟩

def HAP (m : ℕ) := Classical.choose (least m)

theorem comparison (m : ℕ) :
    Landau.g m ≤ Delay.H m ∧ Delay.H m ≤ HAP m := by
  refine ⟨Examples.baseline m,(Delay.H_spec m).2 _ ?_⟩
  intro n σ p hs hp h3 h2 hit
  obtain ⟨e,he,found⟩ := hit
  have u : AP m (HAP m) := (Classical.choose_spec (least m)).1
  obtain ⟨i,hi,w⟩ := u n σ p hs hp h3 h2 1 1 (by decide) (by decide)
    ⟨e-1,by rw [show 1+1*(e-1)=e by omega];exact found⟩
  exact ⟨1+1*i,by omega,by omega,w⟩

theorem upper {m : ℕ} (hm : 256 ≤ m) :
    HAP m ≤ ⌈Real.exp (700 * √((m:ℝ)*Real.log m))⌉₊ := by
  apply (Classical.choose_spec (least m)).2
  intro n σ p _ hp h3 h2 A B _ hb hit
  obtain ⟨j,hj⟩ := hit
  obtain ⟨xs,hd,hc,hr,hw,back⟩ := Sieve.centered hp h3 h2 hj
  obtain ⟨i,hi,w⟩ := ArithmeticWindow.first (A:=A) (j:=j) (xs:=xs) hm hb
    (fun b h => ⟨hd b h,hr b h⟩) hc hw
  exact ⟨i,Nat.lt_ceil.mpr hi,back _ w⟩


open Real Finset

theorem primorial {m n : ℕ} (room : n.primeCounting*n ≤ m) :
    Chebyshev.theta n ≤ Real.log (Landau.g m) := by
  let v := n.primesLE.toList
  have pr : ∀ p ∈ v, p.Prime :=
    fun _ h => (Nat.mem_primesLE.mp (Finset.mem_toList.mp h)).2
  have sum : v.sum ≤ m := by
    have upper (w : List ℕ) (h : ∀ p ∈ w, p ≤ n) : w.sum ≤ w.length*n := by
      induction w with
      | nil => simp
      | cons a w ih =>
        obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
        rw [List.sum_cons,List.length_cons,add_mul,one_mul,add_comm]
        exact Nat.add_le_add (ih tail) head
    have u := upper v (fun _ h => (Nat.mem_primesLE.mp (Finset.mem_toList.mp h)).1)
    simp only [v,Finset.length_toList,Nat.primesLE_card_eq_primeCounting] at u
    exact u.trans room
  have pos := Landau.order_pos (l:=v) fun _ h => (pr _ h).pos
  have dv : n.primesLE ⊆ (Landau.order v).primeFactors := by
    intro p hp
    have t : p ∈ v := Finset.mem_toList.mpr hp
    have pd := (Landau.order_spec v _).mp (dvd_refl (Landau.order v)) p t
    exact Nat.mem_primeFactors.mpr ⟨pr p t,pd,pos.ne'⟩
  have up : (∏ p ∈ n.primesLE,p) ≤ Landau.g m :=
    (Nat.le_of_dvd pos (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ (fun x => x) dv)
      (Nat.prod_primeFactors_dvd _))).trans (Landau.le_g (fun _ h => (pr _ h).two_le) sum)
  have positive (p : ℕ) (h : p ∈ n.primesLE) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.mem_primesLE.mp h).2.pos
  rw [Chebyshev.theta_eq_sum_primesLE_log,
    ← Real.log_prod (s:=n.primesLE) (f:=fun p => (p:ℝ)) (fun p h => (positive p h).ne')]
  exact Real.log_le_log (Finset.prod_pos positive) (by rw [← Nat.cast_prod];exact Nat.cast_le.mpr up)

theorem theta {n : ℕ} (hn : 64^4 ≤ n) : (n:ℝ)/4 ≤ Chebyshev.theta n := by
  have h : (64:ℝ)^4 ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have lo : 1/2 ≤ Real.log 2 := by
    have q := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at q
    linarith
  have s := Real.sq_sqrt pos.le
  have t := Real.sq_sqrt (sqrt_nonneg (n:ℝ))
  have big : (64:ℝ)^2 ≤ √(n:ℝ) := by nlinarith [sqrt_nonneg (n:ℝ)]
  have large : (64:ℝ) ≤ √(√(n:ℝ)) := by nlinarith [sqrt_nonneg (√(n:ℝ))]
  have u := log_le_sub_one_of_pos (sqrt_pos_of_pos (sqrt_pos_of_pos pos))
  rw [Real.log_sqrt (sqrt_nonneg _),Real.log_sqrt pos.le] at u
  have a : 16 * log (n:ℝ) ≤ √(n:ℝ) := by nlinarith
  have b := log_le_log (show (0:ℝ)<n+1 by positivity) (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at b
  norm_num at b
  apply le_trans _ (Chebyshev.theta_ge n)
  nlinarith [mul_le_mul_of_nonneg_left a (sqrt_nonneg (n:ℝ)),mul_le_mul_of_nonneg_left lo pos.le]


theorem lower {m : ℕ} (hm : 2^56 ≤ m) :
    √((m:ℝ)*log m)/64 ≤ log (Landau.g m) := by
  have h : (2:ℝ)^56 ≤ m := by exact_mod_cast hm
  have lm := (PrimeBudget.sizes (m:=m) (by omega)).1
  have z : (m:ℝ) ≤ (m:ℝ)*log m := le_mul_of_one_le_right (by positivity) lm
  let X := √((m:ℝ)*log m)
  let n := ⌊X/8⌋₊
  have sq : X^2 = m*log m := Real.sq_sqrt (by linarith)
  have xp : 0 ≤ X := sqrt_nonneg _
  have xbig : 2^28 ≤ X := by nlinarith
  have left : (n:ℝ) ≤ X/8 := Nat.floor_le (by positivity)
  have right : X/8 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have ge : (64:ℝ)^4 ≤ n := by linarith
  have hn : 64^4 ≤ n := by exact_mod_cast ge
  have f : X ≤ (n:ℝ)^2 := by nlinarith
  have g : (m:ℝ) ≤ (n:ℝ)^4 := by nlinarith
  have logn := Real.log_le_log (show 0 < (m:ℝ) by linarith) g
  rw [Real.log_pow] at logn
  norm_num at logn
  have u := PrimeBudget.counting (k:=n) (by omega)
  have room : n.primeCounting * n ≤ m := by
    have c := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) n)
    have b := mul_le_mul_of_nonneg_left logn (Nat.cast_nonneg (α:=ℝ) m)
    have sqn : 64*(n:ℝ)^2 ≤ X^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    have ok : (n.primeCounting:ℝ)*n ≤ m := by
      apply (mul_le_mul_iff_left₀ (show 0 < log (n:ℝ) by linarith)).mp
      linarith [sq_nonneg (n:ℝ)]
    exact_mod_cast ok
  exact le_trans (show X/64 ≤ (n:ℝ)/4 by linarith) ((theta hn).trans (primorial room))

theorem logarithms {m : ℕ} (hm : 2^56 ≤ m) :
    √((m:ℝ)*log m)/64 ≤ log (Delay.H m) ∧
    log (Delay.H m) ≤ log (HAP m) ∧
    log (HAP m) ≤ 701 * √((m:ℝ)*log m) := by
  obtain ⟨u,v⟩ := comparison m
  have pg : 0 < (Landau.g m:ℝ) := by exact_mod_cast Landau.g_pos m
  have ph := lt_of_lt_of_le pg (Nat.cast_le.mpr u)
  have pa := lt_of_lt_of_le ph (Nat.cast_le.mpr v)
  refine ⟨(lower hm).trans (log_le_log pg (Nat.cast_le.mpr u)),
    log_le_log ph (Nat.cast_le.mpr v),?_⟩
  let X := √((m:ℝ)*log m)
  have lm := (PrimeBudget.sizes (m:=m) (by omega)).1
  have xm : 1 ≤ X := by
    apply Real.le_sqrt (by norm_num) (by positivity) |>.mpr
    have : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith
  rw [Real.log_le_iff_le_exp pa]
  have hi : (HAP m:ℝ) < exp (700*X)+1 :=
    lt_of_le_of_lt (Nat.cast_le.mpr (upper (by omega : 256 ≤ m))) (Nat.ceil_lt_add_one (Real.exp_pos _).le)
  rw [show 701*X = 700*X + X by ring,Real.exp_add]
  have e : 1 ≤ exp (700*X) := Real.one_le_exp_iff.mpr (by linarith)
  nlinarith [Real.add_one_le_exp X,mul_le_mul_of_nonneg_left (Real.add_one_le_exp X) (Real.exp_pos (700*X)).le]

end WindowEstimate
