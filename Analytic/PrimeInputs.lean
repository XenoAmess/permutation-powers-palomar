module
public import Primorial
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Benefit
@[expose] public section
noncomputable section
namespace Iterated
open Real Filter Topology

def X (m : ℕ) := √((m:ℝ)*log m)
def x (m : ℕ) := ⌊X m/4⌋₊
def L (y : ℝ) := log (log y)
def M (y : ℝ) := log (L y)
def scale (y : ℝ) := y * log y * M y / L y
def target (m : ℕ) := X m * log m * M m / L m

theorem large : Tendsto X atTop atTop := by
  exact tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem arg : Tendsto x atTop atTop :=
  tendsto_nat_floor_atTop.comp (large.atTop_div_const (by norm_num : (0:ℝ) < 4))

theorem size : ∀ᶠ m in atTop, 8 ≤ X m ∧ 1024 ≤ (m:ℝ) ∧ 1 ≤ log m ∧ log m ≤ m ∧
    0 < (x m:ℝ) ∧ X m/8 ≤ x m ∧ (x m:ℝ) ≤ m ∧ (m:ℝ) ≤ (x m:ℝ)^4 := by
  filter_upwards [large.eventually_ge_atTop 8,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 4096,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with m a b c
  change 1 ≤ log m at c
  have p : (0:ℝ) < m := by linarith
  have q : log m ≤ m := by linarith [log_le_sub_one_of_pos p]
  have g : (X m)^2 = m*log m := Real.sq_sqrt (by positivity)
  have low : X m/8 ≤ x m := by unfold x; linarith [Nat.lt_floor_add_one (X m/4)]
  have up : (x m:ℝ) ≤ X m/4 := Nat.floor_le (by linarith)
  have xx : X m ≤ m := by nlinarith [mul_le_mul_of_nonneg_left q p.le]
  have y : 0 < (x m:ℝ) := by linarith
  refine ⟨a,by linarith,c,q,y,low,by linarith,?_⟩
  have k : (m:ℝ) ≤ 64*(x m:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_left c p.le]
  nlinarith [mul_le_mul_of_nonneg_left (show (64:ℝ) ≤ (x m:ℝ)^2 by linarith)
    (sq_nonneg (x m:ℝ))]

theorem logs : ∀ᶠ m in atTop,
    0 < L (x m) ∧ L (x m) ≤ L m ∧ 0 < M (x m) ∧ 0 < M m ∧
    log m ≤ 4 * log (x m) ∧ M m ≤ 2 * M (x m) := by
  have l : Tendsto (fun m => L (x m)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp arg))
  have u : Tendsto (fun m => M (x m)) atTop atTop := tendsto_log_atTop.comp l
  filter_upwards [size,l.eventually_ge_atTop 4,u.eventually_ge_atTop 2] with m b e f
  obtain ⟨_,_,lm,_,p,_,le,q⟩ := b
  have a : log m ≤ 4 * log (x m) := by
    have g := Real.log_le_log (show (0:ℝ) < m by linarith) q
    rw [Real.log_pow] at g
    norm_num at g
    exact g
  have lx : 0 < log (x m) := by linarith
  have lp : 0 < L (x m) := by linarith
  have le' : L (x m) ≤ L m := Real.log_le_log lx (Real.log_le_log p le)
  have mp : 0 < M (x m) := by linarith
  have mp' : 0 < M m := mp.trans_le (Real.log_le_log lp le')
  refine ⟨lp,le',mp,mp',a,?_⟩
  have a' : L m ≤ 2 * L (x m) := by
    have g := Real.log_le_log (show 0 < log m by linarith) a
    rw [Real.log_mul (by norm_num) lx.ne'] at g
    unfold L at *
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have g := Real.log_le_log (lp.trans_le le') a'
  rw [Real.log_mul (by norm_num) lp.ne'] at g
  unfold M at *
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem substitute : ∀ᶠ m in atTop, 0 < target m ∧ target m ≤ 64*scale (x m) := by
  filter_upwards [size,logs] with m a b
  obtain ⟨p,_,q,_,u,v,_,_⟩ := a
  obtain ⟨lp,le,mp,mq,lt,gt⟩ := b
  have lq := lp.trans_le le
  have xp : 0 < X m := by linarith
  have lm : 0 < log m := by linarith
  have lx : 0 < log (x m) := by linarith
  unfold target scale
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc]
  apply div_le_div₀ (by positivity) _ lp le
  have h := mul_le_mul (show X m ≤ 8*x m by linarith) lt lm.le (by positivity)
  have g := mul_le_mul h gt mq.le (by positivity)
  exact g.trans_eq (by ring)
end Iterated

namespace Gain
open Iterated Primorial Filter Real Topology
open Landau (g)

def r (m : ℕ) := (primes (x m)).length
def n (m : ℕ) := m - 2*r m

def Coverage := ∃ a : ℝ, 0 < a ∧ ∀ᶠ u : ℕ in atTop,
  ∃ k : ℕ, a * scale u ≤ k ∧ Cover u k

def Estimates :=
  Tendsto (fun m => log (P (x m)) / X m) atTop (𝓝 (1/4)) ∧
  Tendsto (fun m => r m * log m / X m) atTop (𝓝 (1/2)) ∧
  Tendsto (fun m => log (g (n m)) / X m) atTop (𝓝 1)

def Local := ∃ C : ℝ, ∀ᶠ t : ℕ in atTop, ∃ (cost : ℕ → ℝ) (N : ℕ) (ρ : ℝ),
  0 < N ∧ 0 < ρ ∧ cost 1 = 0 ∧ (∀ j : ℕ, cost (g j) ≤ j) ∧
  (∀ j : ℕ, 0 < j → 0 ≤ Benefit.D cost N ρ j) ∧
  Benefit.D cost N ρ (g t) + t - cost (g t) ≤ C * ρ

theorem positive (u : ℕ) : 0 < P u := by
  have p (l : List ℕ) (h : ∀ i ∈ l, 1 < i) : 0 < l.prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.forall_mem_cons] at h
      exact Nat.mul_pos (by omega) (ih h.2)
  exact p _ (fun i hi => (Primorial.mem.mp hi).2.1)

theorem sharp (cover : Coverage) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ m in atTop, b * target m ≤ Y (x m) := by
  obtain ⟨a,p,c⟩ := cover
  refine ⟨a/64,by positivity,?_⟩
  filter_upwards [arg.eventually c,substitute] with m g h
  obtain ⟨k,low,w⟩ := g
  have u := ((longest _).2.2 k).mp ((translate _ _).mp w)
  have v := mul_le_mul_of_nonneg_left h.2 p.le
  linarith [Nat.cast_le (α:=ℝ) |>.mpr u]

theorem basic (est : Estimates) :
    ∀ᶠ m in atTop, 0 < n m ∧ m = n m + 2*r m ∧ m ≤ 2*n m ∧
      ((m:ℝ) - n m)*log m ≤ 2*X m ∧ P (x m)*(n m)^(r m) ≤ g (n m) := by
  obtain ⟨u,v,w⟩ := est
  filter_upwards [size, u.eventually (gt_mem_nhds (by norm_num : (1:ℝ)/4 < 5/16)),
    v.eventually (gt_mem_nhds (by norm_num : (1:ℝ)/2 < 9/16)),
    w.eventually (lt_mem_nhds (by norm_num : (7:ℝ)/8 < 1)),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 4]
      with m b hp hq hg hl
  obtain ⟨hx,hm,l,lm,_⟩ := b
  change 4 ≤ log m at hl
  have px : 0 < X m := by linarith
  have s := (div_lt_iff₀ px).mp hq
  have q : X m ≤ m := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left lm (Nat.cast_nonneg m)]⟩
  have small : 4*r m ≤ m := by
    have h : 4*(r m:ℝ) ≤ (m:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (r m))]
    exact_mod_cast h
  have pos : 0 < m := by exact_mod_cast (by linarith : (0:ℝ) < m)
  have e : m = n m + 2*r m := by unfold n;omega
  have ep : (m:ℝ) = (n m:ℝ) + 2*r m := by exact_mod_cast e
  have a : 0 < n m := by omega
  refine ⟨a,e,by omega,?_,Benefit.room (positive _) a (Landau.g_pos _) (X:=X m) ?_ ?_ ?_⟩
  · rw [show (m:ℝ) - n m = 2*r m by linarith]
    linarith
  · linarith [(div_lt_iff₀ px).mp hp]
  · have h := Real.log_le_log (show 0 < (n m:ℝ) by positivity)
      (show (n m:ℝ) ≤ m by exact_mod_cast (by omega : n m ≤ m))
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (r m))]
  · linarith [(lt_div_iff₀ px).mp hg]

theorem growth (est : Estimates) : Tendsto n atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [basic est,eventually_ge_atTop (2*k)] with m h hm
  have := h.2.2.1
  omega

theorem first (est : Estimates) (loc : Local) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ m in atTop, b * Y (x m) < (Delay.H m : ℝ) / g m := by
  obtain ⟨C,hc⟩ := loc
  refine ⟨exp (-(C+8)),Real.exp_pos _,?_⟩
  filter_upwards [basic est,size,(growth est).eventually hc,large.eventually_ge_atTop (2*C),
      est.2.2.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 3/2))]
      with m h info cond bc hlog
  obtain ⟨np,e,b,s,gain⟩ := h
  obtain ⟨cost,N,ρ,p,rp,z,low,bnd,up⟩ := cond
  have mm : (n m:ℝ) ≤ m := by exact_mod_cast (by omega : n m ≤ m)
  have pn : 0 < (n m:ℝ) := by positivity
  have px : 0 < X m := by linarith [info.1]
  have v := Benefit.compare p (Landau.g_pos _) (Landau.g_pos _) rp z (low m) bnd up
  have bound : log (g (n m)) + C ≤ 2 * X m := by linarith [(div_lt_iff₀ px).mp hlog]
  have small := Benefit.small_step px (show 0 < log m by linarith [info.2.2.1])
    (Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ)*log m)) (by exact_mod_cast b) mm s bound
  have comp := Benefit.factor (Landau.g_pos _) (Landau.g_pos _) rp pn mm v.1 v.2 small
  apply Benefit.ratio (Landau.g_pos _) comp
  have u := Primorial.gain np gain
  change g (n m)*Y (x m) < Delay.H (n m + 2*r m) at u
  rwa [← e] at u

theorem conclusion (est : Estimates) (loc : Local) (cover : Coverage) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ m in atTop,
      0 < target m ∧ b * target m ≤ Y (x m) ∧
      c * Y (x m) < (Delay.H m:ℝ) / g m := by
  obtain ⟨b,p,u⟩ := sharp cover
  obtain ⟨c,q,v⟩ := first est loc
  exact ⟨b,c,p,q,(substitute.and (u.and v)).mono fun _ h => ⟨h.1.1,h.2⟩⟩
end Gain

namespace Inputs
open Real Gain Primorial Iterated Filter Topology

def PNT :=
  Tendsto (fun u : ℕ => log (P u)/(u:ℝ)) atTop (𝓝 1) ∧
  Tendsto (fun u : ℕ => ((primes u).length:ℝ)*log u/u) atTop (𝓝 1)

def OrderLaw :=
  Tendsto (fun u : ℕ => log (Landau.g u)/X u) atTop (𝓝 1)

theorem floor_ratio : Tendsto (fun m => (x m:ℝ)/X m) atTop (𝓝 (1/4)) := by
  have h := (tendsto_const_nhds (x:= (1:ℝ)/4)).sub large.inv_tendsto_atTop
  rw [sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [size] with m b
    have p : 0 < X m := by linarith [b.1]
    rw [Pi.inv_apply,sub_le_iff_le_add,← one_div,← add_div,le_div_iff₀ p]
    unfold x
    linarith [Nat.lt_floor_add_one (X m/4)]
  · filter_upwards [size] with m b
    have p : 0 < X m := by linarith [b.1]
    rw [div_le_iff₀ p]
    unfold x
    linarith [Nat.floor_le (by positivity : 0 ≤ X m/4)]

theorem log_m : Tendsto (fun m : ℕ => log m) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem logratio {f g : ℕ → ℝ} {c : ℝ} (p : 0 < c)
    (a : ∀ᶠ m in atTop, 0 < f m ∧ 0 < g m) (b : Tendsto (fun m => f m/g m) atTop (𝓝 c)) :
    Tendsto (fun m => (log (f m)-log (g m))/log m) atTop (𝓝 0) := by
  apply ((b.log p.ne').div_atTop log_m).congr'
  filter_upwards [a] with m h
  rw [Real.log_div h.1.ne' h.2.ne']

theorem log_x : Tendsto (fun m => log (x m)/log m) atTop (𝓝 (1/2)) := by
  have h := logratio (by norm_num) (size.mono fun m b =>
    ⟨b.2.2.2.2.1,show 0 < X m by linarith [b.1]⟩) floor_ratio
  have q : Tendsto (fun m : ℕ => log (log m)/log m) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_m
  have v := h.add ((q.const_add 1).div_const 2)
  norm_num at v
  apply v.congr'
  filter_upwards [size] with m b
  have p : 0 < log m := by linarith [b.2.2.1]
  have z : 0 < (m:ℝ) := by linarith [b.2.1]
  rw [X,Real.log_sqrt (by positivity),Real.log_mul z.ne' p.ne']
  field_simp
  ring


theorem prime_product (pnt : PNT) :
    Tendsto (fun m => log (P (x m)) / X m) atTop (𝓝 (1/4)) := by
  have t := (pnt.1.comp arg).mul floor_ratio
  rw [one_mul] at t
  apply t.congr'
  filter_upwards [size] with m a
  have v := a.2.2.2.2.1
  simp only [Function.comp_apply]
  field_simp

theorem prime_count (pnt : PNT) :
    Tendsto (fun m => r m * log m / X m) atTop (𝓝 (1/2)) := by
  have t := ((pnt.2.comp arg).mul floor_ratio).div log_x (by norm_num)
  norm_num at t
  apply t.congr'
  filter_upwards [size,logs] with m a b
  have px := a.2.2.2.2.1
  have lm : 0 < log m := by linarith [a.2.2.1]
  have lx : 0 < log (x m) := by linarith [b.2.2.2.2.1]
  simp only [Pi.div_apply,r]
  field_simp

theorem small : Tendsto (fun m : ℕ => X m/(m:ℝ)) atTop (𝓝 0) := by
  have v : Tendsto (fun m : ℕ => log m/(m:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have t := v.sqrt
  rw [Real.sqrt_zero] at t
  apply t.congr'
  filter_upwards [size] with m a
  have p : 0 < (m:ℝ) := by linarith [a.2.1]
  have lh : 0 < log m := by linarith [a.2.2.1]
  rw [show log m/(m:ℝ) = ((m:ℝ)*log m)/(m:ℝ)^2 by field_simp,
    Real.sqrt_div (by positivity),Real.sqrt_sq p.le]
  rfl

theorem fewer : Tendsto (fun m => (n m:ℝ)/m) atTop (𝓝 1) := by
  have le (m) : (r m:ℝ) ≤ X m/4 + 1 := by
    have b : r m ≤ x m + 1 := List.length_filter_le _ _ |>.trans List.length_range.le
    have p : 0 ≤ X m := Real.sqrt_nonneg _
    exact (Nat.cast_le.mpr b).trans (by rw [Nat.cast_add,Nat.cast_one]; gcongr;exact Nat.floor_le (by positivity))
  have low := (small.div_const 4).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  have l := (low.const_mul 2).const_sub 1
  norm_num at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds
  · filter_upwards [size] with m a
    have p : 0 < (m:ℝ) := by linarith [a.2.1]
    have v : (m:ℝ) ≤ (n m:ℝ) + 2*(r m:ℝ) := by exact_mod_cast (show m ≤ n m + 2*r m by unfold n; omega)
    field_simp
    linarith [le m]
  · filter_upwards [size] with m a
    have p : 0 < (m:ℝ) := by linarith [a.2.1]
    rw [div_le_iff₀ p,one_mul]
    exact_mod_cast Nat.sub_le _ _

theorem shifted : Tendsto n atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [fewer.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    eventually_gt_atTop (2*a)] with m b d
  have p : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have g := (lt_div_iff₀ p).mp b
  have e : 2*(a:ℝ) < m := by exact_mod_cast d
  exact_mod_cast (by linarith : (a:ℝ) ≤ n m)

theorem shifted_log : Tendsto (fun m => log (n m)/log m) atTop (𝓝 1) := by
  have p : ∀ᶠ m in atTop, 0 < (n m:ℝ) ∧ 0 < (m:ℝ) := by
    filter_upwards [shifted.eventually_gt_atTop 0,eventually_gt_atTop 0] with m a b
    exact ⟨by positivity,by positivity⟩
  have v := (logratio one_pos p fewer).add_const 1
  rw [zero_add] at v
  apply v.congr'
  filter_upwards [size] with m h
  have l : 0 < log m := by linarith [h.2.2.1]
  rw [sub_div,div_self l.ne',sub_add_cancel]

theorem shifted_scale : Tendsto (fun m => X (n m)/X m) atTop (𝓝 1) := by
  have v := (fewer.mul shifted_log).sqrt
  rw [mul_one,Real.sqrt_one] at v
  apply v.congr'
  filter_upwards [shifted.eventually (size)] with m h
  have l : 0 < log (n m) := by linarith [h.2.2.1]
  rw [div_mul_div_comm,Real.sqrt_div (by positivity)]
  rfl

theorem order (law : OrderLaw) : Tendsto (fun m => log (Landau.g (n m))/X m) atTop (𝓝 1) := by
  have v := (law.comp shifted).mul shifted_scale
  rw [mul_one] at v
  apply v.congr'
  filter_upwards [shifted.eventually size] with m h
  have l : 0 < X (n m) := by linarith [h.1]
  simp only [Function.comp_apply]
  field_simp

theorem transfer (pnt : PNT) (law : OrderLaw) (loc : Local) (c : Coverage) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ m in atTop, 0 < target m ∧
      b * target m ≤ Y (x m) ∧ c * Y (x m) < (Delay.H m:ℝ)/Landau.g m :=
  conclusion ⟨prime_product pnt,prime_count pnt,order law⟩ loc c
end Inputs

namespace PrimeInputs
open Real Primorial Inputs Iterated Gain Filter Topology

theorem prime (d : ℕ) : Transfer.Prime d ↔ d.Prime := by
  refine ⟨fun h => ?_,fun h => ⟨h.one_lt,fun i e => (h.coprime_iff_not_dvd.mpr e).symm⟩⟩
  rw [Nat.prime_def_lt]
  refine ⟨h.1,fun i hi dv => ?_⟩
  have pos := Nat.pos_of_dvd_of_pos dv (show 0 < d by omega)
  have p := h.2 i (fun z => hi.not_ge (Nat.le_of_dvd (by omega) z))
  have := Nat.coprime_iff_gcd_eq_one.mp p
  rw [Nat.gcd_eq_left dv] at this
  omega

theorem primes_eq (u : ℕ) : (primes u).toFinset = u.primesLE := by
  ext i
  rw [List.mem_toFinset,Primorial.mem,prime,Nat.mem_primesLE]

theorem theta (u : ℕ) : log (P u) = Chebyshev.theta u := by
  rw [Chebyshev.theta_eq_sum_primesLE_log,← primes_eq]
  have v (d) (h : d ∈ (primes u).toFinset) : (d:ℝ) ≠ 0 := by
    exact_mod_cast ((prime _).mp (Primorial.mem.mp (List.mem_toFinset.mp h)).2).ne_zero
  rw [← Real.log_prod (s:=(primes u).toFinset) v,← Nat.cast_prod]
  rw [List.prod_toFinset _ (unique u)]
  simp [P]

theorem number (u : ℕ) : (primes u).length = u.primeCounting := by
  rw [← List.toFinset_card_of_nodup (unique u),primes_eq,Nat.primesLE_card_eq_primeCounting]


theorem pnt (a : Tendsto (fun u : ℕ => Chebyshev.theta u/u) atTop (𝓝 1))
    (b : Tendsto (fun u : ℕ => (u.primeCounting:ℝ) * log u/u) atTop (𝓝 1)) : PNT := by
  simpa only [PNT,theta,number] using And.intro a b

theorem run (u k : ℕ) (h : ∃ a : ℕ → ℕ, ∀ i : ℕ, 1 ≤ i → i ≤ k →
    ∃ p ∈ u.primesLE, i % p = a p % p) : Cover u k := by
  obtain ⟨a,h⟩ := h
  refine ⟨fun p => 1 + (p-a p % p),fun j hj => ?_⟩
  obtain ⟨p,hp,e⟩ := h (j+1) (by omega) (by omega)
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
  refine ⟨p,le,(prime _).mpr pr,?_⟩
  have lt := Nat.mod_lt (a p) pr.pos
  rw [show 1+(p-a p%p)+j = (p-a p%p)+(j+1) by omega,Nat.dvd_iff_mod_eq_zero,
      Nat.add_mod,e,← Nat.add_mod_mod,← Nat.add_mod,show p-a p%p+a p%p=p by omega,Nat.mod_self]

def Covered :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ u : ℕ in atTop, ∃ k : ℕ, b * scale u ≤ k ∧
    ∃ a : ℕ → ℕ, ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ p ∈ u.primesLE, i % p = a p % p

theorem full (a : Tendsto (fun u : ℕ => Chebyshev.theta u/u) atTop (𝓝 1))
    (b : Tendsto (fun u : ℕ => (u.primeCounting:ℝ) * log u/u) atTop (𝓝 1))
    (law : OrderLaw) (loc : Local) (c : Covered) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ m in atTop, 0 < target m ∧
      b * target m ≤ Y (x m) ∧ c * Y (x m) < (Delay.H m:ℝ)/Landau.g m := by
  apply Inputs.transfer (pnt a b) law loc
  obtain ⟨d,p,q⟩ := c
  refine ⟨d,p,q.mono ?_⟩
  rintro u ⟨k,l,v⟩
  exact ⟨k,l,run u k v⟩
end PrimeInputs
