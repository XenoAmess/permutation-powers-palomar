module
public import Std
@[expose] public section
section
-- Landau.lean
/-!
An elementary comparison with Landau's function. No asymptotic estimate
for primes is required. One common multiple absorbs all short parts, while
each long part pays for its own contribution to a fixed power of the order.
-/
namespace Landau

/-- Least common multiple of a list, including the empty order. -/
def order : List Nat → Nat
  | [] => 1
  | d :: l => Nat.lcm d (order l)

theorem order_spec (l : List Nat) (n : Nat) : order l ∣ n ↔ ∀ d ∈ l, d ∣ n := by
  induction l with
  | nil => simp [order]
  | cons d l ih => rw [order, Nat.lcm_dvd_iff, ih, List.forall_mem_cons]

theorem order_pos {l : List Nat} (h : ∀ d ∈ l, 0 < d) : 0 < order l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons d l ih =>
    obtain ⟨hd, hl⟩ := List.forall_mem_cons.mp h
    exact Nat.lcm_pos hd (ih hl)

private theorem crude {l : List Nat} (h : ∀ d ∈ l, 2 ≤ d) :
    order l ≤ 2 ^ l.sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons d l ih =>
    obtain ⟨hd, hl⟩ := List.forall_mem_cons.mp h
    rw [List.sum_cons, Nat.pow_add, order]
    have pos := order_pos (l := l) (fun a ha => Nat.lt_of_lt_of_le (by decide : 0 < 2) (hl a ha))
    exact Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos (by omega) pos) (Nat.lcm_dvd_mul _ _))
      (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (ih hl))

private theorem bounded_max {P : Nat → Prop} (inhabited : ∃ a, P a)
    (B : Nat) (bounded : ∀ a, P a → a ≤ B) : ∃ a, P a ∧ ∀ b, P b → b ≤ a := by
  induction B with
  | zero =>
    obtain ⟨a, ha⟩ := inhabited
    exact ⟨a, ha, fun b hb => Nat.le_trans (bounded b hb) (Nat.zero_le a)⟩
  | succ B ih =>
    by_cases top : P (B+1)
    · exact ⟨B+1, top, bounded⟩
    apply ih
    intro a ha
    have := bounded a ha
    have hn : a ≠ B+1 := fun eq => top (eq ▸ ha)
    omega

def Achieved (n a : Nat) := ∃ l : List Nat,
  (∀ d ∈ l, 2 ≤ d) ∧ l.sum ≤ n ∧ order l = a

theorem maximum (n : Nat) :
    ∃ a, Achieved n a ∧ ∀ b, Achieved n b → b ≤ a := by
  apply bounded_max (B := 2^n)
  · exact ⟨1, [], by simp, by simp, rfl⟩
  rintro a ⟨l, hl, hs, rfl⟩
  exact Nat.le_trans (crude hl) (Nat.pow_le_pow_right (by decide) hs)

/-- Landau's function in the cycle-length formulation. Unspent points are
fixed points, and omitting singleton parts leaves the order unchanged. -/
noncomputable def g (n : Nat) := Classical.choose (maximum n)

theorem g_spec (n : Nat) :
    ∃ l : List Nat, (∀ d ∈ l, 2 ≤ d) ∧ l.sum ≤ n ∧ order l = g n :=
  (Classical.choose_spec (maximum n)).1

theorem le_g {l : List Nat} {n : Nat} (h : ∀ d ∈ l, 2 ≤ d) (hs : l.sum ≤ n) :
    order l ≤ g n :=
  (Classical.choose_spec (maximum n)).2 _ ⟨l, h, hs, rfl⟩

theorem g_monotone {m n : Nat} (h : m ≤ n) : g m ≤ g n := by
  obtain ⟨l, hl, hs, eq⟩ := g_spec m
  rw [← eq]
  exact le_g hl (Nat.le_trans hs h)

theorem g_pos (n : Nat) : 0 < g n :=
  le_g (l := []) (by simp) (by simp)

theorem self_le_g (n : Nat) : n ≤ g n := by
  by_cases hn : 2 ≤ n
  · have h := le_g (n := n) (l := [n]) (by simpa using hn) (by simp)
    simpa [order] using h
  have := g_pos n
  omega

/-- The same maximum over positive cycle lengths with total exactly n.
This identifies the convention used here with the usual partition form. -/
theorem g_partition (n : Nat) :
    (∃ l : List Nat, (∀ d ∈ l, 0 < d) ∧ l.sum = n ∧ order l = g n) ∧
    (∀ l : List Nat, (∀ d ∈ l, 0 < d) → l.sum = n → order l ≤ g n) := by
  constructor
  · obtain ⟨l, hl, hs, eq⟩ := g_spec n
    have pad : ∀ k : Nat, ∃ v : List Nat, (∀ d ∈ v, 0 < d) ∧
        v.sum = l.sum + k ∧ order v = g n := by
      intro k
      induction k with
      | zero => exact ⟨l, fun d hd => Nat.lt_of_lt_of_le (by decide : 0 < 2) (hl d hd), rfl, eq⟩
      | succ k ih =>
        obtain ⟨v, pos, sum, best⟩ := ih
        exact ⟨1 :: v, List.forall_mem_cons.mpr ⟨Nat.zero_lt_one, pos⟩,
          by rw [List.sum_cons, sum]; omega, by rw [order, Nat.lcm_one_left, best]⟩
    obtain ⟨v, pos, sum, best⟩ := pad (n-l.sum)
    exact ⟨v, pos, by omega, best⟩
  intro l positive total
  have erase : ∃ v : List Nat, (∀ d ∈ v, 2 ≤ d) ∧ v.sum ≤ l.sum ∧ order v = order l := by
    clear total
    induction l with
    | nil => exact ⟨[], by simp, Nat.le_refl _, rfl⟩
    | cons d l ih =>
      obtain ⟨hd, hl⟩ := List.forall_mem_cons.mp positive
      obtain ⟨v, hv, sum, ord⟩ := ih hl
      by_cases one : d = 1
      · subst d
        exact ⟨v, hv, by rw [List.sum_cons]; omega, by rw [order, Nat.lcm_one_left, ord]⟩
      exact ⟨d :: v, List.forall_mem_cons.mpr ⟨by omega, hv⟩,
        by rw [List.sum_cons, List.sum_cons]; omega, by rw [order, order, ord]⟩
  obtain ⟨v, hv, sum, ord⟩ := erase
  rw [← ord]
  exact le_g hv (by omega)

/-- A convenient elementary bound on long parts. -/
private theorem square {q : Nat} (hq : 4 ≤ q) : q*q ≤ 2^q := by
  induction hq with
  | refl => decide
  | @step q h ih =>
    have := Nat.mul_le_mul_left q h
    have h4 : 4 ≤ q := h
    rw [Nat.succ_mul, Nat.mul_succ, Nat.pow_succ]
    omega

private theorem long_power {K d : Nat} (hk : 0 < K)
    (hd : (2*K+4)*K ≤ d) : d^K ≤ 2^d := by
  let q := d/K
  have hq : 2*K+4 ≤ q := (Nat.le_div_iff_mul_le hk).mpr hd
  have upper : d ≤ 2^q := by
    have h1 : d < K * (q+1) := Nat.lt_mul_div_succ d hk
    have h2 := Nat.mul_le_mul_left K (show q+1 ≤ q+q by omega)
    have h3 := Nat.mul_le_mul_right q (show K+K ≤ q by omega)
    have h4 := square (q := q) (by omega)
    rw [Nat.mul_add K q q] at h2
    rw [Nat.add_mul] at h3
    omega
  apply Nat.le_trans (Nat.pow_le_pow_left upper K)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

/-- A common multiple of all short parts incurs a single cost independent
of the length of the partition. -/
theorem subexponential (K : Nat) (hk : 0 < K) :
    ∃ A : Nat, ∀ n, g n ^ K ≤ A * 2 ^ n := by
  let B := (2*K+4)*K
  let L := order (List.range' 1 B)
  have pos : 0 < L := order_pos fun _ h => (List.mem_range'_1.mp h).1
  have split : ∀ l : List Nat, (∀ d ∈ l, 2 ≤ d) →
      ∃ x : Nat, 0 < x ∧ order l ∣ L*x ∧ x^K ≤ 2^l.sum := by
    intro l hl
    induction l with
    | nil => exact ⟨1, by decide, by simp [order], by simp⟩
    | cons d l ih =>
      obtain ⟨hd, hl⟩ := List.forall_mem_cons.mp hl
      obtain ⟨x, hx, divides, cost⟩ := ih hl
      rw [order, List.sum_cons]
      by_cases big : B ≤ d
      · refine ⟨d*x, Nat.mul_pos (by omega) hx, Nat.lcm_dvd ?_ ?_, ?_⟩
        · rw [Nat.mul_left_comm]
          exact Nat.dvd_mul_right _ _
        · rw [Nat.mul_left_comm]
          exact Nat.dvd_trans divides (Nat.dvd_mul_left _ _)
        · rw [Nat.mul_pow, Nat.pow_add]
          exact Nat.mul_le_mul (long_power hk big) cost
      have small : d ∣ L := (order_spec (List.range' 1 B) L).mp (Nat.dvd_refl _) d
        (List.mem_range'_1.mpr (by omega))
      exact ⟨x, hx, Nat.lcm_dvd (Nat.dvd_trans small (Nat.dvd_mul_right _ _)) divides,
        Nat.le_trans cost (Nat.pow_le_pow_right (by decide) (by omega))⟩
  refine ⟨L^K, ?_⟩
  intro n
  obtain ⟨l, hl, hs, eq⟩ := g_spec n
  obtain ⟨x, hx, divides, cost⟩ := split l hl
  rw [← eq]
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos pos hx) divides) K)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.le_trans cost (Nat.pow_le_pow_right (by decide) hs))

/-- Repeated doubling at a fixed step would contradict the preceding
bound, by taking the exponent to be one greater than the step. -/
private theorem no_doubling (N D : Nat)
    (double : ∀ n ≥ N, 2 * g n ≤ g (n+D)) : False := by
  have iterate : ∀ t : Nat, 2 ^ t ≤ g (N + t * D) := by
    intro t
    induction t with
    | zero => simpa using (show 1 ≤ g N from g_pos N)
    | succ t ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm (2^t)]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) (double _ (by omega))
  obtain ⟨A, bound⟩ := subexponential (D+1) (by omega)
  let t := A * 2 ^ N
  have h := Nat.le_trans (Nat.pow_le_pow_left (iterate t) (D+1)) (bound (N+t*D))
  rw [← Nat.pow_mul, Nat.mul_succ, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc,
    Nat.mul_comm (A * 2^N) (2^(t*D))] at h
  have contra : 2^t ≤ t := Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos _)
  exact Nat.not_lt_of_ge contra Nat.lt_two_pow_self

/-- A family of delayed witnesses with two extra letters per increment
forces an unbounded ratio to Landau's function on every tail. No
monotonicity of H is needed. -/
theorem unbounded_ratio {H : Nat → Nat}
    (lower : ∀ l : List Nat, (∀ d ∈ l, 2 ≤ d) →
      ∀ r : Nat, r + 2 ≤ order l → (r+1)*order l-1 ≤ H (l.sum+2*r)) :
    ∀ C n0 : Nat, ∃ m ≥ n0, C*g m < H m := by
  intro C n0
  apply Classical.byContradiction
  intro no
  have bound : ∀ m ≥ n0, H m ≤ C*g m := fun m hm =>
    Nat.le_of_not_gt (fun h => no ⟨m, hm, h⟩)
  let r := 2 * (C+1)
  apply no_doubling (g n0 + r + 2) (2*r)
  intro n hn
  obtain ⟨l, hl, hs, eq⟩ := g_spec n
  have large := self_le_g n
  have enough : n0 ≤ l.sum := by
    apply Nat.le_of_not_gt
    intro short
    have := le_g hl (Nat.le_of_lt short)
    omega
  have witness := lower l hl r (by omega)
  rw [eq] at witness
  have scale := Nat.le_trans witness (bound (l.sum+2*r) (by omega))
  apply Nat.le_of_not_gt
  intro fails
  have below := Nat.le_trans (g_monotone (Nat.add_le_add_right hs (2*r)))
    (Nat.le_of_lt fails)
  have contra := Nat.le_trans scale (Nat.mul_le_mul_left C below)
  rw [show r+1 = C*2 + 3 by unfold r; omega, Nat.add_mul, Nat.mul_assoc] at contra
  omega

end Landau
end
section
-- Model.lean
namespace Model

/-- A direct sum. Only the initial intervals of the indicated sizes are used. -/
def join (d : Nat) (p q : Nat → Nat) (i : Nat) :=
  if i < d then p i else d + q (i-d)

def rot (d e i : Nat) := (i + e) % d

def blocks (e : Nat) : List Nat → Nat → Nat
  | [] => id
  | d :: ds => join d (rot d e) (blocks e ds)

def power (p : Nat → Nat) : Nat → Nat → Nat
  | 0, i => i
  | e + 1, i => p (power p e i)

/-- Classical containment on initial intervals, by a strictly increasing
position map which preserves and reflects comparisons. -/
def Emb (m : Nat) (p : Nat → Nat) (n : Nat) (q : Nat → Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i, i < m → f i < n) ∧
    (∀ i j, i < j → j < m → f i < f j) ∧
    (∀ i j, i < m → j < m → (p i < p j ↔ q (f i) < q (f j)))

end Model
end
section
-- Single.lean
open Model

namespace Single

theorem formula {d e i : Nat} (hi : i < d) :
    rot d e i = if i < d - e % d then i + e % d else i + e % d - d := by
  have hr := Nat.mod_lt e (show 0 < d by omega)
  unfold rot
  rw [← Nat.add_mod_mod]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem cut {k : Nat} {f : Nat → Nat}
    (hf : ∀ i j, i < j → j < k → f i < f j) (t : Nat) :
    ∃ a, a ≤ k ∧ ∀ i, i < k → (f i < t ↔ i < a) := by
  induction k with
  | zero => exact ⟨0, by omega, by intros; omega⟩
  | succ k ih =>
    by_cases h : f k < t
    · refine ⟨k+1, by omega, ?_⟩
      intro i hi
      by_cases h' : i = k
      · subst i; omega
      · have := hf i k (by omega) (by omega); omega
    · obtain ⟨a,ha,H⟩ := ih (fun i j h1 h2 => hf i j h1 (by omega))
      refine ⟨a, by omega, ?_⟩
      intro i hi
      by_cases h' : i = k
      · subst i; omega
      · exact H i (by omega)

theorem space {k : Nat} {f : Nat → Nat} (hf : ∀ i j, i < j → j < k → f i < f j)
    {i j : Nat} (hij : i ≤ j) (hj : j < k) : f i + j ≤ f j + i := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; omega
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; omega
    have := hf j (j+1) (by omega) hj
    have := ih (by omega) (by omega)
    omega

def shape (a i j : Nat) : Prop :=
  (i < a ∧ j < a ∧ i < j) ∨ (a ≤ i ∧ j < a) ∨ (a ≤ i ∧ a ≤ j ∧ i < j)

theorem cmp {k d e a : Nat} {f : Nat → Nat}
    (h1 : ∀ i, i < k → f i < d)
    (h2 : ∀ i j, i < j → j < k → f i < f j)
    (h3 : ∀ i, i < k → (f i < d - e % d ↔ i < a))
    {i j : Nat} (hi : i < k) (hj : j < k) :
    rot d e (f i) < rot d e (f j) ↔ shape a i j := by
  have I := h1 i hi
  have J := h1 j hj
  have ci := h3 i hi
  have cj := h3 j hj
  have M : f i < f j ↔ i < j := by
    constructor
    · intro ht
      by_cases he : i = j
      · subst i; omega
      by_cases h : j < i
      · have := h2 j i h hi; omega
      · omega
    · exact fun ht => h2 i j ht hj
  rw [formula I, formula J]
  unfold shape
  split <;> split <;> omega

theorem fit {k d e a : Nat} {p : Nat → Nat}
    (hd : 0 < d) (S : ∀ i j, i < k → j < k → (p i < p j ↔ shape a i j))
    (L : a ≤ d - e % d) (R : k - a ≤ e % d) : Emb k p d (rot d e) := by
  have hr := Nat.mod_lt e hd
  let f := fun i => d - e % d - a + i
  have hf : ∀ i, i < k → f i < d := by unfold f; intros; omega
  have hm : ∀ i j, i < j → j < k → f i < f j := by unfold f; intros; omega
  refine ⟨f, hf, hm, fun i j hi hj => (S i j hi hj).trans ?_⟩
  exact (cmp hf hm (by unfold f; intros; omega) hi hj).symm

theorem single {k d e : Nat} {p : Nat → Nat} (hk : 0 < k) (h : Emb k p d (rot d e)) :
    ∃ A : List Nat, A.length + 1 ≤ k ∧
      (∀ a ∈ A, a < d ∧ (a ≤ A.length ∨ d - a ≤ A.length)) ∧
      (∀ a ∈ A, e % d ≠ a % d) ∧
      ∀ z, (∀ a ∈ A, z % d ≠ a % d) → Emb k p d (rot d z) := by
  obtain ⟨f,h1,h2,h3⟩ := h
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) (h1 0 hk)
  have hr := Nat.mod_lt e hd
  obtain ⟨a,ha,C⟩ := cut h2 (d - e % d)
  have S := fun i j hi hj => (h3 i j hi hj).trans (cmp h1 h2 C hi hj)
  have L : a ≤ d - e % d := by
    by_cases hz : a = 0
    · omega
    have := space h2 (i:=0) (j:=a-1) (by omega) (by omega)
    have := C (a-1) (by omega)
    omega
  have R : k - a ≤ e % d := by
    by_cases hz : a = k
    · omega
    have := space h2 (i:=a) (j:=k-1) (by omega) (by omega)
    have := C a (by omega)
    have := h1 (k-1) (by omega)
    omega
  by_cases hz : a = 0
  · subst a
    refine ⟨List.range' 1 (k-1), by simp; omega, ?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_range'_1] at hx
      rw [List.length_range']
      omega
    · intro x hx
      rw [List.mem_range'_1] at hx
      rw [Nat.mod_eq_of_lt (show x < d by omega)]
      omega
    · intro z hz
      by_cases h0 : z % d = 0
      · have T : ∀ i j, i < k → j < k → (p i < p j ↔ shape k i j) := by
          intro i j hi hj
          rw [S i j hi hj]
          unfold shape
          omega
        exact fit hd T (by omega) (by omega)
      · apply fit hd S (by omega)
        apply Classical.byContradiction
        intro hn
        have hh := hz (z % d) (by rw [List.mem_range'_1]; omega)
        exact hh (Nat.mod_mod _ _).symm
  · refine ⟨List.range (k-a) ++ List.range' (d-a+1) (a-1), by simp; omega, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_range, List.mem_range'_1] at hx
      simp only [List.length_append, List.length_range, List.length_range']
      omega
    · intro x hx
      simp only [List.mem_append, List.mem_range, List.mem_range'_1] at hx
      rw [Nat.mod_eq_of_lt (show x < d by omega)]
      omega
    · intro z hz
      have hlt := Nat.mod_lt z hd
      have hn : z % d ∉ List.range (k-a) ++ List.range' (d-a+1) (a-1) :=
        fun hmem => hz _ hmem (Nat.mod_mod _ _).symm
      simp only [List.mem_append, List.mem_range, List.mem_range'_1] at hn
      exact fit hd S (by omega) (by omega)

end Single
end
section
-- Compact.lean
/-!
A finite subcover theorem for scattered subwords with cofinite letter tests.
A test need not be decidable, and there is no bound on its length. The
conclusion is an existence theorem, with indices in the original family.
-/
namespace Compact

abbrev Test := List (Nat → Prop)

/-- Each letter condition accepts every sufficiently large natural number. -/
def Good (t : Test) : Prop := ∀ p ∈ t, ∃ N : Nat, ∀ n ≥ N, p n

/-- An ordered selection of positions satisfying a list of predicates. -/
inductive Hit : Test → List Nat → Prop where
  | nil {w} : Hit [] w
  | skip {t w x} : Hit t w → Hit t (x :: w)
  | keep {p : Nat → Prop} {t x w} : p x → Hit t w → Hit (p :: t) (x :: w)

/-- Store each predicate together with its letter in a chosen occurrence. -/
private structure Letter where
  pred : Nat → Prop
  val : Nat
  ok : pred val
  eventual : ∃ N : Nat, ∀ n ≥ N, pred n

private abbrev Word := List Letter

private def Rel (a b : Word) : Prop := Hit (a.map Letter.pred) (b.map Letter.val)

/-- Discard positions that were not used. All tests met on the shorter
word were also met before deletion. -/
private theorem trim {t w} (ht : Good t) (hw : Hit t w) :
    ∃ a : Word, a.map Letter.pred = t ∧
      ∀ q, Hit q (a.map Letter.val) → Hit q w := by
  induction hw with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    intro q h
    cases h
    exact .nil
  | skip _ ih =>
    obtain ⟨a, ha, sub⟩ := ih ht
    exact ⟨a, ha, fun q h => .skip (sub q h)⟩
  | @keep p t x w hp _ ih =>
    have ht' : Good t := fun q hq => ht q (List.mem_cons_of_mem _ hq)
    obtain ⟨a, ha, sub⟩ := ih ht'
    let l : Letter := ⟨p, x, hp, ht p (by simp)⟩
    refine ⟨l :: a, by simp [l, ha], ?_⟩
    intro q h
    cases h with
    | nil => exact .nil
    | skip h' => exact .skip (sub _ h')
    | keep hp' h' => exact .keep hp' (sub _ h')

/-- An arbitrary increasing choice of steps in a serial relation. -/
private theorem jumps (R : Nat → Nat → Prop)
    (h : ∀ i, ∃ j, i < j ∧ R i j) :
    ∃ f : Nat → Nat, (∀ i j, i < j → f i < f j) ∧ (∀ i, R (f i) (f (i+1))) := by
  let next := fun i => Classical.choose (h i)
  have spec : ∀ i, i < next i ∧ R i (next i) := fun i => Classical.choose_spec (h i)
  let f : Nat → Nat := Nat.rec 0 (fun _ x => next x)
  refine ⟨f, ?_, fun i => (spec (f i)).2⟩
  have step : ∀ i, f i < f (i+1) := fun i => (spec (f i)).1
  intro i j hij
  induction hij with
  | refl => exact step i
  | step h ih => exact Nat.lt_trans ih (step _)

/-- Along some infinite subsequence every predicate accepts all later
letters. Either a value recurs arbitrarily far out or small values
eventually disappear. -/
private theorem selectLetters (l : Nat → Letter) :
    ∃ g : Nat → Nat, (∀ i j, i < j → g i < g j) ∧
      ∀ i j, i < j → (l (g i)).pred (l (g j)).val := by
  by_cases repeatVal : ∃ c : Nat, ∀ i, ∃ j, i < j ∧ (l j).val = c
  · obtain ⟨c, hc⟩ := repeatVal
    obtain ⟨f, inc, hf⟩ := jumps (fun _ j => (l j).val = c) hc
    refine ⟨fun i => f (i+1), fun i j h => inc _ _ (by omega), ?_⟩
    intro i j _
    dsimp only
    rw [hf j, ← hf i]
    exact (l _).ok
  have escape : ∀ b : Nat, ∃ N : Nat, ∀ n > N, b ≤ (l n).val := by
    intro b
    induction b with
    | zero => exact ⟨0, fun n _ => Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨N, hN⟩ := ih
      have last : ∃ M : Nat, ∀ n > M, (l n).val ≠ b := by
        apply Classical.byContradiction
        intro bad
        apply repeatVal
        refine ⟨b, ?_⟩
        intro i
        apply Classical.byContradiction
        intro missing
        exact bad ⟨i, fun n h hn => missing ⟨n, h, hn⟩⟩
      obtain ⟨M, hM⟩ := last
      refine ⟨N+M, fun n hn => ?_⟩
      have := hN n (by omega)
      have := hM n (by omega)
      omega
  have eventual : ∀ i, ∃ j, i < j ∧ ∀ n ≥ j, (l i).pred (l n).val := by
    intro i
    obtain ⟨b, hb⟩ := (l i).eventual
    obtain ⟨N, hN⟩ := escape b
    exact ⟨N+i+1, by omega, fun n h => hb _ (hN n (by omega))⟩
  obtain ⟨f, inc, hf⟩ := jumps (fun i j => ∀ n ≥ j, (l i).pred (l n).val) eventual
  refine ⟨f, inc, fun i j hij => hf i (f j) ?_⟩
  by_cases eq : i+1 = j
  · rw [eq]
    exact Nat.le_refl _
  · exact Nat.le_of_lt (inc _ _ (by omega))

/-- A stream is bad when no earlier test is met by a later word. -/
private def Bad (f : Nat → Word) : Prop :=
  ∀ i j, i < j → ¬ Rel (f i) (f j)

private def HasBad (A : Word → Prop) : Prop :=
  ∃ f : Nat → Word, (∀ i, A (f i)) ∧ Bad f

private def Candidate (A : Word → Prop) (a : Word) : Prop :=
  A a ∧ HasBad (fun b => A b ∧ ¬ Rel a b)

private theorem firstCandidate {A : Word → Prop} {f : Nat → Word}
    (h : ∀ i, A (f i)) (bad : Bad f) : Candidate A (f 0) := by
  refine ⟨h 0, fun i => f (i+1), fun i => ⟨h _, bad _ _ (by omega)⟩, ?_⟩
  exact fun i j ij => bad (i+1) (j+1) (by omega)

private theorem shortest {P : Word → Prop} (existsP : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → a.length ≤ b.length := by
  obtain ⟨a, ha⟩ := existsP
  suffices ∀ n : Nat, ∀ w : Word, w.length = n → P w →
      ∃ u, P u ∧ ∀ b, P b → u.length ≤ b.length from this a.length a rfl ha
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hw pw
    by_cases small : ∃ b, P b ∧ b.length < n
    · obtain ⟨b, pb, hb⟩ := small
      exact ih b.length hb b rfl pb
    exact ⟨w, pw, fun b pb => by
      have : ¬ b.length < n := fun hb => small ⟨b, pb, hb⟩
      omega⟩

private abbrev Stage := {A : Word → Prop // HasBad A}

private theorem pickShortest (s : Stage) :
    ∃ a, Candidate s.val a ∧ ∀ b, Candidate s.val b → a.length ≤ b.length := by
  apply shortest
  obtain ⟨f, hf, bad⟩ := s.property
  exact ⟨f 0, firstCandidate hf bad⟩

private theorem dropHead {a b : Word} (r : Rel a b.tail) : Rel a b := by
  cases b with
  | nil => exact r
  | cons _ _ => exact .skip r

/-- The minimal bad sequence argument uses arbitrary cofinite tests at each
stage, even when the initial stream came from a restricted family. -/
private theorem noBad (f : Nat → Word) (bad : Bad f) : False := by
  let first : Stage := ⟨fun _ => True, f, fun _ => trivial, bad⟩
  let pick := fun s => Classical.choose (pickShortest s)
  have pickOK : ∀ s : Stage, Candidate s.val (pick s) ∧
      ∀ b, Candidate s.val b → (pick s).length ≤ b.length :=
    fun s => Classical.choose_spec (pickShortest s)
  let next := fun s : Stage =>
    (⟨fun b => s.val b ∧ ¬ Rel (pick s) b, (pickOK s).1.2⟩ : Stage)
  let stage : Nat → Stage := Nat.rec first (fun _ s => next s)
  let a := fun i => pick (stage i)
  have step : ∀ i b, (stage (i+1)).val b ↔ (stage i).val b ∧ ¬ Rel (a i) b :=
    fun _ _ => Iff.rfl
  have weaken : ∀ i j, i ≤ j → ∀ b, (stage j).val b → (stage i).val b := by
    intro i j ij
    induction ij with
    | refl => exact fun _ h => h
    | step _ ih => exact fun b h => ih b ((step _ _).mp h).1
  have here : ∀ i, (stage i).val (a i) := fun i => (pickOK (stage i)).1.1
  have apart : Bad a := by
    intro i j ij
    exact ((step i _).mp (weaken (i+1) j ij _ (here j))).2
  have closed : ∀ i b, (stage i).val b → (stage i).val b.tail := by
    intro i
    induction i with
    | zero => exact fun _ _ => trivial
    | succ i ih =>
      intro b h
      obtain ⟨hb, nohit⟩ := (step i b).mp h
      exact (step i _).mpr ⟨ih b hb, fun r => nohit (dropHead r)⟩
  have ne : ∀ i, a i ≠ [] := by
    intro i he
    apply apart i (i+1) (by omega)
    rw [he]
    exact .nil
  let l := fun i => (a i).head (ne i)
  have split : ∀ i, a i = l i :: (a i).tail := fun i =>
    (List.cons_head_tail (ne i)).symm
  obtain ⟨g, inc, fits⟩ := selectLetters l
  let t := fun i => (a (g i)).tail
  have remain : ∀ i, (stage (g 0)).val (t i) := by
    intro i
    apply closed
    apply weaken (g 0) (g i) _ _ (here _)
    cases i with
    | zero => exact Nat.le_refl _
    | succ i => exact Nat.le_of_lt (inc 0 (i+1) (by omega))
  have stillBad : Bad t := by
    intro i j ij r
    apply apart _ _ (inc i j ij)
    rw [split (g i), split (g j)]
    exact .keep (fits i j ij) r
  have short := (pickOK (stage (g 0))).2 (t 0) (firstCandidate remain stillBad)
  change (a (g 0)).length ≤ (a (g 0)).tail.length at short
  rw [List.length_tail] at short
  have pos : (a (g 0)).length ≠ 0 := fun h => ne (g 0) (List.length_eq_zero_iff.mp h)
  omega

universe u

/-- Each violation is witnessed by a cofinite test that implies the same
violation wherever the test occurs. A single finite list of indices then
captures all violations, uniformly over words. -/
theorem finite_subfamily {ι : Type u} (F : ι → List Nat → Prop)
    (h : ∀ i w, F i w → ∃ t, Good t ∧ Hit t w ∧ ∀ v, Hit t v → F i v) :
    ∃ s : List ι, ∀ w, (∃ i, F i w) ↔ (∃ i ∈ s, F i w) := by
  apply Classical.byContradiction
  intro none
  have fresh : ∀ s : List ι, ∃ i w, F i w ∧ ∀ j ∈ s, ¬ F j w := by
    intro s
    apply Classical.byContradiction
    intro fail
    apply none
    refine ⟨s, fun w => ⟨?_, ?_⟩⟩
    · rintro ⟨i, hi⟩
      apply Classical.byContradiction
      intro block
      exact fail ⟨i, w, hi, fun j hj hjw => block ⟨j, hj, hjw⟩⟩
    · rintro ⟨i, _, hi⟩
      exact ⟨i, hi⟩
  let cert := fun (i : ι) (q : Test) => ∀ v, Hit q v → F i v
  have choosePair : ∀ s : List ι, ∃ p : ι × Word,
      cert p.1 (p.2.map Letter.pred) ∧
        ∀ j ∈ s, ∀ q, cert j q → ¬ Hit q (p.2.map Letter.val) := by
    intro s
    obtain ⟨i, w, iw, avoid⟩ := fresh s
    obtain ⟨t, ht, tw, enough⟩ := h i w iw
    obtain ⟨a, ha, sub⟩ := trim ht tw
    exact ⟨(i, a), by simp only [ha]; exact enough,
      fun j hj q cq hit => avoid j hj (cq w (sub q hit))⟩
  let pick := fun s => Classical.choose (choosePair s)
  let seen : Nat → List ι := Nat.rec [] (fun _ s => (pick s).1 :: s)
  let pair := fun i => pick (seen i)
  have old : ∀ i j, i < j → (pair i).1 ∈ seen j := by
    intro i j ij
    induction ij with
    | refl => exact List.mem_cons_self
    | step _ ih => exact List.mem_cons_of_mem _ ih
  apply noBad (fun i => (pair i).2)
  intro i j ij
  exact (Classical.choose_spec (choosePair (seen j))).2 _ (old i j ij) _
    (Classical.choose_spec (choosePair (seen i))).1

/-- Equivalent avoidance formulation with the same uniform quantifiers. -/
theorem finite_avoidance {ι : Type u} (F : ι → List Nat → Prop)
    (h : ∀ i w, F i w → ∃ t, Good t ∧ Hit t w ∧ ∀ v, Hit t v → F i v) :
    ∃ s : List ι, ∀ w, (∀ i, ¬ F i w) ↔ (∀ i ∈ s, ¬ F i w) := by
  obtain ⟨s, hs⟩ := finite_subfamily F h
  refine ⟨s, fun w => ⟨fun all i _ => all i, ?_⟩⟩
  intro avoid i hi
  obtain ⟨j, hj, hit⟩ := (hs w).mp ⟨i, hi⟩
  exact avoid j hj hit

/-- Special case of a family of cofinite tests. -/
theorem finite_tests {ι : Type u} (t : ι → Test) (h : ∀ i, Good (t i)) :
    ∃ s : List ι, ∀ w, (∃ i, Hit (t i) w) ↔ (∃ i ∈ s, Hit (t i) w) :=
  finite_subfamily (fun i => Hit (t i)) fun i _ hit =>
    ⟨t i, h i, hit, fun _ hv => hv⟩

end Compact
end
section
-- Assign.lean
/-!
Project an occurrence into the summands it actually uses. The same cut
positions in the pattern can then be used when the host blocks change.
-/
namespace Assign

open Model

private theorem initial {m d : Nat} {f : Nat → Nat}
    (inc : ∀ i j, i < j → j < m → f i < f j) :
    ∃ k, k ≤ m ∧ ∀ i, i < m → (f i < d ↔ i < k) := by
  induction m with
  | zero => exact ⟨0, Nat.le_refl _, fun i h => by omega⟩
  | succ m ih =>
    by_cases small : f m < d
    · refine ⟨m+1, Nat.le_refl _, fun i hi => ⟨fun _ => hi, fun _ => ?_⟩⟩
      by_cases last : i = m
      · exact last ▸ small
      exact Nat.lt_trans (inc i m (by omega) (by omega)) small
    obtain ⟨k, hk, h⟩ := ih (fun i j hij hj => inc i j hij (by omega))
    refine ⟨k, by omega, ?_⟩
    intro i hi
    by_cases last : i = m
    · subst i
      omega
    exact h i (by omega)

private theorem between {d e : Nat} {q : Nat → Nat} {a b : Nat}
    (ha : a < d) (hb : d ≤ b) :
    join d (rot d e) q a < join d (rot d e) q b := by
  simp only [join, ite_eq_left ha, ite_eq_right (Nat.not_lt.mpr hb)]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega : 0 < d)) (Nat.le_add_right _ _)

/-- Concatenate new occurrences on either side of the original cut. -/
theorem assemble {m k d e n : Nat} {p q : Nat → Nat}
    (cross : ∀ i j, i < k → k ≤ j → j < m → p i < p j)
    (left : Emb k p d (rot d e))
    (right : Emb (m-k) (fun i => p (k+i)) n q) :
    Emb m p (d+n) (join d (rot d e) q) := by
  obtain ⟨f, boundf, incf, orderf⟩ := left
  obtain ⟨g, boundg, incg, orderg⟩ := right
  let v := fun i => if i < k then f i else d + g (i-k)
  have low : ∀ i, i < k → v i = f i := fun i hi => ite_eq_left hi
  have high : ∀ i, ¬i < k → v i = d + g (i-k) := fun i hi => ite_eq_right hi
  have lowVal : ∀ i, i < k → join d (rot d e) q (v i) = rot d e (f i) := by
    intro i hi
    simp only [low i hi, join, ite_eq_left (boundf i hi)]
  have highVal : ∀ i, ¬i < k → join d (rot d e) q (v i) = d + q (g (i-k)) := by
    intro i hi
    simp only [high i hi, join, ite_eq_right (by omega : ¬d + g (i-k) < d), Nat.add_sub_cancel_left]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i hi
    by_cases il : i < k
    · rw [low i il]
      have := boundf i il
      omega
    · rw [high i il]
      have := boundg (i-k) (by omega)
      omega
  · intro i j ij hj
    by_cases jl : j < k
    · rw [low i (by omega), low j jl]
      exact incf i j ij jl
    rw [high j jl]
    by_cases il : i < k
    · rw [low i il]
      have := boundf i il
      omega
    rw [high i il]
    exact Nat.add_lt_add_left (incg _ _ (by omega) (by omega)) d
  · intro i j hi hj
    by_cases il : i < k
    · by_cases jl : j < k
      · rw [lowVal i il, lowVal j jl]
        exact orderf i j il jl
      · rw [lowVal i il, highVal j jl]
        have h := cross i j il (by omega) hj
        have h' : rot d e (f i) < d :=
          Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (boundf i il))
        omega
    by_cases jl : j < k
    · rw [highVal i il, lowVal j jl]
      have h := cross j i jl (by omega) hi
      have h' : rot d e (f j) < d :=
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (boundf j jl))
      omega
    rw [highVal i il, highVal j jl]
    have h := orderg (i-k) (j-k) (by omega) (by omega)
    simp only [Nat.add_sub_of_le (by omega : k ≤ i), Nat.add_sub_of_le (by omega : k ≤ j)] at h
    omega

/-- Split at the first block boundary. Reassembly allows changing block
sizes, the exponent and the remaining host. -/
theorem split_cross {m d n e : Nat} {p q : Nat → Nat}
    (h : Emb m p (d+n) (join d (rot d e) q)) :
    ∃ k, k ≤ m ∧ Emb k p d (rot d e) ∧ Emb (m-k) (fun i => p (k+i)) n q ∧
      (∀ i j, i < k → k ≤ j → j < m → p i < p j) := by
  obtain ⟨f, bound, inc, order⟩ := h
  obtain ⟨k, hk, cut⟩ := initial (d := d) inc
  have low : ∀ i, i < k → f i < d :=
    fun i hi => (cut i (by omega)).mpr hi
  have high : ∀ i, k ≤ i → i < m → d ≤ f i :=
    fun i hi hm => Nat.le_of_not_gt (fun h => (Nat.not_lt.mpr hi) ((cut i hm).mp h))
  have cross : ∀ i j, i < k → k ≤ j → j < m → p i < p j :=
    fun i j hi hj hm => (order i j (by omega) hm).mpr
      (between (low i hi) (high j hj hm))
  refine ⟨k, hk, ?_, ?_, cross⟩
  · refine ⟨f, low, fun i j hij hj => inc i j hij (by omega), ?_⟩
    intro i j hi hj
    have := order i j (by omega) (by omega)
    simp only [join, ite_eq_left (low i hi), ite_eq_left (low j hj)] at this
    exact this
  · refine ⟨fun i => f (k+i) - d, ?_, ?_, ?_⟩
    · intro i hi
      dsimp only
      have := high (k+i) (by omega) (by omega)
      have := bound (k+i) (by omega)
      omega
    · intro i j ij hj
      dsimp only
      have := inc (k+i) (k+j) (by omega) (by omega)
      have := high (k+i) (by omega) (by omega)
      omega
    · intro i j hi hj
      dsimp only
      have h := order (k+i) (k+j) (by omega) (by omega)
      have li := Nat.not_lt.mpr (high (k+i) (by omega) (by omega))
      have lj := Nat.not_lt.mpr (high (k+j) (by omega) (by omega))
      simp only [join, ite_eq_right li, ite_eq_right lj] at h
      omega

/-- Split at the first block boundary. Reassembly allows changing block
sizes, the exponent and the remaining host. -/
theorem split_join {m d n e : Nat} {p q : Nat → Nat}
    (h : Emb m p (d+n) (join d (rot d e) q)) :
    ∃ k, k ≤ m ∧ Emb k p d (rot d e) ∧ Emb (m-k) (fun i => p (k+i)) n q ∧
      ∀ {D N E : Nat} {Q : Nat → Nat}, Emb k p D (rot D E) →
        Emb (m-k) (fun i => p (k+i)) N Q → Emb m p (D+N) (join D (rot D E) Q) := by
  obtain ⟨k,hk,hl,hr,hx⟩ := split_cross h
  exact ⟨k,hk,hl,hr,fun l r => assemble hx l r⟩

/-- A successful assignment yields a list of forbidden residues. Its cost
is bounded by the number of selected entries. A block unused by the
occurrence contributes no restriction, even when its length is zero. -/
theorem assignment
    (single : ∀ {k d e : Nat} {p : Nat → Nat}, 0 < k → Emb k p d (rot d e) →
      ∃ A : List Nat, A.length + 1 ≤ k ∧
        (∀ a ∈ A, a < d ∧ (a ≤ A.length ∨ d - a ≤ A.length)) ∧
        (∀ a ∈ A, e % d ≠ a % d) ∧
        ∀ z, (∀ a ∈ A, z % d ≠ a % d) → Emb k p d (rot d z))
    {m : Nat} {p : Nat → Nat} {w : List Nat} {e : Nat}
    (h : Emb m p w.sum (blocks e w)) :
    ∃ xs : List (Nat × List Nat),
      (∀ b ∈ xs, 0 < b.1) ∧ (xs.map (fun b => b.2.length + 1)).sum ≤ m ∧
      (∀ b ∈ xs, ∀ a ∈ b.2, a < b.1 ∧ (a ≤ b.2.length ∨ b.1-a ≤ b.2.length)) ∧
      (∀ b ∈ xs, ∀ a ∈ b.2, e % b.1 ≠ a % b.1) ∧
      ∀ z, (∀ b ∈ xs, ∀ a ∈ b.2, z % b.1 ≠ a % b.1) → Emb m p w.sum (blocks z w) := by
  induction w generalizing m p with
  | nil => exact ⟨[], by simp, by simp, by simp, by simp, fun _ _ => h⟩
  | cons d w ih =>
    simp only [blocks, List.sum_cons] at h ⊢
    obtain ⟨k, hk, left, right, glue⟩ := split_join h
    obtain ⟨xs, allpos, cost, near, valid, reuse⟩ := ih right
    by_cases zero : k = 0
    · subst k
      refine ⟨xs, allpos, by omega, near, valid, fun z hz => ?_⟩
      exact glue ⟨id, by simp, by simp, by simp⟩ (reuse z hz)
    have pos : 0 < d := by
      obtain ⟨f, bound, _⟩ := left
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (bound 0 (by omega))
    obtain ⟨A, size, short, good, useA⟩ := single (by omega : 0 < k) left
    refine ⟨(d, A) :: xs, ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | old
      · exact pos
      · exact allpos b old
    · simp only [List.map_cons, List.sum_cons]
      omega
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | old
      · exact short
      · exact near b old
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | old
      · exact good
      · exact valid b old
    · intro z hz
      exact glue (useA z (hz (d, A) List.mem_cons_self))
        (reuse z (fun b hb => hz b (List.mem_cons_of_mem _ hb)))

end Assign
end
section
-- Boundary.lean
/-!
# A delayed first occurrence of 4132

Positions and values range over `0, …, n-1`. A permutation is given by a
function on naturals with explicit closure, injection and surjection on that
interval. No value outside the interval enters an occurrence.
-/

namespace Boundary

def Permutes (n : Nat) (p : Nat → Nat) : Prop :=
  (∀ i, i < n → p i < n) ∧
  (∀ i j, i < n → j < n → p i = p j → i = j) ∧
  (∀ j, j < n → ∃ i, i < n ∧ p i = j)

def power (p : Nat → Nat) : Nat → Nat → Nat
  | 0, i => i
  | e + 1, i => p (power p e i)

def Avoids312 (n : Nat) (p : Nat → Nat) : Prop :=
  ¬ ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p b < p c ∧ p c < p a

def HeightAtMostThree (n : Nat) (p : Nat → Nat) : Prop :=
  ¬ ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧
    p d < p c ∧ p c < p b ∧ p b < p a

def HeightAtLeastThree (n : Nat) (p : Nat → Nat) : Prop :=
  ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p c < p b ∧ p b < p a

def Contains4132 (n : Nat) (p : Nat → Nat) : Prop :=
  ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧
    p b < p d ∧ p d < p c ∧ p c < p a

/-- Insert the missing point at rank k. -/
def expand (k j : Nat) := if j < k then j else j + 1

def compress (k i : Nat) := if i < k then i else i - 1

private theorem expand_ne (k j : Nat) : expand k j ≠ k := by
  unfold expand
  split <;> omega

private theorem compress_expand (k j : Nat) : compress k (expand k j) = j := by
  unfold expand compress
  grind

/-- For the exponents considered here the cyclic sum wraps at most once. -/
def wrap (n v : Nat) := if v < n then v else v - n

def turn (k e i : Nat) :=
  if i = k then k
  else expand k (wrap (2 * k - 1) (compress k i + e))

/-- One step on all points other than k, with k fixed. -/
def root (k : Nat) := turn k 1

private theorem turn_zero {k i : Nat} (hk : 2 ≤ k) (hi : i < 2 * k) :
    turn k 0 i = i := by
  unfold turn expand compress wrap
  grind

private theorem turn_step {k e i : Nat} (hk : 2 ≤ k) (hi : i < 2 * k) (he : e < k) :
    turn k 1 (turn k e i) = turn k (e + 1) i := by
  by_cases h : i = k
  · simp [turn, h]
  · simp only [turn, ite_eq_right h, ite_eq_right (expand_ne _ _), compress_expand]
    have hc : compress k i < 2 * k - 1 := by
      unfold compress
      split <;> omega
    congr 1
    unfold wrap
    grind

theorem power_eq_turn {k e i : Nat} (hk : 2 ≤ k) (hi : i < 2 * k) (he : e ≤ k) :
    power (root k) e i = turn k e i := by
  induction e with
  | zero => exact (turn_zero hk hi).symm
  | succ e ih =>
    rw [power, ih (by omega)]
    exact turn_step hk hi he

private theorem root_apply {k i : Nat} (hk : 2 ≤ k) (hi : i < 2 * k) :
    root k i =
      if i + 1 = 2 * k then 0
      else if i = k then k
      else if i + 1 = k then k + 1
      else i + 1 := by
  unfold root turn expand compress wrap
  grind

theorem permutes_root {k : Nat} (hk : 2 ≤ k) : Permutes (2 * k) (root k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [root_apply hk hi]
    grind
  · intro i j hi hj h
    rw [root_apply hk hi, root_apply hk hj] at h
    grind
  · intro j hj
    by_cases h0 : j = 0
    · refine ⟨2 * k - 1, by omega, ?_⟩
      rw [root_apply hk (by omega)]
      grind
    by_cases hf : j = k
    · refine ⟨k, by omega, ?_⟩
      rw [root_apply hk (by omega)]
      grind
    by_cases hs : j = k + 1
    · refine ⟨k - 1, by omega, ?_⟩
      rw [root_apply hk (by omega)]
      grind
    refine ⟨j - 1, by omega, ?_⟩
    rw [root_apply hk (by omega)]
    grind

private theorem inversion {k i j : Nat} (hk : 2 ≤ k) (hij : i < j) (hj : j < 2 * k)
    (h : root k j < root k i) : j + 1 = 2 * k ∨ (i + 1 = k ∧ j = k) := by
  rw [root_apply hk hj, root_apply hk (show i < 2 * k by omega)] at h
  grind

theorem avoids312_root {k : Nat} (hk : 2 ≤ k) : Avoids312 (2 * k) (root k) := by
  rintro ⟨a, b, c, hab, hbc, hc, h₁, h₂⟩
  have h := inversion hk hab (by omega) (Nat.lt_trans h₁ h₂)
  have h' := inversion hk (Nat.lt_trans hab hbc) hc h₂
  rw [root_apply hk hc] at h₁
  grind

theorem height_root {k : Nat} (hk : 2 ≤ k) :
    HeightAtMostThree (2 * k) (root k) ∧ HeightAtLeastThree (2 * k) (root k) := by
  constructor
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hd, _, h₁, h₂⟩
    have h := inversion hk hab (by omega) h₂
    have h' := inversion hk hbc (by omega) h₁
    omega
  · refine ⟨k - 1, k, 2 * k - 1, by omega, by omega, by omega, ?_⟩
    rw [root_apply hk (show 2 * k - 1 < 2 * k by omega),
        root_apply hk (show k < 2 * k by omega),
        root_apply hk (show k - 1 < 2 * k by omega)]
    grind

private theorem early_apply {k e i : Nat} (hk : 2 ≤ k) (he : e < k) (hi : i < 2 * k) :
    power (root k) e i =
      if i < k then (if i + e < k then i + e else i + e + 1)
      else if i = k then k
      else if i + e < 2 * k then i + e
      else i + e - 2 * k := by
  rw [power_eq_turn hk hi (Nat.le_of_lt he)]
  unfold turn expand compress wrap
  grind

/-- Every inversion ends at the fixed point or in the wrapped suffix. -/
private theorem early_inversion {k e i j : Nat} (hk : 2 ≤ k) (he : e < k)
    (hij : i < j) (hj : j < 2 * k)
    (h : power (root k) e j < power (root k) e i) :
    j = k ∨ 2 * k ≤ j + e := by
  rw [early_apply hk he hj, early_apply hk he (show i < 2 * k by omega)] at h
  grind

/-- Each value in the wrapped suffix is below all values in the prefix
before that suffix. The suffix itself is increasing. -/
private theorem early_suffix {k e i j : Nat} (hk : 2 ≤ k) (he : e < k)
    (hij : i < j) (hj : j < 2 * k) (hw : 2 * k ≤ j + e)
    (h : power (root k) e i < power (root k) e j) :
    2 * k ≤ i + e := by
  rw [early_apply hk he hj, early_apply hk he (show i < 2 * k by omega)] at h
  grind

theorem avoids_early {k e : Nat} (hk : 2 ≤ k) (he : e < k) :
    ¬ Contains4132 (2 * k) (power (root k) e) := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, hd, h₁, h₂, h₃⟩
  have hb := early_inversion hk he hab (by omega) (Nat.lt_trans (Nat.lt_trans h₁ h₂) h₃)
  have hd' := early_inversion hk he hcd hd h₂
  have hdLow : 2 * k ≤ d + e := by omega
  have hbLow := early_suffix hk he (Nat.lt_trans hbc hcd) hd hdLow h₁
  rw [early_apply hk he hd, early_apply hk he (show c < 2 * k by omega)] at h₂
  grind

theorem hit_at_k {k : Nat} (hk : 2 ≤ k) :
    Contains4132 (2 * k) (power (root k) k) := by
  have val₁ : power (root k) k (k - 2) = 2 * k - 1 := by
    rw [power_eq_turn hk (by omega) (Nat.le_refl k)]
    unfold turn expand compress wrap
    grind
  have val₂ : power (root k) k (k - 1) = 0 := by
    rw [power_eq_turn hk (by omega) (Nat.le_refl k)]
    unfold turn expand compress wrap
    grind
  have val₃ : power (root k) k k = k := by
    rw [power_eq_turn hk (by omega) (Nat.le_refl k)]
    simp [turn]
  have val₄ : power (root k) k (k + 1) = 1 := by
    rw [power_eq_turn hk (by omega) (Nat.le_refl k)]
    unfold turn expand compress wrap
    grind
  refine ⟨k - 2, k - 1, k, k + 1, by omega, by omega, by omega, by omega, ?_⟩
  omega

/-- Every integer k ≥ 2 is realized as an exact first hitting time. -/
theorem firstHit_4132 {k : Nat} (hk : 2 ≤ k) :
    Permutes (2 * k) (root k) ∧ Avoids312 (2 * k) (root k) ∧
    HeightAtMostThree (2 * k) (root k) ∧ HeightAtLeastThree (2 * k) (root k) ∧
    (∀ e, e < k → ¬ Contains4132 (2 * k) (power (root k) e)) ∧
    Contains4132 (2 * k) (power (root k) k) :=
  ⟨permutes_root hk, avoids312_root hk, (height_root hk).1, (height_root hk).2,
    fun _ he => avoids_early hk he, hit_at_k hk⟩

private theorem finite_bound (L : List Nat) : ∃ k, 2 ≤ k ∧ ∀ e ∈ L, e < k := by
  induction L with
  | nil => exact ⟨2, Nat.le_refl _, by simp⟩
  | cons x xs ih =>
    obtain ⟨k, hk, h⟩ := ih
    refine ⟨x + k, by omega, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with h' | h'
    · omega
    · have := h e h'
      omega

/-- No finite list of exponents suffices, even if the zeroth power may
also be tested. The same witness has height exactly three. -/
theorem no_finite_tests_4132 :
    ¬ ∃ L : List Nat, ∀ (n : Nat) (p : Nat → Nat),
      Permutes n p → Avoids312 n p → HeightAtMostThree n p →
      ((∀ e ∈ L, ¬ Contains4132 n (power p e)) ↔
       (∀ e, 0 < e → ¬ Contains4132 n (power p e))) := by
  rintro ⟨L, h⟩
  obtain ⟨k, hk, hb⟩ := finite_bound L
  obtain ⟨hp, ha, ht, _, h₁, h₂⟩ := firstHit_4132 hk
  exact (h (2 * k) (root k) hp ha ht).mp (fun e he => h₁ e (hb e he)) k (by omega) h₂

end Boundary
end
section
-- Decompose.lean
/-!
# Unique decomposition and powers of the base class

All intervals are zero based. Outside the represented interval, a function
coding a finite permutation is unrestricted. A positive block word gives a
specific extension by the identity.
-/

namespace Decompose

open Model
open Boundary (Permutes Avoids312 HeightAtLeastThree)

/- In the base class, no entry is larger than two later entries. -/
private def Sparse (n : Nat) (p : Nat → Nat) : Prop :=
  ∀ a b c, a < b → b < c → c < n → p b < p a → p c < p a → False

private theorem sparse_iff {n : Nat} {p : Nat → Nat} (hp : Permutes n p) :
    Sparse n p ↔ Avoids312 n p ∧ ¬ HeightAtLeastThree n p := by
  constructor
  · intro hs
    constructor
    · rintro ⟨a, b, c, hab, hbc, hc, h₁, h₂⟩
      exact hs a b c hab hbc hc (Nat.lt_trans h₁ h₂) h₂
    · rintro ⟨a, b, c, hab, hbc, hc, h₁, h₂⟩
      exact hs a b c hab hbc hc h₂ (Nat.lt_trans h₁ h₂)
  · rintro ⟨h3, h2⟩ a b c hab hbc hc hbca hca
    have hne : p b ≠ p c := by
      intro heq
      have := hp.2.1 b c (by omega) hc heq
      omega
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact h3 ⟨a, b, c, hab, hbc, hc, h, hca⟩
    · exact h2 ⟨a, b, c, hab, hbc, hc, h, hbca⟩

private theorem rot_one {i d : Nat} (hi : i < d) :
    rot d 1 i = if i + 1 = d then 0 else i + 1 := by
  unfold rot
  split
  · next h => rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- If the zero is at z, then the preceding entries are exactly 1 through z,
in order. Indeed, each precedes and is smaller than every subsequent
nonzero entry, so surjectivity forces the next unused positive value. -/
private theorem before_zero {n z : Nat} {p : Nat → Nat}
    (hp : Permutes n p) (hs : Sparse n p) (hz : z < n) (h0 : p z = 0) :
    ∀ i, i < z → p i = i + 1 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hpos : 0 < p i := by
      apply Nat.lt_of_not_ge
      intro he
      have := hp.2.1 i z (by omega) hz (by omega)
      omega
    have hl : i + 1 ≤ p i := by
      apply Nat.le_of_not_gt
      intro he
      have := ih (p i - 1) (by omega) (by omega)
      have := hp.2.1 (p i - 1) i (by omega) (by omega) (by omega)
      omega
    obtain ⟨j, hj, hjv⟩ := hp.2.2 (i + 1) (by omega)
    have hij : i ≤ j := by
      apply Nat.le_of_not_gt
      intro hji
      have := ih j hji (by omega)
      omega
    by_cases h : i = j
    · exact h.symm ▸ hjv
    have hne : j ≠ z := by
      intro he
      subst j
      omega
    have hu : p i ≤ i + 1 := by
      apply Nat.le_of_not_gt
      intro he
      rcases Nat.lt_or_gt_of_ne hne with hjz | hzj
      · exact hs i j z (by omega) hjz hz (by omega) (by omega)
      · exact hs i z j hi hzj hj (by omega) (by omega)
    omega

private theorem first_block {n : Nat} {p : Nat → Nat}
    (hp : Permutes n p) (hs : Sparse n p) (hn : 0 < n) :
    ∃ d, 0 < d ∧ d ≤ n ∧ (∀ i, i < d → p i = rot d 1 i) ∧
      (∀ i, d ≤ i → i < n → d ≤ p i) := by
  obtain ⟨z, hz, h0⟩ := hp.2.2 0 hn
  have hl := before_zero hp hs hz h0
  refine ⟨z + 1, by omega, by omega, ?_, ?_⟩
  · intro i hi
    rw [rot_one hi]
    split
    · have h : i = z := by omega
      exact h ▸ h0
    · exact hl i (by omega)
  · intro i hi hin
    have hpos : 0 < p i := by
      apply Nat.lt_of_not_ge
      intro he
      have := hp.2.1 i z hin hz (by omega)
      omega
    apply Nat.le_of_not_gt
    intro he
    have := hl (p i - 1) (by omega)
    have := hp.2.1 (p i - 1) i (by omega) hin (by omega)
    omega

private def tail (d : Nat) (p : Nat → Nat) (i : Nat) := p (d + i) - d

private theorem tail_ok {n d : Nat} {p : Nat → Nat}
    (hp : Permutes n p) (hs : Sparse n p) (hd : 0 < d)
    (hl : ∀ i, i < d → p i = rot d 1 i)
    (hr : ∀ i, d ≤ i → i < n → d ≤ p i) :
    Permutes (n - d) (tail d p) ∧ Sparse (n - d) (tail d p) := by
  unfold Permutes Sparse tail
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    have := hp.1 (d + i) (by omega)
    omega
  · intro i j hi hj he
    have hi' := hr (d + i) (by omega) (by omega)
    have hj' := hr (d + j) (by omega) (by omega)
    have := hp.2.1 (d + i) (d + j) (by omega) (by omega) (by omega)
    omega
  · intro j hj
    obtain ⟨i, hi, he⟩ := hp.2.2 (d + j) (by omega)
    have hi' : d ≤ i := by
      apply Nat.le_of_not_gt
      intro hil
      have h := hl i hil
      unfold rot at h
      have := Nat.mod_lt (i + 1) hd
      omega
    refine ⟨i - d, by omega, ?_⟩
    rw [Nat.add_sub_of_le hi', he, Nat.add_sub_cancel_left]
  · intro a b c hab hbc hc hb ha
    exact hs (d + a) (d + b) (d + c) (by omega) (by omega) (by omega)
      (by omega) (by omega)

private theorem root_word {n : Nat} {p : Nat → Nat} (hp : Permutes n p) (hs : Sparse n p) :
    ∃ w : List Nat, w.sum = n ∧ (∀ d ∈ w, 0 < d) ∧
      ∀ i, i < n → p i = blocks 1 w i := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases h0 : n = 0
    · exact ⟨[], by simp [h0], by simp, fun _ hi => by omega⟩
    obtain ⟨d, hd, hdn, hl, hr⟩ := first_block hp hs (by omega)
    obtain ⟨hp', hs'⟩ := tail_ok hp hs hd hl hr
    obtain ⟨w, hw, hpos, htail⟩ := ih (n - d) (by omega) hp' hs'
    refine ⟨d :: w, ?_, ?_, ?_⟩
    · rw [List.sum_cons, hw, Nat.add_sub_of_le hdn]
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact h ▸ hd
      · exact hpos x h
    · intro i hi
      rw [blocks, join]
      split
      · next h => exact hl i h
      · next h =>
        rw [← htail (i - d) (by omega), tail, Nat.add_sub_of_le (show d ≤ i by omega),
            Nat.add_sub_of_le (hr i (by omega) hi)]

theorem blocks_zero (w : List Nat) (i : Nat) : blocks 0 w i = i := by
  induction w generalizing i with
  | nil => rfl
  | cons d w ih =>
    rw [blocks, join]
    split
    · next hi => exact Nat.mod_eq_of_lt hi
    · rw [ih]
      omega

theorem blocks_step (w : List Nat) (e i : Nat) :
    blocks 1 w (blocks e w i) = blocks (e + 1) w i := by
  induction w generalizing i with
  | nil => rfl
  | cons d w ih =>
    simp only [blocks, join]
    by_cases hi : i < d
    · have hrot : rot d e i < d := Nat.mod_lt _ (by omega)
      simp only [ite_eq_left hi, ite_eq_left hrot]
      unfold rot
      rw [Nat.mod_add_mod, Nat.add_assoc]
    · have hright : ¬d + blocks e w (i - d) < d := by omega
      simp only [ite_eq_right hi, ite_eq_right hright, Nat.add_sub_cancel_left, ih]

theorem power_blocks (w : List Nat) (e i : Nat) :
    Model.power (blocks 1 w) e i = blocks e w i := by
  induction e with
  | zero => exact (blocks_zero w i).symm
  | succ e ih =>
    rw [Model.power, ih, blocks_step]

private theorem power_closed {n : Nat} {p : Nat → Nat} (hp : Permutes n p)
    (e i : Nat) (hi : i < n) : Model.power p e i < n := by
  induction e with
  | zero => exact hi
  | succ e ih => exact hp.1 _ ih

/-- Every base-class permutation has one word describing all its powers. -/
theorem representation {n : Nat} {p : Nat → Nat}
    (hp : Permutes n p) (h3 : Avoids312 n p) (h2 : ¬ HeightAtLeastThree n p) :
    ∃ w : List Nat, w.sum = n ∧ (∀ d ∈ w, 0 < d) ∧
      ∀ e i, i < n → Model.power p e i = Model.blocks e w i := by
  obtain ⟨w, hw, hpos, hr⟩ := root_word hp ((sparse_iff hp).mpr ⟨h3, h2⟩)
  refine ⟨w, hw, hpos, ?_⟩
  intro e i hi
  induction e with
  | zero => exact (blocks_zero w i).symm
  | succ e ih =>
    rw [Model.power, hr _ (power_closed hp e i hi), ih, blocks_step]

private theorem single {d : Nat} (hd : 0 < d) :
    Permutes d (rot d 1) ∧ Sparse d (rot d 1) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i _
    exact Nat.mod_lt _ hd
  · intro i j hi hj he
    rw [rot_one hi, rot_one hj] at he
    grind
  · intro j hj
    by_cases hz : j = 0
    · refine ⟨d - 1, by omega, ?_⟩
      rw [rot_one (by omega)]
      grind
    · refine ⟨j - 1, by omega, ?_⟩
      rw [rot_one (by omega)]
      grind
  · intro a b c hab hbc hc hb _
    rw [rot_one (show b < d by omega), rot_one (show a < d by omega)] at hb
    grind

private theorem join_good {d n : Nat} {p q : Nat → Nat}
    (hp : Permutes d p) (hps : Sparse d p) (hq : Permutes n q) (hqs : Sparse n q) :
    Permutes (d + n) (join d p q) ∧ Sparse (d + n) (join d p q) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    unfold join
    split
    · next h =>
      have := hp.1 i h
      omega
    · have := hq.1 (i - d) (by omega)
      omega
  · intro i j hi hj he
    unfold join at he
    split at he <;> split at he
    · exact hp.2.1 i j (by omega) (by omega) he
    · have := hp.1 i (by omega)
      omega
    · have := hp.1 j (by omega)
      omega
    · have := hq.2.1 (i - d) (j - d) (by omega) (by omega) (by omega)
      omega
  · intro j hj
    by_cases h : j < d
    · obtain ⟨i, hi, he⟩ := hp.2.2 j h
      exact ⟨i, by omega, by rw [join, ite_eq_left hi, he]⟩
    · obtain ⟨i, hi, he⟩ := hq.2.2 (j - d) (by omega)
      refine ⟨d + i, by omega, ?_⟩
      rw [join, ite_eq_right (by omega), Nat.add_sub_cancel_left, he,
          Nat.add_sub_of_le (show d ≤ j by omega)]
  · intro a b c hab hbc hc hb ha
    by_cases hl : c < d
    · have ha' : a < d := by omega
      have hb' : b < d := by omega
      simp only [join, ite_eq_left ha', ite_eq_left hb', ite_eq_left hl] at hb ha
      exact hps a b c hab hbc hl hb ha
    by_cases hm : a < d
    · simp only [join, ite_eq_left hm, ite_eq_right hl] at ha
      have := hp.1 a hm
      omega
    have hb' : ¬b < d := by omega
    simp only [join, ite_eq_right hm, ite_eq_right hb', ite_eq_right hl] at hb ha
    exact hqs (a - d) (b - d) (c - d) (by omega) (by omega) (by omega)
      (by omega) (by omega)

private theorem word_ok {w : List Nat} (hw : ∀ d ∈ w, 0 < d) :
    Permutes w.sum (blocks 1 w) ∧ Sparse w.sum (blocks 1 w) := by
  induction w with
  | nil =>
    simp [blocks, Permutes, Sparse]
  | cons d w ih =>
    have hd := hw d (by simp)
    obtain ⟨hp, hs⟩ := single hd
    obtain ⟨hq, ht⟩ := ih (fun x hx => hw x (List.mem_cons.mpr (.inr hx)))
    rw [List.sum_cons, blocks]
    exact join_good hp hs hq ht

/-- The permutation constructed from any positive word is in the base
class. The power formula for this extension also holds beyond the interval. -/
theorem converse {w : List Nat} (hw : ∀ d ∈ w, 0 < d) :
    Permutes w.sum (blocks 1 w) ∧ Avoids312 w.sum (blocks 1 w) ∧
    ¬ HeightAtLeastThree w.sum (blocks 1 w) ∧
    ∀ e i, Model.power (blocks 1 w) e i = blocks e w i := by
  obtain ⟨hp, hs⟩ := word_ok hw
  obtain ⟨h3, h2⟩ := (sparse_iff hp).mp hs
  exact ⟨hp, h3, h2, power_blocks w⟩

private theorem position_zero {d : Nat} {w : List Nat} (hd : 0 < d) (i : Nat) :
    blocks 1 (d :: w) i = 0 ↔ i + 1 = d := by
  rw [blocks, join]
  split
  · next hi =>
    rw [rot_one hi]
    grind
  · omega

private theorem after_head (w : List Nat) (d i : Nat) :
    blocks 1 (d :: w) (d + i) = d + blocks 1 w i := by
  rw [blocks, join, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Two positive words of equal sum are identical if their first powers
agree on the represented interval. The position of zero recovers the first
letter, so deletion leaves the same problem on a shorter word. -/
theorem unique {v w : List Nat} (hv : ∀ d ∈ v, 0 < d) (hw : ∀ d ∈ w, 0 < d)
    (hn : v.sum = w.sum) (he : ∀ i, i < v.sum → blocks 1 v i = blocks 1 w i) :
    v = w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons d w =>
      have hd := hw d (by simp)
      rw [List.sum_nil, List.sum_cons] at hn
      omega
  | cons d v ih =>
    have hd := hv d (by simp)
    cases w with
    | nil =>
      rw [List.sum_cons, List.sum_nil] at hn
      omega
    | cons x w =>
      have hx := hw x (by simp)
      have hzero : blocks 1 (x :: w) (d - 1) = 0 := by
        rw [← he (d - 1) (by rw [List.sum_cons]; omega)]
        exact (position_zero hd _).mpr (by omega)
      have h := (position_zero hx _).mp hzero
      have hdx : d = x := by omega
      clear h
      subst x
      rw [List.sum_cons, List.sum_cons] at hn
      have hv' : ∀ a ∈ v, 0 < a := fun a ha => hv a (List.mem_cons.mpr (.inr ha))
      have hw' : ∀ a ∈ w, 0 < a := fun a ha => hw a (List.mem_cons.mpr (.inr ha))
      apply congrArg (List.cons d)
      apply ih hv' hw' (Nat.add_left_cancel hn)
      intro i hi
      have hi' := he (d + i) (by rw [List.sum_cons]; omega)
      rw [after_head, after_head] at hi'
      exact Nat.add_left_cancel hi'

/-- Uniqueness in the quantifier form used in `representation`. -/
theorem representation_unique {n : Nat} {p : Nat → Nat} {v w : List Nat}
    (hv : v.sum = n ∧ (∀ d ∈ v, 0 < d) ∧
      ∀ e i, i < n → Model.power p e i = Model.blocks e v i)
    (hw : w.sum = n ∧ (∀ d ∈ w, 0 < d) ∧
      ∀ e i, i < n → Model.power p e i = Model.blocks e w i) :
    v = w := by
  apply unique hv.2.1 hw.2.1 (hv.1.trans hw.1.symm)
  intro i hi
  have hi' := hv.1 ▸ hi
  exact (hv.2.2 1 i hi').symm.trans (hw.2.2 1 i hi')

end Decompose
end
section
-- Reduction.lean
open Model Compact

namespace FiniteTests

/-- At fixed exponent, a long block contains the entire shorter powered block.
Place its cut at the wrap in the new block. -/
theorem enlarge {k d e D : Nat} {p : Nat → Nat} (h : Emb k p d (rot d e))
    (hD : e + d < D) : Emb k p D (rot D e) := by
  obtain ⟨f,h1,h2,h3⟩ := h
  obtain ⟨a,ha,C⟩ := Single.cut h2 (d - e % d)
  have S := fun i j hi hj => (h3 i j hi hj).trans (Single.cmp h1 h2 C hi hj)
  apply Single.fit (by omega) S
  · rw [Nat.mod_eq_of_lt (show e < D by omega)]
    by_cases hz : k = 0
    · omega
    have := Single.space h2 (i:=0) (j:=k-1) (by omega) (by omega)
    have := h1 (k-1) (by omega)
    omega
  · rw [Nat.mod_eq_of_lt (show e < D by omega)]
    by_cases hz : a = k
    · omega
    have := Single.space h2 (i:=a) (j:=k-1) (by omega) (by omega)
    have := C a (by omega)
    have := h1 (k-1) (by omega)
    have := Nat.mod_le e d
    omega

def letters (e : Nat) (w : List Nat) : Test :=
  w.map fun d D => D = d ∨ e + d < D

theorem good (e : Nat) (w : List Nat) : Good (letters e w) := by
  intro p hp
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨e+d+1, fun _ h => Or.inr h⟩

theorem hit_self (e : Nat) (w : List Nat) : Hit (letters e w) w := by
  induction w with
  | nil => exact .nil
  | cons d w ih => exact .keep (Or.inl rfl) ih

theorem skip {m e d : Nat} {p : Nat → Nat} {w : List Nat}
    (h : Emb m p w.sum (blocks e w)) : Emb m p (d::w).sum (blocks e (d::w)) := by
  obtain ⟨f,h1,h2,h3⟩ := h
  refine ⟨fun i => d + f i, ?_, ?_, ?_⟩
  · intro i hi
    simpa using h1 i hi
  · intro i j hij hj
    simpa using h2 i j hij hj
  · intro i j hi hj
    simpa [blocks,join,show ¬d + f i < d by omega,show ¬d + f j < d by omega] using h3 i j hi hj

theorem lift {m e : Nat} {p : Nat → Nat} {w v : List Nat}
    (hv : Hit (letters e w) v) (h : Emb m p w.sum (blocks e w)) :
    Emb m p v.sum (blocks e v) := by
  induction v generalizing m p w with
  | nil =>
    cases w with
    | nil => exact h
    | cons d w => unfold letters at hv; simp only [List.map_cons] at hv; cases hv
  | cons D v ih =>
    cases w with
    | nil =>
      obtain ⟨f,h1,_,_⟩ := h
      have hm : m = 0 := by
        apply Classical.byContradiction
        intro h
        have := h1 0 (by omega)
        simp at this
      subst m
      exact ⟨id, by simp, by simp, by simp⟩
    | cons d w =>
      change Hit ((fun z => z = d ∨ e+d < z) :: letters e w) (D::v) at hv
      cases hv with
      | skip hv => exact skip (ih (w:=d::w) hv h)
      | keep hg hv =>
        rw [List.sum_cons, blocks] at h ⊢
        obtain ⟨k,_,hl,hr,combine⟩ := Assign.split_join h
        apply combine _ (ih hv hr)
        rcases hg with rfl | hD
        · exact hl
        · exact enlarge hl hD

universe u
/-- Simultaneous finite reduction on words, uniform even for unbounded pattern sizes. -/
theorem finite_words {ι : Type u} (m e : ι → Nat) (pat : ι → Nat → Nat) :
    ∃ s : List ι, ∀ w : List Nat,
      (∀ i, ¬ Emb (m i) (pat i) w.sum (blocks (e i) w)) ↔
      (∀ i ∈ s, ¬ Emb (m i) (pat i) w.sum (blocks (e i) w)) := by
  apply Compact.finite_avoidance
  intro i w hw
  exact ⟨letters (e i) w, good _ _, hit_self _ _, fun _ hv => lift hv hw⟩

theorem same {n m : Nat} {p q r : Nat → Nat} (h : ∀ i, i < n → q i = r i) :
    Emb m p n q ↔ Emb m p n r := by
  unfold Emb
  constructor <;> rintro ⟨f,h1,h2,h3⟩ <;> refine ⟨f,h1,h2,?_⟩ <;> intro i j hi hj
  · rw [← h _ (h1 i hi), ← h _ (h1 j hj)]
    exact h3 i j hi hj
  · rw [h _ (h1 i hi), h _ (h1 j hj)]
    exact h3 i j hi hj

/-- The subfamily is chosen before the order n and the host permutation. -/
theorem finite_permutations {ι : Type u} (m e : ι → Nat) (pat : ι → Nat → Nat) :
    ∃ s : List ι, ∀ (n : Nat) (p : Nat → Nat), Boundary.Permutes n p →
      Boundary.Avoids312 n p → ¬ Boundary.HeightAtLeastThree n p →
      ((∀ i, ¬ Emb (m i) (pat i) n (power p (e i))) ↔
       (∀ i ∈ s, ¬ Emb (m i) (pat i) n (power p (e i)))) := by
  obtain ⟨s,hs⟩ := finite_words m e pat
  refine ⟨s, ?_⟩
  intro n p hp h3 h2
  obtain ⟨w,rfl,_,hw⟩ := Decompose.representation hp h3 h2
  constructor
  · exact fun h i _ => h i
  · intro H i hi
    apply (hs w).mpr _ i ((same (hw (e i))).mp hi)
    exact fun j hj h => H j hj ((same (hw (e j))).mpr h)

end FiniteTests
end
section
-- Forced.lean
open Model Compact

namespace Forced

/-- A nontrivial component with its maximum first, of length k. -/
def peak (k i : Nat) := if i = 0 then k-1 else i-1

def pat : List Nat → Nat → Nat
  | [] => id
  | k :: l => join k (peak k) (pat l)

theorem char {k d e : Nat} (hk : 2 ≤ k) :
    Emb k (peak k) d (rot d e) ↔ k-1 ≤ e%d ∧ 0 < d := by
  constructor
  · rintro ⟨f,hf,hm,ho⟩
    have hd := hf 0 (by omega)
    have h1 := hf 1 (by omega)
    have h01 := hm 0 1 (by omega) (by omega)
    have h := (ho 1 0 (by omega) (by omega)).mp (by simp [peak];omega)
    rw [Single.formula hd, Single.formula h1] at h
    have := Single.space hm (i:=1) (j:=k-1) (by omega) (by omega)
    have := hf (k-1) (by omega)
    split at h <;> split at h <;> omega
  · rintro ⟨h,hd⟩
    have := Nat.mod_lt e hd
    apply Single.fit (a:=1) hd _ (by omega) h
    intro i j hi hj
    unfold peak Single.shape
    split <;> split <;> omega

theorem split {k d e : Nat} {l w : List Nat} (hk : 2 ≤ k)
    (h : Emb (k::l).sum (pat (k::l)) (d::w).sum (blocks e (d::w))) :
    Emb (k::l).sum (pat (k::l)) w.sum (blocks e w) ∨
    ((k-1 ≤ e%d ∧ 0 < d) ∧ Emb l.sum (pat l) w.sum (blocks e w)) := by
  rw [List.sum_cons, List.sum_cons, blocks] at h
  obtain ⟨a,ha,hf,hg,hx⟩ := Assign.split_cross h
  by_cases h0 : a = 0
  · subst a
    left
    simpa using hg
  have he : a = k := by
    by_cases ha' : a < k
    · have hh := hx 0 a (by omega) (by omega) (by omega)
      simp [pat,join,peak,ha',h0,show 0 < k by omega] at hh
      omega
    by_cases he : k < a
    · obtain ⟨f,hb,hm,ho⟩ := hf
      have h10 := (ho 1 0 (by omega) (by omega)).mp (by
        simp [pat,join,peak,show 0 < k by omega,show 1 < k by omega];omega)
      have h0k := (ho 0 k (by omega) he).mp (by
        simp [pat,join,peak,show 0 < k by omega];omega)
      have h01 := hm 0 1 (by omega) (by omega)
      have h1k := hm 1 k (by omega) he
      have hbk := hb k he
      rw [Single.formula (hb 1 (by omega)), Single.formula (hb 0 (by omega))] at h10
      rw [Single.formula (hb 0 (by omega)), Single.formula hbk] at h0k
      split at h10 <;> split at h10 <;> split at h0k <;> split at h0k <;> omega
    omega
  subst a
  right
  constructor
  · apply (char hk).mp
    obtain ⟨f,hb,hm,ho⟩ := hf
    refine ⟨f,hb,hm,fun i j hi hj => ?_⟩
    simpa [pat,join,hi,hj] using ho i j hi hj
  · rw [Nat.add_sub_cancel_left] at hg
    obtain ⟨f,hb,hm,ho⟩ := hg
    refine ⟨f,hb,hm,fun i j hi hj => ?_⟩
    simpa [pat,join,show ¬k+i<k by omega,show ¬k+j<k by omega] using ho i j hi hj

theorem paste {k d e : Nat} {l w : List Nat} (hk : 2 ≤ k)
    (hd : k-1 ≤ e%d ∧ 0 < d) (h : Emb l.sum (pat l) w.sum (blocks e w)) :
    Emb (k::l).sum (pat (k::l)) (d::w).sum (blocks e (d::w)) := by
  rw [List.sum_cons, List.sum_cons, blocks]
  apply Assign.assemble (k:=k)
  · intro i j hi hj _
    simp only [pat,join,ite_eq_left hi,ite_eq_right (Nat.not_lt.mpr hj)]
    unfold peak; split <;> omega
  · obtain ⟨f,hb,hm,ho⟩ := (char hk).mpr hd
    refine ⟨f,hb,hm,fun i j hi hj => ?_⟩
    simpa [pat,join,hi,hj] using ho i j hi hj
  · rw [Nat.add_sub_cancel_left]
    obtain ⟨f,hb,hm,ho⟩ := h
    refine ⟨f,hb,hm,fun i j hi hj => ?_⟩
    simpa [pat,join,show ¬k+i<k by omega,show ¬k+j<k by omega] using ho i j hi hj

theorem hit {l w : List Nat} {e : Nat} (hl : ∀ k ∈ l, 2 ≤ k) :
    Emb l.sum (pat l) w.sum (blocks e w) ↔
    Hit (l.map fun k d => k-1 ≤ e%d ∧ 0 < d) w := by
  constructor
  · intro h
    induction w generalizing l with
    | nil =>
      cases l with
      | nil => exact .nil
      | cons k l =>
        have := hl k (by simp)
        obtain ⟨f,hf,_⟩ := h
        have := hf 0 (by rw [List.sum_cons];omega)
        simp at this
    | cons d w ih =>
      cases l with
      | nil => exact .nil
      | cons k l =>
        rcases split (hl k (by simp)) h with hs|⟨hp,ht⟩
        · exact .skip (ih hl hs)
        · exact .keep hp (ih (fun a ha => hl a (by simp [ha])) ht)
  · intro h
    induction w generalizing l with
    | nil =>
      cases l with
      | nil => exact ⟨id,by simp,by simp,by simp⟩
      | cons k l => rw [List.map_cons] at h; cases h
    | cons d w ih =>
      cases l with
      | nil => exact ⟨id,by simp,by simp,by simp⟩
      | cons k l =>
        rw [List.map_cons] at h
        cases h with
        | skip h => exact FiniteTests.skip (ih hl h)
        | keep hp ht => exact paste (hl k (by simp)) hp (ih (fun a ha => hl a (by simp [ha])) ht)

theorem length_hit {t w} (h : Hit t w) : t.length ≤ w.length := by
  induction h with
  | nil => simp
  | skip _ ih => simp; omega
  | keep _ _ ih => simpa using ih

inductive Pair (e : Nat) : List Nat → List Nat → Prop where
  | nil : Pair e [] []
  | cons {k d : Nat} {l w : List Nat} : (k-1 ≤ e%d ∧ 0 < d) → Pair e l w → Pair e (k::l) (d::w)

theorem forced {l w : List Nat} {e : Nat} (hl : ∀ k ∈ l, 2 ≤ k)
    (hw : l.length = w.length) :
    Emb l.sum (pat l) w.sum (blocks e w) ↔
    Pair e l w := by
  rw [hit hl]
  clear hl
  induction l generalizing w with
  | nil =>
    cases w with
    | nil => exact ⟨fun _ => .nil,fun _ => .nil⟩
    | cons => simp at hw
  | cons k l ih =>
    cases w with
    | nil => simp at hw
    | cons d w =>
      simp only [List.length_cons, Nat.succ.injEq] at hw
      rw [List.map_cons]
      constructor
      · intro h
        cases h with
        | skip h =>
          have := length_hit h
          simp [hw] at this; omega
        | keep hp ht => exact .cons hp ((ih hw).mp ht)
      · intro h
        cases h with
        | cons hp ht => exact .keep hp ((ih hw).mpr ht)

end Forced
end
section
-- Delay.lean
open Model Forced

namespace Delay

theorem perm {l : List Nat} (hl : ∀ k ∈ l, 2 ≤ k) :
    Boundary.Permutes l.sum (pat l) := by
  induction l with
  | nil =>
    unfold Boundary.Permutes
    simp
  | cons k l ih =>
    have hk := hl k (by simp)
    obtain ⟨hb,hi,hs⟩ := ih (fun d hd => hl d (by simp [hd]))
    rw [List.sum_cons, pat]
    refine ⟨?_,?_,?_⟩
    · intro i h
      unfold join peak
      by_cases hx : i < k
      · rw [ite_eq_left hx]; split <;> omega
      · rw [ite_eq_right hx]
        have := hb (i-k) (by omega)
        omega
    · intro i j h1 h2
      unfold join peak
      by_cases h3 : i < k <;> by_cases h4 : j < k
      · rw [ite_eq_left h3, ite_eq_left h4]
        split <;> split <;> omega
      · rw [ite_eq_left h3, ite_eq_right h4]
        split <;> omega
      · rw [ite_eq_right h3, ite_eq_left h4]
        split <;> omega
      · rw [ite_eq_right h3, ite_eq_right h4]
        intro he
        have := hi (i-k) (j-k) (by omega) (by omega) (Nat.add_left_cancel he)
        omega
    · intro j h
      by_cases h1 : j < k-1
      · refine ⟨j+1,by omega,?_⟩
        simp [join,peak,show j+1 < k by omega]
      by_cases h2 : j < k
      · refine ⟨0,by omega,?_⟩
        simp [join,peak,show 0 < k by omega];omega
      obtain ⟨i,hi,he⟩ := hs (j-k) (by omega)
      refine ⟨k+i,by omega,?_⟩
      simp [join,show ¬k+i<k by omega,he];omega

def extra (L : Nat) : Nat → List Nat
  | 0 => []
  | r+1 => ((r+1)*L-1) :: extra L r

theorem extra_length (L r : Nat) : (extra L r).length = r := by
  induction r <;> simp_all [extra]

theorem extra_pos {L : Nat} (h : 2 ≤ L) (r : Nat) : ∀ d ∈ extra L r, 0 < d := by
  induction r with
  | zero => simp [extra]
  | succ r ih =>
    intro d hd
    rw [extra,List.mem_cons] at hd
    rcases hd with rfl|hw
    · rw [Nat.succ_mul];omega
    exact ih d hw

theorem on_diag {e k : Nat} (h : 2 ≤ k) :
    k-1 ≤ e%k ↔ k ∣ e+1 := by
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
  have := Nat.mod_lt e (show 0 < k by omega)
  by_cases hc : e % k + 1 < k
  · rw [Nat.mod_eq_of_lt hc];omega
  rw [show e%k+1 = k by omega,Nat.mod_self];omega

theorem blockers {e L r : Nat} (hL : 2 ≤ L) :
    Pair e (List.replicate r 2) (extra L r) ↔
    ∀ j, 1 ≤ j → j ≤ r → ¬ (j*L-1) ∣ e := by
  induction r with
  | zero => exact ⟨fun _ _ _ _ => by omega,fun _ => .nil⟩
  | succ r ih =>
    rw [extra,List.replicate_succ]
    constructor
    · intro h j hj hr
      cases h with
      | cons h ht =>
        by_cases hb : j = r+1
        · subst j
          intro he
          have := Nat.mod_eq_zero_of_dvd he
          omega
        exact ih.mp ht _ hj (by omega)
    · intro h
      have hn := h (r+1) (by omega) (by omega)
      rw [Nat.dvd_iff_mod_eq_zero] at hn
      refine .cons ⟨by omega, ?_⟩ (ih.mpr (fun j h1 h2 => h j h1 (by omega)))
      rw [Nat.succ_mul];omega

theorem diagonal {l v w : List Nat} {e : Nat} (hl : ∀ d ∈ l, 2 ≤ d) :
    Pair e (l ++ v) (l ++ w) ↔ (∀ d ∈ l, d ∣ e+1) ∧ Pair e v w := by
  induction l with
  | nil => simp
  | cons k l ih =>
    have hk := hl k (by simp)
    have H := ih (fun d hd => hl d (by simp [hd]))
    rw [List.cons_append,List.cons_append]
    constructor
    · intro h
      cases h with
      | cons h ht =>
        obtain ⟨hf,hg⟩ := H.mp ht
        exact ⟨by simp only [List.forall_mem_cons]; exact ⟨(on_diag hk).mp h.1,hf⟩,hg⟩
    · rintro ⟨ha,hp⟩
      exact .cons ⟨(on_diag hk).mpr (ha _ (by simp)), by omega⟩
        (H.mpr ⟨fun d hd => ha d (by simp [hd]),hp⟩)

def hit (l : List Nat) (L r e : Nat) :=
  Emb (l ++ List.replicate r 2).sum (pat (l ++ List.replicate r 2))
    (l ++ extra L r).sum (blocks e (l ++ extra L r))

theorem shapes {l : List Nat} (hl : ∀ d ∈ l, 2 ≤ d) (r : Nat) :
    ∀ d ∈ l ++ List.replicate r 2, 2 ≤ d := by
  intro d hd
  rcases List.mem_append.mp hd with h|h
  · exact hl d h
  have := (List.mem_replicate.mp h).2
  omega

theorem hitting {l : List Nat} {L r e : Nat} (hl : ∀ d ∈ l, 2 ≤ d)
    (lord : ∀ x, L ∣ x ↔ ∀ d ∈ l, d ∣ x) (hL : 2 ≤ L) :
    hit l L r e ↔ L ∣ e+1 ∧ ∀ j, 1 ≤ j → j ≤ r → ¬ (j*L-1) ∣ e := by
  unfold hit
  rw [forced (shapes hl r) (by simp [extra_length]),diagonal hl,blockers hL,lord]

theorem delay {l : List Nat} {L r : Nat} (hl : ∀ d ∈ l, 2 ≤ d)
    (lord : ∀ x, L ∣ x ↔ ∀ d ∈ l, d ∣ x) (hr : r+2 ≤ L) :
    hit l L r ((r+1)*L-1) ∧ ∀ e, hit l L r e → (r+1)*L-1 ≤ e := by
  have hL : 2 ≤ L := by omega
  have hM : L ≤ (r+1)*L := by rw [Nat.succ_mul];omega
  constructor
  · rw [hitting hl lord hL,Nat.sub_add_cancel (by omega)]
    refine ⟨Nat.dvd_mul_left _ _,?_⟩
    intro j hj hjr hd
    have ha : L ≤ j*L := by simpa using Nat.mul_le_mul_right L hj
    have ht : j*L-1 ∣ (r+1-j) := by
      have h1 := Nat.dvd_mul_left (j*L-1) (r+1)
      have h2 := Nat.dvd_mul_left_of_dvd hd j
      have h3 := Nat.dvd_sub h2 h1
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one,Nat.mul_one,
        ← Nat.mul_assoc,← Nat.mul_assoc, Nat.mul_comm j (r+1)] at h3
      have h4 : r+1 ≤ (r+1)*(j*L) := by
        simpa using Nat.mul_le_mul_left (r+1) (show 1 ≤ j*L by omega)
      rw [← Nat.mul_assoc] at h4
      rwa [show (r+1)*j*L-j-((r+1)*j*L-(r+1))=r+1-j by omega] at h3
    have := Nat.le_of_dvd (by omega : 0 < r+1-j) ht
    omega
  · intro e he
    obtain ⟨⟨j,hj⟩,avoid⟩ := (hitting hl lord hL).mp he
    rw [Nat.mul_comm] at hj
    by_cases hjr : j ≤ r
    · have jpos : 1 ≤ j := by
        by_cases h : j = 0
        · simp [h] at hj
        omega
      exact (avoid j jpos hjr (by rw [← hj,Nat.add_sub_cancel]; exact Nat.dvd_refl _)).elim
    have := Nat.mul_le_mul_right L (show r+1 ≤ j by omega)
    omega

end Delay
end
section
-- Window.lean
/-! A finite-window theorem for grouped congruences, using integer-valued
translation differences instead of complex roots of unity. -/
namespace Window

def Success (xs : List (Nat × List Nat)) (j : Nat) : Prop :=
  ∀ b ∈ xs, ∀ a ∈ b.2, j % b.1 ≠ a % b.1

private def Per (d : Nat) (f : Nat → Int) : Prop :=
  ∀ x, f (x + d) = f x

private theorem multiples {d : Nat} {f : Nat → Int} (h : Per d f) (n : Nat) :
    Per (d * n) f := by
  intro x
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

private theorem gcdPeriod {f : Nat → Int} (d k : Nat) (h : Per d f) (g : Per k f) :
    Per (Nat.gcd d k) f := by
  induction d using Nat.strongRecOn generalizing k with
  | ind d ih =>
    by_cases hz : d = 0
    · simpa [hz] using g
    rw [Nat.gcd_rec]
    apply ih (k % d) (Nat.mod_lt k (by omega)) d _ h
    intro x
    have := multiples h (k / d) (x + k % d)
    rw [Nat.add_assoc, Nat.mod_add_div] at this
    exact this.symm.trans (g x)

private theorem eqMod {f : Nat → Int} {d : Nat} (h : Per d f) (x : Nat) :
    f x = f (x % d) := by
  simpa only [Nat.mod_add_div] using multiples h (x / d) (x % d)

private theorem noFixed {h f : Nat → Int} {d t : Nat} (hd : 0 < d)
    (hp : Per d h) (hf : ∀ x, f x = h x - h (x+t)) (ht : Per t f) (x : Nat) :
    f x = 0 := by
  have tel (n : Nat) : h (x+t*n) = h x - (n : Int) * f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hf (x+t*n)
      rw [multiples ht n x] at this
      rw [Nat.mul_succ, ← Nat.add_assoc, Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  have z := tel d
  rw [Nat.mul_comm, multiples hp t] at z
  exact (Int.mul_eq_zero.mp (show (d : Int)* f x = 0 by omega)).resolve_left (by omega)

/-- A least divisor greater than one is prime. -/
private def Atom (p : Nat) : Prop :=
  1 < p ∧ ∀ q : Nat, q ∣ p → 1 < q → q = p

private theorem atomExists (n : Nat) (hn : 1 < n) :
    ∃ p, Atom p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Atom n
    · exact ⟨n,hp,Nat.dvd_refl n⟩
    have h' : ¬ ∀ q : Nat, q ∣ n → 1 < q → q = n := fun h => hp ⟨hn,h⟩
    obtain ⟨q,hq⟩ := Classical.not_forall.mp h'
    have hdiv : q ∣ n := Classical.byContradiction fun h => hq (fun a => (h a).elim)
    have hgt : 1 < q := by
      by_cases h : 1 < q
      · exact h
      · exact (hq (fun _ a => (h a).elim)).elim
    have hne : q ≠ n := fun h => hq (fun _ _ => h)
    have hle := Nat.le_of_dvd (by omega : 0 < n) hdiv
    obtain ⟨p,hp,hpq⟩ := ih q (by omega) hgt
    exact ⟨p,hp,Nat.dvd_trans hpq hdiv⟩

private theorem primeProd (p : Nat) (hp : Atom p) (ps : List Nat)
    (hs : ∀ q ∈ ps, Atom q) (hne : p ∉ ps) : ¬ p ∣ ps.prod := by
  induction ps with
  | nil => simp only [List.prod_nil, Nat.dvd_one]; have := hp.1; omega
  | cons q qs ih =>
    have hq := hs q (by simp)
    simp only [List.mem_cons, not_or] at hne
    have hcop : Nat.Coprime p q := by
      have l := Nat.gcd_dvd_left p q
      have r := Nat.gcd_dvd_right p q
      have hpos := Nat.pos_of_dvd_of_pos l (by have := hp.1; omega)
      by_cases h : 1 < Nat.gcd p q
      · exact (hne.1 ((hp.2 _ l h).symm.trans (hq.2 _ r h))).elim
      exact show Nat.gcd p q = 1 by omega
    rw [List.prod_cons]
    exact fun h => ih (fun r hr => hs r (by simp [hr])) hne.2
      (hcop.dvd_of_dvd_mul_left h)

/-- Apply the (I - T^(d/p)) for the distinct prime divisors p of d
to the delta function on the cyclic group. -/
private def pulse (d : Nat) : List Nat → Nat → Int
  | [], x => if x % d = 0 then 1 else 0
  | p :: ps, x => pulse d ps x - pulse d ps (x + d/p)

private theorem pulsePer (d : Nat) (ps : List Nat) : Per d (pulse d ps) := by
  induction ps with
  | nil => intro x; simp [pulse]
  | cons p ps ih =>
    intro x
    simp only [pulse]
    rw [show x+d+d/p = x+d/p+d by omega, ih, ih]

private theorem pulseSupport (d : Nat) (ps : List Nat) (hs : ∀ p ∈ ps, p ∣ d)
    (x : Nat) (hx : pulse d ps x ≠ 0) : d ∣ ps.prod * x := by
  induction ps generalizing x with
  | nil =>
    simp [pulse] at hx
    simpa using Nat.dvd_of_mod_eq_zero hx
  | cons p ps ih =>
    have hpd := hs p (by simp)
    have hfun (y : Nat) (hy : pulse d ps y ≠ 0) : d ∣ (p :: ps).prod * y := by
      rw [List.prod_cons, Nat.mul_assoc]
      exact Nat.dvd_mul_left_of_dvd (ih (fun q hq => hs q (by simp [hq])) y hy) p
    by_cases hz : pulse d ps x = 0
    · have h' : pulse d ps (x+d/p) ≠ 0 := by
        intro h
        simp [pulse, hz, h] at hx
      have hh := hfun _ h'
      rw [Nat.mul_add] at hh
      refine (Nat.dvd_add_iff_left ?_).mpr hh
      rw [List.prod_cons, Nat.mul_comm p ps.prod, Nat.mul_assoc, Nat.mul_div_cancel' hpd]
      exact Nat.dvd_mul_left d ps.prod
    exact hfun _ hz

private theorem pulseOne (d : Nat) (hd : 0 < d) (ps : List Nat) (nodup : ps.Nodup)
    (hs : ∀ p ∈ ps, Atom p ∧ p ∣ d) : pulse d ps 0 = 1 := by
  induction ps with
  | nil => simp [pulse]
  | cons p ps ih =>
    have hp := hs p (by simp)
    have ht : ∀ q ∈ ps, Atom q ∧ q ∣ d := fun q hq => hs q (by simp [hq])
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp nodup
    have hz : pulse d ps (d/p) = 0 := by
      by_cases hh : pulse d ps (d/p) = 0
      · exact hh
      have h := pulseSupport d ps (fun q hq => (ht q hq).2) _ hh
      have dpos := Nat.div_pos (Nat.le_of_dvd hd hp.2) (Nat.pos_of_dvd_of_pos hp.2 hd)
      apply False.elim
      apply primeProd p hp.1 ps (fun q hq => (ht q hq).1) hne
      apply Nat.dvd_of_mul_dvd_mul_right dpos
      rwa [Nat.mul_div_cancel' hp.2]
    simp [pulse, ih hnd ht, hz]

private def Primitive (d : Nat) (f : Nat → Int) : Prop :=
  Per d f ∧ ∀ p, Atom p → p ∣ d →
    ∃ h : Nat → Int, Per d h ∧ ∀ x, f x = h x - h (x+d/p)

private theorem pulseFactors (d p : Nat) (ps : List Nat) (hp : p ∈ ps) :
    ∃ h : Nat → Int, Per d h ∧ ∀ x, pulse d ps x = h x - h (x+d/p) := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with he | hm
    · subst q; exact ⟨pulse d qs, pulsePer _ _, fun _ => rfl⟩
    obtain ⟨f, hf, he⟩ := ih hm
    refine ⟨fun x => f x - f (x+d/q), ?_, ?_⟩
    · intro x
      dsimp
      rw [show x+d+d/q = x+d/q+d by omega,hf,hf]
    · intro x
      dsimp
      simp only [pulse, he]
      rw [show x+d/q+d/p = x+d/p+d/q by omega]
      omega

private theorem primitiveExists (d : Nat) (hd : 0 < d) :
    ∃ f, Primitive d f ∧ f 0 = 1 := by
  classical
  let ps := (List.range (d+1)).filter (fun p => decide (Atom p ∧ p ∣ d))
  have mem (p : Nat) : p ∈ ps ↔ Atom p ∧ p ∣ d := by
    simp only [ps, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hd h.2), h⟩⟩
  have hn : ps.Nodup := List.Pairwise.filter _ List.nodup_range
  exact ⟨pulse d ps, ⟨pulsePer d ps, fun p hp h => pulseFactors d p ps
    ((mem p).mpr ⟨hp,h⟩)⟩, pulseOne d hd ps hn (fun p h => (mem p).mp h)⟩

private theorem primitiveAperiodic {d k : Nat} {f : Nat → Int}
    (hd : 0 < d) (hf : Primitive d f) (hn : ¬ d ∣ k) (hk : Per k f) :
    ∀ x, f x = 0 := by
  have hdiv := Nat.gcd_dvd_left d k
  have hlt : 1 < d / Nat.gcd d k := by
    have hpos := Nat.div_pos (Nat.le_of_dvd hd hdiv) (Nat.pos_of_dvd_of_pos hdiv hd)
    by_cases h : d / Nat.gcd d k = 1
    · have he := Nat.mul_div_cancel' hdiv
      rw [h, Nat.mul_one] at he
      exact (hn (Nat.gcd_eq_left_iff_dvd.mp he)).elim
    omega
  obtain ⟨p,hp,hq⟩ := atomExists _ hlt
  have hpd := Nat.dvd_trans hq (Nat.div_dvd_of_dvd hdiv)
  obtain ⟨g,hg,hrel⟩ := hf.2 p hp hpd
  have hgd : Nat.gcd d k ∣ d / p := by
    rw [Nat.dvd_div_iff_mul_dvd hpd, Nat.mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd hdiv).mp hq
  apply noFixed hd hg hrel
  obtain ⟨m, hm⟩ := hgd
  rw [hm]
  exact multiples (gcdPeriod d k hf.1 hk) m

private theorem primitiveShift {d : Nat} {f : Nat → Int} (hf : Primitive d f)
    (s : Nat) : Primitive d (fun x => f (x+s)) := by
  constructor
  · intro x
    exact (congrArg f (show x+d+s = x+s+d by omega)).trans (hf.1 (x+s))
  intro p hp hpd
  obtain ⟨g,hg,hrel⟩ := hf.2 p hp hpd
  refine ⟨fun x => g (x+s), fun x =>
    (congrArg g (show x+d+s = x+s+d by omega)).trans (hg (x+s)), ?_⟩
  intro x
  dsimp
  rw [hrel, show x+s+d/p = x+d/p+s by omega]

private theorem primitiveSub {d : Nat} {f g : Nat → Int}
    (hf : Primitive d f) (hg : Primitive d g) :
    Primitive d (fun x => f x - g x) := by
  constructor
  · intro x; dsimp; rw [hf.1 x,hg.1 x]
  intro p hp hpd
  obtain ⟨u,hu,hu'⟩ := hf.2 p hp hpd
  obtain ⟨v,hv,hv'⟩ := hg.2 p hp hpd
  refine ⟨fun x => u x - v x, ?_, ?_⟩
  · intro x; dsimp; rw [hu x,hv x]
  intro x
  dsimp
  rw [hu',hv']
  omega

private theorem eqShifts {d : Nat} {f : Nat → Int} (hd : 0 < d) (hf : Primitive d f)
    (hnz : ∃ x, f x ≠ 0) {a b : Nat} (hab : a ≤ b)
    (he : ∀ x, f (x+a) = f (x+b)) : a % d = b % d := by
  let k := b - a
  have hp : Per k (fun x => f (x+a)) := by
    intro x
    dsimp [k]
    rw [show x+(b-a)+a = x+b by omega, he x]
  by_cases hk : d ∣ k
  · rw [show b = a+k by dsimp [k]; omega, Nat.add_mod, Nat.mod_eq_zero_of_dvd hk]
    simp
  have hz := primitiveAperiodic hd (primitiveShift hf a) hk hp
  obtain ⟨x,hx⟩ := hnz
  have hle : a ≤ d * a := Nat.le_mul_of_pos_left a hd
  have hh := hz (x+d*a-a)
  rw [Nat.sub_add_cancel (by omega : a ≤ x+d*a), multiples hf.1 a x] at hh
  exact (hx hh).elim

/-- A block of forbidden residues supplies a polynomial in a translation. -/
private def block (f : Nat → Int) (j : Nat) : List Nat → Nat → Int
  | [], x => f x
  | a :: as, x => block f j as (x+j) - block f j as (x+a)

private theorem blockPrimitive {d : Nat} {f : Nat → Int} (hf : Primitive d f)
    (j : Nat) (as : List Nat) : Primitive d (block f j as) := by
  induction as with
  | nil => exact hf
  | cons a as ih => exact primitiveSub (primitiveShift ih j) (primitiveShift ih a)

private theorem blockCorrect {d : Nat} {f : Nat → Int} (hd : 0 < d)
    (hf : Primitive d f) (hf0 : f 0 = 1) (j : Nat) (as : List Nat) :
    (∃ x, block f j as x ≠ 0) ↔ ∀ a ∈ as, j % d ≠ a % d := by
  induction as with
  | nil => simp only [block,List.not_mem_nil,false_implies,implies_true,iff_true]
           exact ⟨0, by omega⟩
  | cons a as ih =>
    have hg := blockPrimitive hf j as
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨x,hx⟩
      simp only [block] at hx
      constructor
      · intro he
        rw [eqMod hg.1 (x+j), eqMod hg.1 (x+a), Nat.add_mod x j d, Nat.add_mod x a d,he] at hx
        omega
      apply ih.mp
      by_cases h : block f j as (x+j) = 0
      · exact ⟨x+a,by omega⟩
      exact ⟨x+j,h⟩
    rintro ⟨ha,hs⟩
    have hh := ih.mpr hs
    apply Classical.byContradiction
    intro hn
    have he (x : Nat) : block f j as (x+j) = block f j as (x+a) := by
      by_cases h : block f j (a::as) x = 0
      · simp only [block] at h
        omega
      exact (hn ⟨x,h⟩).elim
    apply ha
    rcases Nat.le_total j a with h | h
    · exact eqShifts hd hg hh h he
    exact (eqShifts hd hg hh h (fun x => (he x).symm)).symm

/- A sum of k moving profiles vanishes identically if it vanishes on the
first k slices. The velocities only need to act by commuting maps. -/
private structure Frame where
  X : Type
  move : X → X → X
  commute : ∀ a b x, move a (move b x) = move b (move a x)

private abbrev line : Frame :=
  ⟨Nat, fun v x => x+v, fun _ _ _ => by omega⟩

private abbrev pair (S T : Frame) : Frame :=
  ⟨S.X × T.X, fun v x => (S.move v.1 x.1,T.move v.2 x.2),
    fun _ _ _ => Prod.ext (S.commute _ _ _) (T.commute _ _ _)⟩

private def Travels (S : Frame) (v : S.X) (g : Nat → S.X → Int) : Prop :=
  ∀ j x, g (j+1) x = g j (S.move v x)

private inductive SumOf (S : Frame) : List S.X → (Nat → S.X → Int) → Prop
  | nil : SumOf S [] (fun _ _ => 0)
  | cons {v vs g h} : Travels S v g → SumOf S vs h →
      SumOf S (v::vs) (fun j x => g j x + h j x)

private theorem sumZero (S : Frame) (vs : List S.X) : SumOf S vs (fun _ _ => 0) := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih =>
    have h : Travels S v (fun _ _ => 0) := fun _ _ => rfl
    simpa using SumOf.cons h ih

private theorem sumSub {S : Frame} {vs : List S.X} {f g}
    (hf : SumOf S vs f) (hg : SumOf S vs g) :
    SumOf S vs (fun j x => f j x - g j x) := by
  induction hf generalizing g with
  | nil => cases hg; simpa using (SumOf.nil (S := S))
  | @cons v vs a b ha hb ih =>
    cases hg with
    | @cons _ _ c d hc hd =>
      have h : Travels S v (fun j x => a j x - c j x) := by
        intro j x
        dsimp
        rw [ha j x,hc j x]
      have he : (fun j x => a j x + b j x - (c j x + d j x)) =
          (fun j x => a j x - c j x + (b j x - d j x)) := by
        funext j x
        omega
      rw [he]
      exact .cons h (ih hd)

private theorem sumAppend {S : Frame} {vs ws : List S.X} {f g}
    (hf : SumOf S vs f) (hg : SumOf S ws g) :
    SumOf S (vs ++ ws) (fun j x => f j x + g j x) := by
  induction hf with
  | nil => simpa using hg
  | cons ha _ ih => simpa [Int.add_assoc] using SumOf.cons ha ih

private theorem sumDelay {S : Frame} {vs : List S.X} {f} (hf : SumOf S vs f) :
    SumOf S vs (fun j x => f (j+1) x) := by
  induction hf with
  | nil => exact .nil
  | @cons v vs a b ha hb ih =>
    have h : Travels S v (fun j x => a (j+1) x) := fun j x => ha (j+1) x
    exact .cons h ih

private theorem sumMove {S : Frame} {vs : List S.X} {f} (hf : SumOf S vs f)
    (u : S.X) : SumOf S vs (fun j x => f j (S.move u x)) := by
  induction hf with
  | nil => exact .nil
  | @cons v vs a b ha hb ih =>
    have h : Travels S v (fun j x => a j (S.move u x)) := by
      intro j x
      dsimp
      rw [ha j, S.commute]
    exact .cons h ih

private theorem initialWindow {S : Frame} {vs : List S.X} {f} (hf : SumOf S vs f)
    (hz : ∀ j, j < vs.length → ∀ x, f j x = 0) : ∀ j x, f j x = 0 := by
  induction vs generalizing f with
  | nil => cases hf; exact fun _ _ => rfl
  | cons v vs ih =>
    cases hf with
    | @cons _ _ a b ha hb =>
      simp only [List.length_cons] at hz
      have hd := sumSub (sumDelay hb) (sumMove hb v)
      have hd0 : ∀ j, j < vs.length → ∀ x, b (j+1) x - b j (S.move v x) = 0 := by
        intro j hj x
        have h1 := hz (j+1) (by omega) x
        have h2 := hz j (by omega) (S.move v x)
        rw [ha j x] at h1
        omega
      have he := ih hd hd0
      intro j
      induction j with
      | zero => exact hz 0 (by omega)
      | succ j hs =>
        intro x
        have h := he j x
        have h' := hs (S.move v x)
        dsimp at *
        rw [ha j x]
        omega

/- Multiplying two systems requires one velocity pair for each pair of
velocities. Each system has its own independent test coordinate. -/
private theorem multiplyOne {S T : Frame} {ws : List T.X} {v : S.X} {f g}
    (hf : Travels S v f) (hg : SumOf T ws g) :
    SumOf (pair S T) (ws.map fun w => (v,w))
      (fun j x => f j x.1 * g j x.2) := by
  induction hg with
  | nil => simpa using (SumOf.nil (S := pair S T))
  | @cons w ws a b ha hb ih =>
    have h : Travels (pair S T) (v,w) (fun j x => f j x.1 * a j x.2) := by
      intro j x
      dsimp
      rw [hf j,ha j]
    simpa [Int.mul_add] using SumOf.cons h ih

private theorem multiplyAll {S T : Frame} {vs : List S.X} {ws : List T.X} {f g}
    (hf : SumOf S vs f) (hg : SumOf T ws g) :
    ∃ qs, qs.length = vs.length * ws.length ∧
      SumOf (pair S T) qs (fun j x => f j x.1 * g j x.2) := by
  induction hf with
  | nil => exact ⟨[], by simp, by simpa using (SumOf.nil (S := pair S T))⟩
  | @cons v vs a b ha hb ih =>
    obtain ⟨qs,hq,hs⟩ := ih
    refine ⟨(ws.map fun w => (v,w)) ++ qs, ?_, ?_⟩
    · simp [Nat.succ_mul, hq, Nat.add_comm]
    simpa [Int.add_mul] using sumAppend (multiplyOne ha hg) hs

private def speeds (B : Nat) : Nat → List Nat
  | 0 => [0]
  | m+1 => 0 :: (speeds B m).map (fun v => v+B)

private theorem numSpeeds (B m : Nat) : (speeds B m).length = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [speeds, ih]

private theorem extraSpeed (B m : Nat) :
    speeds B (m+1) = speeds B m ++ [B*(m+1)] := by
  induction m with
  | zero => simp [speeds]
  | succ m ih =>
    rw [speeds, ih, List.map_append]
    simp only [List.map_cons, List.map_nil, ← Nat.mul_succ]
    rw [← ih]
    rfl

private theorem sumRamp {vs : List line.X} {f : Nat → line.X → Int}
    (hf : SumOf line vs f) (A B : Nat) :
    SumOf line (vs.map fun v => v+B) (fun j x => f j (x+(A+B*j))) := by
  induction hf with
  | nil => exact .nil
  | @cons v vs a b ha hb ih =>
    have h : Travels line (v+B) (fun j x => a j (x+(A+B*j))) := by
      intro j x
      dsimp
      rw [ha j]
      simp only [Nat.mul_succ]
      congr 1
      ac_rfl
    exact .cons h ih

private theorem blockExpansion (f : Nat → Int) (A B : Nat) (as : List Nat) :
    SumOf line (speeds B as.length) (fun j x => block f (A+B*j) as x) := by
  induction as with
  | nil =>
    have h : Travels line 0 (fun _ x => f x) := fun _ _ => rfl
    simpa [speeds, block] using SumOf.cons h (SumOf.nil (S := line))
  | cons a as ih =>
    let g (j x : Nat) := block f (A+B*j) as x
    have hu : SumOf line (speeds B (as.length+1))
        (fun j x => g j (x+(A+B*j))) := by
      have ht : Travels line 0 (fun _ _ => 0) := fun _ _ => rfl
      simpa only [speeds,Int.zero_add] using SumOf.cons ht (sumRamp ih A B)
    have hv : SumOf line (speeds B (as.length+1)) (fun j x => g j (x+a)) := by
      rw [extraSpeed]
      simpa only [Int.add_zero] using
        sumAppend (sumMove ih a) (sumZero line [B*(as.length+1)])
    exact sumSub hu hv

/-- Each entry (d, as, A, B) tests A + B*j modulo d against as. -/
def AffineSuccess (xs : List (Nat × List Nat × Nat × Nat)) (j : Nat) : Prop :=
  ∀ b ∈ xs, ∀ a ∈ b.2.1, (b.2.2.1 + b.2.2.2 * j) % b.1 ≠ a % b.1

private theorem represents (xs : List (Nat × List Nat × Nat × Nat))
    (hd : ∀ b ∈ xs, 0 < b.1) :
    ∃ (S : Frame) (vs : List S.X) (F : Nat → S.X → Int),
      vs.length = (xs.map (fun b => b.2.1.length + 1)).prod ∧ SumOf S vs F ∧
      ∀ j, (∃ x, F j x ≠ 0) ↔ AffineSuccess xs j := by
  induction xs with
  | nil =>
    have h : Travels line 0 (fun _ _ => 1) := fun _ _ => rfl
    refine ⟨line, [0], fun _ _ => 1, rfl, ?_, ?_⟩
    · simpa using SumOf.cons h (SumOf.nil (S := line))
    · intro j
      constructor
      · simp [AffineSuccess]
      · exact fun _ => ⟨0,by simp⟩
  | cons b xs ih =>
    obtain ⟨d,as,A,B⟩ := b
    have hpos : 0 < d := hd (d,as,A,B) (by simp)
    obtain ⟨u,hu,hu0⟩ := primitiveExists d hpos
    obtain ⟨S,vs,F,hlen,hs,hh⟩ := ih (fun c hc => hd c (by simp [hc]))
    obtain ⟨qs,hq,hq'⟩ := multiplyAll (blockExpansion u A B as) hs
    refine ⟨pair line S,qs,_,?_,hq',?_⟩
    · rw [hq,hlen,numSpeeds]
      rfl
    intro j
    simp only [AffineSuccess,List.forall_mem_cons]
    constructor
    · rintro ⟨⟨x,y⟩,h⟩
      have hx : block u (A+B*j) as x ≠ 0 := by
        intro e
        simp [e] at h
      have hy : F j y ≠ 0 := by
        intro e
        simp [e] at h
      exact ⟨(blockCorrect hpos hu hu0 _ _).mp ⟨x,hx⟩, (hh j).mp ⟨y,hy⟩⟩
    rintro ⟨hleft,hright⟩
    obtain ⟨x,hx⟩ := (blockCorrect hpos hu hu0 (A+B*j) as).mpr hleft
    obtain ⟨y,hy⟩ := (hh j).mpr hright
    exact ⟨(x,y),Int.mul_ne_zero hx hy⟩

/-- A common success of arbitrary affine residue tests has a witness in
the first product of (one plus the number of forbidden residues) indices.
Offsets and slopes may differ by block. Duplicate residues are harmless. -/
theorem affine (xs : List (Nat × List Nat × Nat × Nat))
    (hd : ∀ b ∈ xs, 0 < b.1) (h : ∃ j, AffineSuccess xs j) :
    ∃ j, j < (xs.map (fun b => b.2.1.length + 1)).prod ∧ AffineSuccess xs j := by
  obtain ⟨S,vs,F,hlen,hs,hh⟩ := represents xs hd
  rw [← hlen]
  apply Classical.byContradiction
  intro hn
  have hz : ∀ j, j < vs.length → ∀ x, F j x = 0 := by
    intro j hj x
    exact Classical.byContradiction fun hne => hn ⟨j,hj,(hh j).mp ⟨x,hne⟩⟩
  obtain ⟨j,hj⟩ := h
  obtain ⟨x,hx⟩ := (hh j).mpr hj
  exact hx (initialWindow hs hz j x)

/-- Specialization to one common arithmetic progression. -/
theorem progression (xs : List (Nat × List Nat)) (A B : Nat)
    (hd : ∀ b ∈ xs, 0 < b.1) (h : ∃ j, Success xs (A + B*j)) :
    ∃ j, j < (xs.map (fun b => b.2.length + 1)).prod ∧ Success xs (A + B*j) := by
  let ys := xs.map fun b => (b.1,b.2,A,B)
  have he (j : Nat) : AffineSuccess ys j ↔ Success xs (A+B*j) := by
    constructor
    · intro hg c hc a ha
      exact hg (c.1,c.2,A,B) (List.mem_map.mpr ⟨c,hc,rfl⟩) a ha
    intro hg b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact hg c hc
  have hp : ∀ b ∈ ys, 0 < b.1 := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact hd c hc
  obtain ⟨j,hj⟩ := h
  obtain ⟨k,hk,hk'⟩ := affine ys hp ⟨j,(he j).mpr hj⟩
  exact ⟨k,by simpa [ys,Function.comp_def] using hk,(he k).mp hk'⟩

/-- Grouped residue classes, with the window starting at zero. -/
theorem first (xs : List (Nat × List Nat)) (hd : ∀ b ∈ xs, 0 < b.1)
    (h : ∃ j, Success xs j) :
    ∃ j, j < (xs.map (fun b => b.2.length + 1)).prod ∧ Success xs j := by
  simpa using progression xs 0 1 hd (by simpa using h)

end Window
end
section
-- Prefix.lean
open Model

namespace FiniteTests

/-- Products of positive parts whose sum is at most m, with at most fuel parts.
A slack budget is the same as filling it by ones for the maximum product. -/
def products : Nat → Nat → List Nat
  | 0, _ => [1]
  | t+1, m => 1 :: (List.range m).flatMap fun i =>
    (products t (m-(i+1))).map fun p => (i+1)*p

theorem products_spec (t m p : Nat) :
    p ∈ products t m ↔ ∃ l : List Nat, (∀ a ∈ l, 0 < a) ∧ l.length ≤ t ∧
      l.sum ≤ m ∧ l.prod = p := by
  induction t generalizing m p with
  | zero =>
    simp [products]
    constructor
    · rintro rfl; exact ⟨[],by simp⟩
    · rintro ⟨l,_,rfl,_,rfl⟩; rfl
  | succ t ih =>
    rw [products, List.mem_cons]
    constructor
    · rintro (rfl|hp)
      · exact ⟨[], by simp⟩
      obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      obtain ⟨l,hl,h1,h2,rfl⟩ := (ih _ _).mp hq
      rw [List.mem_range] at hi
      refine ⟨(i+1) :: l, by simp; exact hl, by simp [h1], ?_, by simp⟩
      rw [List.sum_cons]; omega
    · rintro ⟨l,hl,h1,h2,rfl⟩
      cases l with
      | nil => exact .inl rfl
      | cons a l =>
        have ha := hl a (by simp)
        simp only [List.length_cons, List.sum_cons] at h1 h2
        cases a with
        | zero => omega
        | succ i =>
          right
          apply List.mem_flatMap.mpr
          refine ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨l.prod,?_,rfl⟩⟩
          exact (ih _ _).mpr ⟨l,fun b hb => hl b (by simp [hb]),by omega,by omega,rfl⟩

def P (m : Nat) := (products m m).max (by cases m <;> simp [products])

theorem P_spec (m : Nat) :
    (∃ l : List Nat, (∀ a ∈ l, 0 < a) ∧ l.sum = m ∧ l.prod = P m) ∧
    ∀ l : List Nat, (∀ a ∈ l, 0 < a) → l.sum ≤ m → l.prod ≤ P m := by
  constructor
  · obtain ⟨l,hl,_,hs,hp⟩ := (products_spec m m (P m)).mp (List.max_mem _)
    have ones (n : Nat) : (List.replicate n 1).sum = n ∧ (List.replicate n 1).prod = 1 := by
      induction n with
      | zero => simp
      | succ n ih => simp [List.replicate_succ,ih.1,ih.2,Nat.add_comm]
    refine ⟨l ++ List.replicate (m-l.sum) 1, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with h|h
      · exact hl a h
      · have := (List.mem_replicate.mp h).2; omega
    · rw [List.sum_append, (ones _).1]; omega
    · rw [List.prod_append, (ones _).2, Nat.mul_one, hp]
  · intro l hl hs
    have len : l.length ≤ l.sum := by
      clear hs
      induction l with
      | nil => simp
      | cons a l ih =>
        have := hl a (by simp)
        have := ih (fun b hb => hl b (by simp [hb]))
        rw [List.length_cons,List.sum_cons]; omega
    exact List.le_max_of_mem ((products_spec _ _ _).mpr ⟨l,hl,by omega,hs,rfl⟩)

theorem window_word (A B : Nat) {m : Nat} {p : Nat → Nat} {w : List Nat}
    (h : ∃ j, Emb m p w.sum (blocks (A+B*j) w)) :
    ∃ j, j < P m ∧ Emb m p w.sum (blocks (A+B*j) w) := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨xs,hd,hc,_,hv,hr⟩ := Assign.assignment @Single.single hj
  obtain ⟨i,hi,hgood⟩ := Window.progression xs A B hd ⟨j,hv⟩
  refine ⟨i,Nat.lt_of_lt_of_le hi ((P_spec m).2 _ ?_ hc),hr _ hgood⟩
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact Nat.succ_pos _

theorem progression {n m : Nat} {p σ : Nat → Nat} (A B : Nat)
    (hp : Boundary.Permutes n p) (h3 : Boundary.Avoids312 n p)
    (h2 : ¬ Boundary.HeightAtLeastThree n p) :
    (∀ j, ¬ Emb m σ n (power p (A+B*j))) ↔
    (∀ j, j < P m → ¬ Emb m σ n (power p (A+B*j))) := by
  constructor
  · exact fun h j _ => h j
  intro h j hj
  obtain ⟨w,rfl,_,hw⟩ := Decompose.representation hp h3 h2
  obtain ⟨i,hi,hit⟩ := window_word A B (w := w) (m := m) (p := σ)
    ⟨j,(same (hw _)).mp hj⟩
  exact h i hi ((same (hw _)).mpr hit)

end FiniteTests
end
section
-- Gap.lean
open Model

namespace Delay

def Bound (m t : Nat) : Prop :=
  ∀ (n : Nat) (q p : Nat → Nat), Boundary.Permutes m q →
    Boundary.Permutes n p → Boundary.Avoids312 n p → ¬ Boundary.HeightAtLeastThree n p →
    (∃ e, 0 < e ∧ Emb m q n (power p e)) → ∃ e, 0 < e ∧ e ≤ t ∧ Emb m q n (power p e)

theorem bound_exists (m : Nat) : Bound m (FiniteTests.P m) := by
  intro n q p _ hp h3 h2 h
  obtain ⟨e,he,h⟩ := h
  apply Classical.byContradiction
  intro hn
  have hv := (FiniteTests.progression (m:=m) (σ:=q) 1 1 hp h3 h2).mpr
    (fun j hj H => hn ⟨_,by omega,by omega,H⟩)
  apply hv (e-1)
  rwa [show 1+1*(e-1) = e by omega]

theorem minimum (m : Nat) : ∃ t, Bound m t ∧ ∀ s, Bound m s → t ≤ s := by
  suffices ∀ u, Bound m u → ∃ t, Bound m t ∧ ∀ s, Bound m s → t ≤ s from
    this _ (bound_exists m)
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu
    by_cases hex : ∃ s, s < u ∧ Bound m s
    · obtain ⟨s,h,hb⟩ := hex
      exact ih s h hb
    · exact ⟨u,hu,fun s h => Nat.le_of_not_gt (fun hlt => hex ⟨s,hlt,h⟩)⟩

noncomputable def H (m : Nat) := Classical.choose (minimum m)
theorem H_spec (m : Nat) : Bound m (H m) ∧ ∀ s, Bound m s → H m ≤ s :=
  Classical.choose_spec (minimum m)

theorem upper (m : Nat) : H m ≤ FiniteTests.P m := (H_spec m).2 _ (bound_exists m)

theorem lower (l : List Nat) (hl : ∀ d ∈ l, 2 ≤ d)
    (r : Nat) (hr : r+2 ≤ Landau.order l) :
    (r+1)*Landau.order l-1 ≤ H (l.sum+2*r) := by
  let L := Landau.order l
  let v := l ++ List.replicate r 2
  let w := l ++ extra L r
  have hw : ∀ d ∈ w, 0 < d := by
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · have := hl d h; omega
    exact extra_pos (L:=L) (by unfold L;omega) r d h
  obtain ⟨hp,h3,h2,he⟩ := Decompose.converse hw
  have eq : v.sum = l.sum+2*r := by
    simp [v,List.sum_replicate_nat,Nat.mul_comm]
  obtain ⟨hh,early⟩ := delay hl (Landau.order_spec l) hr
  have pos : 0 < (r+1)*L-1 := by unfold L;rw [Nat.succ_mul];omega
  rw [← eq]
  have H0 := (H_spec v.sum).1 w.sum (Forced.pat v) (blocks 1 w) (perm (shapes hl r)) hp h3 h2
  obtain ⟨e,_,he',hit'⟩ := H0 ⟨_,pos,(FiniteTests.same (fun i _ => he _ i)).mpr hh⟩
  exact Nat.le_trans (early e ((FiniteTests.same (fun i _ => he e i)).mp hit')) he'

theorem arbitrarily_large_ratio (C n₀ : Nat) : ∃ m ≥ n₀, C * Landau.g m < H m :=
  Landau.unbounded_ratio lower C n₀

end Delay
end
section
-- Rigid.lean
/-! A prefix of descents fixes a full suffix, even if that suffix
contains singleton components or several adjacent identity blocks. -/
namespace Rigid
open Model
open Boundary (Permutes)

def lead (p : Nat → Nat) : Nat → Nat → Nat
  | 0 => p
  | r+1 => join 2 (Forced.peak 2) (lead p r)

private theorem sum_perm {m n} {p q} (hp : Permutes m p) (hq : Permutes n q) :
    Permutes (m+n) (join m p q) := by
  obtain ⟨b,i,s⟩ := hp
  obtain ⟨c,j,t⟩ := hq
  refine ⟨?_,?_,?_⟩
  · intro x hx
    unfold join
    split
    · next h => have := b x h; omega
    · next => have := c (x-m) (by omega); omega
  · intro x y hx hy he
    unfold join at he
    split at he <;> split at he
    · exact i x y (by omega) (by omega) he
    · have := b x (by omega); omega
    · have := b y (by omega); omega
    · have := j (x-m) (y-m) (by omega) (by omega) (by omega)
      omega
  · intro x hx
    by_cases h : x < m
    · obtain ⟨a,ha,eq⟩ := s x h
      exact ⟨a,by omega,by simp [join,ha,eq]⟩
    · obtain ⟨a,ha,eq⟩ := t (x-m) (by omega)
      refine ⟨m+a,by omega,?_⟩
      simp [join,eq,show ¬m+a<m by omega]; omega

theorem valid {w : List Nat} (hw : ∀ d ∈ w, 0 < d) (u r : Nat) :
    Permutes (2*r+w.sum) (lead (blocks u w) r) := by
  induction r with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,lead]
    induction w with
    | nil => simp [Permutes,blocks]
    | cons d w ih =>
      rw [List.sum_cons,blocks]
      refine sum_perm ?_ (ih (fun a ha => hw a (by simp [ha])))
      have hd := hw d List.mem_cons_self
      refine ⟨fun i _ => Nat.mod_lt _ hd,?_,?_⟩
      · intro i j hi hj eq
        rw [Single.formula hi,Single.formula hj] at eq
        split at eq <;> split at eq <;> omega
      · intro x hx
        have hm := Nat.mod_lt u hd
        by_cases h : u%d ≤ x
        · refine ⟨x-u%d,by omega,?_⟩
          rw [Single.formula (by omega : x-u%d < d)]
          split <;> omega
        · refine ⟨x+d-u%d,by omega,?_⟩
          rw [Single.formula (by omega : x+d-u%d < d)]
          split <;> omega
  | succ r ih =>
    rw [lead,show 2*(r+1)+w.sum = 2+(2*r+w.sum) by omega]
    refine sum_perm ?_ ih
    refine ⟨?_,?_,?_⟩
    · intro i hi; unfold Forced.peak; split <;> omega
    · intro i j hi hj he;unfold Forced.peak at he;split at he <;> split at he <;> omega
    · intro i hi; refine ⟨1-i,by omega,?_⟩;unfold Forced.peak; split <;> omega

private theorem compare_rot {d u e : Nat} (hd : 0 < d)
    (h : ∀ j, j < d → (rot d u 0 < rot d u j ↔ rot d e 0 < rot d e j)) :
    u%d = e%d := by
  have hu := Nat.mod_lt u hd
  have he := Nat.mod_lt e hd
  have step (j : Nat) (hj : j < d) (hj' : 0 < j) : j < d-u%d ↔ j < d-e%d := by
    have := h j hj
    rw [Single.formula hd,Single.formula hj,Single.formula hd,Single.formula hj] at this
    split at this <;> split at this <;> split at this <;> split at this <;> omega
  rcases Nat.lt_trichotomy (u%d) (e%d) with lt | eq | gt
  · have := step (d-e%d) (by omega) (by omega);omega
  · exact eq
  · have := step (d-u%d) (by omega) (by omega);omega

private theorem size {m n p q} (h : Emb m p n q) : m ≤ n := by
  obtain ⟨f,b,i,_⟩ := h
  by_cases h0 : m = 0
  · omega
  have := Single.space i (i:=0) (j:=m-1) (by omega) (by omega)
  have := b (m-1) (by omega)
  omega

theorem full {w : List Nat} (hw : ∀ d ∈ w, 0 < d) (u e : Nat) :
    Emb w.sum (blocks u w) w.sum (blocks e w) ↔
      ∀ d ∈ w, e%d = u%d := by
  constructor
  · rintro ⟨f,b,i,o⟩
    have eq (x : Nat) (hx : x < w.sum) : f x = x := by
      have := Single.space i (i:=0) (j:=x) (by omega) hx
      have := Single.space i (i:=x) (j:=w.sum-1) (by omega) (by omega)
      have := b (w.sum-1) (by omega)
      omega
    have cmp (x y : Nat) (hx : x < w.sum) (hy : y < w.sum) :
        blocks u w x < blocks u w y ↔ blocks e w x < blocks e w y := by
      simpa [eq x hx,eq y hy] using o x y hx hy
    clear eq b i o f
    induction w with
    | nil => simp
    | cons d w ih =>
      have hd := hw d List.mem_cons_self
      rw [List.sum_cons] at cmp
      rw [List.forall_mem_cons]
      constructor
      · apply compare_rot hd
        intro j hj
        simpa [blocks,join,hd,hj] using (cmp 0 j (by omega) (by omega)).symm
      · apply ih (fun a ha => hw a (by simp [ha]))
        intro x y hx hy
        simpa [blocks,join,show ¬d+x<d by omega,show ¬d+y<d by omega] using cmp (d+x) (d+y) (by omega) (by omega)
  · intro h
    have same : blocks e w = blocks u w := by
      induction w with
      | nil => rfl
      | cons d w ih =>
        have hr : rot d e = rot d u := by
          funext j
          rw [rot,rot,Nat.add_mod j e,Nat.add_mod j u,h d List.mem_cons_self]
        rw [blocks,blocks,hr,ih (fun a ha => hw a (by simp [ha])) (fun a ha => h a (by simp [ha]))]
    rw [same]
    exact ⟨id,by simp,fun _ _ h _ => h,by simp⟩

theorem split {d n e p} {w : List Nat}
    (h : Emb (2+n) (join 2 (Forced.peak 2) p) (d+w.sum) (join d (rot d e) (blocks e w))) :
    Emb (2+n) (join 2 (Forced.peak 2) p) w.sum (blocks e w) ∨
      (¬ d ∣ e) ∧ Emb n p w.sum (blocks e w) := by
  obtain ⟨a,ha,hf,hg,hx⟩ := Assign.split_cross h
  by_cases hz : a = 0
  · subst a;left;simpa using hg
  have he : a = 2 := by
    by_cases low : a < 2
    · have := hx 0 1 (by omega) (by omega) (by omega)
      simp [join,Forced.peak] at this
    by_cases high : 2 < a
    · obtain ⟨f,b,i,o⟩ := hf
      have h10 := (o 1 0 (by omega) (by omega)).mp (by simp [join,Forced.peak])
      have h02 := (o 0 2 (by omega) high).mp (by simp [join,Forced.peak];omega)
      have := i 0 1 (by omega) (by omega)
      have := i 1 2 (by omega) high
      have := b 2 high
      rw [Single.formula (b 1 (by omega)),Single.formula (b 0 (by omega))] at h10
      rw [Single.formula (b 0 (by omega)),Single.formula (b 2 high)] at h02
      split at h10 <;> split at h10 <;> split at h02 <;> split at h02 <;> omega
    omega
  subst a
  right
  constructor
  · rintro dv
    obtain ⟨f,b,i,o⟩ := hf
    have h10 := (o 1 0 (by decide) (by decide)).mp (by simp [join,Forced.peak])
    have := i 0 1 (by decide) (by decide)
    rw [rot,rot,← Nat.add_mod_mod,← Nat.add_mod_mod (f 0),Nat.mod_eq_zero_of_dvd dv] at h10
    simp [Nat.mod_eq_of_lt (b 0 (by decide)),Nat.mod_eq_of_lt (b 1 (by decide))] at h10
    omega
  · rw [Nat.add_sub_cancel_left] at hg
    obtain ⟨f,b,i,o⟩ := hg
    refine ⟨f,b,i,fun x y hx hy => ?_⟩
    simpa [join,show ¬2+x<2 by omega,show ¬2+y<2 by omega] using o x y hx hy

private theorem too_short {r n e p} {v w : List Nat} (hn : w.sum = n) (h : v.length < r)
    (occ : Emb (2*r+n) (lead p r) (v++w).sum (blocks e (v++w))) : False := by
  induction v generalizing r with
  | nil => have := size occ; simp only [List.nil_append] at this; omega
  | cons d v ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [List.cons_append,List.sum_cons,blocks,lead,
        show 2*(r+1)+n = 2+(2*r+n) by omega] at occ
      rw [List.length_cons] at h
      rcases split occ with skip | ⟨_,useD⟩
      · exact ih (r:=r+1) (by omega) (by
          rw [lead, show 2*(r+1)+n = 2+(2*r+n) by omega]; exact skip)
      · exact ih (by omega) useD

private theorem paste {d n e p} {w : List Nat} (hd : 0 < d) (dv : ¬d ∣ e)
    (occ : Emb n p w.sum (blocks e w)) :
    Emb (2+n) (join 2 (Forced.peak 2) p) (d+w.sum) (join d (rot d e) (blocks e w)) := by
  apply Assign.assemble (k:=2)
  · intro i j hi hj _
    simp [join,hi,Nat.not_lt.mpr hj,Forced.peak]
    split <;> omega
  · obtain ⟨f,b,i,o⟩ := (Forced.char (k:=2) (d:=d) (e:=e) (by decide)).mpr
      ⟨by rw [Nat.dvd_iff_mod_eq_zero] at dv;omega,hd⟩
    refine ⟨f,b,i,fun x y hx hy => ?_⟩
    simpa [join,hx,hy] using o x y hx hy
  · rw [Nat.add_sub_cancel_left]
    obtain ⟨f,b,i,o⟩ := occ
    refine ⟨f,b,i,fun x y hx hy => ?_⟩
    simpa [join,show ¬2+x<2 by omega,show ¬2+y<2 by omega] using o x y hx hy

theorem force {v w : List Nat} (hv : ∀ d ∈ v, 0 < d) (hw : ∀ d ∈ w, 0 < d) (u e : Nat) :
    Emb (2*v.length+w.sum) (lead (blocks u w) v.length) (v++w).sum (blocks e (v++w)) ↔
      (∀ d ∈ v, ¬ d ∣ e) ∧ ∀ d ∈ w, e%d = u%d := by
  induction v with
  | nil => simpa [lead] using full hw u e
  | cons d v ih =>
    have H := ih (fun a ha => hv a (by simp [ha]))
    rw [List.cons_append,List.sum_cons,blocks,List.length_cons,lead,
        show 2*(v.length+1)+w.sum = 2+(2*v.length+w.sum) by omega,
        List.forall_mem_cons]
    constructor
    · intro h
      rcases split h with hs|⟨hd,sub⟩
      · apply False.elim
        apply too_short (w:=w) (v:=v) (p:=blocks u w) (e:=e) (r:=v.length+1) rfl (by omega)
        rw [lead,show 2*(v.length+1)+w.sum = 2+(2*v.length+w.sum) by omega]
        exact hs
      · obtain ⟨a,b⟩ := H.mp sub
        exact ⟨⟨hd,a⟩,b⟩
    · rintro ⟨⟨hd,a⟩,b⟩
      exact paste (hv d List.mem_cons_self) hd (H.mpr ⟨a,b⟩)

end Rigid
end
section
-- Transfer.lean
/-! Transfer runs of integers covered by divisibility tests to first
occurrences. The moduli need not be prime or pairwise coprime. -/
namespace Transfer
open Model Landau

def Clear (ds : List Nat) (x : Nat) : Prop := ∀ d ∈ ds, ¬ d ∣ x

def Run (ds : List Nat) (b y : Nat) : Prop :=
  Clear ds (b+y) ∧ ∀ j, j < y → ¬ Clear ds (b+j)

/-- A concrete occurrence at e, the first at or after A. -/
def First (m A e : Nat) : Prop :=
  ∃ (n : Nat) (q p : Nat → Nat), Boundary.Permutes m q ∧
    Boundary.Permutes n p ∧ Boundary.Avoids312 n p ∧ ¬ Boundary.HeightAtLeastThree n p ∧
    A ≤ e ∧ Emb m q n (power p e) ∧
    ∀ f, A ≤ f → f < e → ¬ Emb m q n (power p f)

theorem lower {m e} (h : First m 1 e) : e ≤ Delay.H m := by
  obtain ⟨n,q,p,hq,hp,h3,h2,he,hit,early⟩ := h
  obtain ⟨f,hf,hb,hoc⟩ := (Delay.H_spec m).1 n q p hq hp h3 h2 ⟨e,he,hit⟩
  exact Nat.le_trans (Nat.le_of_not_gt fun lt => early f hf lt hoc) hb

private theorem congruent {w : List Nat} {e u : Nat} :
    (∀ d ∈ w, e%d = u%d) ↔ e % order w = u % order w := by
  constructor
  · intro h
    have a : order w ∣ e-u := (order_spec w _).mpr
      (fun d hd => Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (h d hd)))
    have b : order w ∣ u-e := (order_spec w _).mpr
      (fun d hd => Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (h d hd).symm))
    obtain ⟨r,hr⟩ := a
    obtain ⟨s,hs⟩ := b
    apply Nat.mod_eq_mod_iff.mpr
    exact ⟨s,r,by rw [Nat.mul_comm s,Nat.mul_comm r];omega⟩
  · intro h d hd
    have dvd := (order_spec w _).mp (Nat.dvd_refl _) d hd
    rw [← Nat.mod_mod_of_dvd e dvd,h,Nat.mod_mod_of_dvd _ dvd]

private theorem later {f u L : Nat} (hf : u < f+L) (h : f%L = u%L) :
    ∃ j, f = u+L*j := by
  have hu : u ≤ f := by
    apply Nat.le_of_not_gt
    intro lt
    have := Nat.le_of_dvd (by omega : 0 < u-f)
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm))
    omega
  obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)
  exact ⟨j,by omega⟩

theorem embed_run {ds w : List Nat} {Q R z b y A : Nat}
    (hd : ∀ d ∈ ds, 1 < d) (hw : ∀ d ∈ w, 0 < d) (hQ : 0 < Q)
    (hL : order w = Q*R) (lo : A ≤ Q*z) (hi : Q*z < A+order w)
    (run : Run ds b y) (matchTests : ∀ j, Clear ds (z+R*j) ↔ Clear ds (b+j)) :
    First (w.sum+2*ds.length) A (Q*z+order w*y) := by
  let v := ds.map (Q*·)
  have hv : ∀ d ∈ v, 0 < d := by
    intro d h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact Nat.mul_pos hQ (Nat.lt_trans (by decide : 0 < 1) (hd a ha))
  have hpos : ∀ d ∈ v++w, 0 < d := by
    intro d h
    rcases List.mem_append.mp h with h|h
    · exact hv d h
    · exact hw d h
  obtain ⟨hp,h3,h2,pow⟩ := Decompose.converse hpos
  let q := Rigid.lead (blocks (Q*z) w) v.length
  have key (e : Nat) :
      Emb (2*v.length+w.sum) q (v++w).sum (power (blocks 1 (v++w)) e) ↔
        (∀ d ∈ ds, ¬ Q*d ∣ e) ∧ e % order w = Q*z % order w := by
    rw [FiniteTests.same (fun i _ => pow e i)]
    unfold q
    rw [Rigid.force hv hw, congruent,show v = ds.map (Q*·) by rfl,List.forall_mem_map]
  have block (j : Nat) :
      (∀ d ∈ ds, ¬ Q*d ∣ Q*z+order w*j) ↔ Clear ds (b+j) := by
    rw [← matchTests j, hL,Nat.mul_assoc,← Nat.left_distrib]
    constructor
    · exact fun h d hd dd => h d hd (Nat.mul_dvd_mul_left Q dd)
    · exact fun h d hd dd => h d hd (Nat.dvd_of_mul_dvd_mul_left hQ dd)
  have he : w.sum + 2*ds.length = 2*v.length + w.sum := by simp [v,Nat.add_comm]
  rw [he]
  refine ⟨(v++w).sum,q,blocks 1 (v++w),Rigid.valid hw _ _,hp,h3,h2,by omega,?_,?_⟩
  · exact (key _).mpr ⟨(block _).mpr run.1,Nat.add_mul_mod_self_left _ _ _⟩
  · intro f hf lt hit
    obtain ⟨test,eq⟩ := (key f).mp hit
    obtain ⟨j,rfl⟩ := later (by omega) eq
    have jl : j < y := Nat.lt_of_not_ge (fun h => by
      have := Nat.mul_le_mul_left (order w) h;omega)
    exact run.2 j jl ((block j).mp test)

private theorem phase {ds : List Nat} {P R : Nat}
    (hP : 0 < P) (hd : ∀ d ∈ ds, d ∣ P) (hc : ∀ d ∈ ds, Nat.Coprime d R)
    (b : Nat) :
    ∃ z, 0 < z ∧ z ≤ P ∧ ∀ j, Clear ds (z+R*j) ↔ Clear ds (b+j) := by
  let z := if R*b%P = 0 then P else R*b%P
  have less := Nat.mod_lt (R*b) hP
  refine ⟨z,by unfold z;split <;> omega,by unfold z;split <;> omega,?_⟩
  have eq : z % P = R*b%P := by
    unfold z
    split
    · next h => rw [Nat.mod_self,h]
    · exact Nat.mod_mod _ _
  intro j
  have iff (d : Nat) (mem : d ∈ ds) : d ∣ z+R*j ↔ d ∣ b+j := by
    have same : z%d = R*b%d := by
      rw [← Nat.mod_mod_of_dvd z (hd d mem),eq,Nat.mod_mod_of_dvd _ (hd d mem)]
    have fact : (z+R*j)%d = (R*(b+j))%d := by
      rw [Nat.left_distrib, Nat.add_mod z, same,← Nat.add_mod]
    rw [Nat.dvd_iff_mod_eq_zero,fact,← Nat.dvd_iff_mod_eq_zero]
    exact ⟨(hc d mem).dvd_of_dvd_mul_left,fun h => Nat.dvd_mul_left_of_dvd h _⟩
  exact ⟨fun h d m t => h d m ((iff d m).mpr t),fun h d m t => h d m ((iff d m).mp t)⟩

/-- The ordinary window. The available phase space has size R. -/
theorem ordinary {ds w : List Nat} {P Q R b y : Nat}
    (hd : ∀ d ∈ ds, 1 < d) (hw : ∀ d ∈ w, 0 < d) (hQ : 0 < Q)
    (hL : order w = Q*R) (hP : 0 < P) (hdv : ∀ d ∈ ds, d ∣ P) (hr : P ≤ R)
    (hc : ∀ d ∈ ds, Nat.Coprime d R) (run : Run ds b y) :
    ∃ z, 0 < z ∧ z ≤ P ∧ First (w.sum+2*ds.length) 1 (Q*z+order w*y) ∧
      order w*y < Delay.H (w.sum+2*ds.length) := by
  obtain ⟨z,hz,hb,matchTests⟩ := phase hP hdv hc b
  have pos := Nat.mul_pos hQ hz
  have hi := Nat.mul_le_mul_left Q (Nat.le_trans hb hr)
  have first := embed_run (z:=z) (A:=1) hd hw hQ hL pos (by omega) run matchTests
  exact ⟨z,hz,hb,first,by have := lower first;omega⟩

/-- For a translated unit-step progression there is no phase-space
restriction and no coprimality assumption at all. -/
theorem translated {ds : List Nat} {b y : Nat} (n : Nat)
    (hd : ∀ d ∈ ds, 1 < d) (hb : 0 < b) (run : Run ds b y) :
    ∃ A, 0 < A ∧ First (n+2*ds.length) A (A+g n*(y+1)-1) := by
  obtain ⟨w,hw,hs,hg⟩ := (g_partition n).1
  have hL := order_pos hw
  let L := order w
  let A := L*b-L+1
  have pos : L ≤ L*b := Nat.le_mul_of_pos_right L hb
  have low : A ≤ L*b := by unfold A L at *;omega
  have hi : L*b < A+order w := by unfold A L at *;omega
  have f := embed_run (R:=1) hd hw hL (Nat.mul_one _).symm low hi run
    (by intro j;rw [Nat.one_mul])
  rw [hs] at f
  refine ⟨A, Nat.succ_pos _,?_⟩
  rw [← hg,Nat.mul_succ,show A+(order w*y+order w)-1 = L*b+order w*y by
    unfold A L at *;omega]
  exact f

end Transfer
end
section
-- Limit.lean
/-!
A uniform comparison on every sufficiently long pattern length.
The exchange argument uses only two primes and elementary divisibility.
-/
namespace Limit

open Landau

private def common (B : Nat) := order (List.range' 1 B)

private theorem common_pos (B : Nat) : 0 < common B :=
  order_pos fun _ h => (List.mem_range'_1.mp h).1

private theorem divides_common {B d : Nat} (hd : 0 < d) (hb : d ≤ B) :
    d ∣ common B :=
  (order_spec (List.range' 1 B) (common B)).mp (Nat.dvd_refl _) d
    (List.mem_range'_1.mpr (by omega))

theorem remove {l : List Nat} {d : Nat} (hd : d ∈ l) :
    ∃ u : List Nat, l.sum = d + u.sum ∧ ∀ x, x ∈ l ↔ x = d ∨ x ∈ u := by
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hd
  refine ⟨a ++ b, ?_, ?_⟩
  · rw [List.sum_append, List.sum_cons, List.sum_append]
    omega
  intro x
  simp only [List.mem_append, List.mem_cons]
  exact or_left_comm

theorem coprime_two {x : Nat} (h : ¬ 2 ∣ x) : x.Coprime 2 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
  rw [Nat.dvd_iff_mod_eq_zero] at h
  rw [show x % 2 = 1 by omega]
  decide

theorem coprime_three {x : Nat} (h : ¬ 3 ∣ x) : x.Coprime 3 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
  rw [Nat.dvd_iff_mod_eq_zero] at h
  rcases (show x % 3 = 1 ∨ x % 3 = 2 by omega) with he | he <;> rw [he] <;> decide

/-- Two coprime powers fit in a budget D while their product exceeds D L. -/
private theorem bargain {D L : Nat} (hl : 0 < L) (hD : 2*3^(4*L)+6 < D) :
    ∃ i j : Nat, 2 ≤ 2^i ∧ 2 ≤ 3^j ∧ 2^i + 3^j ≤ D ∧ D * L < 2^i * 3^j := by
  let i := (D/2).log2
  have lo : 2^i ≤ D/2 := Nat.log2_self_le (by omega)
  have hi : D/2 < 2^(i+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at hi
  have big : 4*L < 3^(4*L) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  refine ⟨i, 4*L, by omega, by omega, by omega, ?_⟩
  calc
    D * L ≤ (2^i * 4) * L := Nat.mul_le_mul_right _ (by omega)
    _ = 2^i * (4*L) := Nat.mul_assoc _ _ _
    _ < 2^i * 3^(4*L) := Nat.mul_lt_mul_of_pos_left big (Nat.two_pow_pos _)

/-- Every maximizing list at sufficiently large n contains a part above
the given threshold divisible by 2 or 3. Otherwise the two new powers
strictly improve the order. -/
theorem large_multiple (B : Nat) :
    ∃ N : Nat, ∀ n ≥ N, ∀ l : List Nat, (∀ x ∈ l, 2 ≤ x) → l.sum ≤ n → order l = g n →
      ∃ d ∈ l, B < d ∧ (2 ∣ d ∨ 3 ∣ d) := by
  let L := common B
  let K := 2*3^(4*L)+6
  refine ⟨common K + 1, ?_⟩
  intro n hn l hl hs best
  have huge : ∃ D ∈ l, K < D := by
    apply Classical.byContradiction
    intro missing
    have div : order l ∣ common K := by
      apply (order_spec _ _).mpr
      intro d hd
      have := hl d hd
      exact divides_common (by omega) (Nat.le_of_not_gt fun h => missing ⟨d, hd, h⟩)
    have := Nat.le_of_dvd (common_pos K) div
    have := self_le_g n
    omega
  obtain ⟨D, hd, hD⟩ := huge
  obtain ⟨u, total, member⟩ := remove hd
  obtain ⟨i, j, hi, hj, budget, gain⟩ := bargain (common_pos B) hD
  let v := 2^i :: 3^j :: u
  have good : ∀ d ∈ v, 2 ≤ d := by
    rw [show v = 2^i :: 3^j :: u from rfl, List.forall_mem_cons, List.forall_mem_cons]
    exact ⟨hi, hj, fun d h => hl d ((member d).mpr (.inr h))⟩
  have fits : v.sum ≤ n := by
    simp only [v, List.sum_cons]
    omega
  have pos : 0 < order v := order_pos (fun d h =>
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (good d h))
  have part := (order_spec v (order v)).mp (Nat.dvd_refl _)
  have cop : Nat.Coprime (2^i) (3^j) :=
    ((by decide : Nat.Coprime 2 3).pow_left i).pow_right j
  obtain ⟨V, eq⟩ := cop.mul_dvd_of_dvd_of_dvd (part _ List.mem_cons_self)
    (part _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have pv : 0 < V := by
    by_cases h : V = 0
    · simp [h] at eq
      omega
    omega
  apply Classical.byContradiction
  intro missing
  have div : order l ∣ D * L * V := by
    apply (order_spec _ _).mpr
    intro d h
    rcases (member d).mp h with rfl | rest
    · exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
    by_cases small : d ≤ B
    · have hd' := hl d h
      have divL : d ∣ L := divides_common (by omega) small
      exact Nat.dvd_trans divL (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
    have two := coprime_two (x:=d) (fun he => missing ⟨d, h, by omega, .inl he⟩)
    have three := coprime_three (x:=d) (fun he => missing ⟨d, h, by omega, .inr he⟩)
    have du := part d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rest))
    rw [eq] at du
    have divV := ((two.pow_right i).mul_right (three.pow_right j)).dvd_of_dvd_mul_left du
    exact Nat.dvd_trans divV (Nat.dvd_mul_left _ _)
  have bigger : order l < order v := by
    rw [eq]
    have dp : 0 < D := by omega
    exact Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos dp (common_pos B)) pv) div)
      (Nat.mul_lt_mul_of_pos_right gain pv)
  have := le_g good fits
  omega

/-- Exact padding above the single gap at one. -/
theorem pad (k : Nat) (hk : 2 ≤ k) :
    ∃ b : List Nat, b.sum = k ∧ ∀ a ∈ b, a = 2 ∨ a = 3 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases two : k = 2
    · exact ⟨[2], by simp [two], by simp⟩
    by_cases three : k = 3
    · exact ⟨[3], by simp [three], by simp⟩
    obtain ⟨b, total, els⟩ := ih (k-2) (by omega) (by omega)
    exact ⟨2 :: b, by rw [List.sum_cons, total]; omega,
      List.forall_mem_cons.mpr ⟨.inl rfl, els⟩⟩

/-- A fixed loss of 2r units of budget costs at most a factor of three in
order, for all sufficiently large budgets. We attain the smaller budget
exactly, with no singleton parts. -/
theorem fixed_loss (r : Nat) :
    ∃ N : Nat, ∀ n ≥ N, ∃ w : List Nat, (∀ d ∈ w, 2 ≤ d) ∧
      w.sum + 2*r = n ∧ g n ≤ 3*order w := by
  obtain ⟨N, large⟩ := large_multiple (4*r+4)
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨l, hl, hs, best⟩ := g_spec n
  obtain ⟨d, hd, big, divides⟩ := large n hn l hl hs best
  obtain ⟨u, total, member⟩ := remove hd
  obtain ⟨p, hp, j, hj⟩ : ∃ p : Nat, (p = 2 ∨ p = 3) ∧ ∃ j, d = p*j := by
    rcases divides with h | h
    · exact ⟨2, .inl rfl, h⟩
    exact ⟨3, .inr rfl, h⟩
  have cut : 2 ≤ j ∧ j + 2*r + 2 ≤ d := by
    rcases hp with rfl | rfl <;> omega
  obtain ⟨b, sb, eb⟩ := pad (n - (j+u.sum+2*r)) (by omega)
  let w := j :: (u ++ b)
  have good : ∀ x ∈ w, 2 ≤ x := by
    rw [show w = j :: (u ++ b) from rfl, List.forall_mem_cons, List.forall_mem_append]
    refine ⟨cut.1, fun x h => hl x ((member x).mpr (.inr h)), ?_⟩
    intro x h
    rcases eb x h with rfl | rfl <;> decide
  have size : w.sum + 2*r = n := by
    simp only [w, List.sum_cons, List.sum_append]
    omega
  have part := (order_spec w (order w)).mp (Nat.dvd_refl _)
  have div : order l ∣ p * order w := by
    apply (order_spec l _).mpr
    intro x hx
    rcases (member x).mp hx with eq | old
    · rw [eq, hj]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) (part j List.mem_cons_self)
    have hw : x ∈ w := List.mem_cons_of_mem _ (List.mem_append.mpr (.inl old))
    exact Nat.dvd_trans (part x hw) (Nat.dvd_mul_left _ _)
  have pos : 0 < order w := order_pos (fun d h =>
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (good d h))
  refine ⟨w, good, size, ?_⟩
  rw [← best]
  exact Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos (by omega) pos) div)
    (Nat.mul_le_mul_right _ (by omega))

/-- The ratio tends to infinity along all pattern lengths. The only
hypothesis on H is the delayed-occurrence construction. -/
theorem diverges {H : Nat → Nat}
    (lower : ∀ l : List Nat, (∀ d ∈ l, 2 ≤ d) →
      ∀ r : Nat, r + 2 ≤ order l → (r+1)*order l-1 ≤ H (l.sum+2*r))
    (C : Nat) : ∃ n0, ∀ n ≥ n0, C * g n < H n := by
  let r := 3*C + 1
  obtain ⟨N, loss⟩ := fixed_loss r
  refine ⟨N + 3*(r+2), ?_⟩
  intro n hn
  obtain ⟨l, hl, size, big⟩ := loss n (by omega)
  have := self_le_g n
  have witness := lower l hl r (by omega)
  rw [size, show r+1 = C*3+2 by unfold r; omega, Nat.add_mul, Nat.mul_assoc] at witness
  have := Nat.mul_le_mul_left C big
  omega

end Limit
end
section
-- Quantitative.lean
/-!
An explicit fourth-power threshold for the comparison of first-hit
times with Landau's function. The exchange can retain the contributions
of small parts by paying only for their 2- and 3-parts.
-/
namespace Quantitative

open Landau

theorem power_below {p B : Nat} (hp : 1 < p) (hb : 0 < B) :
    ∃ a : Nat, p^a ≤ B ∧ B < p^(a+1) := by
  induction B with
  | zero => omega
  | succ B ih =>
    by_cases zero : B = 0
    · exact ⟨0, by simp, by simp [zero, hp]⟩
    obtain ⟨a, low, high⟩ := ih (by omega)
    by_cases keep : B + 1 < p^(a+1)
    · exact ⟨a, by omega, keep⟩
    have := Nat.pow_lt_pow_right hp (show a+1 < a+1+1 by omega)
    exact ⟨a+1, by omega, by omega⟩

/-- If a divisor is below the next power, retaining the preceding power
of p suffices. The implication supplied for p is used at p = 2, 3. -/
theorem trim_power {p x a b V : Nat} (hp : 1 < p)
    (prime : ∀ d, ¬ p ∣ d → d.Coprime p) (hx : 0 < x)
    (small : x < p^(b+1)) (div : x ∣ p^a * V) : x ∣ p^b * V := by
  induction b generalizing x a with
  | zero =>
    simp only [Nat.zero_add, Nat.pow_one] at small
    have no : ¬ p ∣ x := fun h => Nat.not_le.mpr small (Nat.le_of_dvd hx h)
    simpa using ((prime x no).pow_right a).dvd_of_dvd_mul_left div
  | succ b ih =>
    by_cases factor : p ∣ x
    · cases a with
      | zero =>
        simp only [Nat.pow_zero, Nat.one_mul] at div
        exact Nat.dvd_trans div (Nat.dvd_mul_left _ _)
      | succ a =>
        obtain ⟨u, rfl⟩ := factor
        have pos : 0 < u := by
          by_cases h : u = 0
          · simp [h] at hx
          omega
        rw [Nat.pow_succ, Nat.mul_comm (p^(b+1))] at small
        rw [Nat.pow_succ, Nat.mul_comm (p^a), Nat.mul_assoc] at div
        rw [Nat.pow_succ, Nat.mul_comm (p^b), Nat.mul_assoc]
        exact Nat.mul_dvd_mul_left p (ih pos (Nat.lt_of_mul_lt_mul_left small)
          (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) div))
    exact Nat.dvd_trans (((prime x factor).pow_right a).dvd_of_dvd_mul_left div)
      (Nat.dvd_mul_left _ _)

private theorem trim_both {x i j a b V : Nat} (hx : 0 < x)
    (h₂ : x < 2^(a+1)) (h₃ : x < 3^(b+1)) (div : x ∣ 2^i * 3^j * V) :
    x ∣ 2^a * 3^b * V := by
  rw [Nat.mul_assoc] at div
  have h := trim_power (by decide : 1 < 2) (fun _ => Limit.coprime_two) hx h₂ div
  rw [Nat.mul_left_comm] at h
  rw [Nat.mul_assoc, Nat.mul_left_comm]
  exact trim_power (by decide : 1 < 3) (fun _ => Limit.coprime_three) hx h₃ h

/-- Spend an available part D on the largest powers of 2 and 3 at most
D/2. When D exceeds 24 B² the product is greater than D B². -/
private theorem bargain {D B : Nat} (hb : 0 < B) (hD : 24*(B*B) < D) :
    ∃ i j : Nat, 2 ≤ 2^i ∧ 2 ≤ 3^j ∧ 2^i + 3^j ≤ D ∧ D * (B*B) < 2^i * 3^j := by
  have := Nat.mul_pos hb hb
  obtain ⟨i, low2, high2⟩ := power_below (by decide : 1 < 2) (by omega : 0 < D/2)
  obtain ⟨j, low3, high3⟩ := power_below (by decide : 1 < 3) (by omega : 0 < D/2)
  rw [Nat.pow_succ] at high2 high3
  refine ⟨i, j, by omega, by omega, by omega, ?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := 24)
  calc
    24 * (D * (B*B)) = D * (24 * (B*B)) := Nat.mul_left_comm _ _ _
    _ < D * D := Nat.mul_lt_mul_of_pos_left hD (by omega)
    _ ≤ (4 * 2^i) * (6 * 3^j) := Nat.mul_le_mul (by omega) (by omega)
    _ = 24 * (2^i * 3^j) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (2^i) 6, ← Nat.mul_assoc]

/-- Under this budget, some optimal list contains a part above K. If
the given one does not, list all possible old parts once and add 2K. -/
private theorem large_part {K n : Nat} (hk : 2 ≤ K) (hn : K*K + 2*K ≤ n) :
    ∃ l : List Nat, (∀ d ∈ l, 2 ≤ d) ∧ l.sum ≤ n ∧ order l = g n ∧ ∃ D ∈ l, K < D := by
  obtain ⟨l, hl, hs, best⟩ := g_spec n
  by_cases big : ∃ D ∈ l, K < D
  · exact ⟨l, hl, hs, best, big⟩
  let w := 2*K :: List.range' 2 (K-1)
  have good : ∀ x ∈ w, 2 ≤ x := List.forall_mem_cons.mpr
    ⟨by omega, fun _ h => (List.mem_range'_1.mp h).1⟩
  have fits : w.sum ≤ n := by
    have bounded : ∀ u : List Nat, (∀ x ∈ u, x ≤ K) → u.sum ≤ u.length * K := by
      intro u hu
      induction u with
      | nil => simp
      | cons a u ih =>
        obtain ⟨ha, hu⟩ := List.forall_mem_cons.mp hu
        have := ih hu
        rw [List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
    have br := bounded (List.range' 2 (K-1)) (fun _ h => by
      have := List.mem_range'_1.mp h
      omega)
    rw [List.length_range'] at br
    have := Nat.mul_le_mul_right K (show K - 1 ≤ K by omega)
    rw [show w = 2*K :: List.range' 2 (K-1) from rfl, List.sum_cons]
    omega
  have div : order l ∣ order w := by
    apply (order_spec _ _).mpr
    intro d hd
    have lo := hl d hd
    have high : d ≤ K := Nat.le_of_not_gt fun h => big ⟨d, hd, h⟩
    exact (order_spec w _).mp (Nat.dvd_refl _) d
      (List.mem_cons_of_mem _ (List.mem_range'_1.mpr (by omega)))
  have pos : 0 < order w := order_pos fun x hx => Nat.lt_of_lt_of_le
    (by decide : 0 < 2) (good x hx)
  exact ⟨w, good, fits, Nat.le_antisymm (le_g good fits) (best ▸ Nat.le_of_dvd pos div),
    2*K, List.mem_cons_self, by omega⟩

/-- A polynomial budget ensures the existence of an optimal partition
having a large part divisible by 2 or 3. -/
theorem large_multiple {B n : Nat} (hb : 0 < B)
    (hn : (24*(B*B)) * (24*(B*B)) + 2*(24*(B*B)) ≤ n) :
    ∃ l : List Nat, (∀ x ∈ l, 2 ≤ x) ∧ l.sum ≤ n ∧ order l = g n ∧
      ∃ d ∈ l, B < d ∧ (2 ∣ d ∨ 3 ∣ d) := by
  have := Nat.mul_pos hb hb
  obtain ⟨l, hl, hs, best, D, hd, hD⟩ := large_part (by omega) hn
  obtain ⟨u, total, member⟩ := Limit.remove hd
  obtain ⟨i, j, hi, hj, budget, gain⟩ := bargain hb hD
  let v := 2^i :: 3^j :: u
  have good : ∀ d ∈ v, 2 ≤ d := by
    rw [show v = 2^i :: 3^j :: u from rfl, List.forall_mem_cons, List.forall_mem_cons]
    exact ⟨hi, hj, fun d h => hl d ((member d).mpr (.inr h))⟩
  have fits : v.sum ≤ n := by
    simp only [v, List.sum_cons]
    omega
  have pos : 0 < order v := order_pos (fun d h =>
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (good d h))
  have part := (order_spec v (order v)).mp (Nat.dvd_refl _)
  have cop : Nat.Coprime (2^i) (3^j) :=
    ((by decide : Nat.Coprime 2 3).pow_left i).pow_right j
  obtain ⟨V, eq⟩ := cop.mul_dvd_of_dvd_of_dvd (part _ List.mem_cons_self)
    (part _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have pv : 0 < V := by
    by_cases h : V = 0
    · simp [h] at eq
      omega
    omega
  obtain ⟨a, ulo, uhi⟩ := power_below (by decide : 1 < 2) hb
  obtain ⟨b, wlo, whi⟩ := power_below (by decide : 1 < 3) hb
  refine ⟨l, hl, hs, best, ?_⟩
  apply Classical.byContradiction
  intro missing
  have div : order l ∣ D * (2^a * 3^b * V) := by
    apply (order_spec _ _).mpr
    intro d h
    rcases (member d).mp h with rfl | rest
    · exact Nat.dvd_mul_right _ _
    apply Nat.dvd_trans _ (Nat.dvd_mul_left _ _)
    have du := part d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rest))
    rw [eq] at du
    by_cases small : d ≤ B
    · have := hl d h
      exact trim_both (by omega) (by omega) (by omega) du
    have two := Limit.coprime_two (x:=d) (fun he => missing ⟨d, h, by omega, .inl he⟩)
    have three := Limit.coprime_three (x:=d) (fun he => missing ⟨d, h, by omega, .inr he⟩)
    have divV := ((two.pow_right i).mul_right (three.pow_right j)).dvd_of_dvd_mul_left du
    exact Nat.dvd_trans divV (Nat.dvd_mul_left _ _)
  have bigger : order l < order v := by
    rw [eq]
    have dp : 0 < D := by omega
    have hprod := Nat.mul_pos (Nat.two_pow_pos a) (Nat.pow_pos (n:=b) (by decide : 0 < 3))
    apply Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos dp (Nat.mul_pos hprod pv)) div)
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left D (Nat.mul_le_mul ulo wlo)) gain) pv
  have := le_g good fits
  omega

def threshold (r : Nat) := 24*((4*r+4)*(4*r+4))

/-- Removing 2r units of budget is possible with a loss of at most
a factor of three in order, with an explicit threshold. -/
theorem fixed_loss {r n : Nat}
    (hn : threshold r * threshold r + 2 * threshold r ≤ n) :
    ∃ w : List Nat, (∀ d ∈ w, 2 ≤ d) ∧ w.sum + 2*r = n ∧ g n ≤ 3*order w := by
  obtain ⟨l, hl, hs, best, d, hd, big, divides⟩ :=
    large_multiple (by omega : 0 < 4*r+4) hn
  obtain ⟨u, total, member⟩ := Limit.remove hd
  obtain ⟨p, hp, j, hj⟩ : ∃ p : Nat, (p = 2 ∨ p = 3) ∧ ∃ j, d = p*j := by
    rcases divides with h | h
    · exact ⟨2, .inl rfl, h⟩
    exact ⟨3, .inr rfl, h⟩
  have cut : 2 ≤ j ∧ j + 2*r + 2 ≤ d := by
    rcases hp with rfl | rfl <;> omega
  obtain ⟨b, sb, eb⟩ := Limit.pad (n - (j+u.sum+2*r)) (by omega)
  let w := j :: (u ++ b)
  have good : ∀ x ∈ w, 2 ≤ x := by
    rw [show w = j :: (u ++ b) from rfl, List.forall_mem_cons, List.forall_mem_append]
    refine ⟨cut.1, fun x h => hl x ((member x).mpr (.inr h)), ?_⟩
    intro x h
    rcases eb x h with rfl | rfl <;> decide
  have size : w.sum + 2*r = n := by
    simp only [w, List.sum_cons, List.sum_append]
    omega
  have part := (order_spec w (order w)).mp (Nat.dvd_refl _)
  have div : order l ∣ p * order w := by
    apply (order_spec l _).mpr
    intro x hx
    rcases (member x).mp hx with eq | old
    · rw [eq, hj]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) (part j List.mem_cons_self)
    have hw : x ∈ w := List.mem_cons_of_mem _ (List.mem_append.mpr (.inl old))
    exact Nat.dvd_trans (part x hw) (Nat.dvd_mul_left _ _)
  have pos : 0 < order w := order_pos (fun d h =>
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (good d h))
  refine ⟨w, good, size, ?_⟩
  rw [← best]
  exact Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos (by omega) pos) div)
    (Nat.mul_le_mul_right _ (by omega))

private theorem scaled_square (a b : Nat) : (a*b)*(a*b) = (a*a)*(b*b) := by
  rw [Nat.mul_assoc, Nat.mul_left_comm b a, ← Nat.mul_assoc]

private theorem enough (C : Nat) :
    threshold (3*C+1) * threshold (3*C+1) + 2 * threshold (3*C+1) ≤
      12000000 * (C+1)^4 := by
  let r := 3*C+1
  have small : 4*r+4 ≤ 12*(C+1) := by unfold r; omega
  have bound : threshold r ≤ 3456*(C+1)^2 := by
    unfold threshold
    apply Nat.le_trans (Nat.mul_le_mul_left 24 (Nat.mul_le_mul small small))
    rw [scaled_square, ← Nat.mul_assoc, Nat.pow_two]
    exact Nat.le_refl _
  have sq := Nat.mul_le_mul bound bound
  rw [scaled_square 3456, ← Nat.pow_add] at sq
  have lower : (C+1)^2 ≤ (C+1)^(2+2) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  change threshold r * threshold r + 2 * threshold r ≤ 12000000 * (C+1)^(2+2)
  omega

/-- A pointwise lower bound for every sufficiently large n, polynomial
in the requested factor C. -/
theorem quartic {H : Nat → Nat}
    (lower : ∀ l : List Nat, (∀ d ∈ l, 2 ≤ d) →
      ∀ r : Nat, r + 2 ≤ order l → (r+1)*order l-1 ≤ H (l.sum+2*r))
    (C n : Nat) (hn : 12000000 * (C+1)^4 ≤ n) : C * g n < H n := by
  obtain ⟨l, hl, size, big⟩ := fixed_loss (Nat.le_trans (enough C) hn)
  have := self_le_g n
  have := Nat.le_pow (a:=C+1) (by decide : 0 < 4)
  have witness := lower l hl (3*C+1) (by omega)
  rw [size, show 3*C+1+1 = C*3+2 by omega, Nat.add_mul, Nat.mul_assoc] at witness
  have := Nat.mul_le_mul_left C big
  omega

end Quantitative
end
section
-- PrimeWindow.lean
namespace Transfer
open Landau

/-- The prime condition is stated in the form used for cancellation. -/
def Prime (p : Nat) := 1 < p ∧ ∀ d, ¬ p ∣ d → d.Coprime p

private theorem peel {p u : Nat} (hp : 1 < p) (hu : 0 < u) :
    ∃ a v : Nat, u = p^a*v ∧ ¬ p ∣ v := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases h : p ∣ u
    · obtain ⟨w,hw⟩ := h
      have hw' : 0 < w := by
        by_cases he : w = 0
        · simp [he] at hw;omega
        omega
      have lt : w < u := by
        have := Nat.mul_lt_mul_of_pos_right hp hw'
        rw [Nat.one_mul] at this
        omega
      obtain ⟨a,v,eq,n⟩ := ih w lt hw'
      exact ⟨a+1,v,by rw [hw,eq,Nat.pow_succ];ac_rfl,n⟩
    exact ⟨0,u,by simp,h⟩

private theorem part_bound {v : List Nat} {p a z : Nat}
    (hv : ∀ d ∈ v, 0 < d) (hs : 0 < v.sum)
    (hp : Prime p) (he : order v = p^a*z) : p^a ≤ v.sum := by
  obtain ⟨b,lo,hi⟩ := Quantitative.power_below hp.1 hs
  have zd : 0 < z := by
    have := order_pos hv
    by_cases hz : z = 0
    · simp [hz] at he;omega
    omega
  have dv : order v ∣ p^b*z := by
    apply (order_spec _ _).mpr
    intro d hd
    have small : d ≤ v.sum := by
      clear he hi lo hs hv
      induction v with
      | nil => simp at hd
      | cons x v ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp hd with rfl|ht
        · omega
        · have := ih ht;omega
    have orig := (order_spec _ _).mp (Nat.dvd_refl (order v)) d hd
    rw [he] at orig
    exact Quantitative.trim_power hp.1 hp.2 (hv d hd) (Nat.lt_of_le_of_lt small hi) orig
  have hb := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (by have := hp.1;omega : 0 < p)) zd) dv
  rw [he] at hb
  exact Nat.le_trans (Nat.le_of_mul_le_mul_right hb zd) lo

theorem split_order {ds v : List Nat} (hd : ∀ d ∈ ds, Prime d)
    (hv : ∀ d ∈ v, 0 < d) (hs : 0 < v.sum) :
    ∃ Q R, 0 < Q ∧ order v = Q*R ∧ Q ≤ v.sum^ds.length ∧ ∀ d ∈ ds, Nat.Coprime d R := by
  induction ds with
  | nil => exact ⟨1,order v,by decide,by simp,by simp,by simp⟩
  | cons p ds ih =>
    obtain ⟨Q,R,hQ,eq,bound,unit⟩ := ih (fun a ha => hd a (by simp [ha]))
    have hp := hd p List.mem_cons_self
    have rp : 0 < R := by
      have := order_pos hv
      by_cases zr : R = 0
      · rw [zr,Nat.mul_zero] at eq;omega
      omega
    obtain ⟨a,z,fac,n⟩ := peel hp.1 rp
    have small := part_bound (a:=a) (z:=Q*z) hv hs hp (by rw [eq,fac];ac_rfl)
    have pp : 0 < p := Nat.lt_trans (by decide) hp.1
    refine ⟨Q*p^a,z,Nat.mul_pos hQ (Nat.pow_pos pp),by rw [eq,fac,Nat.mul_assoc],?_,?_⟩
    · rw [List.length_cons,Nat.pow_succ];exact Nat.mul_le_mul bound small
    · rw [List.forall_mem_cons]
      exact ⟨(hp.2 z n).symm,fun d h => Nat.Coprime.coprime_dvd_right
        (show z ∣ R by rw [fac];exact Nat.dvd_mul_left _ _) (unit d h)⟩

/-- A checkable sufficient condition depending only on the pattern budget,
the length of the prime list and its common period. -/
theorem prime_window {n b y P : Nat} {ds : List Nat} (hn : 0 < n) (hd : ∀ d ∈ ds, Prime d)
    (hP : 0 < P) (dv : ∀ d ∈ ds, d ∣ P) (room : P*n^ds.length ≤ g n)
    (run : Run ds b y) :
    g n*y < Delay.H (n+2*ds.length) := by
  obtain ⟨w,hw,hs,hg⟩ := (g_partition n).1
  obtain ⟨Q,R,hQ,eq,bound,unit⟩ := split_order hd hw (by omega)
  have hr : P ≤ R := by
    rw [hs] at bound
    have h := Nat.le_trans (Nat.mul_le_mul_left P bound) room
    rw [← hg,eq,Nat.mul_comm P] at h
    exact Nat.le_of_mul_le_mul_left h hQ
  obtain ⟨_,_,_,_,h⟩ := ordinary (fun d h => (hd d h).1) hw hQ eq hP dv hr unit run
  rwa [hg,hs] at h

theorem example_1308 : First 23 1 1308 := by
  have run : Run [2,3] 2 3 := by
    constructor
    · simp [Clear]
    · have h : ∀ j : Fin 3, 2 ∣ 2+j.val ∨ 3 ∣ 2+j.val := by decide
      intro j hj h'
      rcases h ⟨j,hj⟩ with a|a
      · exact h' 2 (by simp) a
      · exact h' 3 (by simp) a
  have matchTests (j : Nat) : Clear [2,3] (4+35*j) ↔ Clear [2,3] (2+j) := by
    have iff (d : Nat) (hm : d ∈ [2,3]) : d ∣ 4+35*j ↔ d ∣ 2+j := by
      have add : d ∣ 66 := by simp at hm;rcases hm with rfl|rfl <;> decide
      have cp : Nat.Coprime d 35 := by simp at hm;rcases hm with rfl|rfl <;> decide
      rw [Nat.dvd_add_iff_left add, show 4+35*j+66 = 35*(2+j) by omega]
      exact ⟨cp.dvd_of_dvd_mul_left,fun h => Nat.dvd_mul_left_of_dvd h 35⟩
    exact ⟨fun h d m t => h d m ((iff d m).mpr t),fun h d m t => h d m ((iff d m).mp t)⟩
  exact embed_run (w:=[3,4,5,7]) (Q:=12) (R:=35) (z:=4) (A:=1) (by simp)
    (by simp) (by decide) (by decide) (by decide) (by decide) run matchTests

end Transfer
end
section
-- Spectrum.lean
/-!
# Which sets of block lengths can be simultaneous failures?

Lists represent finite sets by membership. A test (e,a,b) passes on d if the
e-th power of a d-cycle in increasing order contains the skew sum of the
increasing words of lengths a and b. The convention is a high run followed
by a low run.
-/

namespace Spectrum

structure Test where
  e : Nat
  a : Nat
  b : Nat
  deriving DecidableEq

def Test.Valid (t : Test) : Prop := 0 < t.a ∧ 0 < t.b ∧ t.b ≤ t.e

def Test.Pass (t : Test) (d : Nat) : Prop :=
  t.b ≤ t.e % d ∧ t.a ≤ d - t.e % d

def Represents (D : List Nat) (L : List Test) : Prop :=
  L ≠ [] ∧ (∀ t ∈ L, t.Valid) ∧
    ∀ d, 0 < d → (d ∈ D ↔ ∀ t ∈ L, ¬ t.Pass d)

def Data (D : List Nat) (N : Nat) : Prop :=
  1 ∈ D ∧ N ∈ D ∧ ∀ d ∈ D, 0 < d ∧ d ≤ N

/-- The period used in the finite search, lcm(1,...,N). -/
def period : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (period n) (n + 1)

theorem period_pos (N : Nat) : 0 < period N := by
  induction N with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

theorem dvd_period {d N : Nat} (hd : 0 < d) (h : d ≤ N) : d ∣ period N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [period]
    by_cases h' : d = n + 1
    · rw [h']
      exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

def Witness (D : List Nat) (c e : Nat) : Prop :=
  0 < e % c ∧ ∀ d ∈ D, e % d < e % c ∨ d - e % d < c - e % c

def Criterion (D : List Nat) (N : Nat) : Prop :=
  ∀ c, 0 < c → c ≤ N → c ∉ D →
    ∃ e, 0 < e ∧ e ≤ period N ∧ Witness D c e

def Normalized (D : List Nat) (N : Nat) : Prop :=
  ∀ c, 0 < c → c ≤ N → c ∉ D →
    ∃ X, 0 < X ∧ X ≤ period N ∧ X % c = c - 1 ∧ ∀ d ∈ D, X % d < c - 1

/-- Replacing (e,a,b) by (e+a-1,1,a+b-1) preserves every positive
length, including those shorter than a+b. -/
def Test.normalize (t : Test) : Test := ⟨t.e + (t.a - 1), 1, t.b + (t.a - 1)⟩

theorem Test.normalize_valid {t : Test} (ht : t.Valid) : t.normalize.Valid := by
  unfold Valid normalize
  unfold Valid at ht
  simp only
  omega

theorem Test.pass_iff {t : Test} (ht : t.Valid) {d : Nat} (hd : 0 < d) :
    t.Pass d ↔ t.b + (t.a - 1) ≤ (t.e + (t.a - 1)) % d := by
  unfold Valid at ht
  unfold Pass
  have := Nat.mod_lt t.e hd
  rw [← Nat.mod_add_mod]
  by_cases h : t.e % d + (t.a - 1) < d
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (show t.e % d + (t.a - 1) ≥ d by omega)]
    have := Nat.mod_le (t.e % d + (t.a - 1) - d) d
    omega

theorem Test.normalize_pass {t : Test} (ht : t.Valid) {d : Nat} (hd : 0 < d) :
    t.normalize.Pass d ↔ t.Pass d := by
  rw [Test.pass_iff ht hd]
  unfold normalize Pass
  simp only
  have := Nat.mod_lt (t.e + (t.a - 1)) hd
  omega

theorem Test.eventual {t : Test} (ht : t.Valid) {d : Nat} (hd : t.e + t.a ≤ d) :
    t.Pass d := by
  unfold Valid at ht
  unfold Pass
  rw [Nat.mod_eq_of_lt (show t.e < d by omega)]
  omega

theorem includes_one {D : List Nat} {L : List Test} (h : Represents D L) : 1 ∈ D := by
  apply (h.2.2 1 (by decide)).mpr
  intro t ht hpass
  have hpos := (h.2.1 t ht).2.1
  unfold Test.Pass at hpass
  rw [Nat.mod_one] at hpass
  omega

theorem passes_outside {D : List Nat} {L : List Test} (h : Represents D L)
    {c : Nat} (hc : 0 < c) (hm : c ∉ D) : ∃ t ∈ L, t.Pass c := by
  apply Classical.byContradiction
  intro hnone
  exact hm ((h.2.2 c hc).mpr (fun t ht hpass => hnone ⟨t, ht, hpass⟩))

/-- A test passing a missing length can be tightened to total size c. -/
theorem tighten {D : List Nat} {L : List Test} (h : Represents D L)
    {t : Test} (ht : t ∈ L) {c : Nat} (hpass : t.Pass c) : Witness D c t.e := by
  obtain ⟨_, hb, _⟩ := h.2.1 t ht
  unfold Test.Pass at hpass
  refine ⟨by omega, ?_⟩
  intro d hd
  by_cases hlt : t.e % d < t.e % c
  · exact .inl hlt
  right
  apply Nat.lt_of_not_ge
  intro hge
  by_cases h0 : 0 < d
  · exact (h.2.2 d h0).mp hd t ht ⟨by omega, by omega⟩
  · have hzero : d = 0 := by omega
    have ha := (h.2.1 t ht).1
    omega

private theorem witness_mod {D : List Nat} {N c e : Nat}
    (hD : Data D N) (hc : 0 < c) (hcN : c ≤ N) (he : Witness D c e) :
    Witness D c (e % period N) := by
  unfold Witness
  rw [Nat.mod_mod_of_dvd e (dvd_period hc hcN)]
  refine ⟨he.1, ?_⟩
  intro d hd
  obtain ⟨hd0, hdN⟩ := hD.2.2 d hd
  rw [Nat.mod_mod_of_dvd e (dvd_period hd0 hdN)]
  exact he.2 d hd

theorem criterion_of_represents {D : List Nat} {N : Nat} {L : List Test}
    (hD : Data D N) (h : Represents D L) : Criterion D N := by
  intro c hc hcN hm
  obtain ⟨t, ht, hpass⟩ := passes_outside h hc hm
  have hw := witness_mod hD hc hcN (tighten h ht hpass)
  have hpos := hw.1
  have hle := Nat.mod_le (t.e % period N) c
  exact ⟨t.e % period N, by omega, Nat.le_of_lt (Nat.mod_lt _ (period_pos N)), hw⟩

theorem normalized_of_criterion {D : List Nat} {N : Nat}
    (hD : Data D N) (h : Criterion D N) : Normalized D N := by
  intro c hc hcN hm
  obtain ⟨e, _, _, hr, hs⟩ := h c hc hcN hm
  let t : Test := ⟨e, c - e % c, e % c⟩
  have hlt := Nat.mod_lt e hc
  have ht : t.Valid := by
    have := Nat.mod_le e c
    simp only [t, Test.Valid]
    omega
  let X := t.e + (t.a - 1)
  have hwidth : t.b + (t.a - 1) = c - 1 := by simp only [t]; omega
  have hxc : X % c = c - 1 := by
    have hpass : t.Pass c := by simp [t, Test.Pass]
    have hlow : t.b + (t.a - 1) ≤ X % c := (Test.pass_iff ht hc).mp hpass
    have := Nat.mod_lt X hc
    omega
  have hmod := Nat.mod_mod_of_dvd X (dvd_period hc hcN)
  have hle := Nat.mod_le (X % period N) c
  refine ⟨X % period N, by omega, Nat.le_of_lt (Nat.mod_lt _ (period_pos N)),
    hmod.trans hxc, ?_⟩
  intro d hd
  obtain ⟨hd0, hdN⟩ := hD.2.2 d hd
  rw [Nat.mod_mod_of_dvd X (dvd_period hd0 hdN), ← hwidth]
  apply Nat.lt_of_not_ge
  intro hge
  have hpass := (Test.pass_iff ht hd0).mpr hge
  have := hs d hd
  simp only [t, Test.Pass] at hpass
  omega

/-- The extra test in the construction cuts off every length greater than
N, while preserving all lengths from 1 to N. -/
theorem cutoff {N d : Nat} (_hN : 0 < N) (hd : 0 < d) :
    (Test.mk N 1 N).Pass d ↔ N < d := by
  unfold Test.Pass
  simp only
  have := Nat.mod_lt N hd
  constructor
  · intro h
    omega
  · intro h
    rw [Nat.mod_eq_of_lt h]
    omega

theorem cutoff_original {N d : Nat} (hN : 0 < N) (hd : 0 < d) :
    (Test.mk 1 N 1).Pass d ↔ N < d := by
  have hv : (Test.mk 1 N 1).Valid := ⟨hN, Nat.zero_lt_one, Nat.le_refl 1⟩
  rw [← Test.normalize_pass hv hd]
  have heq : (Test.mk 1 N 1).normalize = Test.mk N 1 N := by
    unfold Test.normalize
    simp only
    rw [Nat.add_sub_of_le hN]
  rw [heq, cutoff hN hd]

private def Canonical (D : List Nat) (N : Nat) (t : Test) : Prop :=
  t.Valid ∧ t.a = 1 ∧ t.e ≤ period N ∧ ∀ d ∈ D, ¬ t.Pass d

private theorem small_tests {D : List Nat} {N : Nat} (hD : Data D N)
    (h : Normalized D N) (M : Nat) (hM : M ≤ N) :
    ∃ L : List Test, (∀ t ∈ L, Canonical D N t) ∧
      ∀ c, 0 < c → c ≤ M → c ∉ D → ∃ t ∈ L, t.Pass c := by
  induction M with
  | zero => exact ⟨[], by simp, fun _ _ _ _ => by omega⟩
  | succ m ih =>
    obtain ⟨L, hL, hcover⟩ := ih (by omega)
    by_cases hm : m + 1 ∈ D
    · refine ⟨L, hL, ?_⟩
      intro c hc hcm hgap
      have hne : c ≠ m + 1 := by intro he; exact hgap (he ▸ hm)
      exact hcover c hc (by omega) hgap
    obtain ⟨X, _, hX, hx, hs⟩ := h (m + 1) (by omega) hM hm
    have hm0 : 0 < m := by
      have hne : m + 1 ≠ 1 := by
        intro he
        apply hm
        rw [he]
        exact hD.1
      omega
    let t : Test := ⟨X, 1, m⟩
    have ht : Canonical D N t := by
      have hle := Nat.mod_le X (m + 1)
      refine ⟨⟨Nat.zero_lt_one, hm0, ?_⟩, rfl, hX, ?_⟩
      · simp only [t]
        omega
      · intro d hd hp
        have := hs d hd
        simp only [t, Test.Pass] at hp
        omega
    refine ⟨t :: L, ?_, ?_⟩
    · intro s hs'
      rcases List.mem_cons.mp hs' with he | he
      · exact he ▸ ht
      · exact hL s he
    · intro c hc hcm hgap
      by_cases he : c = m + 1
      · refine ⟨t, List.mem_cons.mpr (.inl rfl), ?_⟩
        simp only [t, Test.Pass, he]
        omega
      · obtain ⟨s, hmem, hpass⟩ := hcover c hc (by omega) hgap
        exact ⟨s, List.mem_cons.mpr (.inr hmem), hpass⟩

/-- There is a representation using only a = 1 and exponents bounded
by the common period. -/
theorem canonical_representation {D : List Nat} {N : Nat}
    (hD : Data D N) (h : Normalized D N) :
    ∃ L, Represents D L ∧ ∀ t ∈ L, t.a = 1 ∧ t.e ≤ period N := by
  obtain ⟨L, hL, hcover⟩ := small_tests hD h N (Nat.le_refl _)
  have hN := (hD.2.2 N hD.2.1).1
  let t : Test := ⟨N, 1, N⟩
  have hcanon : ∀ s ∈ t :: L, Canonical D N s := by
    intro s hs
    rcases List.mem_cons.mp hs with he | hl
    · subst s
      refine ⟨⟨Nat.zero_lt_one, hN, Nat.le_refl _⟩, rfl,
        Nat.le_of_dvd (period_pos N) (dvd_period hN (Nat.le_refl _)), ?_⟩
      intro d hd hp
      obtain ⟨hd0, hdN⟩ := hD.2.2 d hd
      have := (cutoff hN hd0).mp hp
      omega
    · exact hL s hl
  refine ⟨t :: L, ⟨by simp, fun s hs => (hcanon s hs).1, ?_⟩,
    fun s hs => ⟨(hcanon s hs).2.1, (hcanon s hs).2.2.1⟩⟩
  intro d hd
  constructor
  · exact fun hm s hs => (hcanon s hs).2.2.2 d hm
  · intro hf
    apply Classical.byContradiction
    intro hm
    by_cases hle : d ≤ N
    · obtain ⟨s, hs, hp⟩ := hcover d hd hle hm
      exact hf s (List.mem_cons.mpr (.inr hs)) hp
    · exact hf t (List.mem_cons.mpr (.inl rfl)) ((cutoff hN hd).mpr (by omega))

theorem characterization {D : List Nat} {N : Nat} (hD : Data D N) :
    (∃ L, Represents D L) ↔ Criterion D N := by
  constructor
  · rintro ⟨L, h⟩
    exact criterion_of_represents hD h
  · intro h
    obtain ⟨L, hL, _⟩ := canonical_representation hD (normalized_of_criterion hD h)
    exact ⟨L, hL⟩

theorem normalized_characterization {D : List Nat} {N : Nat} (hD : Data D N) :
    (∃ L, Represents D L) ↔ Normalized D N := by
  constructor
  · exact fun h => normalized_of_criterion hD ((characterization hD).mp h)
  · intro h
    obtain ⟨L, hL, _⟩ := canonical_representation hD h
    exact ⟨L, hL⟩

/-- Search the bounded criterion with tail-recursive quantifiers. -/
def check (D : List Nat) (N : Nat) : Bool :=
  Nat.allLTTR (N + 1) fun c _ =>
    (c == 0) || D.contains c ||
      Nat.anyLTTR (period N + 1) fun X _ =>
        decide (0 < X) && decide (X % c = c - 1) &&
        D.all (fun d => decide (X % d < c - 1))

theorem check_correct {D : List Nat} {N : Nat} (hD : Data D N) :
    check D N = true ↔ ∃ L, Represents D L := by
  rw [normalized_characterization hD]
  simp only [check, Nat.allLTTR_eq_true, Nat.anyLTTR_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h c hc hcN hm
    rcases h c (by omega) with (hz | hmem) | ⟨X, hX, ⟨hpos, hx⟩, hs⟩
    · omega
    · exact False.elim (hm hmem)
    · exact ⟨X, hpos, by omega, hx, hs⟩
  · intro h c hcN
    by_cases hz : c = 0
    · exact .inl (.inl hz)
    by_cases hm : c ∈ D
    · exact .inl (.inr hm)
    obtain ⟨X, hX, hle, hx, hs⟩ := h c (by omega) (by omega) hm
    exact .inr ⟨X, by omega, ⟨hX, hx⟩, hs⟩

private theorem gap {D : List Nat} {N : Nat} {L : List Test}
    (hD : Data D N) (h : Represents D L) {c : Nat} (hc : 0 < c) (hm : c ∉ D) :
    ∃ X, X % c = c - 1 ∧ ∀ d ∈ D, X % d < c - 1 := by
  by_cases hle : c ≤ N
  · obtain ⟨X, _, _, hx, hs⟩ := (normalized_characterization hD).mp ⟨L, h⟩ c hc hle hm
    exact ⟨X, hx, hs⟩
  · refine ⟨c - 1, Nat.mod_eq_of_lt (by omega), ?_⟩
    intro d hd
    obtain ⟨hd0, hdN⟩ := hD.2.2 d hd
    have := Nat.mod_lt (c - 1) hd0
    omega

private theorem fold_lcm_dvd {F : List Nat} {x : Nat} (h : ∀ d ∈ F, d ∣ x) :
    F.foldr Nat.lcm 1 ∣ x := by
  induction F with
  | nil => exact Nat.one_dvd _
  | cons d F ih =>
    exact Nat.lcm_dvd (h d (by simp)) (ih fun a ha => h a (List.mem_cons.mpr (.inr ha)))

private theorem residue_bound {X c y : Nat} (hy : y ≤ X) (hc : c ∣ X - y) :
    X % c ≤ y := by
  calc
    X % c = (X - y + y) % c := by rw [Nat.sub_add_cancel hy]
    _ = y % c := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hc, Nat.zero_add, Nat.mod_mod]
    _ ≤ y := Nat.mod_le _ _

/-- A common divisor at least c-1 forces the small residues for a gap c
to agree. Thus the lcm of the family cannot be divisible by c. -/
theorem common_divisor_closure {D F : List Nat} {N c g : Nat} {L : List Test}
    (hD : Data D N) (h : Represents D L) (hF : F ⊆ D) (hne : F ≠ [])
    (hc : 0 < c) (hg : c - 1 ≤ g) (hdvd : ∀ d ∈ F, g ∣ d)
    (hlcm : c ∣ F.foldr Nat.lcm 1) : c ∈ D := by
  apply Classical.byContradiction
  intro hm
  obtain ⟨X, hx, hs⟩ := gap hD h hc hm
  have key (d : Nat) (hd : d ∈ F) : X % d = X % g := by
    have hsmall := hs d (hF hd)
    have := Nat.mod_mod_of_dvd X (hdvd d hd)
    rw [Nat.mod_eq_of_lt (show X % d < g by omega)] at this
    exact this
  have hl : F.foldr Nat.lcm 1 ∣ X - X % g := by
    apply fold_lcm_dvd
    intro d hd
    rw [← key d hd]
    exact Nat.dvd_sub_mod X
  have hbound := residue_bound (Nat.mod_le X g) (Nat.dvd_trans hlcm hl)
  cases F with
  | nil => exact hne rfl
  | cons d ds =>
    have hd : d ∈ d :: ds := by simp
    have hv := hs d (hF hd)
    have := key d hd
    omega

theorem lcm_closure {D : List Nat} {N c d₁ d₂ : Nat} {L : List Test}
    (hD : Data D N) (h : Represents D L) (h₁ : d₁ ∈ D) (h₂ : d₂ ∈ D)
    (hc : 0 < c) (hg : c - 1 ≤ Nat.gcd d₁ d₂) (hlcm : c ∣ Nat.lcm d₁ d₂) : c ∈ D := by
  apply common_divisor_closure (F := [d₁, d₂]) hD h _ (by simp) hc hg
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with he | he
    · exact he ▸ Nat.gcd_dvd_left _ _
    · exact he ▸ Nat.gcd_dvd_right _ _
  · simpa using hlcm
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with he | he
    · exact he ▸ h₁
    · exact he ▸ h₂

def DivisorClosed (D : List Nat) : Prop :=
  ∀ d ∈ D, ∀ c, 0 < c → c ∣ d → c ∈ D

theorem divisor_closed {D : List Nat} {N : Nat} {L : List Test}
    (hD : Data D N) (h : Represents D L) : DivisorClosed D := by
  intro d hd c hc hdvd
  have := Nat.le_of_dvd (hD.2.2 d hd).1 hdvd
  apply lcm_closure hD h hd hd hc
  · rw [Nat.gcd_self]
    omega
  · rw [Nat.lcm_self]
    exact hdvd

def obstruction : List Nat := [1, 2, 3, 5, 10, 15]

theorem obstruction_data : Data obstruction 15 := by
  simp [Data, obstruction]

theorem obstruction_closed : DivisorClosed obstruction := by
  have hs : ∀ d c : Fin 16, d.val ∈ obstruction → c.val ∣ d.val → c.val ∈ obstruction := by
    decide
  intro d hd c _ hdvd
  obtain ⟨hd0, hdN⟩ := obstruction_data.2.2 d hd
  have := Nat.le_of_dvd hd0 hdvd
  exact hs ⟨d, by omega⟩ ⟨c, by omega⟩ hd hdvd

theorem obstruction_impossible : ¬ ∃ L, Represents obstruction L := by
  rintro ⟨L, h⟩
  have h6 := lcm_closure (d₁ := 10) (d₂ := 15) (c := 6) obstruction_data h
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (show 6 ∉ obstruction by decide) h6

theorem counterexample :
    Data obstruction 15 ∧ DivisorClosed obstruction ∧ ¬ ∃ L, Represents obstruction L :=
  ⟨obstruction_data, obstruction_closed, obstruction_impossible⟩

/-- Discard redundant leading tests until one has a positive witness
passing it and no other remaining test. No minimality oracle is needed. -/
theorem essential {D : List Nat} {N : Nat} {L : List Test}
    (hD : Data D N) (h : Represents D L) :
    ∃ t ts x, Represents D (t :: ts) ∧ t :: ts ⊆ L ∧
      0 < x ∧ t.Pass x ∧ ∀ s ∈ ts, ¬ s.Pass x := by
  induction L with
  | nil => exact False.elim (h.1 rfl)
  | cons t ts ih =>
    by_cases hex : ∃ x, 0 < x ∧ t.Pass x ∧ ∀ s ∈ ts, ¬ s.Pass x
    · obtain ⟨x, hx, hp, hf⟩ := hex
      exact ⟨t, ts, x, h, List.Subset.refl _, hx, hp, hf⟩
    have heq (d : Nat) (hd : 0 < d) : d ∈ D ↔ ∀ s ∈ ts, ¬ s.Pass d := by
      rw [h.2.2 d hd]
      constructor
      · exact fun hf s hs => hf s (List.mem_cons.mpr (.inr hs))
      · intro hf s hs
        rcases List.mem_cons.mp hs with he | ht
        · subst s
          exact fun hp => hex ⟨d, hd, hp, hf⟩
        · exact hf s ht
    have hne : ts ≠ [] := by
      intro he
      have hm := (heq (N + 1) (by omega)).mpr (by simp [he])
      have := (hD.2.2 (N + 1) hm).2
      omega
    have htail : Represents D ts :=
      ⟨hne, fun s hs => h.2.1 s (List.mem_cons.mpr (.inr hs)), heq⟩
    obtain ⟨u, us, x, hr, hsub, ha⟩ := ih htail
    exact ⟨u, us, x, hr, List.subset_cons_of_subset t hsub, ha⟩

theorem canonical_essential {D : List Nat} {N : Nat}
    (hD : Data D N) (h : ∃ L, Represents D L) :
    ∃ t ts x, Represents D (t :: ts) ∧
      (∀ s ∈ t :: ts, s.a = 1 ∧ s.e ≤ period N) ∧
      0 < x ∧ t.Pass x ∧ ∀ s ∈ ts, ¬ s.Pass x := by
  obtain ⟨L, hr, hcanon⟩ := canonical_representation hD ((normalized_characterization hD).mp h)
  obtain ⟨t, ts, x, hL, hsub, hwit⟩ := essential hD hr
  exact ⟨t, ts, x, hL, fun s hs => hcanon s (hsub hs), hwit⟩

end Spectrum
end
section
-- Automaton.lean
/-!
For a finite family of tests it suffices to retain the set of bounded-length
subsequences of the word of clipped block lengths. This gives a finite,
inflationary state machine reading one block at a time, from left to right.
-/
namespace Automaton

open Model

/-- A pattern of size k in a rotation survives any replacement of the
block length by a number at least e + k. -/
theorem long_block {k d D e : Nat} {p : Nat → Nat}
    (hd : e + k ≤ D) (h : Emb k p d (rot d e)) :
    Emb k p D (rot D e) := by
  by_cases zero : k = 0
  · subst k
    exact ⟨id, by simp, by simp, by simp⟩
  obtain ⟨f, bound, inc, order⟩ := h
  obtain ⟨a, ha, C⟩ := Single.cut inc (d - e % d)
  have shape := fun i j hi hj => (order i j hi hj).trans (Single.cmp bound inc C hi hj)
  have R : k - a ≤ e % d := by
    by_cases full : k = a
    · omega
    have := Single.space inc (i:=a) (j:=k-1) (by omega) (by omega)
    have := C a (by omega)
    have := bound (k-1) (by omega)
    omega
  apply Single.fit (by omega : 0 < D) shape
  · rw [Nat.mod_eq_of_lt (by omega : e < D)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : e < D)]
    exact Nat.le_trans R (Nat.mod_le _ _)

private theorem replace_head {m d D e : Nat} {p : Nat → Nat} {w W : List Nat}
    (hd : d = D ∨ e + m ≤ D)
    (tail : ∀ {k : Nat} {q : Nat → Nat}, k ≤ m →
      Emb k q w.sum (blocks e w) → Emb k q W.sum (blocks e W))
    (h : Emb m p (d :: w).sum (blocks e (d :: w))) :
    Emb m p (D :: W).sum (blocks e (D :: W)) := by
  simp only [blocks, List.sum_cons] at h ⊢
  obtain ⟨k, hk, left, right, glue⟩ := Assign.split_join h
  refine glue ?_ (tail (by omega) right)
  rcases hd with rfl | big
  · exact left
  exact long_block (by omega) left

/-- The entire clipped word gives exactly the same answer. -/
theorem clip {m e T : Nat} {p : Nat → Nat} {w : List Nat} (hT : e + m ≤ T) :
    Emb m p w.sum (blocks e w) ↔
      Emb m p (w.map (fun d => min d T)).sum (blocks e (w.map (fun d => min d T))) := by
  induction w generalizing m p with
  | nil => exact Iff.rfl
  | cons d w ih =>
    simp only [List.map_cons]
    constructor
    · apply replace_head (by omega)
      intro k q hk
      exact (ih (m := k) (p := q) (by omega)).mp
    · apply replace_head (by omega)
      intro k q hk
      exact (ih (m := k) (p := q) (by omega)).mpr

private theorem prepend {m e : Nat} {p : Nat → Nat} {w : List Nat} (d : Nat)
    (h : Emb m p w.sum (blocks e w)) :
    Emb m p (d :: w).sum (blocks e (d :: w)) := by
  obtain ⟨f, bound, inc, order⟩ := h
  simp only [List.sum_cons, blocks]
  refine ⟨fun i => d + f i, fun i hi => Nat.add_lt_add_left (bound i hi) d,
    fun i j ij hj => Nat.add_lt_add_left (inc i j ij hj) d, ?_⟩
  intro i j hi hj
  simp only [join, ite_eq_right (by omega : ¬d + f i < d),
    ite_eq_right (by omega : ¬d + f j < d), Nat.add_sub_cancel_left]
  have := order i j hi hj
  omega

/-- Inserting unused blocks cannot destroy an occurrence. -/
theorem lift_sublist {m e : Nat} {p : Nat → Nat} {v w : List Nat}
    (sub : v.Sublist w) (h : Emb m p v.sum (blocks e v)) :
    Emb m p w.sum (blocks e w) := by
  induction sub generalizing m p with
  | slnil => exact h
  | cons d _ ih => exact prepend d (ih h)
  | cons_cons d _ ih => exact replace_head (.inl rfl) (fun _ => ih) h

/-- An occurrence uses at most one block per pattern entry. -/
theorem thin {m e : Nat} {p : Nat → Nat} {w : List Nat}
    (h : Emb m p w.sum (blocks e w)) :
    ∃ v : List Nat, v.length ≤ m ∧ v.Sublist w ∧ Emb m p v.sum (blocks e v) := by
  induction w generalizing m p with
  | nil => exact ⟨[], by simp, .slnil, h⟩
  | cons d w ih =>
    simp only [List.sum_cons, blocks] at h
    obtain ⟨k, hk, left, right, glue⟩ := Assign.split_join h
    obtain ⟨v, len, sub, emb⟩ := ih right
    by_cases zero : k = 0
    · subst k
      exact ⟨v, by omega, .cons d sub, by simpa using emb⟩
    refine ⟨d :: v, by simp only [List.length_cons]; omega, .cons_cons d sub, ?_⟩
    simp only [List.sum_cons, blocks]
    exact glue left emb

/-- The finite test for one exponent-pattern pair. -/
theorem short_test {m e T : Nat} {p : Nat → Nat} {w : List Nat} (hT : e + m ≤ T) :
    Emb m p w.sum (blocks e w) ↔
      ∃ v : List Nat, v.length ≤ m ∧ v.Sublist (w.map (fun d => min d T)) ∧
        Emb m p v.sum (blocks e v) := by
  rw [clip hT]
  exact ⟨thin, fun ⟨_, _, sub, h⟩ => lift_sublist sub h⟩

/-- A state records membership in the set of short words already seen. -/
abbrev State := List Nat → Prop

def initial : State := fun v => v = []

def step (M T : Nat) (s : State) (d : Nat) : State :=
  fun v => s v ∨ ∃ u, s u ∧ u.length < M ∧ v = u ++ [min d T]

def run (M T : Nat) (w : List Nat) : State :=
  w.foldl (step M T) initial

theorem start (M T : Nat) : run M T [] = initial := rfl

theorem advance (M T : Nat) (w : List Nat) (d : Nat) :
    run M T (w ++ [d]) = step M T (run M T w) d := by
  simp [run, List.foldl_append]

theorem inflationary (M T : Nat) (s : State) (d : Nat) :
    ∀ v, s v → step M T s d v := fun _ h => .inl h

/-- All sufficiently large letters induce the same transition. -/
theorem constant_tail (M T : Nat) (s : State) {d : Nat} (hd : T ≤ d) :
    step M T s d = step M T s T := by
  unfold step
  rw [Nat.min_eq_right hd, Nat.min_self]

private theorem singleton_tail {v w : List Nat} {d : Nat} :
    v.Sublist (w ++ [d]) ↔ v.Sublist w ∨ ∃ u, u.Sublist w ∧ v = u ++ [d] := by
  constructor
  · intro sub
    obtain ⟨u, t, rfl, su, st⟩ := List.sublist_append_iff.mp sub
    rcases List.sublist_cons_iff.mp st with empty | ⟨r, rfl, sr⟩
    · rw [List.sublist_nil.mp empty, List.append_nil]
      exact .inl su
    · rw [List.sublist_nil.mp sr]
      exact .inr ⟨u, su, rfl⟩
  · rintro (sub | ⟨u, su, rfl⟩)
    · exact sub.trans (List.sublist_append_left w [d])
    · exact su.append_right [d]

/-- Every stored word is an actual subsequence, and every eligible
subsequence is stored. -/
theorem run_spec (M T : Nat) (w v : List Nat) :
    run M T w v ↔ v.length ≤ M ∧ v.Sublist (w.map (fun d => min d T)) := by
  suffices ∀ u : List Nat, ∀ t : List Nat, run M T u.reverse t ↔
      t.length ≤ M ∧ t.Sublist (u.reverse.map (fun d => min d T)) by
    simpa using this w.reverse v
  intro u
  induction u with
  | nil =>
    intro t
    simp only [List.reverse_nil, start, initial, List.map_nil, List.sublist_nil]
    exact ⟨fun h => ⟨by simp [h], h⟩, fun h => h.2⟩
  | cons d u ih =>
    intro t
    rw [List.reverse_cons, advance, List.map_append]
    simp only [List.map_cons, List.map_nil, singleton_tail, step, ih]
    constructor
    · rintro (⟨len, sub⟩ | ⟨y, ⟨_, sub⟩, len, rfl⟩)
      · exact ⟨len, .inl sub⟩
      · exact ⟨by simp; omega, .inr ⟨y, sub, rfl⟩⟩
    · rintro ⟨len, sub | ⟨y, sub, rfl⟩⟩
      · exact .inl ⟨len, sub⟩
      · simp at len
        exact .inr ⟨y, ⟨by omega, sub⟩, by omega, rfl⟩

/-- All words of length at most M with letters between zero and T. -/
def words : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | M+1, T => [] :: (List.range (T+1)).flatMap fun d => (words M T).map (d :: ·)

theorem mem_words {M T : Nat} {v : List Nat} :
    v ∈ words M T ↔ v.length ≤ M ∧ ∀ d ∈ v, d ≤ T := by
  induction M generalizing v with
  | zero => cases v <;> simp [words]
  | succ M ih =>
    cases v with
    | nil => simp [words]
    | cons d u =>
      simp only [words, List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap,
        List.mem_range, List.mem_map, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨x, hx, v, hv, rfl, rfl⟩
        obtain ⟨len, bounds⟩ := ih.mp hv
        refine ⟨by omega, ?_⟩
        rintro a (rfl | ha)
        · omega
        exact bounds _ ha
      · rintro ⟨len, bounds⟩
        have := bounds d (.inl rfl)
        exact ⟨d, by omega, u, ih.mpr ⟨by omega, fun a ha => bounds a (.inr ha)⟩, rfl, rfl⟩

/-- Enumerate all subsets as membership predicates. -/
def subsets : List (List Nat) → List State
  | [] => [fun _ => False]
  | x :: xs => subsets xs ++ (subsets xs).map (fun s v => v = x ∨ s v)

theorem mem_subsets {s : State} {xs : List (List Nat)} :
    s ∈ subsets xs ↔ ∀ v, s v → v ∈ xs := by
  induction xs generalizing s with
  | nil =>
    rw [subsets, List.mem_singleton]
    constructor
    · rintro rfl v h
      exact False.elim h
    · intro empty
      funext v
      exact propext ⟨fun h => List.not_mem_nil (empty v h), False.elim⟩
  | cons x xs ih =>
    rw [subsets, List.mem_append, List.mem_map]
    constructor
    · rintro (old | ⟨t, ht, rfl⟩)
      · exact fun v hv => List.mem_cons_of_mem x (ih.mp old v hv)
      · rintro v (rfl | hv)
        · exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (ih.mp ht v hv)
    intro bound
    by_cases hx : s x
    · let t : State := fun v => s v ∧ v ≠ x
      refine .inr ⟨t, ih.mpr ?_, ?_⟩
      · exact fun v hv => (List.mem_cons.mp (bound v hv.1)).resolve_left hv.2
      · funext v
        apply propext
        constructor
        · rintro (rfl | hv)
          · exact hx
          exact hv.1
        · intro hv
          by_cases eq : v = x
          · exact .inl eq
          exact .inr ⟨hv, eq⟩
    · refine .inl (ih.mpr ?_)
      intro v hv
      exact (List.mem_cons.mp (bound v hv)).resolve_left (fun he => hx (he ▸ hv))

def states (M T : Nat) := subsets (words M T)

theorem finite_states (M T : Nat) : ∀ w, run M T w ∈ states M T := by
  intro w
  apply mem_subsets.mpr
  intro v hv
  obtain ⟨len, sub⟩ := (run_spec M T w v).mp hv
  refine mem_words.mpr ⟨len, fun d hd => ?_⟩
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp (sub.subset hd)
  exact Nat.min_le_right _ _

theorem closed {M T : Nat} {s : State} (hs : s ∈ states M T) (d : Nat) :
    step M T s d ∈ states M T := by
  have bound := mem_subsets.mp hs
  apply mem_subsets.mpr
  rintro v (old | ⟨u, hu, len, rfl⟩)
  · exact bound v old
  refine mem_words.mpr ⟨by simp; omega, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with earlier | last
  · exact (mem_words.mp (bound u hu)).2 x earlier
  rw [List.mem_singleton.mp last]
  exact Nat.min_le_right _ _

/-- Geometric sum giving the length of the word list. -/
def capacity : Nat → Nat → Nat
  | 0, _ => 1
  | M+1, T => (T+1) * capacity M T + 1

theorem states_length (M T : Nat) : (states M T).length = 2 ^ capacity M T := by
  have ws : (words M T).length = capacity M T := by
    induction M with
    | zero => rfl
    | succ M ih =>
      simp only [words, capacity, List.length_cons, List.length_flatMap, List.length_map,
        List.map_const', List.sum_replicate_nat, List.length_range, ih]
  unfold states
  rw [← ws]
  generalize words M T = xs
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [subsets, List.length_append, List.length_map, List.length_cons, ih,
      Nat.pow_succ, Nat.mul_two]

/-- A test prohibits a pattern of size m at exponent e. -/
structure Constraint where
  m : Nat
  e : Nat
  p : Nat → Nat

def accepts (cs : List Constraint) (s : State) : Prop :=
  ∀ c ∈ cs, ∀ v, s v → ¬ Emb c.m c.p v.sum (blocks c.e v)

/-- Rejection in any state persists under all later transitions. -/
theorem absorbing_rejection (cs : List Constraint) (M T : Nat) (s : State) (d : Nat)
    (h : ¬ accepts cs s) : ¬ accepts cs (step M T s d) :=
  fun ok => h fun c hc v hv => ok c hc v (inflationary M T s d v hv)

/-- The state recognizes every chain subject to the two bounds, with no
restriction on the length of the input. -/
theorem recognizes (cs : List Constraint) (M T : Nat)
    (h : ∀ c ∈ cs, c.m ≤ M ∧ c.e + c.m ≤ T) (w : List Nat) :
    accepts cs (run M T w) ↔ ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w) := by
  constructor
  · intro ok c hc occurs
    obtain ⟨size, cap⟩ := h c hc
    obtain ⟨v, len, sub, emb⟩ := (short_test cap).mp occurs
    exact ok c hc v ((run_spec M T w v).mpr ⟨Nat.le_trans len size, sub⟩) emb
  · intro avoid c hc v here occurs
    have sub := ((run_spec M T w v).mp here).2
    exact avoid c hc ((clip (h c hc).2).mpr (lift_sublist sub occurs))

/-- Compute simultaneous bounds, including for an empty chain. -/
def limits : List Constraint → Nat × Nat
  | [] => (0, 0)
  | c :: cs => (max c.m (limits cs).1, max (c.e + c.m) (limits cs).2)

theorem recognizes_all (cs : List Constraint) (w : List Nat) :
    accepts cs (run (limits cs).1 (limits cs).2 w) ↔
      ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w) := by
  apply recognizes
  induction cs with
  | nil => simp
  | cons c cs ih =>
    intro a ha
    simp only [limits]
    rcases List.mem_cons.mp ha with rfl | old
    · omega
    have := ih a old
    omega

end Automaton
end
section
-- Loops.lean
/-!
Strengthened automaton for positive compositions. On reading a block,
store the option of using just one point of it. This does not change
recognition. It forces each nonempty set of self-loop lengths to contain
one, which controls the period in enumeration.
-/
namespace Loops

open Model

abbrev State := Automaton.State
abbrev Constraint := Automaton.Constraint
abbrev initial := Automaton.initial
abbrev accepts := Automaton.accepts
abbrev states := Automaton.states

def step (M T : Nat) (s : State) (d : Nat) : State :=
  fun v => Automaton.step M T s d v ∨ Automaton.step M T s 1 v

def run (M T : Nat) (w : List Nat) : State := w.foldl (step M T) initial

theorem start (M T : Nat) : run M T [] = initial := rfl

theorem advance (M T : Nat) (w : List Nat) (d : Nat) :
    run M T (w ++ [d]) = step M T (run M T w) d := by
  simp [run, List.foldl_append]

theorem inflationary (M T : Nat) (s : State) (d : Nat) :
    ∀ v, s v → step M T s d v := fun _ h => .inl (.inl h)

theorem closed {M T : Nat} {s : State} (hs : s ∈ states M T) (d : Nat) :
    step M T s d ∈ states M T := by
  apply Automaton.mem_subsets.mpr
  rintro v (actual | unit)
  · exact Automaton.mem_subsets.mp (Automaton.closed hs d) v actual
  · exact Automaton.mem_subsets.mp (Automaton.closed hs 1) v unit

theorem finite_states (M T : Nat) : ∀ w, run M T w ∈ states M T := by
  suffices ∀ u : List Nat, run M T u.reverse ∈ states M T by
    intro w
    simpa using this w.reverse
  intro u
  induction u with
  | nil => exact Automaton.finite_states M T []
  | cons d u ih =>
    rw [List.reverse_cons, advance]
    exact closed ih d

theorem contains_empty (M T : Nat) (w : List Nat) : run M T w [] := by
  suffices ∀ u : List Nat, run M T u.reverse [] by simpa using this w.reverse
  intro u
  induction u with
  | nil => exact rfl
  | cons d u ih =>
    rw [List.reverse_cons, advance]
    exact inflationary _ _ _ _ _ ih

theorem constant_tail (M T : Nat) (s : State) {d : Nat} (hd : T ≤ d) :
    step M T s d = step M T s T := by
  unfold step
  rw [Automaton.constant_tail M T s hd]

theorem absorbing_rejection (cs : List Constraint) (M T : Nat) (s : State) (d : Nat)
    (h : ¬ accepts cs s) : ¬ accepts cs (step M T s d) :=
  fun ok => h fun c hc v hv => ok c hc v (inflationary M T s d v hv)

/-- The singleton alternative is present in every transition. -/
theorem one_loop {M T : Nat} {s : State} {d : Nat} (h : step M T s d = s) :
    step M T s 1 = s := by
  funext v
  apply propext
  refine ⟨?_, inflationary _ _ _ _ _⟩
  intro hit
  have now : step M T s d v := .inr (hit.elim id id)
  rwa [h] at now

open Classical in
noncomputable def missing (s : State) (xs : List (List Nat)) :=
  xs.filter fun v => decide (¬ s v)

/-- Count unrecorded words in the fixed finite alphabet of tests. -/
noncomputable def rank (M T : Nat) (s : State) : Nat :=
  (missing s (Automaton.words M T)).length

private theorem fewer {s t : State} (incl : ∀ v, s v → t v) (xs : List (List Nat)) :
    (missing t xs).Sublist (missing s xs) := by
  classical
  unfold missing
  induction xs with
  | nil => exact .slnil
  | cons v xs ih =>
    by_cases hit : s v
    · simpa [hit, incl v hit] using ih
    by_cases new : t v
    · simpa [hit, new] using ih.cons v
    simpa [hit, new] using ih.cons_cons v

/-- A strict transition decreases the number of unrecorded words. -/
theorem rank_drop {M T : Nat} {s : State} {d : Nat} (hs : s ∈ states M T)
    (hne : step M T s d ≠ s) : rank M T (step M T s d) < rank M T s := by
  classical
  have sub := fewer (inflationary M T s d) (Automaton.words M T)
  unfold rank
  apply Nat.lt_of_le_of_ne sub.length_le
  intro eq
  have same := sub.eq_of_length eq
  apply hne
  funext v
  apply propext
  refine ⟨?_, inflationary _ _ _ _ _⟩
  intro hv
  apply Classical.byContradiction
  intro old
  have existsWord := Automaton.mem_subsets.mp (closed hs d) v hv
  have hm : v ∈ missing s (Automaton.words M T) :=
    List.mem_filter.mpr ⟨existsWord, decide_eq_true old⟩
  rw [← same] at hm
  exact of_decide_eq_true (List.mem_filter.mp hm).2 hv

/-- A shortened word can use a singleton in place of any positive block. -/
private inductive Short : List Nat → List Nat → Prop where
  | nil : Short [] []
  | cons {d D v u} : (d = D ∨ d = 1 ∧ 0 < D) → Short v u → Short (d :: v) (D :: u)

private theorem Short.length {v u : List Nat} (h : Short v u) :
    v.length = u.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem Short.snoc {v u : List Nat} (h : Short v u) {d D : Nat}
    (last : d = D ∨ d = 1 ∧ 0 < D) : Short (v ++ [d]) (u ++ [D]) := by
  induction h with
  | nil => exact .cons last .nil
  | cons step _ ih => exact .cons step ih

private theorem unit_emb {m e D : Nat} {p : Nat → Nat} (pos : 0 < D)
    (hit : Emb m p 1 (rot 1 e)) : Emb m p D (rot D e) := by
  obtain ⟨f, bound, inc, _⟩ := hit
  have small : m ≤ 1 := by
    apply Nat.le_of_not_gt
    intro big
    have := bound 1 big
    have := inc 0 1 (by omega) big
    omega
  refine ⟨id, ?_, fun i j ij _ => ij, ?_⟩
  · intro i hi
    exact Nat.lt_of_lt_of_le hi (by omega)
  intro i j hi hj
  have same : i = j := by omega
  subst j
  simp

private theorem Short.lift {v u : List Nat} (h : Short v u) {m e : Nat}
    {p : Nat → Nat} (hit : Emb m p v.sum (blocks e v)) : Emb m p u.sum (blocks e u) := by
  induction h generalizing m p with
  | nil => exact hit
  | cons head _ ih =>
    simp only [List.sum_cons, blocks] at hit ⊢
    obtain ⟨_, _, left, right, glue⟩ := Assign.split_join hit
    refine glue ?_ (ih right)
    rcases head with rfl | ⟨rfl, pos⟩
    · exact left
    exact unit_emb pos left

private theorem weaken_step {M T : Nat} {s t : State} {d : Nat} (h : ∀ v, s v → t v) :
    ∀ v, Automaton.step M T s d v → step M T t d v := by
  rintro v (old | ⟨u, earlier, len, rfl⟩)
  · exact .inl (.inl (h v old))
  exact .inl (.inr ⟨u, h u earlier, len, rfl⟩)

/-- The two runs agree up to block shortening. -/
private theorem compare_runs (M T : Nat) (w : List Nat) (ht : 0 < T)
    (hw : ∀ d ∈ w, 0 < d) :
    (∀ v, Automaton.run M T w v → run M T w v) ∧
    (∀ v, run M T w v → ∃ u, Automaton.run M T w u ∧ Short v u) := by
  suffices ∀ x : List Nat, (∀ d ∈ x, 0 < d) →
      (∀ v, Automaton.run M T x.reverse v → run M T x.reverse v) ∧
      (∀ v, run M T x.reverse v → ∃ u, Automaton.run M T x.reverse u ∧ Short v u) by
    simpa using this w.reverse (by simpa using hw)
  intro x
  induction x with
  | nil =>
    intro _
    refine ⟨fun _ h => h, ?_⟩
    intro v hv
    change v = [] at hv
    subst v
    exact ⟨[], rfl, .nil⟩
  | cons d x ih =>
    intro hx
    rw [List.reverse_cons, advance, Automaton.advance]
    obtain ⟨sub, lift⟩ := ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
    refine ⟨weaken_step sub, ?_⟩
    have hd := hx d List.mem_cons_self
    have expand : ∀ b, b = d ∨ b = 1 →
        ∀ v, Automaton.step M T (run M T x.reverse) b v →
        ∃ u, Automaton.step M T (Automaton.run M T x.reverse) d u ∧ Short v u := by
      rintro b hb v (old | ⟨y, earlier, len, rfl⟩)
      · obtain ⟨u, hu, le⟩ := lift v old
        exact ⟨u, .inl hu, le⟩
      obtain ⟨u, hu, le⟩ := lift y earlier
      refine ⟨u ++ [min d T], .inr ⟨u, hu, le.length ▸ len, rfl⟩, le.snoc ?_⟩
      rcases hb with rfl | rfl
      · exact .inl rfl
      exact .inr ⟨by omega, by omega⟩
    rintro v (actual | unit)
    · exact expand d (.inl rfl) v actual
    exact expand 1 (.inr rfl) v unit

theorem recognizes (cs : List Constraint) (M T : Nat)
    (h : ∀ c ∈ cs, c.m ≤ M ∧ c.e + c.m ≤ T) (w : List Nat)
    (hT : 0 < T) (hw : ∀ d ∈ w, 0 < d) :
    accepts cs (run M T w) ↔ ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w) := by
  rw [← Automaton.recognizes cs M T h w]
  obtain ⟨sub, lift⟩ := compare_runs M T w hT hw
  constructor
  · exact fun ok c hc v hv => ok c hc v (sub v hv)
  intro ok c hc v here hit
  obtain ⟨u, hu, le⟩ := lift v here
  exact ok c hc u hu (le.lift hit)

/-- At least one constraint is violated on some positive block word. -/
def Effective (cs : List Constraint) : Prop :=
  ∃ c ∈ cs, ∃ w : List Nat, (∀ d ∈ w, 0 < d) ∧ Emb c.m c.p w.sum (blocks c.e w)

/-- Replace every used block by an equally large universal block. -/
theorem uniform_word {m e T : Nat} {p : Nat → Nat} {w : List Nat}
    (hT : e + m ≤ T) (hit : Emb m p w.sum (blocks e w)) :
    Emb m p (List.replicate w.length T).sum (blocks e (List.replicate w.length T)) := by
  induction w generalizing m p with
  | nil => exact hit
  | cons d w ih =>
    simp only [List.length_cons, List.replicate_succ, List.sum_cons, blocks] at hit ⊢
    obtain ⟨k, hk, left, right, glue⟩ := Assign.split_join hit
    exact glue (Automaton.long_block (by omega) left) (ih (by omega) right)

/-- A loop above the cutoff creates every all-T word of admissible length. -/
theorem repeat_tail {M T : Nat} {s : State} {d : Nat} (hd : T ≤ d) (empty : s [])
    (loop : step M T s d = s) : ∀ n ≤ M, s (List.replicate n T) := by
  rw [constant_tail M T s hd] at loop
  intro n
  induction n with
  | zero => exact fun _ => empty
  | succ n ih =>
    intro hn
    have next : step M T s T (List.replicate (n+1) T) :=
      .inl (.inr ⟨List.replicate n T, ih (by omega),
        by rw [List.length_replicate]; omega, by rw [List.replicate_succ', Nat.min_self]⟩)
    rwa [loop] at next

/-- No safe state containing the empty word can have a tail loop if the
test family forbids anything. This also covers unreachable such states. -/
theorem no_tail_loop {cs : List Constraint} {M T : Nat}
    (bounds : ∀ c ∈ cs, c.m ≤ M ∧ c.e + c.m ≤ T) (eff : Effective cs)
    {s : State} (empty : s []) (safe : accepts cs s) {d : Nat} (hd : T ≤ d) :
    step M T s d ≠ s := by
  intro loop
  obtain ⟨c, hc, w, _, hit⟩ := eff
  obtain ⟨v, len, _, small⟩ := Automaton.thin hit
  obtain ⟨size, cap⟩ := bounds c hc
  exact safe c hc _ (repeat_tail hd empty loop v.length (Nat.le_trans len size))
    (uniform_word cap small)

theorem reachable_no_tail_loop {cs : List Constraint} {M T : Nat}
    (bounds : ∀ c ∈ cs, c.m ≤ M ∧ c.e + c.m ≤ T) (eff : Effective cs)
    {w : List Nat} (safe : accepts cs (run M T w)) {d : Nat} (hd : T ≤ d) :
    step M T (run M T w) d ≠ run M T w :=
  no_tail_loop bounds eff (contains_empty M T w) safe hd

end Loops
end
section
-- Alphabet.lean
/-!
Maximal safe alphabets. Every length absent from a maximal alphabet has
a separating two-run test at an exponent from the original chain.
-/
namespace Alphabet

open Model
open Automaton (Constraint)

def Safe (cs : List Constraint) (D : List Nat) : Prop :=
  ∀ w : List Nat, (∀ d ∈ w, d ∈ D) → ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w)

/-- If the two runs both fit, the entire smaller rotation embeds. -/
theorem dominates {c d e : Nat} (hc : 0 < c) (hd : 0 < d)
    (low : e % c ≤ e % d) (high : c - e % c ≤ d - e % d) :
    Emb c (rot c e) d (rot d e) := by
  have h := Nat.mod_lt e hc
  apply Single.fit (a := c - e % c) hd _ high (by omega)
  intro i j hi hj
  exact Single.cmp (d:=c) (e:=e) (f:=id) (fun _ h => h)
    (fun _ _ h _ => h) (fun _ _ => Iff.rfl) hi hj

private theorem compose {m n k : Nat} {p q r : Nat → Nat}
    (h : Emb m p n q) (h' : Emb n q k r) : Emb m p k r := by
  obtain ⟨f,hf,if',of'⟩ := h
  obtain ⟨g,hg,ig,og⟩ := h'
  exact ⟨g ∘ f, fun i hi => hg _ (hf i hi),
    fun i j hij hj => ig _ _ (if' i j hij hj) (hf j hj),
    fun i j hi hj => (of' i j hi hj).trans (og _ _ (hf i hi) (hf j hj))⟩

/-- A block fixed by the chosen exponent can be expanded into singletons. -/
private theorem ones (e c : Nat) (w : List Nat) (i : Nat) :
    blocks e (List.replicate c 1 ++ w) i =
      if i < c then i else c + blocks e w (i-c) := by
  induction c generalizing i with
  | zero => simp
  | succ c ih =>
    rw [List.replicate_succ,List.cons_append,blocks,join]
    by_cases h : i < 1
    · rw [ite_eq_left h,ite_eq_left (by omega : i < c+1),rot,Nat.mod_one]
      omega
    rw [ite_eq_right h,ih]
    split
    · rw [ite_eq_left (by omega : i < c+1)]; omega
    · rw [ite_eq_right (by omega : ¬ i < c+1),Nat.sub_sub,Nat.add_comm 1 c]
      omega

private theorem replace_fixed {m c e : Nat} {p : Nat → Nat} {w : List Nat}
    (hr : e % c = 0)
    (h : Emb m p (c+w.sum) (join c (rot c e) (blocks e w))) :
    Emb m p (List.replicate c 1 ++ w).sum (blocks e (List.replicate c 1 ++ w)) := by
  have eq : blocks e (List.replicate c 1 ++ w) = join c (rot c e) (blocks e w) := by
    funext i
    rw [ones,join]
    split
    · next hi =>
      rw [Single.formula hi,hr]
      simp [hi]
    · rfl
  simpa only [eq,List.sum_append,List.sum_replicate_nat,Nat.mul_one] using h

private theorem find_alternative {D : List Nat} {c e : Nat} (hr : 0 < e % c)
    (none : ¬ Spectrum.Witness D c e) :
    ∃ d ∈ D, e % c ≤ e % d ∧ c - e % c ≤ d - e % d := by
  apply Classical.byContradiction
  intro h
  apply none
  refine ⟨hr,?_⟩
  intro d hd
  have hn : ¬ (e % c ≤ e % d ∧ c - e % c ≤ d - e % d) := fun a => h ⟨d,hd,a⟩
  omega

/-- Replacements may depend on the exponent. All the pieces used by
one occurrence are transferred at that same exponent. -/
theorem replace_word {D : List Nat} {N c e : Nat} (hD : Spectrum.Data D N)
    (hc : 0 < c) (none : ¬ Spectrum.Witness D c e)
    {m : Nat} {p : Nat → Nat} {w : List Nat} (hw : ∀ d ∈ w, d ∈ c::D)
    (h : Emb m p w.sum (blocks e w)) :
    ∃ v : List Nat, (∀ d ∈ v, d ∈ D) ∧ Emb m p v.sum (blocks e v) := by
  induction w generalizing m p with
  | nil => exact ⟨[],by simp,h⟩
  | cons b w ih =>
    rw [List.sum_cons,blocks] at h
    obtain ⟨k,_,hl,hr,glue⟩ := Assign.split_join h
    obtain ⟨v,hv,hit⟩ := ih (fun d hd => hw d (List.mem_cons_of_mem _ hd)) hr
    have add (d : Nat) (hd : d ∈ D) (left : Emb k p d (rot d e)) :
        ∃ u : List Nat, (∀ a ∈ u, a ∈ D) ∧ Emb m p u.sum (blocks e u) := by
      refine ⟨d::v,?_,?_⟩
      · exact List.forall_mem_cons.mpr ⟨hd,hv⟩
      rw [List.sum_cons,blocks]
      exact glue left hit
    rcases List.mem_cons.mp (hw b List.mem_cons_self) with rfl | hb
    · by_cases hz : e % b = 0
      · refine ⟨List.replicate b 1 ++ v,?_,replace_fixed hz (glue hl hit)⟩
        intro a ha
        rcases List.mem_append.mp ha with ones' | rest
        · have he := (List.mem_replicate.mp ones').2
          exact he.symm ▸ hD.1
        exact hv a rest
      obtain ⟨d,hd,h1,h2⟩ := find_alternative (by omega) none
      exact add d hd (compose hl (dominates hc (hD.2.2 d hd).1 h1 h2))
    exact add b hb hl

/-- In fact a separating exponent is already present in the original chain. -/
theorem witness_of_extension {cs : List Constraint} {D : List Nat} {N c : Nat}
    (hD : Spectrum.Data D N) (hs : Safe cs D) (hc : 0 < c)
    (hm : ¬ Safe cs (c::D)) :
    ∃ t ∈ cs, Spectrum.Witness D c t.e := by
  apply Classical.byContradiction
  intro no
  apply hm
  intro w hw t ht h
  have hn : ¬ Spectrum.Witness D c t.e := fun z => no ⟨t,ht,z⟩
  obtain ⟨v,hv,h'⟩ := replace_word hD hc hn hw h
  exact hs v hv t ht h'

/-- Reduce a separating exponent modulo the common finite search period.
Its residue modulo the missing length stays positive. -/
theorem criterion_of_maximal {cs : List Constraint} {D : List Nat} {N : Nat}
    (hD : Spectrum.Data D N) (hs : Safe cs D)
    (hm : ∀ c : Nat, 0 < c → c ∉ D → ¬ Safe cs (c::D)) : Spectrum.Criterion D N := by
  intro c hc hcN hgap
  obtain ⟨t,_,hr,hw⟩ := witness_of_extension hD hs hc (hm c hc hgap)
  have he := Nat.mod_mod_of_dvd t.e (Spectrum.dvd_period hc hcN)
  have le := Nat.mod_le (t.e % Spectrum.period N) c
  refine ⟨t.e % Spectrum.period N, by omega,
    Nat.le_of_lt (Nat.mod_lt _ (Spectrum.period_pos N)),by omega,?_⟩
  intro d hd
  obtain ⟨hp,hn⟩ := hD.2.2 d hd
  rw [he,Nat.mod_mod_of_dvd t.e (Spectrum.dvd_period hp hn)]
  exact hw d hd

/-- Every maximal safe alphabet satisfies the normalized separation test. -/
theorem normalized_of_maximal {cs : List Constraint} {D : List Nat} {N : Nat}
    (hD : Spectrum.Data D N) (hs : Safe cs D)
    (hm : ∀ c : Nat, 0 < c → c ∉ D → ¬ Safe cs (c::D)) : Spectrum.Normalized D N :=
  Spectrum.normalized_of_criterion hD (criterion_of_maximal hD hs hm)

end Alphabet
end
section
-- Series.lean
/-! Bivariate length and number-of-parts enumeration for finite automata.
The proof works with integer coefficients and polynomial shift operators.
All sums involve finitely many terms in each bidegree. -/
namespace Series

abbrev Seq := Nat → Nat → Int

variable {α : Type}

open Classical in
/-- Accepted compositions, generated in increasing order of the first part. -/
noncomputable def words (step : α → Nat → α) (accept : α → Prop) :
    α → Nat → Nat → List (List Nat)
  | s, n, 0 => if n = 0 ∧ accept s then [[]] else []
  | s, n, k+1 => (List.range n).flatMap fun i =>
      (words step accept (step s (i+1)) (n-(i+1)) k).map (List.cons (i+1))

theorem mem_words {step : α → Nat → α} {accept : α → Prop}
    {s : α} {n k : Nat} {w : List Nat} :
    w ∈ words step accept s n k ↔
    (∀ d ∈ w, 0 < d) ∧ w.sum = n ∧ w.length = k ∧ accept (w.foldl step s) := by
  induction k generalizing s n w with
  | zero =>
    rw [words]
    cases w with
    | nil => split <;> simp_all [eq_comm]
    | cons => split <;> simp
  | succ k ih =>
    rw [words,List.mem_flatMap]
    constructor
    · rintro ⟨i,hi,h⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      obtain ⟨hp,hs,hl,ha⟩ := ih.mp hv
      have := List.mem_range.mp hi
      simp only [List.forall_mem_cons, List.sum_cons, List.length_cons,List.foldl_cons]
      exact ⟨⟨by omega,hp⟩,by omega,by omega,ha⟩
    · cases w with
      | nil => simp
      | cons d v =>
        simp only [List.forall_mem_cons,List.sum_cons,List.length_cons,List.foldl_cons]
        rintro ⟨⟨hd,hp⟩,hs,hl,ha⟩
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        refine ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨v,?_,rfl⟩⟩
        exact ih.mpr ⟨hp,by omega,by omega,ha⟩

private theorem distinctHeads (f : Nat → List (List Nat)) (hf : ∀ i, (f i).Nodup)
    (xs : List Nat) (hx : xs.Nodup) :
    (xs.flatMap fun i => (f i).map (List.cons (i+1))).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hne,ht⟩ := List.nodup_cons.mp hx
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun a b hab e => hab (List.cons.inj e).2) (hf i),ih ht,?_⟩
    intro a ha b hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hb
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    intro he
    have hij : i = j := Nat.succ.inj (List.cons.inj he).1
    exact hne (hij.symm ▸ hj)

theorem words_nodup (step : α → Nat → α) (accept : α → Prop) (s : α) (n k : Nat) :
    (words step accept s n k).Nodup := by
  induction k generalizing n s with
  | zero => rw [words]; split <;> simp
  | succ k ih =>
    rw [words]
    exact distinctHeads (fun i => words step accept (step s (i+1)) (n-(i+1)) k)
      (fun i => ih _ _) _ List.nodup_range

noncomputable def count (step : α → Nat → α) (accept : α → Prop) (s : α) : Seq :=
  fun n k => ((words step accept s n k).length : Int)

/- Multiplication by a bivariate integer polynomial is generated by the
two coordinate shifts, the zero map, addition, subtraction and composition. -/
def zero : Seq := fun _ _ => 0
def delta : Seq := fun n k => if n = 0 ∧ k = 0 then 1 else 0
def plus (f g : Seq) : Seq := fun n k => f n k + g n k
def minus (f g : Seq) : Seq := fun n k => f n k - g n k
def shift (d b : Nat) (f : Seq) : Seq :=
  fun n k => if d ≤ n ∧ b ≤ k then f (n-d) (k-b) else 0

local infixl:65 " +ₛ " => plus
local infixl:65 " -ₛ " => minus

inductive Poly : (Seq → Seq) → Prop
  | zero : Poly (fun _ => Series.zero)
  | one : Poly id
  | mono (d b : Nat) : Poly (shift d b)
  | add {P Q} : Poly P → Poly Q → Poly (fun f => P f +ₛ Q f)
  | sub {P Q} : Poly P → Poly Q → Poly (fun f => P f -ₛ Q f)
  | mul {P Q} : Poly P → Poly Q → Poly (P ∘ Q)

def Normal (P : Seq → Seq) : Prop := Poly P ∧ ∀ f, P f 0 0 = f 0 0

private def Strict (P : Seq → Seq) : Prop := Poly P ∧ ∀ f, P f 0 0 = 0

/-- Q f = P where P,Q are polynomials and the constant coefficient of Q is one. -/
def Rational (f : Seq) : Prop :=
  ∃ Q P : Seq → Seq, Normal Q ∧ Poly P ∧ Q f = P delta

private theorem linear {P} (hp : Poly P) (f g : Seq) :
    P (f +ₛ g) = P f +ₛ P g ∧ P (f -ₛ g) = P f -ₛ P g := by
  induction hp generalizing f g with
  | zero => constructor <;> funext n k <;> simp [plus,minus,zero]
  | one => exact ⟨rfl,rfl⟩
  | mono d b =>
    constructor <;> funext n k <;> simp only [plus,minus,shift] <;> split <;> omega
  | add hp hq ih jh | sub hp hq ih jh =>
    specialize ih f g
    specialize jh f g
    constructor <;> funext n k <;>
      simp only [ih.1,ih.2,jh.1,jh.2,plus,minus] <;> omega
  | mul hp hq ih jh =>
    specialize jh f g
    simp only [Function.comp_apply,jh.1,jh.2]
    exact ih _ _

private theorem zeroMap {P} (hp : Poly P) : P zero = zero := by
  have h := (linear hp zero zero).2
  have he : zero -ₛ zero = zero := by funext n k; simp [minus,zero]
  rw [he] at h
  funext n k
  exact (congrFun (congrFun h n) k).trans (Int.sub_self _)

private theorem commuteMono {P} (hp : Poly P) (d b : Nat) (f : Seq) :
    P (shift d b f) = shift d b (P f) := by
  induction hp generalizing f with
  | zero => exact (zeroMap (.mono d b)).symm
  | one => rfl
  | mono i j =>
    funext n k
    simp only [shift]
    repeat' split
    all_goals try omega
    rw [Nat.sub_sub,Nat.sub_sub,Nat.sub_sub,Nat.sub_sub,Nat.add_comm i d,Nat.add_comm j b]
  | add hp hq ih jh =>
    dsimp only
    rw [ih,jh]
    exact (linear (.mono d b) _ _).1.symm
  | sub hp hq ih jh =>
    dsimp only
    rw [ih,jh]
    exact (linear (.mono d b) _ _).2.symm
  | mul hp hq ih jh => simp only [Function.comp_apply,jh,ih]

theorem commute {P Q} (hp : Poly P) (hq : Poly Q) (f : Seq) : P (Q f) = Q (P f) := by
  induction hq generalizing f with
  | zero => exact zeroMap hp
  | one => rfl
  | mono i j => exact commuteMono hp i j f
  | add hq hr ih jh => rw [(linear hp _ _).1,ih,jh]
  | sub hq hr ih jh => rw [(linear hp _ _).2,ih,jh]
  | mul hq hr ih jh => simp only [Function.comp_apply,ih,jh]

private theorem normMul {P Q} (hp : Normal P) (hq : Normal Q) : Normal (P ∘ Q) :=
  ⟨.mul hp.1 hq.1,fun f => (hp.2 _).trans (hq.2 f)⟩

private theorem ratAdd {f g} (hf : Rational f) (hg : Rational g) : Rational (f +ₛ g) := by
  obtain ⟨A,P,ha,hp,he⟩ := hf
  obtain ⟨B,Q,hb,hq,hf'⟩ := hg
  refine ⟨B ∘ A,_,normMul hb ha,.add (.mul hb.1 hp) (.mul ha.1 hq),?_⟩
  simp only [Function.comp_apply,(linear ha.1 f g).1,(linear hb.1 _ _).1,he]
  rw [commute hb.1 ha.1,hf']

private theorem ratPoly {f P} (hp : Poly P) (hf : Rational f) : Rational (P f) := by
  obtain ⟨A,Q,ha,hq,h⟩ := hf
  exact ⟨A,P ∘ Q,ha,.mul hp hq,(commute ha.1 hp f).trans (congrArg P h)⟩

private theorem ratSolve {f P} (hp : Normal P) (hf : Rational (P f)) : Rational f := by
  obtain ⟨A,Q,ha,hq,h⟩ := hf
  exact ⟨A ∘ P,Q,normMul ha hp,hq,h⟩

private theorem ratBase {P} (hp : Poly P) : Rational (P delta) :=
  ⟨id,P,⟨.one,fun _ => rfl⟩,hp,rfl⟩

/-- Right sides consist of a rational constant and polynomial multiples
with zero constant term of the as yet unknown series. -/
private inductive Lin (F : α → Seq) (xs : List α) : Seq → Prop
  | base {f} : Rational f → Lin F xs f
  | term {P s} : Strict P → s ∈ xs → Lin F xs (P (F s))
  | add {f g} : Lin F xs f → Lin F xs g → Lin F xs (f +ₛ g)

private theorem linPoly {F : α → Seq} {xs : List α} {f P} (hp : Poly P)
    (hf : Lin F xs f) : Lin F xs (P f) := by
  induction hf with
  | base h => exact .base (ratPoly hp h)
  | @term Q s hq hs =>
    have h : Strict (Q ∘ P) := ⟨.mul hq.1 hp,fun g => hq.2 (P g)⟩
    rw [commute hp hq.1]
    exact .term h hs
  | add _ _ ih jh => rw [(linear hp _ _).1]; exact .add ih jh

private theorem linRat {F : α → Seq} {xs : List α} {f}
    (hf : Lin F xs f) (hr : ∀ s ∈ xs, Rational (F s)) : Rational f := by
  induction hf with
  | base h => exact h
  | term hp hs => exact ratPoly hp.1 (hr _ hs)
  | add _ _ ih jh => exact ratAdd ih jh

private theorem splitLin {F : α → Seq} {xs : List α} {s f}
    (hf : Lin F (s::xs) f) :
    ∃ P g, Strict P ∧ Lin F xs g ∧ f = P (F s) +ₛ g := by
  have hzero : Strict (fun _ => zero) := ⟨.zero,fun _ => rfl⟩
  have left (g : Seq) : zero +ₛ g = g := by funext n k; simp [plus,zero]
  induction hf with
  | base hr => exact ⟨_,_,hzero,.base hr,(left _).symm⟩
  | @term Q t hq ht =>
    rcases List.mem_cons.mp ht with he | h
    · subst t
      refine ⟨Q,zero,hq,.base (ratBase .zero),?_⟩
      funext n k; simp [plus,zero]
    exact ⟨_,_,hzero,.term hq h,(left _).symm⟩
  | add _ _ ih jh =>
    obtain ⟨P,g,hp,hg,he⟩ := ih
    obtain ⟨Q,h,hq,hh,hf⟩ := jh
    refine ⟨_,_,⟨.add hp.1 hq.1,?_⟩,.add hg hh,?_⟩
    · intro a; simp [plus,hp.2,hq.2]
    rw [he,hf]
    funext n k
    simp only [plus]
    omega

/-- Fraction-free elimination. Multiplying an equation by a pivot of
constant coefficient one preserves the same condition at the next stage. -/
private theorem eliminate (F : α → Seq) (xs : List α)
    (sys : ∀ s ∈ xs, ∃ P, Normal P ∧ Lin F xs (P (F s))) :
    ∀ s ∈ xs, Rational (F s) := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    obtain ⟨A,ha,he⟩ := sys s (by simp)
    obtain ⟨B,g,hb,hg,he⟩ := splitLin he
    let D := fun f => A f -ₛ B f
    have hd : Normal D :=
      ⟨.sub ha.1 hb.1,fun f => by simp [D,minus,ha.2,hb.2]⟩
    have eq : D (F s) = g := by
      dsimp [D]
      rw [he]
      funext n k
      simp only [minus,plus]
      omega
    have tail : ∀ t ∈ xs, Rational (F t) := by
      apply ih
      intro t ht
      obtain ⟨P,hp,hr⟩ := sys t (by simp [ht])
      obtain ⟨C,r,hc,hr,he'⟩ := splitLin hr
      refine ⟨D ∘ P,normMul hd hp,?_⟩
      rw [Function.comp_apply,he',(linear hd.1 _ _).1,commute hd.1 hc.1,eq]
      exact .add (linPoly hc.1 hg) (linPoly hd.1 hr)
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact ratSolve hd (eq.symm ▸ linRat hg tail)
    exact tail t h

/-- Multiplication by 1-x. -/
def diff (f : Seq) : Seq := f -ₛ shift 1 0 f

private theorem normalDiff : Normal diff :=
  ⟨.sub .one (.mono 1 0),fun f => by simp [diff,minus,shift]⟩

private theorem diffInjective {f g : Seq} (h : diff f = diff g) : f = g := by
  funext n k
  induction n with
  | zero => simpa [diff,minus,shift] using congrFun (congrFun h 0) k
  | succ n ih =>
    have hh := congrFun (congrFun h (n+1)) k
    simp [diff,minus,shift,ih] at hh
    omega

/-- Sum of x^d y f(d) over positive d at most t. -/
def pieces (f : Nat → Seq) : Nat → Seq
  | 0 => zero
  | t+1 => pieces f t +ₛ shift (t+1) 1 (f (t+1))

/-- A sum with no fixed upper limit, locally finite in each bidegree. -/
def allParts (f : Nat → Seq) : Seq := fun n k => pieces f n n k

open Classical in
noncomputable def start (p : Prop) : Seq := if p then delta else zero

private theorem acceptedPrefix (step : α → Nat → α) (accept : α → Prop)
    (s : α) (n k m : Nat) (hm : m ≤ n) :
    (((List.range m).flatMap fun i =>
      (words step accept (step s (i+1)) (n-(i+1)) k).map
        (List.cons (i+1))).length : Int) =
    pieces (fun d => count step accept (step s d)) m n (k+1) := by
  induction m with
  | zero => simp [pieces,zero]
  | succ m ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,Int.natCast_add,ih (by omega)]
    simp [pieces,plus,shift,hm,count]

/-- The infinite first-part recurrence counts exactly the accepted words. -/
theorem first_part (step : α → Nat → α) (accept : α → Prop) (s : α) :
    count step accept s =
    start (accept s) +ₛ allParts (fun d => count step accept (step s d)) := by
  funext n k
  cases k with
  | zero =>
    have z (m : Nat) :
        pieces (fun d => count step accept (step s d)) m n 0 = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => simp [pieces,plus,shift,ih]
    simp only [plus,allParts,z,Int.add_zero,count,words,start]
    split <;> split <;> simp_all [delta,zero]
  | succ k =>
    have h : start (accept s) n (k+1) = 0 := by
      unfold start
      split <;> simp [delta,zero]
    simp only [plus,h,Int.zero_add,allParts,count,words]
    exact acceptedPrefix step accept s n k n (Nat.le_refl _)

private theorem atMost (f : Nat → Seq) (m n k : Nat) (hm : n ≤ m) :
    pieces f m n k = allParts f n k := by
  induction hm with
  | refl => rfl
  | @step m hm ih =>
    change n ≤ m at hm
    have h : ¬ m+1 ≤ n := by omega
    simp [pieces,plus,shift,h,ih]

private theorem shiftOne (d : Nat) (f : Seq) :
    shift 1 0 (shift d 1 f) = shift (d+1) 1 f := by
  funext n k
  simp only [shift,Nat.sub_zero]
  repeat' split
  all_goals try omega
  rw [Nat.sub_sub,Nat.add_comm 1 d]

private theorem telescoping (f : Nat → Seq) {T : Nat} (hT : 0 < T)
    (stable : ∀ d, T ≤ d → f d = f T) {m : Nat} (hm : T-1 ≤ m) :
    diff (pieces f m) +ₛ shift (m+1) 1 (f T) =
    diff (pieces f (T-1)) +ₛ shift T 1 (f T) := by
  induction hm with
  | refl => rw [Nat.sub_add_cancel hT]
  | @step m hm ih =>
    change T-1 ≤ m at hm
    rw [pieces,stable _ (by omega),(linear normalDiff.1 _ _).1,← ih]
    have h : diff (shift (m+1) 1 (f T)) =
        shift (m+1) 1 (f T) -ₛ shift (m+1+1) 1 (f T) := by
      rw [diff,shiftOne]
    rw [h]
    funext n k
    simp only [plus,minus, Nat.succ_eq_add_one]
    omega

/-- Exact removal of the common geometric tail. -/
theorem geometric (f : Nat → Seq) {T : Nat} (hT : 0 < T)
    (stable : ∀ d, T ≤ d → f d = f T) :
    diff (allParts f) = diff (pieces f (T-1)) +ₛ shift T 1 (f T) := by
  funext n k
  let m := n + T
  rw [← telescoping f hT stable (m:=m) (by dsimp [m]; omega)]
  have hm : n ≤ m := by dsimp [m]; omega
  have hz : ¬ m+1 ≤ n := by omega
  simp [diff,plus,minus,shift,hz,atMost f m n k hm,atMost f m (n-1) k (by omega)]

/-- The finite polynomial system. For each s the equation reads
(1-x)F_s = (1-x)([s final] + sum_{d=1}^{T-1} x^d y F_{step(s,d)})
             + x^T y F_{step(s,T)}. -/
def System (step : α → Nat → α) (accept : α → Prop) (states : List α)
    (T : Nat) (F : α → Seq) : Prop :=
  ∀ s ∈ states, diff (F s) =
    diff (start (accept s)) +ₛ
      (diff (pieces (fun d => F (step s d)) (T-1)) +ₛ shift T 1 (F (step s T)))

private theorem system_iff (step : α → Nat → α) (accept : α → Prop) (states : List α)
    (T : Nat) (hT : 0 < T)
    (stable : ∀ s ∈ states, ∀ d : Nat, T ≤ d → step s d = step s T)
    (F : α → Seq) :
    System step accept states T F ↔
      ∀ s ∈ states, F s = start (accept s) +ₛ allParts (fun d => F (step s d)) := by
  have eq (s : α) (hs : s ∈ states) :=
    geometric (fun d => F (step s d)) hT (fun d hd => congrArg F (stable s hs d hd))
  constructor
  · intro sys s hs
    apply diffInjective
    rw [(linear normalDiff.1 _ _).1,eq s hs]
    exact sys s hs
  intro h s hs
  exact (congrArg diff (h s hs)).trans
    (((linear normalDiff.1 _ _).1).trans (congrArg (plus _) (eq s hs)))

theorem count_system (step : α → Nat → α) (accept : α → Prop) (states : List α)
    (T : Nat) (hT : 0 < T)
    (stable : ∀ s ∈ states, ∀ d : Nat, T ≤ d → step s d = step s T) :
    System step accept states T (count step accept) :=
  (system_iff step accept states T hT stable _).mpr (fun s _ => first_part step accept s)

private theorem piecesCongr {f g : Nat → Seq} (m n k : Nat)
    (h : ∀ d, 0 < d → ∀ b, b < k → ∀ i, f d i b = g d i b) :
    pieces f m n k = pieces g m n k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [pieces,plus,shift,ih]
    split
    · rw [h _ (by omega) _ (by omega)]
    · rfl

/-- On a closed list of states the polynomial system has precisely the
coefficient array obtained by enumerating accepted compositions. -/
theorem system_unique (step : α → Nat → α) (accept : α → Prop) (states : List α)
    (T : Nat) (hT : 0 < T)
    (closed : ∀ s ∈ states, ∀ d : Nat, 0 < d → step s d ∈ states)
    (stable : ∀ s ∈ states, ∀ d : Nat, T ≤ d → step s d = step s T)
    (F : α → Seq) (sys : System step accept states T F) :
    ∀ s ∈ states, F s = count step accept s := by
  have h := (system_iff step accept states T hT stable _).mp sys
  intro s hs
  funext n k
  induction k using Nat.strongRecOn generalizing s n with
  | ind k ih =>
    rw [h s hs, first_part step accept s]
    simp only [plus,allParts]
    congr 1
    exact piecesCongr _ _ _ (fun d hd b hb i => ih b hb _ (closed s hs d hd) i)

private theorem linPieces (step : α → Nat → α) (F : α → Seq) (states : List α) (s : α)
    (closed : ∀ d, 0 < d → step s d ∈ states) (t : Nat) :
    Lin F states (pieces (fun d => F (step s d)) t) := by
  induction t with
  | zero => exact .base (ratBase .zero)
  | succ t ih =>
    rw [pieces]
    exact .add ih (.term ⟨.mono (t+1) 1,fun _ => by simp [shift]⟩
      (closed _ (by omega)))

/-- Any solution of the finite system on a closed set is rational.
This step is algebraic and does not require a tail hypothesis. -/
theorem system_rational (step : α → Nat → α) (accept : α → Prop) (states : List α)
    (T : Nat) (hT : 0 < T)
    (closed : ∀ s ∈ states, ∀ d : Nat, 0 < d → step s d ∈ states)
    (F : α → Seq) (sys : System step accept states T F) :
    ∀ s ∈ states, Rational (F s) := by
  apply eliminate F states
  intro s hs
  refine ⟨diff,normalDiff,?_⟩
  rw [sys s hs]
  have h : Rational (start (accept s)) := by
    unfold start
    split
    · exact ratBase .one
    exact ratBase .zero
  exact .add (.base (ratPoly normalDiff.1 h))
    (.add (linPoly normalDiff.1 (linPieces step F states s (closed s hs) _))
      (.term ⟨.mono T 1,fun _ => by simp [shift]⟩ (closed s hs _ hT)))

/-- Bivariate rationality for accepted positive compositions in an
automaton whose long part transitions stabilize at a common threshold. -/
theorem rational (step : α → Nat → α) (accept : α → Prop) (states : List α)
    (T : Nat) (hT : 0 < T)
    (closed : ∀ s ∈ states, ∀ d : Nat, 0 < d → step s d ∈ states)
    (stable : ∀ s ∈ states, ∀ d : Nat, T ≤ d → step s d = step s T)
    (s : α) (hs : s ∈ states) : Rational (count step accept s) :=
  system_rational step accept states T hT closed _ (count_system step accept states T hT stable) s hs

/- The constant term determines the diagonal of each polynomial multiplier
in the filtration by total degree. This also verifies that clearing
denominators in the definition of Rational never identifies two series. -/
private theorem diagonal {P} (hp : Poly P) (f g : Seq) (n k : Nat)
    (h : ∀ i j, i+j < n+k → f i j = g i j) :
    P f n k - P g n k = P delta 0 0 * (f n k - g n k) := by
  induction hp generalizing f g n k with
  | zero => simp [zero]
  | one => simp [delta]
  | mono d b =>
    by_cases hz : d = 0 ∧ b = 0
    · obtain ⟨rfl,rfl⟩ := hz
      simp [shift,delta]
    have hn : ¬ (d ≤ 0 ∧ b ≤ 0) := by omega
    simp only [shift,ite_eq_right hn,Int.zero_mul]
    split
    · rw [h _ _ (by omega),Int.sub_self]
    · rfl
  | add hp hq ih jh =>
    specialize ih f g n k h
    specialize jh f g n k h
    simp only [plus,Int.add_mul]
    omega
  | sub hp hq ih jh =>
    specialize ih f g n k h
    specialize jh f g n k h
    simp only [minus,Int.sub_mul]
    omega
  | @mul P Q hp hq ih jh =>
    have hh (i j : Nat) (hlt : i+j < n+k) : Q f i j = Q g i j := by
      have ht := jh f g i j (fun a b hab => h a b (by omega))
      rw [h i j hlt,Int.sub_self,Int.mul_zero] at ht
      omega
    have eq : P (Q delta) 0 0 = P delta 0 0 * Q delta 0 0 := by
      have e := ih (Q delta) zero 0 0 (by intros; omega)
      rw [zeroMap hp] at e
      simpa [zero] using e
    simp only [Function.comp_apply,ih (Q f) (Q g) n k hh,jh f g n k h,eq,Int.mul_assoc]

/-- Each normalized denominator acts injectively on all bivariate series. -/
theorem normal_injective {P} (hp : Normal P) : Function.Injective P := by
  intro f g he
  have every (m : Nat) : ∀ n k, n+k = m → f n k = g n k := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro n k e
      have h := diagonal hp.1 f g n k (fun i j hij => ih (i+j) (by omega) i j rfl)
      rw [he,hp.2] at h
      simp [delta] at h
      omega
  funext n k
  exact every (n+k) n k rfl

end Series
end
section
-- Enumeration.lean
/-!
Bivariate enumeration at the level of finite permutations. A one-line
record keeps exactly the values on the interval [0,n). In particular,
different extensions beyond n never create additional objects.
-/
namespace Enumeration

open Model
open Boundary (Permutes Avoids312 HeightAtLeastThree)
open Automaton (Constraint limits)

/-- The least point of an orbit is counted once, including fixed points. -/
def minimum (p : Nat → Nat) (i : Nat) : Prop := ∀ e, i ≤ power p e i

open Classical in
noncomputable def cycles (n : Nat) (p : Nat → Nat) : Nat :=
  ((List.range n).filter fun i => decide (minimum p i)).length

theorem cycles_congr {n : Nat} {p q : Nat → Nat}
    (h : ∀ e i, i < n → power p e i = power q e i) :
    cycles n p = cycles n q := by
  classical
  unfold cycles
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have he : minimum p i ↔ minimum q i := by
    unfold minimum
    simp only [h _ i (List.mem_range.mp hi)]
  simp only [he]

private theorem first_min {d i : Nat} (hi : i < d) (w : List Nat) :
    minimum (blocks 1 (d::w)) i ↔ i = 0 := by
  constructor
  · intro h
    have ht := h (d-i)
    rw [Decompose.power_blocks, blocks, join, ite_eq_left hi, rot,
      Nat.add_sub_of_le (by omega : i ≤ d), Nat.mod_self] at ht
    omega
  rintro rfl e
  exact Nat.zero_le _

private theorem later_min (d i : Nat) (w : List Nat) :
    minimum (blocks 1 (d::w)) (d+i) ↔ minimum (blocks 1 w) i := by
  unfold minimum
  simp only [Decompose.power_blocks]
  simp only [blocks,join,ite_eq_right (by omega : ¬ d+i < d),
    Nat.add_sub_cancel_left,Nat.add_le_add_iff_left]

private theorem only_first {d : Nat} (hd : 0 < d) :
    ((List.range d).filter fun i => decide (i = 0)) = [0] := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [List.range_succ_eq_map,List.filter_cons,List.filter_map]
  simp

/-- A positive block word has one orbit minimum in each part. -/
theorem cycles_blocks {w : List Nat} (hw : ∀ d ∈ w, 0 < d) :
    cycles w.sum (blocks 1 w) = w.length := by
  classical
  induction w with
  | nil => simp [cycles]
  | cons d w ih =>
    have hd := hw d List.mem_cons_self
    specialize ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    unfold cycles at ih ⊢
    rw [List.sum_cons,List.range_add,List.filter_append,List.filter_map,
      List.length_append,List.length_map]
    have he : ((List.range d).filter fun i => decide (minimum (blocks 1 (d::w)) i)) = [0] := by
      rw [← only_first hd]
      apply List.filter_congr
      intro i hi
      simp only [first_min (List.mem_range.mp hi)]
    simp only [he,List.length_cons,List.length_nil,Function.comp_def,later_min,ih]
    omega

theorem cycles_of_representation {n : Nat} {p : Nat → Nat} {w : List Nat}
    (hn : w.sum = n) (hw : ∀ d ∈ w, 0 < d)
    (h : ∀ e i, i < n → power p e i = blocks e w i) : cycles n p = w.length := by
  subst n
  have he (e i : Nat) (hi : i < w.sum) :
      power p e i = power (blocks 1 w) e i :=
    (h e i hi).trans (Decompose.power_blocks w e i).symm
  exact (cycles_congr he).trans (cycles_blocks hw)

def oneLine (n : Nat) (p : Nat → Nat) : List Nat := (List.range n).map p

theorem oneLine_eq {n : Nat} {p q : Nat → Nat} :
    oneLine n p = oneLine n q ↔ ∀ i, i < n → p i = q i := by
  simp only [oneLine,List.map_inj_left,List.mem_range]

def base (n : Nat) (p : Nat → Nat) : Prop :=
  Permutes n p ∧ Avoids312 n p ∧ ¬ HeightAtLeastThree n p

def avoids (cs : List Constraint) (n : Nat) (p : Nat → Nat) : Prop :=
  ∀ c ∈ cs, ¬ Emb c.m c.p n (power p c.e)

def size (cs : List Constraint) : Nat := (limits cs).1
def cutoff (cs : List Constraint) : Nat := max 1 (limits cs).2

theorem cutoff_pos (cs : List Constraint) : 0 < cutoff cs := by
  unfold cutoff
  omega

theorem bounds (cs : List Constraint) :
    ∀ c ∈ cs, c.m ≤ size cs ∧ c.e + c.m ≤ cutoff cs := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    intro b hb
    simp only [size,cutoff,limits] at ih ⊢
    rcases List.mem_cons.mp hb with rfl | ht
    · omega
    have := ih b ht
    omega

/-- Enumerate accepted words of total size n and exactly k parts. -/
noncomputable def accepted (cs : List Constraint) (n k : Nat) : List (List Nat) :=
  Series.words (Loops.step (size cs) (cutoff cs)) (Loops.accepts cs) Loops.initial n k

theorem mem_accepted {cs : List Constraint} {n k : Nat} {w : List Nat} :
    w ∈ accepted cs n k ↔
      (∀ d ∈ w, 0 < d) ∧ w.sum = n ∧ w.length = k ∧
      ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w) := by
  rw [accepted,Series.mem_words]
  constructor
  · rintro ⟨hw,hn,hk,ha⟩
    exact ⟨hw,hn,hk,(Loops.recognizes cs _ _ (bounds cs) w (cutoff_pos cs) hw).mp ha⟩
  rintro ⟨hw,hn,hk,ha⟩
  exact ⟨hw,hn,hk,(Loops.recognizes cs _ _ (bounds cs) w (cutoff_pos cs) hw).mpr ha⟩

/-- The list of one-line records from all accepted block words. -/
noncomputable def enumerate (cs : List Constraint) (n k : Nat) : List (List Nat) :=
  (accepted cs n k).map (fun w => oneLine n (blocks 1 w))

/-- Membership is tested against powers of the original permutation,
without any restrictions on its values outside the indicated interval. -/
theorem mem_enumerate {cs : List Constraint} {n k : Nat} {v : List Nat} :
    v ∈ enumerate cs n k ↔
      ∃ p, base n p ∧ cycles n p = k ∧ avoids cs n p ∧ oneLine n p = v := by
  rw [enumerate,List.mem_map]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨pos,rfl,len,ha⟩ := mem_accepted.mp hw
    obtain ⟨hp,h3,h2,he⟩ := Decompose.converse pos
    refine ⟨blocks 1 w, ⟨hp,h3,h2⟩, (cycles_blocks pos).trans len, ?_,rfl⟩
    intro c hc h
    exact ha c hc ((FiniteTests.same (fun i _ => he c.e i)).mp h)
  rintro ⟨p,⟨hp,h3,h2⟩,hk,ha,rfl⟩
  obtain ⟨w,hn,pos,he⟩ := Decompose.representation hp h3 h2
  refine ⟨w,mem_accepted.mpr ⟨pos,hn,(cycles_of_representation hn pos he).symm.trans hk,?_⟩,
    oneLine_eq.mpr (fun i hi => (he 1 i hi).symm)⟩
  intro c hc h
  rw [hn] at h
  exact ha c hc ((FiniteTests.same (he c.e)).mpr h)

/-- Distinct positive compositions produce distinct records. -/
theorem enumerate_nodup (cs : List Constraint) (n k : Nat) :
    (enumerate cs n k).Nodup := by
  rw [enumerate,List.Nodup,List.pairwise_map]
  have hwords : (accepted cs n k).Nodup := Series.words_nodup _ _ _ _ _
  apply List.Pairwise.imp_of_mem _ hwords
  intro v w hv hw hne he
  obtain ⟨pv,nv,_⟩ := mem_accepted.mp hv
  obtain ⟨pw,nw,_⟩ := mem_accepted.mp hw
  exact hne (Decompose.unique pv pw (nv.trans nw.symm)
    (fun i hi => oneLine_eq.mp he i (nv ▸ hi)))

/-- The coefficient of x^n y^k counts permutations of size n with k cycles. -/
noncomputable def counts (cs : List Constraint) : Series.Seq :=
  fun n k => ((enumerate cs n k).length : Int)

theorem transfer (cs : List Constraint) :
    counts cs =
    Series.count (Loops.step (size cs) (cutoff cs)) (Loops.accepts cs) Loops.initial := by
  funext n k
  simp only [counts,enumerate,List.length_map,accepted,Series.count]

/-- Bivariate rationality for every finite list of simultaneous constraints,
including the empty list. -/
theorem rational (cs : List Constraint) : Series.Rational (counts cs) := by
  rw [transfer]
  exact Series.rational _ _ (Loops.states (size cs) (cutoff cs)) (cutoff cs)
    (cutoff_pos cs) (fun _ hs d _ => Loops.closed hs d)
    (fun s _ _ hd => Loops.constant_tail _ _ s hd) _ (Loops.finite_states _ _ [])

universe u
variable {ι : Type u}

/-- Arbitrary indexed constraints. No effectiveness assumption is imposed. -/
def avoidsAll (m e : ι → Nat) (pat : ι → Nat → Nat) (n : Nat) (p : Nat → Nat) : Prop :=
  ∀ i, ¬ Emb (m i) (pat i) n (power p (e i))

open Classical in
/-- Define the objects before choosing any finite subfamily. -/
noncomputable def family (m e : ι → Nat) (pat : ι → Nat → Nat) (n k : Nat) :
    List (List Nat) :=
  (enumerate [] n k).filter fun v =>
    decide (∃ p, base n p ∧ cycles n p = k ∧ avoidsAll m e pat n p ∧ oneLine n p = v)

theorem mem_family {m e : ι → Nat} {pat : ι → Nat → Nat} {n k : Nat} {v : List Nat} :
    v ∈ family m e pat n k ↔
      ∃ p, base n p ∧ cycles n p = k ∧ avoidsAll m e pat n p ∧ oneLine n p = v := by
  classical
  rw [family,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨p,hp,hk,_,he⟩ := h
  exact mem_enumerate.mpr ⟨p,hp,hk,by simp [avoids],he⟩

theorem family_nodup (m e : ι → Nat) (pat : ι → Nat → Nat) (n k : Nat) :
    (family m e pat n k).Nodup :=
  List.Pairwise.filter _ (enumerate_nodup [] n k)

def constraints (m e : ι → Nat) (pat : ι → Nat → Nat) (is : List ι) : List Constraint :=
  is.map fun i => ⟨m i,e i,pat i⟩

/-- One subfamily works simultaneously in every bidegree, at the level
of actual permutations. List permutation allows any enumeration order. -/
theorem finite_family (m e : ι → Nat) (pat : ι → Nat → Nat) :
    ∃ is : List ι, ∀ n k,
      (family m e pat n k).Perm (enumerate (constraints m e pat is) n k) := by
  obtain ⟨is,h⟩ := FiniteTests.finite_permutations m e pat
  refine ⟨is,fun n k => (List.perm_ext_iff_of_nodup (family_nodup _ _ _ _ _)
      (enumerate_nodup _ _ _)).mpr ?_⟩
  intro v
  rw [mem_family,mem_enumerate]
  constructor
  · rintro ⟨p,hp,hk,ha,he⟩
    refine ⟨p,hp,hk,?_,he⟩
    intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact ha i
  rintro ⟨p,hp,hk,ha,he⟩
  refine ⟨p,hp,hk,(h n p hp.1 hp.2.1 hp.2.2).mpr ?_,he⟩
  intro i hi
  exact ha ⟨m i,e i,pat i⟩ (List.mem_map.mpr ⟨i,hi,rfl⟩)

noncomputable def familyCounts (m e : ι → Nat) (pat : ι → Nat → Nat) : Series.Seq :=
  fun n k => ((family m e pat n k).length : Int)

theorem family_rational (m e : ι → Nat) (pat : ι → Nat → Nat) :
    Series.Rational (familyCounts m e pat) := by
  obtain ⟨is,h⟩ := finite_family m e pat
  have he : familyCounts m e pat = counts (constraints m e pat is) := by
    funext n k
    exact congrArg Int.ofNat (h n k).length_eq
  rw [he]
  exact rational _

end Enumeration
end
section
-- Realize.lean
/-!
# Realizing length sets and a prescribed bound on exceptional blocks

The same set of exceptional lengths works for every positive bound h.
The first test prohibits h copies of a peak component in direct sum, and
each remaining test prohibits its single peak component.
-/

namespace Realize

open Model Spectrum
open Automaton (Constraint)
open Compact (Hit)

open Classical in
noncomputable def count (P : Nat → Prop) (w : List Nat) : Nat :=
  (w.filter fun d => decide (P d)).length

open Classical in
theorem count_cons (P : Nat → Prop) (d : Nat) (w : List Nat) :
    count P (d :: w) = if P d then count P w + 1 else count P w := by
  by_cases h : P d <;> simp [count, h]

theorem count_zero {P : Nat → Prop} {w : List Nat} :
    count P w = 0 ↔ ∀ d ∈ w, ¬ P d := by
  simp only [count, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]

theorem count_congr {P Q : Nat → Prop} {w : List Nat}
    (he : ∀ d ∈ w, P d ↔ Q d) : count P w = count Q w := by
  unfold count
  apply congrArg List.length
  apply List.filter_congr
  intro d hd
  exact decide_eq_decide.mpr (he d hd)

theorem repeated_hit (P : Nat → Prop) (h : Nat) (w : List Nat) :
    Hit (List.replicate h P) w ↔ h ≤ count P w := by
  induction w generalizing h with
  | nil =>
    cases h with
    | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => .nil⟩
    | succ h =>
      rw [List.replicate_succ]
      constructor
      · intro hit
        cases hit
      · simp [count]
  | cons d w ih =>
    cases h with
    | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => .nil⟩
    | succ h =>
      constructor
      · intro hit
        rw [List.replicate_succ] at hit
        rw [count_cons]
        cases hit with
        | skip ht =>
          rw [← List.replicate_succ] at ht
          have := (ih (h + 1)).mp ht
          split <;> omega
        | keep hp ht =>
          have := (ih h).mp ht
          rw [ite_eq_left hp]
          omega
      · intro hc
        rw [count_cons] at hc
        split at hc
        · next hp =>
          rw [List.replicate_succ]
          exact .keep hp ((ih h).mpr (by omega))
        · exact .skip ((ih (h + 1)).mpr hc)

/-- The direct sum of h copies of the peak of size a+b, tested at e+a-1. -/
def repeated (t : Test) (h : Nat) : Constraint :=
  let shape := List.replicate h (t.a + t.b)
  ⟨shape.sum, t.normalize.e, Forced.pat shape⟩

def family (t : Test) (ts : List Test) (h : Nat) : List Constraint :=
  repeated t h :: ts.map (fun s => repeated s 1)

def valid (c : Constraint) : Prop :=
  0 < c.e ∧ 0 < c.m ∧ Boundary.Permutes c.m c.p

def avoids (cs : List Constraint) (w : List Nat) : Prop :=
  ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w)

private theorem sizes {t : Test} (ht : t.Valid) (h : Nat) :
    ∀ k ∈ List.replicate h (t.a + t.b), 2 ≤ k := by
  intro k hk
  have := (List.mem_replicate.mp hk).2
  unfold Test.Valid at ht
  omega

theorem repeated_valid {t : Test} {h : Nat} (ht : t.Valid) (hh : 0 < h) :
    valid (repeated t h) := by
  refine ⟨?_, ?_, Delay.perm (sizes ht h)⟩
  · simp only [repeated, Test.normalize]
    unfold Test.Valid at ht
    omega
  · simp only [repeated, List.sum_replicate_nat]
    unfold Test.Valid at ht
    exact Nat.mul_pos hh (by omega)

/-- A repeated peak occurs exactly when the word has at least h positions
passing the original arithmetic test. -/
theorem repeated_iff {t : Test} {w : List Nat} (ht : t.Valid)
    (hw : ∀ d ∈ w, 0 < d) (h : Nat) :
    Emb (repeated t h).m (repeated t h).p w.sum (blocks (repeated t h).e w) ↔
      h ≤ count t.Pass w := by
  simp only [repeated]
  rw [Forced.hit (sizes ht h), List.map_replicate, repeated_hit]
  have eq : count (fun d => t.a + t.b - 1 ≤ t.normalize.e % d ∧ 0 < d) w =
      count t.Pass w := by
    apply count_congr
    intro d hd
    have hpos := hw d hd
    rw [Test.pass_iff ht hpos]
    simp only [Test.normalize]
    unfold Test.Valid at ht
    omega
  rw [eq]

theorem family_iff {t : Test} {ts : List Test} {w : List Nat}
    (ht : ∀ s ∈ t :: ts, s.Valid) (hw : ∀ d ∈ w, 0 < d) (h : Nat) :
    avoids (family t ts h) w ↔
      count t.Pass w < h ∧ ∀ s ∈ ts, ∀ d ∈ w, ¬ s.Pass d := by
  unfold avoids family
  rw [List.forall_mem_cons, List.forall_mem_map,
    repeated_iff (ht t List.mem_cons_self) hw h, Nat.not_le]
  apply and_congr_right
  intro _
  constructor
  · intro hrest s hs
    have hh := hrest s hs
    rw [repeated_iff (ht s (List.mem_cons_of_mem _ hs)) hw 1] at hh
    exact count_zero.mp (by omega)
  · intro hrest s hs
    rw [repeated_iff (ht s (List.mem_cons_of_mem _ hs)) hw 1]
    have := count_zero.mpr (hrest s hs)
    omega

/-- Exceptional letters pass exactly the first test. -/
def exceptional (t : Test) (ts : List Test) (d : Nat) : Prop :=
  0 < d ∧ t.Pass d ∧ ∀ s ∈ ts, ¬ s.Pass d

private theorem split_letter {D : List Nat} {t : Test} {ts : List Test}
    (hr : Represents D (t :: ts)) {d : Nat} (hd : 0 < d) :
    (∀ s ∈ ts, ¬ s.Pass d) ↔ d ∈ D ∨ exceptional t ts d := by
  rw [hr.2.2 d hd, List.forall_mem_cons]
  constructor
  · intro hf
    by_cases hp : t.Pass d
    · exact .inr ⟨hd, hp, hf⟩
    · exact .inl ⟨hp, hf⟩
  · rintro (⟨_, hf⟩ | ⟨_, _, hf⟩) <;> exact hf

def language (D : List Nat) (E : Nat → Prop) (h : Nat) (w : List Nat) : Prop :=
  (∀ d ∈ w, d ∈ D ∨ E d) ∧ count E w < h

/-- Recognition for the explicitly constructed family, without any
assumption on the order or multiplicities of the parts of w. -/
theorem recognizes {D w : List Nat} {t : Test} {ts : List Test}
    (hr : Represents D (t :: ts)) (hw : ∀ d ∈ w, 0 < d) (h : Nat) :
    avoids (family t ts h) w ↔ language D (exceptional t ts) h w := by
  rw [family_iff hr.2.1 hw]
  have eq (hf : ∀ d ∈ w, ∀ s ∈ ts, ¬ s.Pass d) :
      count (exceptional t ts) w = count t.Pass w := by
    apply count_congr
    intro d hd
    exact ⟨fun he => he.2.1, fun hp => ⟨hw d hd, hp, hf d hd⟩⟩
  constructor
  · rintro ⟨hc, hf⟩
    have hrest : ∀ d ∈ w, ∀ s ∈ ts, ¬ s.Pass d := fun d hd s hs => hf s hs d hd
    refine ⟨fun d hd => (split_letter hr (hw d hd)).mp (hrest d hd), ?_⟩
    rw [eq hrest]
    exact hc
  · rintro ⟨hletters, hc⟩
    have hrest : ∀ d ∈ w, ∀ s ∈ ts, ¬ s.Pass d :=
      fun d hd => (split_letter hr (hw d hd)).mpr (hletters d hd)
    rw [eq hrest] at hc
    exact ⟨hc, fun s hs d hd => hrest d hd s hs⟩

def admissible (D : List Nat) (N : Nat) (E : Nat → Prop) : Prop :=
  (∃ d, E d) ∧ (∀ d, E d → 0 < d ∧ d ∉ D) ∧
  ((∀ d, E d ↔ 0 < d ∧ d ∉ D) ∨ (∀ d, E d → d ≤ period N))

private theorem admissible_exceptional {D : List Nat} {N : Nat} {t : Test} {ts : List Test}
    (hr : Represents D (t :: ts))
    (hcan : ∀ s ∈ t :: ts, s.a = 1 ∧ s.e ≤ period N)
    (hex : ∃ d, exceptional t ts d) : admissible D N (exceptional t ts) := by
  have hdisj (d : Nat) (he : exceptional t ts d) : 0 < d ∧ d ∉ D :=
    ⟨he.1, fun hd => (hr.2.2 d he.1).mp hd t List.mem_cons_self he.2.1⟩
  refine ⟨hex, hdisj, ?_⟩
  cases ts with
  | nil =>
    left
    intro d
    refine ⟨hdisj d, ?_⟩
    rintro ⟨hd, hm⟩
    exact ((split_letter hr hd).mp (by simp)).resolve_left hm
  | cons s ss =>
    right
    intro d he
    have hs : s ∈ t :: s :: ss := List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨ha, hb⟩ := hcan s hs
    apply Nat.le_of_not_gt
    intro hbig
    exact he.2.2 s List.mem_cons_self (Test.eventual (hr.2.1 s hs) (by omega))

def legal (cs : List Constraint) (N : Nat) : Prop :=
  cs ≠ [] ∧ ∀ c ∈ cs, valid c ∧ c.e ≤ period N

private theorem family_legal {D : List Nat} {N h : Nat} {t : Test} {ts : List Test}
    (hr : Represents D (t :: ts))
    (hcan : ∀ s ∈ t :: ts, s.a = 1 ∧ s.e ≤ period N)
    (hh : 0 < h) : legal (family t ts h) N := by
  have good (s : Test) (hs : s ∈ t :: ts) (r : Nat) (hr' : 0 < r) :
      valid (repeated s r) ∧ (repeated s r).e ≤ period N := by
    obtain ⟨ha, he⟩ := hcan s hs
    refine ⟨repeated_valid (hr.2.1 s hs) hr', ?_⟩
    simpa [repeated, Test.normalize, ha] using he
  refine ⟨by simp [family], ?_⟩
  unfold family
  rw [List.forall_mem_cons, List.forall_mem_map]
  exact ⟨good t List.mem_cons_self h hh, fun s hs =>
    good s (List.mem_cons_of_mem _ hs) 1 Nat.zero_lt_one⟩

/-- The exceptional alphabet can be chosen once for all positive h. It is
either the entire positive complement of D or bounded by the common period. -/
theorem uniform {D : List Nat} {N : Nat} (hD : Data D N)
    (h : ∃ L, Represents D L) :
    ∃ E : Nat → Prop, admissible D N E ∧
      ∀ h, 0 < h → ∃ cs : List Constraint, legal cs N ∧
        ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ language D E h w) := by
  obtain ⟨t, ts, x, hr, hcan, hx⟩ := canonical_essential hD h
  refine ⟨exceptional t ts, admissible_exceptional hr hcan ⟨x, hx⟩, ?_⟩
  intro h hh
  exact ⟨family t ts h, family_legal hr hcan hh, fun _ hw => recognizes hr hw h⟩

theorem realize {D : List Nat} {N h : Nat} (hD : Data D N)
    (hC : Normalized D N) (hh : 0 < h) :
    ∃ (cs : List Constraint) (E : Nat → Prop), legal cs N ∧ admissible D N E ∧
      ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ language D E h w) := by
  obtain ⟨E, hE, hfamily⟩ := uniform hD ((normalized_characterization hD).mpr hC)
  obtain ⟨cs, hc, hiff⟩ := hfamily h hh
  exact ⟨cs, E, hc, hE, hiff⟩

theorem one {D : List Nat} {N : Nat} (hD : Data D N) (hC : Normalized D N) :
    ∃ cs : List Constraint, legal cs N ∧
      ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ ∀ d ∈ w, d ∈ D) := by
  obtain ⟨cs, E, hc, hE, hiff⟩ := realize hD hC Nat.zero_lt_one
  refine ⟨cs, hc, ?_⟩
  intro w hw
  rw [hiff w hw]
  constructor
  · rintro ⟨ha, hb⟩ d hd
    have hz : count E w = 0 := by omega
    exact (ha d hd).resolve_right (count_zero.mp hz d hd)
  · intro h
    have hz : count E w = 0 :=
      count_zero.mpr (fun d hd he => (hE.2.1 d he).2 (h d hd))
    exact ⟨fun d hd => .inl (h d hd), by omega⟩

/-! A constructive and unambiguous decomposition into ordinary runs. The
initial run and all runs following an exceptional letter may be empty. -/

structure Gaps where
  front : List Nat
  rest : List (Nat × List Nat)

def Gaps.word (R : Gaps) : List Nat :=
  R.front ++ R.rest.flatMap (fun z => z.1 :: z.2)

def Gaps.fits (R : Gaps) (D : List Nat) (E : Nat → Prop) : Prop :=
  (∀ d ∈ R.front, d ∈ D) ∧
    ∀ z ∈ R.rest, E z.1 ∧ ∀ d ∈ z.2, d ∈ D

def parse (D : List Nat) : List Nat → Gaps
  | [] => ⟨[], []⟩
  | d :: w =>
    let R := parse D w
    if d ∈ D then ⟨d :: R.front, R.rest⟩
    else ⟨[], (d, R.front) :: R.rest⟩

theorem word_parse (D w : List Nat) : (parse D w).word = w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    unfold Gaps.word at ih ⊢
    by_cases hd : d ∈ D <;> simp [parse, hd, ih]

private theorem parse_prefix {D u : List Nat} (hu : ∀ d ∈ u, d ∈ D) (v : List Nat) :
    parse D (u ++ v) = ⟨u ++ (parse D v).front, (parse D v).rest⟩ := by
  induction u with
  | nil => rfl
  | cons d u ih =>
    obtain ⟨hd, ht⟩ := List.forall_mem_cons.mp hu
    simp [parse, hd, ih ht]

theorem parse_word {D : List Nat} {E : Nat → Prop} {N : Nat} (hE : admissible D N E)
    {R : Gaps} (hr : R.fits D E) : parse D R.word = R := by
  obtain ⟨u, v⟩ := R
  simp only [Gaps.word, Gaps.fits] at hr ⊢
  induction v generalizing u with
  | nil =>
    rw [parse_prefix hr.1]
    simp [parse]
  | cons z v ih =>
    obtain ⟨⟨hz, hu⟩, ht⟩ := List.forall_mem_cons.mp hr.2
    have hn := (hE.2.1 z.1 hz).2
    rw [List.flatMap_cons, List.cons_append, parse_prefix hr.1]
    simp [parse, hn, ih (u := z.2) ⟨hu, ht⟩]

theorem parse_spec {D w : List Nat} {E : Nat → Prop} {N : Nat} (hE : admissible D N E)
    (hw : ∀ d ∈ w, d ∈ D ∨ E d) :
    (parse D w).fits D E ∧ (parse D w).rest.length = count E w := by
  induction w with
  | nil => simp [parse, Gaps.fits, count]
  | cons d w ih =>
    obtain ⟨hd, ht⟩ := List.forall_mem_cons.mp hw
    obtain ⟨⟨hf, hr⟩, hc⟩ := ih ht
    rcases hd with hd | he
    · have hn : ¬ E d := fun he => (hE.2.1 d he).2 hd
      simp [parse, Gaps.fits, hd, count_cons, hn, hc]
      exact ⟨hf, fun a b => hr (a, b)⟩
    · have hn := (hE.2.1 d he).2
      simp [parse, Gaps.fits, he, hn, count_cons, hc]
      exact ⟨hf, fun a b => hr (a, b)⟩

theorem Gaps.letters {R : Gaps} {D : List Nat} {E : Nat → Prop} (hr : R.fits D E) :
    ∀ d ∈ R.word, d ∈ D ∨ E d := by
  intro d hd
  rcases List.mem_append.mp hd with hu | hv
  · exact .inl (hr.1 d hu)
  obtain ⟨z, hz, hd'⟩ := List.mem_flatMap.mp hv
  obtain ⟨he, ht⟩ := hr.2 z hz
  rcases List.mem_cons.mp hd' with heq | hm
  · exact .inr (heq ▸ he)
  · exact .inl (ht d hm)

theorem Gaps.positive {R : Gaps} {D : List Nat} {E : Nat → Prop} {N : Nat}
    (hD : Data D N) (hE : admissible D N E) (hr : R.fits D E) :
    ∀ d ∈ R.word, 0 < d := by
  intro d hd
  rcases Gaps.letters hr d hd with hm | he
  · exact (hD.2.2 d hm).1
  · exact (hE.2.1 d he).1

theorem Gaps.statistic {R : Gaps} {D : List Nat} {E : Nat → Prop} {N : Nat}
    (hE : admissible D N E) (hr : R.fits D E) :
    count E R.word = R.rest.length := by
  have := (parse_spec hE (Gaps.letters hr)).2
  rw [parse_word hE hr] at this
  exact this.symm

/-- Both exponents of the bivariate weight are additive. -/
theorem Gaps.weights (R : Gaps) :
    R.word.sum = R.front.sum + (R.rest.map fun z => z.1 + z.2.sum).sum ∧
    R.word.length = R.front.length + (R.rest.map fun z => 1 + z.2.length).sum := by
  unfold word
  rw [List.sum_append, List.length_append, List.length_flatMap]
  constructor
  · apply congrArg (Nat.add R.front.sum)
    induction R.rest with
    | nil => rfl
    | cons z rest ih =>
      rw [List.flatMap_cons, List.sum_append, List.sum_cons, ih, List.map_cons, List.sum_cons]
  · simp [Nat.add_comm 1]

/-- Every accepted word has exactly one factorization
u₀ x₁ u₁ ... xⱼ uⱼ with j < h, ordinary runs uᵢ and exceptional letters xᵢ.
The inverse is given by `parse`. -/
theorem factorization {D w : List Nat} {N h : Nat} {E : Nat → Prop}
    (hE : admissible D N E) :
    language D E h w ↔
      ∃ R : Gaps, R.fits D E ∧ R.rest.length < h ∧ R.word = w ∧
        ∀ S : Gaps, S.fits D E → S.word = w → S = R := by
  constructor
  · rintro ⟨ha, hc⟩
    obtain ⟨hr, he⟩ := parse_spec hE ha
    refine ⟨parse D w, hr, by omega, word_parse D w, ?_⟩
    intro S hs hw
    rw [← hw]
    exact (parse_word hE hs).symm
  · rintro ⟨R, hr, hl, rfl, _⟩
    exact ⟨Gaps.letters hr, by rw [Gaps.statistic hE hr]; exact hl⟩

/-! Interfaces to safe alphabets and the enumeration by size and cycles. -/

private theorem repeat_forbidden {D : List Nat} {E : Nat → Prop} {d h : Nat}
    (hh : 0 < h) (hm : d ∉ D) : ¬ language D E h (List.replicate h d) := by
  rintro ⟨hletters, hfew⟩
  have hd : E d :=
    (hletters d (List.mem_replicate.mpr ⟨by omega, rfl⟩)).resolve_left hm
  simp [count, hd] at hfew

theorem effective {D : List Nat} {N h : Nat} {E : Nat → Prop} {cs : List Constraint}
    (hE : admissible D N E) (hh : 0 < h)
    (hs : ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ language D E h w)) :
    Loops.Effective cs := by
  obtain ⟨d, hd⟩ := hE.1
  obtain ⟨hp, hm⟩ := hE.2.1 d hd
  have hw : ∀ a ∈ List.replicate h d, 0 < a := fun a ha =>
    (List.mem_replicate.mp ha).2 ▸ hp
  apply Classical.byContradiction
  intro hnone
  apply repeat_forbidden hh hm
  exact (hs _ hw).mp (fun c hc he => hnone ⟨c, hc, _, hw, he⟩)

/-- D is the unique largest safe alphabet, not only maximal by inclusion. -/
theorem safe_iff {D F : List Nat} {N h : Nat} {E : Nat → Prop} {cs : List Constraint}
    (hE : admissible D N E) (hh : 0 < h)
    (hs : ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ language D E h w))
    (hF : ∀ d ∈ F, 0 < d) : Alphabet.Safe cs F ↔ F ⊆ D := by
  constructor
  · intro hf d hd
    apply Classical.byContradiction
    intro hm
    have hw : ∀ a ∈ List.replicate h d, a ∈ F := fun a ha =>
      (List.mem_replicate.mp ha).2 ▸ hd
    exact repeat_forbidden hh hm ((hs _ (fun a ha => hF a (hw a ha))).mp (hf _ hw))
  · intro hsub w hw
    have hall : ∀ d ∈ w, d ∈ D := fun d hd => hsub (hw d hd)
    have hz : count E w = 0 :=
      count_zero.mpr (fun d hd he => (hE.2.1 d he).2 (hall d hd))
    exact (hs w (fun d hd => hF d (hw d hd))).mpr
      ⟨fun d hd => .inl (hall d hd), by omega⟩

/-- The shape of this statement also provides the maximal safety
certificate used for the reachable self-loop alphabets. -/
theorem maximal_safe {D : List Nat} {N h : Nat} {E : Nat → Prop} {cs : List Constraint}
    (hD : Data D N) (hE : admissible D N E) (hh : 0 < h)
    (hs : ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ language D E h w)) :
    D ≠ [] ∧ (∀ d ∈ D, 0 < d) ∧ Alphabet.Safe cs D ∧
      ∀ F : List Nat, (∀ d ∈ F, 0 < d) → Alphabet.Safe cs F → D ⊆ F → F ⊆ D := by
  have hp : ∀ d ∈ D, 0 < d := fun d hd => (hD.2.2 d hd).1
  exact ⟨List.ne_nil_of_mem hD.1, hp, (safe_iff hE hh hs hp).mpr (List.Subset.refl _),
    fun _ hF hsafe _ => (safe_iff hE hh hs hF).mp hsafe⟩

/-- A normalized alphabet is realized as the largest safe alphabet for
every h by a nonempty effective list of valid permutation constraints. -/
theorem spectrum {D : List Nat} {N : Nat} (hD : Data D N) (hC : Normalized D N) :
    ∃ E : Nat → Prop, admissible D N E ∧
      ∀ h, 0 < h → ∃ cs : List Constraint, legal cs N ∧ Loops.Effective cs ∧
        (∀ F : List Nat, (∀ d ∈ F, 0 < d) → (Alphabet.Safe cs F ↔ F ⊆ D)) ∧
        ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ language D E h w) := by
  obtain ⟨E, hE, hc⟩ := uniform hD ((normalized_characterization hD).mpr hC)
  refine ⟨E, hE, ?_⟩
  intro h hh
  obtain ⟨cs, hl, hw⟩ := hc h hh
  exact ⟨cs, hl, effective hE hh hw, fun _ hp => safe_iff hE hh hw hp, hw⟩

/-- The arithmetic test is equivalent to realizability as an
inclusion-maximal safe alphabet. -/
theorem maximal_iff {D : List Nat} {N : Nat} (hD : Data D N) :
    Normalized D N ↔ ∃ cs : List Constraint, legal cs N ∧ Loops.Effective cs ∧
      Alphabet.Safe cs D ∧ ∀ c, 0 < c → c ∉ D → ¬ Alphabet.Safe cs (c :: D) := by
  constructor
  · intro hC
    obtain ⟨_, _, gen⟩ := spectrum hD hC
    obtain ⟨cs, hl, he, hall, _⟩ := gen 1 Nat.zero_lt_one
    have hp : ∀ d ∈ D, 0 < d := fun d hd => (hD.2.2 d hd).1
    refine ⟨cs, hl, he, (hall D hp).mpr (List.Subset.refl _), ?_⟩
    intro c hc hm hsafe
    have hpos : ∀ d ∈ c :: D, 0 < d := List.forall_mem_cons.mpr ⟨hc, hp⟩
    exact hm ((hall (c :: D) hpos).mp hsafe List.mem_cons_self)
  · rintro ⟨_, _, _, hs, hm⟩
    exact Alphabet.normalized_of_maximal hD hs hm

noncomputable def gapList (cs : List Constraint) (D : List Nat) (n k : Nat) : List Gaps :=
  (Enumeration.accepted cs n k).map (parse D)

theorem gaps_nodup (cs : List Constraint) (D : List Nat) (n k : Nat) :
    (gapList cs D n k).Nodup := by
  rw [gapList, List.Nodup, List.pairwise_map]
  have hwords : (Enumeration.accepted cs n k).Nodup := Series.words_nodup _ _ _ _ _
  apply List.Pairwise.imp_of_mem _ hwords
  intro v w _ _ hne heq
  apply hne
  have := congrArg Gaps.word heq
  simpa only [word_parse] using this

theorem gaps_mem {D : List Nat} {N h n k : Nat} {E : Nat → Prop}
    {cs : List Constraint} {R : Gaps} (hD : Data D N) (hE : admissible D N E)
    (hs : ∀ w, (∀ d ∈ w, 0 < d) → (avoids cs w ↔ language D E h w)) :
    R ∈ gapList cs D n k ↔ R.fits D E ∧ R.rest.length < h ∧
      R.front.sum + (R.rest.map fun z => z.1 + z.2.sum).sum = n ∧
      R.front.length + (R.rest.map fun z => 1 + z.2.length).sum = k := by
  rw [← R.weights.1, ← R.weights.2, gapList, List.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hp, hn, hk, ha⟩ := Enumeration.mem_accepted.mp hw
    obtain ⟨halph, hcount⟩ := (hs w hp).mp ha
    obtain ⟨hfit, he⟩ := parse_spec hE halph
    rw [word_parse]
    exact ⟨hfit, by omega, hn, hk⟩
  · rintro ⟨hfit, hcount, hn, hk⟩
    have hp := Gaps.positive hD hE hfit
    refine ⟨R.word, Enumeration.mem_accepted.mpr ⟨hp, hn, hk, ?_⟩, parse_word hE hfit⟩
    exact (hs _ hp).mpr ⟨Gaps.letters hfit, by rw [Gaps.statistic hE hfit]; exact hcount⟩

theorem gaps_count (cs : List Constraint) (D : List Nat) (n k : Nat) :
    Enumeration.counts cs n k = ((gapList cs D n k).length : Int) := by
  simp only [Enumeration.counts, Enumeration.enumerate, gapList, List.length_map]

end Realize
end
section
-- Examples.lean
namespace Examples
open Model

private theorem mono_id {n : Nat} {f : Nat → Nat}
    (b : ∀ i, i < n → f i < n) (s : ∀ i j, i < j → j < n → f i < f j) :
    ∀ i, i < n → f i = i := by
  intro i hi
  have := Single.space s (i:=0) (j:=i) (by omega) hi
  have := Single.space s (i:=i) (j:=n-1) (by omega) (by omega)
  have := b (n-1) (by omega)
  omega

theorem full_identity {w : List Nat} {e : Nat} (pos : ∀ d ∈ w, 0 < d) :
    Emb w.sum id w.sum (blocks e w) ↔ Landau.order w ∣ e := by
  rw [Landau.order_spec]
  induction w with
  | nil => exact ⟨fun _ => by simp,fun _ => ⟨id,by simp,fun _ _ h _ => h,by simp⟩⟩
  | cons d w ih =>
    have hd := pos d (by simp)
    have tail := ih (fun a ha => pos a (by simp [ha]))
    rw [List.sum_cons,blocks,List.forall_mem_cons]
    constructor
    · rintro ⟨f,hb,hs,ho⟩
      have eq := mono_id hb hs
      have ord (i j : Nat) (hi : i < d+w.sum) (hj : j < d+w.sum) :=
        (show i < j ↔ join d (rot d e) (blocks e w) i < join d (rot d e) (blocks e w) j by
          simpa [eq i hi, eq j hj] using ho i j hi hj)
      have on_block : ∀ i j, i < j → j < d → rot d e i < rot d e j := by
        intro i j hh hj
        have hi : i < d := by omega
        simpa [join,hi,hj] using (ord i j (by omega) (by omega)).mp hh
      have h := mono_id (fun i _ => Nat.mod_lt (i+e) hd) on_block 0 hd
      refine ⟨Nat.dvd_of_mod_eq_zero (by simpa [rot] using h),tail.mp ?_⟩
      refine ⟨id,by simp,fun _ _ h _ => h,?_⟩
      intro i j hi hj
      simpa [join,show ¬d+i<d by omega,show ¬d+j<d by omega]
        using (ord (d+i) (d+j) (by omega) (by omega))
    · rintro ⟨hdv,ht⟩
      apply Assign.assemble (k:=d)
      · intro i j hi hj _
        exact show i < j by omega
      · have hr (i : Nat) (hi : i < d) : rot d e i = i := by
          rw [rot,← Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd hdv,Nat.add_zero,Nat.mod_eq_of_lt hi]
        exact ⟨id,by simp,fun _ _ h _ => h,fun i j hi hj => by simp [hr i hi,hr j hj]⟩
      · rw [Nat.add_sub_cancel_left]
        obtain ⟨f,hb,hm,ho⟩ := tail.mpr ht
        exact ⟨f,hb,hm,fun i j hi hj => by simpa using ho i j hi hj⟩

theorem baseline (m : Nat) : Landau.g m ≤ Delay.H m := by
  obtain ⟨w,hw,rfl,hg⟩ := (Landau.g_partition m).1
  obtain ⟨hp,h3,h2,he⟩ := Decompose.converse hw
  have ok : Boundary.Permutes w.sum id :=
    ⟨fun _ h => h,fun _ _ _ _ h => h,fun j hj => ⟨j,hj,rfl⟩⟩
  obtain ⟨e,hpos,hbound,hh⟩ := (Delay.H_spec w.sum).1 w.sum id _ ok hp h3 h2
    ⟨Landau.order w,Landau.order_pos hw,
      (FiniteTests.same (fun i _ => he _ i)).mpr ((full_identity hw).mpr (Nat.dvd_refl _))⟩
  rw [← hg]
  exact Nat.le_trans (Nat.le_of_dvd hpos
    ((full_identity hw).mp ((FiniteTests.same (fun i _ => he _ i)).mp hh))) hbound

theorem six (e : Nat) :
    Emb 6 (Forced.pat [2,4]) 7 (blocks e [3,4]) ↔ (¬ 3 ∣ e) ∧ e%4 = 3 := by
  rw [show 6 = [2,4].sum by decide,show 7 = [3,4].sum by decide]
  rw [Forced.forced (by simp) (by decide),Nat.dvd_iff_mod_eq_zero]
  have := Nat.mod_lt e (by decide : 0 < 4)
  constructor
  · intro h
    cases h with
    | cons hx h =>
      cases h with
      | cons hy _ => omega
  · exact fun _ => .cons (by omega) (.cons (by omega) .nil)

theorem first_seven :
    Emb 6 (Forced.pat [2,4]) 7 (blocks 7 [3,4]) ∧
    ∀ e, 0 < e → e < 7 → ¬ Emb 6 (Forced.pat [2,4]) 7 (blocks e [3,4]) := by
  refine ⟨(six _).mpr (by decide),?_⟩
  intro e he h
  rw [six,Nat.dvd_iff_mod_eq_zero]
  omega

set_option maxRecDepth 4096 in
theorem first_179 :
    Emb 15 (Forced.pat [3,4,5,3]) 71 (blocks 179 [3,4,5,59]) ∧
    ∀ e, 0 < e → e < 179 → ¬ Emb 15 (Forced.pat [3,4,5,3]) 71 (blocks e [3,4,5,59]) := by
  have F (e) := Forced.forced (e:=e) (l:=[3,4,5,3]) (w:=[3,4,5,59]) (by simp) (by decide)
  refine ⟨(F _).mpr (.cons (by decide) (.cons (by decide) (.cons (by decide)
    (.cons (by decide) .nil)))),?_⟩
  intro e he h hit
  have t := (F _).mp hit
  cases t with
  | cons ha t => cases t with
    | cons hb t => cases t with
      | cons hc t => cases t with
        | cons hd _ =>
          have small : ∀ n : Fin 179, 0 < n.val → 2 ≤ n.val%3 → 3 ≤ n.val%4 →
              4 ≤ n.val%5 → 2 ≤ n.val%59 → False := by decide
          exact small ⟨e,h⟩ he ha.1 hb.1 hc.1 hd.1

theorem example_alphabets (d : Nat) (hd : 0 < d) :
    (10%d < 2 ↔ d ∈ [1,2,3,5,9,10]) ∧
    (10%d < 2 ∧ 5%d ≥ 2 ↔ d ∈ [3,9,10]) ∧
    (10%d < 2 ∧ 5%d < 2 ↔ d ∈ [1,2,5]) := by
  by_cases hx : d ≤ 10
  · have h : ∀ j : Fin 11, 0 < j.val →
      (10%j.val < 2 ↔ j.val ∈ [1,2,3,5,9,10]) ∧
      (10%j.val < 2 ∧ 5%j.val ≥ 2 ↔ j.val ∈ [3,9,10]) ∧
      (10%j.val < 2 ∧ 5%j.val < 2 ↔ j.val ∈ [1,2,5]) := by decide
    exact h ⟨d,by omega⟩ hd
  rw [Nat.mod_eq_of_lt (by omega : 10 < d)]
  simp; omega

/-- An oracle for a set of exponents cannot yield a finite reduction by
a computation inspecting finitely many membership answers at the empty set. -/
theorem no_finite_queries :
    ¬ ∃ f : (Nat → Prop) → List Nat,
       (∃ Q : List Nat, ∀ S, (∀ i ∈ Q, ¬ S i) → f S = f (fun _ => False)) ∧
       (∀ S, (∀ i, S i → 0 < i) → (∀ i ∈ f S, S i) ∧ ∀ (n : Nat) (p : Nat → Nat), Enumeration.base n p →
       ((∀ i, S i → ¬ Emb 2 (Forced.peak 2) n (power p i)) ↔
        (∀ i ∈ f S, ¬ Emb 2 (Forced.peak 2) n (power p i)))) := by
  rintro ⟨f,⟨Q,fix⟩,hf⟩
  let e := Q.sum + 1
  have he : 0 < e := by unfold e;omega
  have miss : ∀ i ∈ Q, ¬ (fun x => x = e) i := by
    intro i hi h
    have le : ∀ l : List Nat, i ∈ l → i ≤ l.sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.sum_cons]
        intro ha
        rcases List.mem_cons.mp ha with rfl|hh
        · omega
        · have := ih hh; omega
    have := le Q hi
    change i = Q.sum+1 at h
    omega
  let w := [e+1]
  obtain ⟨hp,h3,h2,hb⟩ := Decompose.converse (w:=w) (by simp [w])
  have test := ((hf (fun x => x = e) (by intro i hi; subst i; exact he)).2 w.sum (blocks 1 w) ⟨hp,h3,h2⟩).mpr
  have none : ∀ i ∈ f (fun x => x = e), ¬ Emb 2 (Forced.peak 2) w.sum (power (blocks 1 w) i) := by
    rw [fix _ miss]
    exact fun i hi => ((hf (fun _ => False) (by simp)).1 i hi).elim
  apply test none e rfl
  apply (FiniteTests.same (fun i _ => hb e i)).mpr
  have H := (Forced.char (k:=2) (e:=e) (d:=e+1) (by decide)).mpr
    (by rw [Nat.mod_eq_of_lt (by omega : e < e+1)]; omega)
  obtain ⟨g,b,s,t⟩ := H
  refine ⟨g,by simpa [w] using b,s,?_⟩
  intro i j hi hj
  simpa [w,blocks,join,b i hi,b j hj] using t i j hi hj

end Examples
end
section
-- Increasing.lean
/-! The sharp all-positive-powers window for an increasing pattern. -/
namespace Increasing
open Model Landau

def cap (e d : Nat) : Nat := max (d-e%d) (e%d)
def slots (e : Nat) (w : List Nat) : Nat := (w.map (cap e)).sum

theorem can_select {m e : Nat} {w : List Nat} (hw : ∀ d ∈ w, 0 < d)
    (h : m ≤ slots e w) : Emb m id w.sum (blocks e w) := by
  induction w generalizing m with
  | nil =>
    simp [slots] at h
    subst m
    exact ⟨id,by simp,by simp,by simp⟩
  | cons d w ih =>
    have hd := hw d List.mem_cons_self
    have hm : m ≤ cap e d + slots e w := by simpa [slots] using h
    let k := min m (cap e d)
    have le : k ≤ cap e d := Nat.min_le_right _ _
    rw [List.sum_cons,blocks]
    apply Assign.assemble (k:=k)
    · intro i j hi hj _;exact Nat.lt_of_lt_of_le hi hj
    · unfold cap at le
      by_cases high : k ≤ d-e%d
      · exact Single.fit (a:=k) hd (by unfold Single.shape; simp only [id];intros;omega)
          high (by omega)
      · exact Single.fit (a:=0) hd (by unfold Single.shape; simp only [id];intros;omega)
          (by omega) (by omega)
    · obtain ⟨f,b,i,o⟩ := ih (m:=m-k) (fun a ha => hw a (by simp [ha])) (by unfold k;omega)
      exact ⟨f,b,i,by simpa using o⟩

theorem capacity {m e : Nat} {w : List Nat} (hw : ∀ d ∈ w, 0 < d) :
    Emb m id w.sum (blocks e w) ↔ m ≤ slots e w := by
  refine ⟨?_,can_select hw⟩
  intro hit
  induction w generalizing m with
  | nil =>
    obtain ⟨f,b,_⟩ := hit
    by_cases hm : 0 < m
    · have := b 0 hm;simp at this
    omega
  | cons d w ih =>
    rw [List.sum_cons,blocks] at hit
    obtain ⟨k,hk,⟨f,b,i,o⟩,⟨g,bg,ig,og⟩,_⟩ := Assign.split_cross hit
    have tail := ih (m:=m-k) (fun a ha => hw a (by simp [ha]))
      ⟨g,bg,ig,fun x y hx hy => by simpa using og x y hx hy⟩
    have front : k ≤ cap e d := by
      by_cases hz : k = 0
      · omega
      have hf := b 0 (by omega)
      have hl := b (k-1) (by omega)
      have := Single.space i (i:=0) (j:=k-1) (by omega) (by omega)
      have good := (o 0 (k-1) (by omega) (by omega)).mp
      rw [Single.formula hf,Single.formula hl] at good
      have hd := hw d List.mem_cons_self
      have := Nat.mod_lt e hd
      unfold cap
      simp only [id] at good
      split at good <;> split at good <;> omega
    rw [slots,List.map_cons,List.sum_cons]
    unfold slots at tail
    omega

theorem pigeon (n : Nat) (f : Nat → Nat) (hf : ∀ i, i ≤ n → f i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n generalizing f with
  | zero => have := hf 0 (by omega);omega
  | succ n ih =>
    by_cases h : ∃ i, i ≤ n ∧ f i = f (n+1)
    · obtain ⟨i,hi,he⟩ := h
      exact ⟨i,n+1,by omega,by omega,he⟩
    have ne (i) (hi : i ≤ n) : f i ≠ f (n+1) := fun eq => h ⟨i,hi,eq⟩
    let g := fun i => if f i < f (n+1) then f i else f i - 1
    have hg (i) (hi : i ≤ n) : g i < n := by
      have := ne i hi
      have := hf i (by omega)
      have := hf (n+1) (by omega)
      unfold g;split <;> omega
    obtain ⟨i,j,hij,hj,eq⟩ := ih g hg
    have := ne i (by omega)
    have := ne j hj
    refine ⟨i,j,hij,by omega,?_⟩
    unfold g at eq;split at eq <;> split at eq <;> omega

/-- Two of b+1 multiples lie in one of b consecutive bins. -/
theorem near_multiple {d r b : Nat} (hd : 0 < d) (h : d ≤ b*(r+1)) (L : Nat) :
    ∃ j, 0 < j ∧ j ≤ b ∧ d ≤ cap (j*L) d + r := by
  let f := fun i => (i*L%d)/(r+1)
  have hf (i) (_ : i ≤ b) : f i < b :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (Nat.lt_of_lt_of_le (Nat.mod_lt _ hd) h)
  obtain ⟨i,j,hij,hj,eq⟩ := pigeon b f hf
  let t := (j-i)*L
  have hi := Nat.mod_lt (i*L) hd
  have ht := Nat.mod_lt t hd
  have a := Nat.div_add_mod (i*L%d) (r+1)
  have b' := Nat.div_add_mod (j*L%d) (r+1)
  unfold f at eq
  rw [eq] at a
  have := Nat.mod_lt (i*L%d) (by omega : 0 < r+1)
  have := Nat.mod_lt (j*L%d) (by omega : 0 < r+1)
  have key : (i*L%d + t%d)%d = j*L%d := by
    rw [← Nat.add_mod, show i*L + t = j*L by
      unfold t;rw [← Nat.right_distrib, Nat.add_sub_of_le (by omega)]]
  refine ⟨j-i,by omega,by omega,?_⟩
  change d ≤ cap t d + r
  unfold cap
  by_cases low : i*L%d+t%d < d
  · rw [Nat.mod_eq_of_lt low] at key;omega
  · rw [Nat.mod_eq_sub_mod (by omega : i*L%d+t%d ≥ d),
      Nat.mod_eq_of_lt (by omega : i*L%d+t%d-d < d)] at key
    omega

private theorem sum_perm {v w : List Nat} (hp : v.Perm w) : v.sum = w.sum := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons];omega
  | trans _ _ ih it => exact ih.trans it

private theorem slots_perm {v w : List Nat} (hp : v.Perm w) (e) :
    slots e v = slots e w := sum_perm (hp.map (cap e))

private theorem fill {v : List Nat} {e : Nat} (he : ∀ d ∈ v, d ∣ e) : slots e v = v.sum := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    have dv := he d List.mem_cons_self
    have H := ih (fun x hx => he x (by simp [hx]))
    change cap e d + slots e v = d + v.sum
    simp [H,cap,Nat.mod_eq_zero_of_dvd dv]

private theorem order_bound {m : Nat} {w : List Nat} (hw : ∀ d ∈ w, 0 < d) (h : w.sum ≤ m) :
    order w ≤ g m := Nat.le_trans ((g_partition w.sum).2 w hw rfl) (g_monotone h)

private theorem two_part {w : List Nat} (h : ∀ d ∈ w, ¬ 2 ∣ d) :
    Nat.Coprime 2 (order w) := by
  induction w with
  | nil => decide
  | cons d w ih =>
    have hc : Nat.Coprime 2 d := by
      have nd := h d List.mem_cons_self
      have ha := Nat.gcd_dvd_left 2 d
      have hb := Nat.gcd_dvd_right 2 d
      have hg := Nat.le_of_dvd (by decide : 0 < 2) ha
      have hp := Nat.gcd_pos_of_pos_left d (by decide : 0 < 2)
      change Nat.gcd 2 d = 1
      by_cases he : Nat.gcd 2 d = 2
      · rw [he] at hb;contradiction
      omega
    exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
      (hc.mul_right (ih fun a ha => h a (by simp [ha])))

/-- If both lengths are even then one can be halved for free.
Both compressed orders divide the original one and their doubles
are multiples of it. If both became smaller, each would be half the
order, which is impossible since together they retain all the parts. -/
private theorem halve {a b : Nat} {v : List Nat} (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ d ∈ v, 0 < d) :
    ∃ e, 0 < e ∧ (e = order (a::2*b::v) ∨ e = order (2*a::b::v)) ∧
       ∀ d ∈ 2*a::2*b::v, d ∣ e := by
  let A := order (a::2*b::v)
  let B := order (2*a::b::v)
  have ap : 0 < A := order_pos (List.forall_mem_cons.mpr ⟨ha,
      List.forall_mem_cons.mpr ⟨by omega,hv⟩⟩)
  have bp : 0 < B := order_pos (List.forall_mem_cons.mpr ⟨by omega,
      List.forall_mem_cons.mpr ⟨hb,hv⟩⟩)
  have u := (order_spec (a::2*b::v) A).mp (Nat.dvd_refl _)
  have z := (order_spec (2*a::b::v) B).mp (Nat.dvd_refl _)
  rw [List.forall_mem_cons,List.forall_mem_cons] at u z
  by_cases h : 2*a ∣ A
  · exact ⟨A,ap,.inl rfl,List.forall_mem_cons.mpr ⟨h,List.forall_mem_cons.mpr u.2⟩⟩
  have a2 : A ∣ 2*B := by
    apply (order_spec _ _).mpr
    rw [List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (Nat.dvd_mul_left _ _) z.1) _,
      Nat.mul_dvd_mul_left _ z.2.1,fun d hd => Nat.dvd_mul_left_of_dvd (z.2.2 d hd) _⟩
  have b2 : B ∣ 2*A := by
    apply (order_spec _ _).mpr
    rw [List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨Nat.mul_dvd_mul_left _ u.1,
      Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (Nat.dvd_mul_left _ _) u.2.1) _,
      fun d hd => Nat.dvd_mul_left_of_dvd (u.2.2 d hd) _⟩
  have cmp (x y : Nat) (xp : 0 < x) (yp : 0 < y) (dvd : x ∣ 2*y) (no : ¬x ∣ y) :
      x < y ∨ x = 2*y := by
    obtain ⟨k,hk⟩ := dvd
    by_cases l : k ≤ 2
    · have alt : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases alt with rfl|rfl|rfl
      · simp at hk;omega
      · simp at hk;omega
      · have : x = y := by omega
        subst x;exact (no (Nat.dvd_refl _)).elim
    have := Nat.mul_le_mul_left x (show 3 ≤ k by omega)
    omega
  have bgt := cmp B A bp ap b2 (fun dv => h (Nat.dvd_trans z.1 dv))
  have ab : A ∣ B := by
    apply Classical.byContradiction
    intro hn
    have := cmp A B ap bp a2 hn
    have ne : A ≠ 2*B := fun eq => h (eq.symm ▸ Nat.dvd_mul_left_of_dvd z.1 2)
    have ne' : B ≠ 2*A := fun eq => hn (eq.symm ▸ Nat.dvd_mul_left _ _)
    omega
  exact ⟨B,bp,.inr rfl,List.forall_mem_cons.mpr
    ⟨z.1,List.forall_mem_cons.mpr ⟨Nat.dvd_trans u.2.1 ab,z.2.2⟩⟩⟩

private theorem two_even {d t m r : Nat} {v : List Nat}
    (hd : 2 ∣ d) (ht : 2 ∣ t) (hv : ∀ x ∈ v, 0 < x)
    (hs : (d::t::v).sum = m+r) (big : 2*r < d) (big' : 2*r < t) :
    ∃ e, 0 < e ∧ e ≤ g m ∧ m ≤ slots e (d::t::v) := by
  obtain ⟨a,rfl⟩ := hd
  obtain ⟨b,rfl⟩ := ht
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  obtain ⟨e,he,ord,all⟩ := halve ha hb hv
  refine ⟨e,he,?_,by rw [fill all,hs]; omega⟩
  simp only [List.sum_cons] at hs
  rcases ord with rfl|rfl
  · exact order_bound (List.forall_mem_cons.mpr
      ⟨ha,List.forall_mem_cons.mpr ⟨by omega,hv⟩⟩) (by simp only [List.sum_cons];omega)
  · exact order_bound (List.forall_mem_cons.mpr
      ⟨by omega,List.forall_mem_cons.mpr ⟨hb,hv⟩⟩) (by simp only [List.sum_cons];omega)

private theorem odd_rest {d m r : Nat} {v : List Nat}
    (hv : ∀ x ∈ v, 0 < x) (hs : d+v.sum = m+r) (big : 2*r < d)
    (hr : 0 < r) (odd : ∀ x ∈ v, ¬2 ∣ x) :
    ∃ e, 0 < e ∧ e ≤ g m ∧ m ≤ slots e (d::v) := by
  obtain ⟨a,lo,hi⟩ := Quantitative.power_below (p:=2) (by decide) (show 0 < d-r by omega)
  let b := 2^a
  rw [Nat.pow_succ] at hi
  have bp : 0 < b := Nat.pow_pos (by decide : 0 < 2)
  have prod : d ≤ b*(r+1) := by
    have hh := Nat.mul_le_mul_right (r-1) (show 1 ≤ b by omega)
    rw [Nat.one_mul, Nat.mul_sub,Nat.mul_one] at hh
    have := Nat.mul_le_mul_left b (show 1 ≤ r by omega)
    rw [Nat.mul_one] at this
    rw [Nat.mul_add,Nat.mul_one]
    change d-r < b*2 at hi
    omega
  let L := order v
  obtain ⟨j,hj,hb,hit⟩ := near_multiple (by omega : 0 < d) prod L
  have hp : 0 < L := order_pos hv
  have dv : ∀ x ∈ v, x ∣ j*L :=
    fun x hx => Nat.dvd_mul_left_of_dvd ((order_spec _ _).mp (Nat.dvd_refl (order v)) x hx) j
  refine ⟨j*L,Nat.mul_pos hj hp,?_,?_⟩
  · have hn := (order_spec (b::v) _).mp (Nat.dvd_refl (order (b::v)))
    rw [List.forall_mem_cons] at hn
    have dvd : b*L ∣ order (b::v) :=
      ((two_part odd).pow_left a).mul_dvd_of_dvd_of_dvd hn.1 ((order_spec _ _).mpr hn.2)
    have pos : ∀ d ∈ b::v, 0 < d := List.forall_mem_cons.mpr ⟨bp,hv⟩
    have hle := Nat.le_of_dvd (order_pos pos) dvd
    exact Nat.le_trans (Nat.mul_le_mul_right L hb)
      (Nat.le_trans hle (order_bound pos (by rw [List.sum_cons];unfold b;omega)))
  · change m ≤ cap (j*L) d + slots (j*L) v
    rw [fill dv];omega

/-- The argument can discard blocks, or pay for one whole crossing
block if its longer run alone suffices. -/
theorem enough {m : Nat} {w : List Nat} (hw : ∀ d ∈ w, 0 < d) (hs : m ≤ w.sum) :
    ∃ e, 0 < e ∧ e ≤ g m ∧ m ≤ slots e w := by
  induction len : w.length using Nat.strongRecOn generalizing w with
  | ind len ih =>
    by_cases eq : m = w.sum
    · have all := (order_spec w _).mp (Nat.dvd_refl (order w))
      exact ⟨_,order_pos hw,order_bound hw (by omega),by rw [fill all];omega⟩
    let r := w.sum-m
    have sum : w.sum = m+r := by unfold r;omega
    have hr : 0 < r := by omega
    by_cases small : ∃ d ∈ w, d ≤ 2*r
    · obtain ⟨d,hd,le⟩ := small
      let v := w.erase d
      have perm : w.Perm (d::v) := List.perm_cons_erase hd
      have hv (a) (ha : a ∈ v) := hw a (perm.symm.subset (List.mem_cons_of_mem _ ha))
      have sv := sum_perm perm
      rw [List.sum_cons] at sv
      by_cases low : m ≤ v.sum
      · have sz := perm.length_eq
        rw [List.length_cons] at sz
        obtain ⟨e,p,b,h⟩ := ih v.length (by omega) hv low rfl
        refine ⟨e,p,b,?_⟩
        rw [slots_perm perm]
        change m ≤ cap e d + slots e v
        omega
      · have all := (order_spec v _).mp (Nat.dvd_refl (order v))
        refine ⟨_,order_pos hv,order_bound hv (by omega),?_⟩
        rw [slots_perm perm]
        change m ≤ cap (order v) d + slots (order v) v
        rw [fill all]
        unfold cap;omega
    have large (d) (hd : d ∈ w) : 2*r < d :=
      Nat.lt_of_not_ge (fun h => small ⟨d,hd,h⟩)
    obtain ⟨d,v,perm,special⟩ :
        ∃ d v, w.Perm (d::v) ∧ ((∃ x ∈ w, 2 ∣ x) → 2 ∣ d) := by
      by_cases ev : ∃ x ∈ w, 2 ∣ x
      · obtain ⟨d,hd,h⟩ := ev
        exact ⟨d,_,List.perm_cons_erase hd,fun _ => h⟩
      · cases w with
        | nil => simp at sum;omega
        | cons d v => exact ⟨d,v,.refl _,fun h => (ev h).elim⟩
    have big := large d (perm.symm.subset List.mem_cons_self)
    have hv (a) (ha : a ∈ v) := hw a (perm.symm.subset (List.mem_cons_of_mem _ ha))
    by_cases ev : ∃ t ∈ v, 2 ∣ t
    · obtain ⟨t,ht,div⟩ := ev
      have rest := List.perm_cons_erase ht
      have hp := perm.trans (rest.cons d)
      have tm : t ∈ w := perm.symm.subset (List.mem_cons_of_mem _ ht)
      have hr' (x) (hx : x ∈ v.erase t) := hv x (rest.symm.subset (List.mem_cons_of_mem _ hx))
      obtain ⟨e,p,b,h⟩ := two_even (special ⟨t,tm,div⟩) div hr'
        ((sum_perm hp).symm.trans sum) big (large t tm)
      exact ⟨e,p,b,by rw [slots_perm hp]; exact h⟩
    · have odd : ∀ x ∈ v, ¬ 2 ∣ x := fun x hx dx => ev ⟨x,hx,dx⟩
      have sv := (sum_perm perm).symm.trans sum
      rw [List.sum_cons] at sv
      obtain ⟨e,p,b,h⟩ := odd_rest hv sv big hr odd
      exact ⟨e,p,b,by rw [slots_perm perm];exact h⟩

def Window (m t : Nat) : Prop :=
  ∀ n, m ≤ n → ∀ p, Boundary.Permutes n p → Boundary.Avoids312 n p →
    ¬ Boundary.HeightAtLeastThree n p →
    ∃ e, 0 < e ∧ e ≤ t ∧ Emb m id n (power p e)

/-- Exact minimum over all host sizes, with the identity pattern fixed. -/
theorem exact_window (m : Nat) : Window m (g m) ∧ ∀ t, Window m t → g m ≤ t := by
  constructor
  · intro n h p hp hs ht
    obtain ⟨w,rfl,hw,H⟩ := Decompose.representation hp hs ht
    obtain ⟨e,he,b,c⟩ := enough hw h
    exact ⟨e,he,b,(FiniteTests.same (H e)).mpr (can_select hw c)⟩
  · intro t ht
    obtain ⟨w,hw,hs,hg⟩ := (g_partition m).1
    obtain ⟨hp,h3,h2,H⟩ := Decompose.converse hw
    subst m
    obtain ⟨e,he,b,c⟩ := ht _ (Nat.le_refl _) _ hp h3 h2
    have dv := (Examples.full_identity hw).mp ((FiniteTests.same (fun i _ => H e i)).mp c)
    rw [hg] at dv
    exact Nat.le_trans (Nat.le_of_dvd he dv) b

end Increasing
end
section
-- Sieve.lean
/-! Finite components of the logarithmic-window proof.
The representative x in [0,2m) is the original signed shift translated
by m. The bound on its distance from m is charged to this piece alone. -/
namespace Sieve
open Model

theorem centered {n m e : Nat} {p σ : Nat → Nat}
    (hp : Boundary.Permutes n p) (h3 : Boundary.Avoids312 n p)
    (h2 : ¬ Boundary.HeightAtLeastThree n p) (hit : Emb m σ n (power p e)) :
    ∃ xs : List (Nat × List Nat),
      (∀ b ∈ xs, 0 < b.1) ∧ (xs.map (fun b => b.2.length + 1)).sum ≤ m ∧
      (∀ b ∈ xs, ∀ a ∈ b.2, a < b.1 ∧ (a ≤ b.2.length ∨ b.1 - a ≤ b.2.length)) ∧
      Window.Success xs e ∧
      ∀ z, Window.Success xs z → Emb m σ n (power p z) := by
  obtain ⟨w,rfl,_,hw⟩ := Decompose.representation hp h3 h2
  obtain ⟨xs,hd,hc,hb,hv,hr⟩ :=
    Assign.assignment @Single.single ((FiniteTests.same (hw e)).mp hit)
  exact ⟨xs,hd,hc,hb,hv,fun z hz => (FiniteTests.same (hw z)).mpr (hr z hz)⟩

private theorem cancel_sum {a b c d : Nat} :
    (c+a) % d = (c+b) % d ↔ a % d = b % d := by
  constructor
  · intro h
    obtain ⟨r,s,he⟩ := Nat.mod_eq_mod_iff.mp h
    exact Nat.mod_eq_mod_iff.mpr ⟨r,s,by omega⟩
  · intro h
    rw [Nat.add_mod c a, Nat.add_mod c b,h]

theorem shift {a d m k : Nat} (hd : a < d) (hs : a ≤ k ∨ d-a ≤ k) (hk : k < m) :
    ∃ x, x < 2*m ∧ x ≤ m+k ∧ m ≤ x+k ∧
      ∀ y, (m+y) % d = x % d ↔ y % d = a % d := by
  rcases hs with h|h
  · exact ⟨m+a,by omega,by omega,by omega,fun _ => cancel_sum⟩
  · let x := m-(d-a)
    have hx : (m+a) % d = x % d := by
      rw [show m+a = x+d by unfold x;omega, Nat.add_mod_right]
    refine ⟨x,by unfold x;omega,by unfold x;omega,by unfold x;omega,?_⟩
    intro y
    rw [← hx, cancel_sum]

private theorem cancel_mul {c u i j : Nat} (hc : Nat.Coprime u c) :
    (c*i) % u = (c*j) % u ↔ i % u = j % u := by
  have aux (x y : Nat) (le : x ≤ y) (h : (c*x)%u = (c*y)%u) : x%u = y%u := by
    have eq : (c*(y-x))%u = 0 := by
      have ht : (c*x+c*(y-x))%u = (c*x+0)%u := by
        rw [← Nat.left_distrib, Nat.add_sub_of_le le, Nat.add_zero, h]
      simpa using cancel_sum.mp ht
    have dv := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero eq)
    obtain ⟨z,hz⟩ := dv
    have h' : y = x + u*z := by omega
    rw [h',Nat.add_mul_mod_self_left]
  constructor
  · intro h
    rcases Nat.le_total i j with le | le
    · exact aux i j le h
    · exact (aux j i le h.symm).symm
  · intro h
    rw [Nat.mul_mod c i,Nat.mul_mod c j,h]

theorem pullback {A g c u i j : Nat} (hg : 0 < g) (hc : Nat.Coprime u c) :
    (A+g*c*i) % (g*u) = (A+g*c*j) % (g*u) ↔ i % u = j % u := by
  rw [cancel_sum, Nat.mul_assoc g c i, Nat.mul_assoc g c j,
    Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
  exact (Nat.mul_right_inj (Nat.ne_of_gt hg)).trans (cancel_mul hc)

/-- A surviving class of j has modulus d/gcd(d,B). -/
theorem reduce_modulus {A B d i j : Nat} (hd : 0 < d) :
    (A+B*i) % d = (A+B*j) % d ↔ i % (d / d.gcd B) = j % (d / d.gcd B) := by
  have hg := Nat.gcd_pos_of_pos_left B hd
  have h := pullback (A:=A) (i:=i) (j:=j) hg (Nat.coprime_div_gcd_div_gcd hg)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d B),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right d B)] at h
  exact h

/-- Projections from different pieces agree at every common active
prime power for an identical shift. Here g is the part of B supported
on that prime, and c is the remaining unit. -/
theorem common_projection {A g c u d D i j x : Nat}
    (hg : 0 < g) (hc : Nat.Coprime u c) (hd : g*u ∣ d) (hD : g*u ∣ D)
    (hi : (A+g*c*i)%d = x%d) (hj : (A+g*c*j)%D = x%D) :
    i%u = j%u := by
  apply (pullback (A:=A) hg hc).mp
  rw [← Nat.mod_mod_of_dvd (A+g*c*i) hd, ← Nat.mod_mod_of_dvd (A+g*c*j) hD,
    hi,hj,Nat.mod_mod_of_dvd x hd,Nat.mod_mod_of_dvd x hD]

/-- Two adjacent lifts suffice. The choice avoids every shift in
[0,2m) at once for every modulus divisible by g*(u*p). -/
theorem next_digit {A g c u p m : Nat} (hg : 0 < g) (hu : 2*m < u)
    (hp : 1 < p) (hc : Nat.Coprime p c) (j : Nat) :
    ∃ t, t % u = j % u ∧
      ∀ i, i % (u*p) = t % (u*p) → ∀ d, g*(u*p) ∣ d →
        ∀ x, x < 2*m → (A+g*c*i)%d ≠ x%d := by
  let D := g*(u*p)
  let f := fun z => (A+g*c*z)%D
  have div : g*u ∣ D := by unfold D; rw [← Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
  have pos : 0 < u := by omega
  have ge : 2*m < g*u := Nat.lt_of_lt_of_le hu (Nat.le_mul_of_pos_left u hg)
  have geD : 2*m < D := Nat.lt_of_lt_of_le ge
    (Nat.le_of_dvd (Nat.mul_pos hg (Nat.mul_pos pos (by omega))) div)
  have pick : 2*m ≤ f j ∨ 2*m ≤ f (j+u) := by
    by_cases h1 : 2*m ≤ f j
    · exact .inl h1
    right
    apply Nat.le_of_not_gt
    intro h2
    have he : f j % (g*u) = f (j+u) % (g*u) := by
      unfold f
      rw [Nat.mod_mod_of_dvd _ div,Nat.mod_mod_of_dvd _ div,
        Nat.left_distrib (g*c) j u,← Nat.add_assoc,
        show g*c*u = g*u*c by ac_rfl,Nat.add_mul_mod_self_left]
    rw [Nat.mod_eq_of_lt (by omega : f j < g*u),
        Nat.mod_eq_of_lt (by omega : f (j+u) < g*u)] at he
    have eq : (A+g*c*j+0)%D = (A+g*c*j+g*c*u)%D := by
      rw [Nat.add_zero, Nat.add_assoc, ← Nat.left_distrib]
      exact he
    have dv := Nat.dvd_of_mod_eq_zero
      (show (g*c*u)%D = 0 by simpa using (cancel_sum.mp eq).symm)
    unfold D at dv
    rw [← Nat.mul_assoc, show g*c*u = g*u*c by ac_rfl] at dv
    have hp1 := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hg pos) dv
    have := hc.dvd_of_dvd_mul_left (n:=1) (by simpa using hp1)
    have := Nat.dvd_one.mp this
    omega
  obtain ⟨t,ht,hb⟩ : ∃ t, t%u = j%u ∧ 2*m ≤ f t := by
    rcases pick with h|h
    · exact ⟨j,rfl,h⟩
    · exact ⟨j+u,Nat.add_mod_right _ _,h⟩
  refine ⟨t,ht,?_⟩
  intro i hi d hd x hx bad
  have hmod : f i = f t := by
    apply cancel_sum.mpr
    rw [Nat.mul_assoc g c i,Nat.mul_assoc g c t]
    unfold D
    rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mul_mod c i,Nat.mul_mod c t,hi]
  have equal : f i = x := by
    unfold f D
    rw [← Nat.mod_mod_of_dvd _ hd,bad,Nat.mod_mod_of_dvd x hd,
        Nat.mod_eq_of_lt (by unfold D at geD;omega : x < g*(u*p))]
  omega

end Sieve
end
section
-- Descents.lean
/-! Exact arithmetic progression windows for a direct sum of descents. -/
namespace Descents
open Model Transfer

def target (r : Nat) := Rigid.lead (blocks 1 []) r
def Hit (r n : Nat) (p : Nat → Nat) (e : Nat) := Emb (2*r) (target r) n (power p e)

def AP (r t : Nat) : Prop :=
  ∀ (n : Nat) (p : Nat → Nat), Boundary.Permutes n p → Boundary.Avoids312 n p →
    ¬ Boundary.HeightAtLeastThree n p → ∀ A B, 0 < A → 0 < B →
    (∃ j, Hit r n p (A+B*j)) → ∃ j, j < t ∧ Hit r n p (A+B*j)

def Jacobsthal (r t : Nat) : Prop :=
  ∀ ps : List Nat, ps.length ≤ r → (∀ p ∈ ps, Prime p) →
    ∀ b, 0 < b → ∃ j, j < t ∧ Clear ps (b+j)

theorem pattern (r : Nat) : Boundary.Permutes (2*r) (target r) := by
  simpa [target] using Rigid.valid (w:=[]) (by simp) 1 r

theorem active {w : List Nat} {r e : Nat} (hw : ∀ d ∈ w, 0 < d) :
    Emb (2*r) (target r) w.sum (blocks e w) ↔
      ∃ v : List Nat, v.Sublist w ∧ v.length = r ∧ Clear v e := by
  constructor
  · induction w generalizing r with
    | nil =>
      intro h
      obtain ⟨f,b,_⟩ := h
      refine ⟨[],by simp,?_,by simp [Clear]⟩
      by_cases he : r = 0
      · simp [he]
      have := b 0 (by omega)
      simp at this
    | cons d w ih =>
      intro h
      have pos : ∀ c ∈ w, 0 < c := fun c m => hw c (by simp [m])
      cases r with
      | zero => exact ⟨[],by simp,by simp,by simp [Clear]⟩
      | succ r =>
        rw [List.sum_cons,blocks,show 2*(r+1) = 2+2*r by omega,target,Rigid.lead] at h
        rcases Rigid.split h with skip | ⟨ok,useD⟩
        · obtain ⟨v,s,l,c⟩ := ih (r:=r+1) pos (by
            rw [show 2*(r+1) = 2+2*r by omega,target,Rigid.lead];exact skip)
          exact ⟨v,s.cons d,l,c⟩
        · obtain ⟨v,s,l,c⟩ := ih (r:=r) pos useD
          exact ⟨d::v,s.cons_cons d,by simp [l],by simpa [Clear] using And.intro ok c⟩
  · rintro ⟨v,s,rfl,c⟩
    have hv := fun d h => hw d (s.subset h)
    have h := (Rigid.force (v:=v) (w:=[]) hv (by simp) 1 e).mpr ⟨c,by simp⟩
    apply Automaton.lift_sublist s
    simpa [target] using h

theorem ordinary {n r e : Nat} {p : Nat → Nat} (hp : Boundary.Permutes n p)
    (h3 : Boundary.Avoids312 n p) (h2 : ¬ Boundary.HeightAtLeastThree n p)
    (hit : Hit r n p e) : Hit r n p 1 := by
  obtain ⟨w,rfl,hw,pow⟩ := Decompose.representation hp h3 h2
  obtain ⟨v,s,l,c⟩ := (active hw).mp ((FiniteTests.same (pow e)).mp hit)
  apply (FiniteTests.same (pow 1)).mpr
  refine (active hw).mpr ⟨v,s,l,fun d h hd => c d h ?_⟩
  rw [Nat.eq_one_of_dvd_one hd]
  simp

private theorem factor {q : Nat} (h : 1 < q) : ∃ p, Prime p ∧ p ∣ q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases sub : ∃ d, 1 < d ∧ d < q ∧ d ∣ q
    · obtain ⟨d,hd,lt,dq⟩ := sub
      obtain ⟨p,hp,pd⟩ := ih d lt hd
      exact ⟨p,hp,Nat.dvd_trans pd dq⟩
    refine ⟨q,⟨h,?_⟩,Nat.dvd_refl _⟩
    intro d nd
    have pos := Nat.gcd_pos_of_pos_right d (show 0 < q by omega)
    have dv := Nat.gcd_dvd_right d q
    have lt : d.gcd q < q := by
      have := Nat.le_of_dvd (by omega : 0 < q) dv
      by_cases eq : d.gcd q = q
      · have := Nat.gcd_dvd_left d q
        rw [eq] at this
        exact (nd this).elim
      omega
    unfold Nat.Coprime
    exact Nat.eq_of_le_of_lt_succ pos (by
      by_cases b : 1 < d.gcd q
      · exact (sub ⟨_,b,lt,dv⟩).elim
      omega)

private theorem reduce {v : List Nat} {G a c z : Nat} (hg : 0 < G)
    (cop : a.Coprime c) (hv : ∀ d ∈ v, 0 < d)
    (good : Clear v (G*(a+c*z))) :
    ∃ ps : List Nat, ps.length ≤ v.length ∧ (∀ p ∈ ps, Prime p) ∧
      (∀ p ∈ ps, Nat.Coprime p c) ∧ ∀ j, Clear ps (a+c*j) → Clear v (G*(a+c*j)) := by
  induction v with
  | nil => exact ⟨[],by simp [Clear]⟩
  | cons d v ih =>
    obtain ⟨ps,l,pr,co,lift⟩ := ih (fun t h => hv t (by simp [h]))
      (fun t h => good t (by simp [h]))
    by_cases hit : ∃ j, d ∣ G*(a+c*j)
    · obtain ⟨i,hi⟩ := hit
      let q := d / d.gcd G
      have hd := hv d List.mem_cons_self
      have h := Nat.gcd_pos_of_pos_right d hg
      have eq := Nat.mul_div_cancel' (Nat.gcd_dvd_left d G)
      have hq : 1 < q := by
        have hde : d.gcd G*q = d := eq
        have pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d G)) h
        by_cases one : q = 1
        · rw [one,Nat.mul_one] at hde
          have := Nat.gcd_dvd_right d G
          rw [hde] at this
          exact (good d List.mem_cons_self (Nat.dvd_mul_right_of_dvd this _)).elim
        omega
      obtain ⟨p,hp,dv⟩ := factor hq
      have proj (x : Nat) (dd : d ∣ G*x) : p ∣ x := by
        apply Nat.dvd_trans dv
        apply (Nat.coprime_div_gcd_div_gcd h).dvd_of_dvd_mul_left
        apply Nat.dvd_of_mul_dvd_mul_left h
        rw [eq,← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right d G)]
        exact dd
      have cp : p.Coprime c := Nat.Coprime.coprime_dvd_left (proj _ hi)
        (by unfold Nat.Coprime;rw [Nat.gcd_add_mul_left_left];exact cop)
      refine ⟨p::ps,by simp [l],List.forall_mem_cons.mpr ⟨hp,pr⟩,List.forall_mem_cons.mpr ⟨cp,co⟩,?_⟩
      intro j hj
      rw [Clear,List.forall_mem_cons]
      exact ⟨fun dd => hj p List.mem_cons_self (proj _ dd),
        lift j (fun t ht => hj t (by simp [ht]))⟩
    · refine ⟨ps,by simp; omega,pr,co,?_⟩
      intro j hj
      rw [Clear,List.forall_mem_cons]
      exact ⟨fun dd => hit ⟨j,dd⟩,lift j hj⟩

private theorem multiple {ps : List Nat} {c : Nat}
    (hp : ∀ p ∈ ps, Prime p) (hc : ∀ p ∈ ps, Nat.Coprime p c) :
    ∃ M : Nat, 0 < M ∧ M.Coprime c ∧ ∀ p ∈ ps, p ∣ M := by
  induction ps with
  | nil => exact ⟨1,by decide,Nat.coprime_one_left _,by simp⟩
  | cons p ps ih =>
    rw [List.forall_mem_cons] at hp hc
    obtain ⟨M,pos,co,dv⟩ := ih hp.2 hc.2
    refine ⟨p*M,Nat.mul_pos (Nat.lt_trans (by decide) hp.1.1) pos,hc.1.mul_left co,?_⟩
    rw [List.forall_mem_cons]
    exact ⟨Nat.dvd_mul_right _ _,fun q h => Nat.dvd_mul_left_of_dvd (dv q h) _⟩

private theorem shift {ps : List Nat} {c : Nat} (hp : ∀ p ∈ ps, Prime p)
    (hc : ∀ p ∈ ps, Nat.Coprime p c) (a : Nat) :
    ∃ b, 0 < b ∧ ∀ j, Clear ps (b+j) → Clear ps (a+c*j) := by
  obtain ⟨M,pos,co,dv⟩ := multiple hp hc
  let f := fun i => if i = 0 then a%M else c*i%M
  have bound (i) (_ : i ≤ M) : f i < M := by unfold f;split <;> exact Nat.mod_lt _ pos
  obtain ⟨i,b,lt,le,eq⟩ := Increasing.pigeon M f bound
  have bp : 0 < b := by omega
  have eq' : a%M = c*b%M := by
    simp [f,show b ≠ 0 by omega] at eq
    split at eq
    · exact eq
    · have h := (Sieve.pullback (A:=0) (g:=1) (i:=i) (j:=b) (by decide) co).mp (by simpa using eq)
      rw [Nat.mod_eq_of_lt (by omega : i < M)] at h
      by_cases be : b = M
      · rw [be,Nat.mod_self] at h;omega
      rw [Nat.mod_eq_of_lt (by omega : b < M)] at h
      omega
  refine ⟨b,bp,?_⟩
  intro j clear p mem dd
  have fact : (c*(b+j))%p = (a+c*j)%p := by
    have he : a%p = (c*b)%p := by
      rw [← Nat.mod_mod_of_dvd a (dv p mem),eq',Nat.mod_mod_of_dvd _ (dv p mem)]
    rw [Nat.left_distrib,Nat.add_mod,Nat.add_mod a,he]
  exact clear p mem ((hc p mem).dvd_of_dvd_mul_left
    (Nat.dvd_of_mod_eq_zero (fact.trans (Nat.mod_eq_zero_of_dvd dd))))

theorem exact (r t : Nat) : AP r t ↔ Jacobsthal r t := by
  constructor
  · intro bound ps len pr b hb
    let w := ps ++ List.replicate (r-ps.length) 2
    have size : w.length = r := by simp [w];omega
    have hd (d : Nat) (h : d ∈ w) : 1 < d := by
      rcases List.mem_append.mp h with a|a
      · exact (pr d a).1
      · have := (List.mem_replicate.mp a).2;omega
    have hw (d) (h : d ∈ w) : 0 < d := Nat.lt_trans (by decide) (hd d h)
    obtain ⟨hp,h3,h2,pow⟩ := Decompose.converse hw
    have test (e : Nat) : Hit r w.sum (blocks 1 w) e ↔ Clear w e := by
      unfold Hit target
      rw [FiniteTests.same (fun i _ => pow e i)]
      have H := Rigid.force (v:=w) (w:=[]) hw (by simp) 1 e
      simpa [size,Clear] using H
    let L := Landau.order w
    have pos : 0 < L := Landau.order_pos hw
    have good : Clear w (b+1*(b*L+1-b)) := by
      rw [Nat.one_mul,Nat.add_sub_of_le (by have := Nat.mul_le_mul_left b pos;omega)]
      intro d m dd
      have dv := (Landau.order_spec w L).mp (Nat.dvd_refl L) d m
      have one := Nat.eq_one_of_dvd_one
        ((Nat.dvd_add_right (Nat.dvd_mul_left_of_dvd dv b)).mp dd)
      have := hd d m
      omega
    obtain ⟨j,lt,hit⟩ := bound _ _ hp h3 h2 b 1 hb (by decide) ⟨_,(test _).mpr good⟩
    rw [Nat.one_mul,test] at hit
    exact ⟨j,lt,fun p h => hit p (List.mem_append_left _ h)⟩
  · rintro bound n p hp h3 h2 A B ha _ ⟨z,hit⟩
    obtain ⟨w,rfl,hw,pow⟩ := Decompose.representation hp h3 h2
    obtain ⟨v,s,l,ok⟩ := (active hw).mp ((FiniteTests.same (pow _)).mp hit)
    let G := A.gcd B
    let a := A/G
    let c := B/G
    have hG : 0 < G := Nat.gcd_pos_of_pos_left B ha
    have eq (j : Nat) : G*(a+c*j) = A+B*j := by
      unfold a c G
      rw [Nat.left_distrib,← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left A B),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)]
    obtain ⟨ps,le,pr,co,lift⟩ := reduce (z:=z) hG (Nat.coprime_div_gcd_div_gcd hG)
      (v:=v) (fun d h => hw d (s.subset h)) (by rwa [eq])
    obtain ⟨b,hb,sh⟩ := shift pr co a
    obtain ⟨j,lt,clear⟩ := bound ps (by omega) pr b hb
    refine ⟨j,lt,(FiniteTests.same (pow _)).mpr ((active hw).mpr ⟨v,s,l,?_⟩)⟩
    rw [← eq]
    exact lift j (sh j clear)

theorem finite (r : Nat) : Jacobsthal r (2^r) := by
  intro ps len pr b _
  have pos (p) (h : p ∈ ps) : 0 < p := Nat.lt_trans (by decide) (pr p h).1
  let L := Landau.order ps
  have hL : 0 < L := Landau.order_pos pos
  let xs : List (Nat × List Nat) := ps.map fun p => (p,[0])
  have key (e : Nat) : Window.Success xs e ↔ Clear ps e := by
    simp [Window.Success,xs,Clear,Nat.dvd_iff_mod_eq_zero]
  have good : Clear ps (b+1*(b*L+1-b)) := by
    rw [Nat.one_mul,Nat.add_sub_of_le (by have := Nat.mul_le_mul_left b hL;omega)]
    intro d m dd
    have dv := (Landau.order_spec ps L).mp (Nat.dvd_refl L) d m
    have one := Nat.eq_one_of_dvd_one
      ((Nat.dvd_add_right (Nat.dvd_mul_left_of_dvd dv b)).mp dd)
    have := (pr d m).1
    omega
  obtain ⟨j,hj,ok⟩ := Window.progression xs b 1
    (by simpa [xs] using pos) ⟨_,(key _).mpr good⟩
  rw [Nat.one_mul,key] at ok
  have prod (v : List Nat) :
      ((v.map (fun p => (p,([0] : List Nat)))).map (fun b => b.2.length+1)).prod =
        2^v.length := by
    induction v with
    | nil => simp
    | cons x v ih =>
      rw [List.map_cons,List.map_cons,List.prod_cons,ih,show (x::v).length = v.length + 1 by rfl,Nat.pow_succ,Nat.mul_comm]
      rfl
  unfold xs at hj
  rw [prod] at hj
  exact ⟨j,Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) len),ok⟩

theorem least (r : Nat) :
    ∃ t, Jacobsthal r t ∧ ∀ u, Jacobsthal r u → t ≤ u := by
  suffices ∀ k, Jacobsthal r k → ∃ t, Jacobsthal r t ∧ ∀ u, Jacobsthal r u → t ≤ u from
    this _ (finite r)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases ex : ∃ j, j < k ∧ Jacobsthal r j
    · obtain ⟨j,hj,h⟩ := ex
      exact ih j hj h
    exact ⟨k,hk,fun u hu => Nat.le_of_not_gt (fun lt => ex ⟨u,lt,hu⟩)⟩

noncomputable def J (r : Nat) := Classical.choose (least r)

theorem sharp (r : Nat) : AP r (J r) ∧ (∀ t, AP r t → J r ≤ t) ∧ J r ≤ 2^r := by
  have H : Jacobsthal r (J r) ∧ ∀ t, Jacobsthal r t → J r ≤ t :=
    Classical.choose_spec (least r)
  exact ⟨(exact _ _).mpr H.1,fun t ht => H.2 t ((exact _ _).mp ht),H.2 _ (finite r)⟩

theorem longest (r : Nat) :
    ∃ (ps : List Nat) (b y : Nat), ps.length = r ∧ (∀ p ∈ ps, Prime p) ∧ 0 < b ∧
      Run ps b y ∧ y+1 = J r := by
  have H := (exact r _).mp (sharp r).1
  obtain ⟨j,hj,_⟩ := H [] (by simp) (by simp) 1 (by decide)
  have ex : ∃ (qs : List Nat) (b : Nat), qs.length ≤ r ∧ (∀ p ∈ qs, Prime p) ∧
      0 < b ∧ ∀ i, i < J r-1 → ¬ Clear qs (b+i) := by
    apply Classical.byContradiction
    intro hn
    have cut : Jacobsthal r (J r-1) := by
      intro qs l pr b hb
      apply Classical.byContradiction
      intro fail
      exact hn ⟨qs,b,l,pr,hb,fun i hi h => fail ⟨i,hi,h⟩⟩
    have := (sharp r).2.1 _ ((exact _ _).mpr cut)
    omega
  obtain ⟨qs,b,l,pr,hb,run⟩ := ex
  obtain ⟨p,hp,_⟩ := factor (q:=2) (by decide)
  let ps := qs ++ List.replicate (r-qs.length) p
  have size : ps.length = r := by simp [ps];omega
  have ok (d) (hd : d ∈ ps) : Prime d := by
    rcases List.mem_append.mp hd with h|h
    · exact pr d h
    · rw [(List.mem_replicate.mp h).2];exact hp
  have blocked (i : Nat) (hi : i < J r-1) : ¬ Clear ps (b+i) :=
    fun good => run i hi (fun d h => good d (List.mem_append_left _ h))
  obtain ⟨i,lt,free⟩ := H ps (by omega) ok b hb
  have eq : i = J r - 1 := by
    have : ¬ i < J r - 1 := fun h => blocked i h free
    omega
  exact ⟨ps,b,i,size,ok,hb,⟨free,by rw [eq];exact blocked⟩,by omega⟩

theorem spaced (n r : Nat) : ∃ A, 0 < A ∧
    First (n+2*r) A (A+Landau.g n*J r-1) := by
  obtain ⟨ps,b,y,size,pr,hb,run,eq⟩ := longest r
  have h := Transfer.translated n (fun d hd => (pr d hd).1) hb run
  rwa [size,eq] at h

end Descents
end
section
-- Brun.lean
/-! Two applications of the same truncation. For a fixed integer use
zero-one weights indicating hits and sum the bounds over the interval.
For the model use r_p/p. No independence is assumed for the first use. -/
namespace Brun

def valid (w : List Rat) : Prop := ∀ x ∈ w, 0 ≤ x ∧ x ≤ 1

def survival : List Rat → Rat
  | [] => 1
  | x::xs => (1-x) * survival xs

def cut : List Rat → Nat → Rat
  | [], _ => 1
  | _::_, 0 => 1
  | x::xs, s+1 => cut xs (s+1) - x * cut xs s

def term : List Rat → Nat → Rat
  | _, 0 => 1
  | [], _+1 => 0
  | x::xs, s+1 => term xs (s+1) + x * term xs s

def mass : List Rat → Rat
  | [] => 0
  | x::xs => x + mass xs

def fac : Nat → Rat
  | 0 => 1
  | n+1 => ((n:Rat)+1)*fac n

private theorem tail {x xs} (h : valid (x::xs)) : valid xs :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem survival_bounds {xs} (h : valid xs) : 0 ≤ survival xs ∧ survival xs ≤ 1 := by
  induction xs with
  | nil => simp [survival]; decide
  | cons x xs ih =>
    obtain ⟨hx,h1⟩ := h x List.mem_cons_self
    obtain ⟨ha,hb⟩ := ih (tail h)
    rw [survival]
    have ha' := Rat.mul_nonneg (by grind : 0 ≤ 1-x) ha
    have hb' := Rat.mul_nonneg hx ha
    grind

theorem indicator (xs : List Bool) :
    survival (xs.map (fun b => if b then 1 else 0)) = if true ∈ xs then 0 else 1 := by
  induction xs with
  | nil => simp [survival]
  | cons x xs ih => cases x <;> simp [survival,ih] <;> grind

private theorem one_way {xs} (h : valid xs) (s : Nat) :
    (s%2 = 0 → survival xs ≤ cut xs s) ∧ (s%2 = 1 → cut xs s ≤ survival xs) := by
  induction xs generalizing s with
  | nil => simp [cut,survival]
  | cons x xs ih =>
    have hx := (h x List.mem_cons_self).1
    cases s with
    | zero =>
      simp only [cut]
      exact ⟨fun _ => (survival_bounds h).2,fun hbad => by omega⟩
    | succ s =>
      have a := ih (tail h) (s+1)
      have b := ih (tail h) s
      rw [cut,survival]
      constructor
      · intro he
        have h₁ := a.1 he
        have h₂ := Rat.mul_le_mul_of_nonneg_left (b.2 (by omega)) hx
        grind
      · intro ho
        have h₁ := a.2 ho
        have h₂ := Rat.mul_le_mul_of_nonneg_left (b.1 (by omega)) hx
        grind

theorem brackets {xs} (h : valid xs) (s : Nat) :
    (cut xs s ≤ survival xs ∧ survival xs ≤ cut xs (s+1)) ∨
    (cut xs (s+1) ≤ survival xs ∧ survival xs ≤ cut xs s) := by
  by_cases he : s%2 = 0
  · exact .inr ⟨(one_way h _).2 (by omega),(one_way h _).1 he⟩
  · exact .inl ⟨(one_way h _).2 (by omega),(one_way h _).1 (by omega)⟩

theorem gap (xs : List Rat) (s : Nat) :
    (s%2=0 → cut xs s - cut xs (s+1) = term xs (s+1)) ∧
    (s%2=1 → cut xs (s+1) - cut xs s = term xs (s+1)) := by
  induction xs generalizing s with
  | nil => simp [cut,term];grind
  | cons x xs ih =>
    cases s with
    | zero =>
      have hz : cut xs 0 = 1 := by cases xs <;> rfl
      have h := (ih 0).1 rfl
      rw [cut,cut,term,show term xs 0 = 1 by rw [term]]
      grind
    | succ s =>
      have h₁ := ih s
      have h₂ := ih (s+1)
      rw [cut,cut,term]
      constructor
      · intro e
        have := h₂.1 e
        have := h₁.2 (by omega)
        grind
      · intro e
        have := h₂.2 e
        have := h₁.1 (by omega)
        grind

private theorem nonneg {xs} (h : valid xs) : 0 ≤ mass xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih => exact Rat.add_nonneg (h x List.mem_cons_self).1 (ih (tail h))

private theorem pow_step {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (s : Nat) :
    y^(s+1) + ((s:Rat)+1)*x*y^s ≤ (x+y)^(s+1) := by
  induction s with
  | zero => simp;grind
  | succ s ih =>
    have h₁ := Rat.mul_le_mul_of_nonneg_right ih (Rat.add_nonneg hx hy)
    have h₂ := Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (Rat.add_nonneg (Rat.natCast_nonneg (a:=s)) (by decide : (0:Rat) ≤ 1)) hx)
      hx) (Rat.pow_nonneg (n:=s) hy)
    rw [Rat.pow_succ y (s+1),Rat.pow_succ (x+y) (s+1)]
    rw [Rat.pow_succ y s] at *
    rw [Rat.natCast_add,show ((1:Nat):Rat) = 1 by rfl]
    grind

theorem moment {xs} (h : valid xs) (s : Nat) : fac s * term xs s ≤ mass xs ^ s := by
  induction xs generalizing s with
  | nil =>
    cases s with
    | zero => simp [fac,term]
    | succ n =>
      rw [term,Rat.mul_zero]
      exact Rat.pow_nonneg (by simp [mass])
  | cons x xs ih =>
    cases s with
    | zero => simp [fac,term]
    | succ s =>
      have hx := (h x List.mem_cons_self).1
      have h₁ := ih (tail h) (s+1)
      have hn : 0 ≤ (s:Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide)
      have h₂ := Rat.mul_le_mul_of_nonneg_left (ih (tail h) s) (Rat.mul_nonneg hn hx)
      have h₃ := pow_step hx (nonneg (tail h)) s
      rw [term,mass]
      rw [fac] at h₁ ⊢
      grind

end Brun
end
section
-- Mixed.lean
namespace Mixed
open Model Realize Spectrum

def t : Test := ⟨5,1,2⟩
def u : Test := ⟨10,1,2⟩
def exceptional (d : Nat) : Prop := d ∈ [3,9,10]

theorem exact_chain {w : List Nat} (hw : ∀ d ∈ w, 0 < d) :
    avoids (family t [u] 2) w ↔ language [1,2,5] exceptional 2 w := by
  have ht : ∀ s ∈ [t,u], s.Valid := by
    simp [t,u,Test.Valid]
  have hu (d : Nat) (hd : 0 < d) : ¬ u.Pass d ↔ 10%d < 2 := by
    have := Nat.mod_lt 10 hd
    simp only [Test.Pass,u]
    omega
  have he (d : Nat) (hd : 0 < d) (hh : 10%d < 2) : t.Pass d ↔ exceptional d := by
    have := Nat.mod_lt 5 hd
    rw [exceptional,← (Examples.example_alphabets d hd).2.1]
    simp only [Test.Pass,t]
    omega
  have ha (d : Nat) (hd : 0 < d) :
      10%d < 2 ↔ d ∈ [1,2,5] ∨ exceptional d := by
    rw [exceptional,← (Examples.example_alphabets d hd).2.1,
        ← (Examples.example_alphabets d hd).2.2]
    omega
  rw [family_iff ht hw,language]
  simp only [List.forall_mem_singleton]
  constructor
  · rintro ⟨hc,hu'⟩
    have hb := fun d hd => (hu d (hw d hd)).mp (hu' d hd)
    refine ⟨fun d hd => (ha d (hw d hd)).mp (hb d hd),?_⟩
    rwa [count_congr (Q:=exceptional) (w:=w) (fun d hd => he d (hw d hd) (hb d hd))] at hc
  · rintro ⟨hx,hc⟩
    have hb := fun d hd => (ha d (hw d hd)).mpr (hx d hd)
    refine ⟨?_,fun d hd => (hu d (hw d hd)).mpr (hb d hd)⟩
    rwa [count_congr (Q:=exceptional) (w:=w) (fun d hd => he d (hw d hd) (hb d hd))]

theorem unique_cuts {w : List Nat} (hw : ∀ d ∈ w, 0 < d) :
    avoids (family t [u] 2) w ↔
      ∃ R : Gaps, R.fits [1,2,5] exceptional ∧ R.rest.length < 2 ∧ R.word = w ∧
        ∀ S : Gaps, S.fits [1,2,5] exceptional → S.word = w → S = R := by
  have h : admissible [1,2,5] 5 exceptional := by
    refine ⟨⟨3,by simp [exceptional]⟩,?_,.inr ?_⟩
    · simp [exceptional]
    · have bound : 10 ≤ period 5 := by decide
      simp [exceptional]
      omega
  exact (exact_chain hw).trans (factorization h)

private theorem rotation (d e : Nat) (hd : 0 < d) (i : Nat) (hi : i < d) :
    power (blocks 1 [d]) e i = rot d e i := by
  rw [(Decompose.converse (w:=[d]) (by simpa using hd)).2.2.2 e i]
  simp [blocks,join,hi]

theorem not_hereditary :
    Emb 3 (blocks 1 [3]) 5 (blocks 1 [5]) ∧
    ¬ Emb 3 (Forced.peak 3) 5 (power (blocks 1 [5]) 5) ∧
    Emb 3 (Forced.peak 3) 3 (power (blocks 1 [3]) 5) := by
  have self : Emb 3 (rot 3 1) 3 (rot 3 1) :=
    ⟨id,by simp,fun _ _ h _ => h,by simp⟩
  have emb := FiniteTests.enlarge (D:=5) self (by decide)
  have r (d : Nat) (i : Nat) (hi : i < d) : blocks 1 [d] i = rot d 1 i := by
    simp [blocks,join,hi]
  have sub : Emb 3 (blocks 1 [3]) 5 (rot 5 1) := by
    obtain ⟨f,hb,hs,ho⟩ := emb
    refine ⟨f,hb,hs,fun i j hi hj => ?_⟩
    rw [r 3 i hi,r 3 j hj]
    exact ho i j hi hj
  rw [FiniteTests.same (r 5),FiniteTests.same (rotation 5 5 (by decide)),
      FiniteTests.same (rotation 3 5 (by decide)), Forced.char (by decide),Forced.char (by decide)]
  exact ⟨sub,by decide,by decide⟩

end Mixed
end
section
-- Paths.lean
/-!
A disjoint path expansion for the block automaton. Every stay at a state
allows an arbitrary word over its loop alphabet. Consecutive stays are
separated by one letter giving a strict transition.

The final coefficient formula is constructed from the graph, independently
of the list of accepted words. It sums over bounded state paths, then chooses
loop words and edge labels with the specified total size and number of parts.
-/
namespace Paths

open Loops (State Constraint step states rank accepts initial)

def Loop (M T : Nat) (s : State) (d : Nat) : Prop := 0 < d ∧ step M T s d = s

def Stays (M T : Nat) (s : State) (l : List Nat) : Prop := ∀ d ∈ l, Loop M T s d

def Edge (M T : Nat) (s t : State) (d : Nat) : Prop :=
  0 < d ∧ step M T s d = t ∧ t ≠ s

theorem edge_tail {M T : Nat} (ht : 0 < T) (s t : State) {d : Nat} (hd : T ≤ d) :
    Edge M T s t d ↔ Edge M T s t T := by
  unfold Edge
  rw [Loops.constant_tail _ _ _ hd]
  simp only [ht,show 0 < d by omega,true_and]

theorem tail_dichotomy {M T : Nat} (ht : 0 < T) (s t : State) :
    (∀ d, T ≤ d → Edge M T s t d) ∨ (∀ d, T ≤ d → ¬ Edge M T s t d) := by
  by_cases e : Edge M T s t T
  · exact .inl (fun _ h => (edge_tail ht s t h).mpr e)
  exact .inr (fun _ h he => e ((edge_tail ht s t h).mp he))

theorem loop_one {M T : Nat} {s : State} {d : Nat} (h : Loop M T s d) :
    Loop M T s 1 := ⟨Nat.zero_lt_one,Loops.one_loop h.2⟩

theorem loop_bound {cs : List Constraint} {M T : Nat}
    (bounds : ∀ c ∈ cs, c.m ≤ M ∧ c.e + c.m ≤ T) (eff : Loops.Effective cs)
    {s : State} (empty : s []) (safe : accepts cs s) {d : Nat} (h : Loop M T s d) :
    d < T :=
  Nat.lt_of_not_ge (fun hd => Loops.no_tail_loop bounds eff empty safe hd h.2)

/-- The starting state is supplied separately. Every strict edge records
its letter and target, followed by the remaining path. -/
inductive Trace where
  | stop (l : List Nat)
  | go (l : List Nat) (d : Nat) (t : State) (rest : Trace)

namespace Trace

def word : Trace → List Nat
  | .stop l => l
  | .go l d _ r => l ++ d :: r.word

def weight : Trace → Nat
  | .stop l => l.sum
  | .go l d _ r => l.sum + d + r.weight

def parts : Trace → Nat
  | .stop l => l.length
  | .go l _ _ r => l.length + 1 + r.parts

/-- The destinations of the strict edges, in order. -/
def route : Trace → List State
  | .stop _ => []
  | .go _ _ t r => t :: r.route

def finish (s : State) : Trace → State
  | .stop _ => s
  | .go _ _ t r => finish t r

def Valid (M T : Nat) (s : State) : Trace → Prop
  | .stop l => Stays M T s l
  | .go l d t r => Stays M T s l ∧ Edge M T s t d ∧ Valid M T t r

def push (xs : List Nat) : Trace → Trace
  | .stop l => .stop (xs ++ l)
  | .go l d t r => .go (xs ++ l) d t r

theorem push_word (xs : List Nat) (q : Trace) :
    (push xs q).word = xs ++ q.word := by
  cases q <;> simp [push,word]

theorem push_append (u v : List Nat) (q : Trace) :
    push (u ++ v) q = push u (push v q) := by
  cases q <;> simp [push]

theorem conservation (q : Trace) : q.word.sum = q.weight ∧ q.word.length = q.parts := by
  induction q with
  | stop => exact ⟨rfl,rfl⟩
  | go l d t r ih =>
    simp only [word,weight,parts,List.sum_append,List.sum_cons,List.length_append,
      List.length_cons,ih.1,ih.2]
    omega

variable {M T : Nat} {s : State} {q : Trace}

theorem push_valid (hv : Valid M T s q) {xs : List Nat} (hx : Stays M T s xs) :
    Valid M T s (push xs q) := by
  have add {l : List Nat} (hl : Stays M T s l) : Stays M T s (xs ++ l) :=
    fun d hd => (List.mem_append.mp hd).elim (hx d) (hl d)
  cases q with
  | stop l => exact add hv
  | go l d t r => exact ⟨add hv.1,hv.2⟩

theorem positive (hv : Valid M T s q) : ∀ d ∈ q.word, 0 < d := by
  induction q generalizing s with
  | stop l => exact fun d hd => (hv d hd).1
  | go l d t r ih =>
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact (hv.1 a h).1
    rcases List.mem_cons.mp h with rfl | hm
    · exact hv.2.1.1
    exact ih hv.2.2 a hm

theorem rank_bound (hv : Valid M T s q) (hs : s ∈ states M T) :
    q.route.length + rank M T (finish s q) ≤ rank M T s := by
  induction q generalizing s with
  | stop l => simp [route,finish]
  | go l d t r ih =>
    obtain ⟨_,⟨_,rfl,hne⟩,hr⟩ := hv
    have hdrop := Loops.rank_drop hs hne
    have := ih hr (Loops.closed hs d)
    simp only [route,List.length_cons,finish]
    omega

theorem visits (hv : Valid M T s q) (hs : s ∈ states M T) :
    ∀ t ∈ q.route, t ∈ states M T ∧ rank M T t < rank M T s := by
  induction q generalizing s with
  | stop => simp [route]
  | go l d t r ih =>
    obtain ⟨_,⟨_,rfl,hne⟩,hr⟩ := hv
    have hdrop := Loops.rank_drop hs hne
    have ht := Loops.closed hs d
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hold
    · exact ⟨ht,hdrop⟩
    obtain ⟨hu',hle⟩ := ih hr ht u hold
    exact ⟨hu',Nat.lt_trans hle hdrop⟩

theorem no_repeat (hv : Valid M T s q) (hs : s ∈ states M T) :
    (s :: q.route).Nodup := by
  refine List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (visits hv hs s h).2,?_⟩
  induction q generalizing s with
  | stop => simp [route]
  | go l d t r ih =>
    obtain ⟨_,⟨_,rfl,_⟩,hr⟩ := hv
    have ht := Loops.closed hs d
    exact List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (visits hr ht _ h).2, ih hr ht⟩

end Trace

variable {M T : Nat} {s : State} {q : Trace}

private theorem stay_fold {l : List Nat} (hl : Stays M T s l) :
    l.foldl (step M T) s = s := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.foldl_cons,(hl d List.mem_cons_self).2]
    exact ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))

theorem endpoint (hv : q.Valid M T s) :
    q.word.foldl (step M T) s = q.finish s := by
  induction q generalizing s with
  | stop => exact stay_fold hv
  | go l d t r ih =>
    obtain ⟨hl,⟨_,he,_⟩,hr⟩ := hv
    rw [Trace.word,List.foldl_append,stay_fold hl,List.foldl_cons,he]
    exact ih hr

/-- A path ending in an accepting state never visits a rejecting state. -/
theorem all_safe {cs : List Constraint} (hv : q.Valid M T s)
    (ha : accepts cs (q.finish s)) : ∀ u ∈ s :: q.route, accepts cs u := by
  induction q generalizing s with
  | stop l => simpa [Trace.route,Trace.finish] using ha
  | go l d t r ih =>
    obtain ⟨_,⟨_,rfl,_⟩,hr⟩ := hv
    have ht := ih hr ha
    rw [List.forall_mem_cons]
    refine ⟨?_,ht⟩
    exact Classical.byContradiction fun h =>
      Loops.absorbing_rejection cs M T s d h (ht _ List.mem_cons_self)

open Classical in
/-- Delete each stay from the strict state path, retaining the entire
word of loop labels in that state. -/
noncomputable def compress (M T : Nat) (s : State) : List Nat → Trace
  | [] => .stop []
  | d :: w =>
    if step M T s d = s then (compress M T s w).push [d]
    else .go [] d (step M T s d) (compress M T (step M T s d) w)

theorem decompress (M T : Nat) (s : State) (w : List Nat) :
    (compress M T s w).word = w := by
  induction w generalizing s with
  | nil => rfl
  | cons d w ih =>
    rw [compress]
    split <;> simp [Trace.push_word,Trace.word,ih]

theorem compress_valid (M T : Nat) (s : State) {w : List Nat} (hw : ∀ d ∈ w, 0 < d) :
    (compress M T s w).Valid M T s := by
  induction w generalizing s with
  | nil => intro d h; simp at h
  | cons d w ih =>
    have hd := hw d List.mem_cons_self
    have ht : ∀ a ∈ w, 0 < a := fun a ha => hw a (List.mem_cons_of_mem _ ha)
    rw [compress]
    split
    · next he =>
      exact Trace.push_valid (ih s ht) (fun a ha => (List.mem_singleton.mp ha).symm ▸ ⟨hd,he⟩)
    · next he =>
      exact ⟨by simp [Stays],⟨hd,rfl,he⟩,ih _ ht⟩

private theorem compress_stay {l : List Nat} (hl : Stays M T s l) (w : List Nat) :
    compress M T s (l ++ w) = (compress M T s w).push l := by
  induction l with
  | nil => rw [List.nil_append]; cases compress M T s w <;> rfl
  | cons d l ih =>
    have ht : Stays M T s l := fun a ha => hl a (List.mem_cons_of_mem _ ha)
    rw [List.cons_append,compress,ite_eq_left (hl d List.mem_cons_self).2,
      ih ht,← Trace.push_append]
    rfl

theorem recompress (hv : q.Valid M T s) : compress M T s q.word = q := by
  induction q generalizing s with
  | stop l =>
    simpa [compress,Trace.word,Trace.push] using compress_stay hv []
  | go l d t r ih =>
    obtain ⟨hl,⟨_,rfl,hne⟩,hr⟩ := hv
    rw [Trace.word,compress_stay hl,compress,ite_eq_right hne,ih hr,Trace.push,List.append_nil]

theorem unique (M T : Nat) (s : State) (w : List Nat) (hw : ∀ d ∈ w, 0 < d) :
    ∃ q : Trace, q.Valid M T s ∧ q.word = w ∧
      ∀ r : Trace, r.Valid M T s → r.word = w → r = q := by
  refine ⟨compress M T s w, compress_valid M T s hw, decompress M T s w,?_⟩
  intro r hr he
  rw [← he, recompress hr]

/- Finite indexing of paths and truncated loop factors. A list of possible
states need not be duplicate-free, since it may enumerate subsets of a
finite universe in different ways. We explicitly remove repetitions. -/
open Classical in
noncomputable def dedup {α : Type} : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

private theorem mem_dedup {α : Type} {x : α} (xs : List α) :
    x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons y ys ih =>
    rw [dedup]
    split
    · next h =>
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun a => a.elim (fun he => he.symm ▸ h) id⟩
    simp only [List.mem_cons,ih]

private theorem nodup_dedup {α : Type} (xs : List α) : (dedup xs).Nodup := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    rw [dedup]
    split
    · exact ih
    · next h => exact List.nodup_cons.mpr ⟨fun a => h ((mem_dedup _).mp a),ih⟩

def upTo {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => [] :: xs.flatMap fun x => (upTo xs k).map (List.cons x)

private theorem mem_upTo {α : Type} {xs w : List α} {k : Nat} :
    w ∈ upTo xs k ↔ w.length ≤ k ∧ ∀ x ∈ w, x ∈ xs := by
  induction k generalizing w with
  | zero => cases w <;> simp [upTo]
  | succ k ih =>
    cases w with
    | nil => simp [upTo]
    | cons x w =>
      rw [upTo,List.mem_cons,List.mem_flatMap]
      constructor
      · rintro (h | ⟨a,ha,hm⟩)
        · cases h
        obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
        cases he
        obtain ⟨hl,hw⟩ := ih.mp hv
        exact ⟨Nat.succ_le_succ hl,List.forall_mem_cons.mpr ⟨ha,hw⟩⟩
      rintro ⟨hl,hm⟩
      obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp hm
      exact .inr ⟨x,hx,List.mem_map.mpr ⟨w,ih.mpr ⟨Nat.le_of_succ_le_succ hl,hw⟩,rfl⟩⟩

/-- A skeleton lists destinations, with no loop lengths or edge labels. -/
def Skeleton (M T : Nat) (cs : List Constraint) (s : State) : List State → Prop
  | [] => accepts cs s
  | t :: ts => accepts cs s ∧ (∃ d, Edge M T s t d) ∧ Skeleton M T cs t ts

theorem edge_exists {s t : State} (ht : 0 < T) :
    (∃ d, Edge M T s t d) ↔ ∃ d, d ≤ T ∧ Edge M T s t d := by
  constructor
  · rintro ⟨d,hd⟩
    by_cases h : d ≤ T
    · exact ⟨d,h,hd⟩
    exact ⟨T,Nat.le_refl _,(edge_tail ht s t (by omega : T ≤ d)).mp hd⟩
  exact fun ⟨d,_,hd⟩ => ⟨d,hd⟩

open Classical in
noncomputable def skeletons (M T : Nat) (cs : List Constraint) (s : State) :
    List (List State) :=
  (dedup (upTo (states M T) (rank M T s))).filter fun ts => decide (Skeleton M T cs s ts)

theorem skeletons_nodup (M T : Nat) (cs : List Constraint) (s : State) :
    (skeletons M T cs s).Nodup := List.Pairwise.filter _ (nodup_dedup _)

theorem mem_skeletons {cs : List Constraint} {ts : List State} :
    ts ∈ skeletons M T cs s ↔
      (ts.length ≤ rank M T s ∧ ∀ t ∈ ts, t ∈ states M T) ∧ Skeleton M T cs s ts := by
  classical
  simp only [skeletons,List.mem_filter,mem_dedup,mem_upTo,decide_eq_true_eq]

theorem finish_iff {cs : List Constraint} (hv : q.Valid M T s) :
    Skeleton M T cs s q.route ↔ accepts cs (q.finish s) := by
  induction q generalizing s with
  | stop => exact Iff.rfl
  | go l d t r ih =>
    simp only [Trace.route,Skeleton,Trace.finish,ih hv.2.2]
    exact ⟨fun h => h.2.2,fun h =>
      ⟨all_safe hv h s List.mem_cons_self,⟨d,hv.2.1⟩,h⟩⟩

theorem covers {cs : List Constraint} (hv : q.Valid M T s) (hs : s ∈ states M T)
    (ha : accepts cs (q.finish s)) : q.route ∈ skeletons M T cs s :=
  mem_skeletons.mpr ⟨⟨Nat.le_trans (Nat.le_add_right _ _) (q.rank_bound hv hs),
    fun t ht => (q.visits hv hs t ht).1⟩,(finish_iff hv).mpr ha⟩

open Classical in
/-- Truncate the geometric factor to bidegrees at most (n,k). -/
noncomputable def stays (M T : Nat) (s : State) (n k : Nat) : List (List Nat) :=
  (dedup (upTo (List.range (n+1)) k)).filter fun l =>
    decide (Stays M T s l ∧ l.sum ≤ n)

private theorem le_sum {d : Nat} {l : List Nat} (h : d ∈ l) : d ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    have := ih ht
    omega

theorem mem_stays {n k : Nat} {l : List Nat} :
    l ∈ stays M T s n k ↔ Stays M T s l ∧ l.sum ≤ n ∧ l.length ≤ k := by
  classical
  simp only [stays,List.mem_filter,mem_dedup,mem_upTo,List.mem_range,decide_eq_true_eq]
  exact ⟨fun ⟨⟨hl,_⟩,h,hs⟩ => ⟨h,hs,hl⟩,
    fun ⟨h,hs,hl⟩ => ⟨⟨hl,fun _ hx => Nat.lt_succ_of_le (Nat.le_trans (le_sum hx) hs)⟩,h,hs⟩⟩

theorem stays_nodup (M T : Nat) (s : State) (n k : Nat) :
    (stays M T s n k).Nodup := List.Pairwise.filter _ (nodup_dedup _)

open Classical in
noncomputable def exits (M T : Nat) (s t : State) (l : List Nat) (n k : Nat) : List Nat :=
  (List.range (n+1)).filter fun d =>
    decide (Edge M T s t d ∧ l.sum + d ≤ n ∧ l.length + 1 ≤ k)

theorem mem_exits {t : State} {l : List Nat} {n k d : Nat} :
    d ∈ exits M T s t l n k ↔ Edge M T s t d ∧ l.sum + d ≤ n ∧ l.length + 1 ≤ k := by
  classical
  simp only [exits,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨by have := h.2.1; omega,h⟩⟩

open Classical in
/-- Coefficient extraction from the last geometric factor. -/
noncomputable def last (M T : Nat) (s : State) (n k : Nat) : List (List Nat) :=
  (stays M T s n k).filter fun l => decide (l.sum = n ∧ l.length = k)

theorem mem_last {l : List Nat} {n k : Nat} :
    l ∈ last M T s n k ↔ Stays M T s l ∧ l.sum = n ∧ l.length = k := by
  classical
  simp only [last,List.mem_filter,mem_stays,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega,by omega⟩,h.2⟩⟩

/-- Expand one path by independent factors. The residual bidegree is
obtained by subtracting the length and block count already consumed. -/
noncomputable def expand (M T : Nat) (s : State) :
    List State → Nat → Nat → List Trace
  | [], n, k => (last M T s n k).map Trace.stop
  | t :: ts, n, k =>
    (stays M T s n k).flatMap fun l =>
      (exits M T s t l n k).flatMap fun d =>
        (expand M T t ts (n-(l.sum+d)) (k-(l.length+1))).map (Trace.go l d t)

theorem mem_expand {ts : List State} {n k : Nat} :
    q ∈ expand M T s ts n k ↔
      q.Valid M T s ∧ q.route = ts ∧ q.weight = n ∧ q.parts = k := by
  induction ts generalizing s n k q with
  | nil =>
    cases q with
    | stop l =>
      simp only [expand,List.mem_map,Trace.stop.injEq,exists_eq_right,
        mem_last,Trace.Valid,Trace.route,Trace.weight,Trace.parts,true_and]
    | go => simp [expand,Trace.route]
  | cons t ts ih =>
    rw [expand,List.mem_flatMap]
    constructor
    · rintro ⟨l,hl,h⟩
      obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      obtain ⟨hloop,_,_⟩ := mem_stays.mp hl
      obtain ⟨hedge,hsize,hparts⟩ := mem_exits.mp hd
      obtain ⟨hv,he,hn,hk⟩ := ih.mp hr
      simp only [Trace.Valid,Trace.route,Trace.weight,Trace.parts,he]
      exact ⟨⟨hloop,hedge,hv⟩,trivial,by omega,by omega⟩
    cases q with
    | stop => simp [Trace.route]
    | go l d u r =>
      simp only [Trace.Valid,Trace.route,Trace.weight,Trace.parts,List.cons.injEq]
      rintro ⟨⟨hl,hd,hv⟩,⟨rfl,he⟩,hn,hk⟩
      refine ⟨l,mem_stays.mpr ⟨hl,by omega,by omega⟩,List.mem_flatMap.mpr
        ⟨d,mem_exits.mpr ⟨hd,by omega,by omega⟩,List.mem_map.mpr ⟨r,?_,rfl⟩⟩⟩
      exact ih.mpr ⟨hv,he,by omega,by omega⟩

private theorem disjoint_flatMap {α β : Type} {xs : List α} {f : α → List β}
    (hx : xs.Nodup) (hf : ∀ a ∈ xs, (f a).Nodup)
    (disj : ∀ a b, ∀ x ∈ f a, x ∈ f b → a = b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.nodup_append]
    obtain ⟨hne,ht⟩ := List.nodup_cons.mp hx
    refine ⟨hf a List.mem_cons_self,ih ht (fun b hb => hf b (List.mem_cons_of_mem _ hb)),?_⟩
    intro x hx y hy e
    subst y
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hy
    exact hne ((disj a b _ hx h).symm ▸ hb)

theorem expand_nodup (M T : Nat) (s : State) (ts : List State) (n k : Nat) :
    (expand M T s ts n k).Nodup := by
  induction ts generalizing s n k with
  | nil =>
    rw [expand]
    have h : (last M T s n k).Nodup := List.Pairwise.filter _ (stays_nodup _ _ _ _ _)
    exact List.Pairwise.map _ (fun _ _ hne he => hne (Trace.stop.inj he)) h
  | cons t ts ih =>
    rw [expand]
    apply disjoint_flatMap (stays_nodup _ _ _ _ _)
    · intro l _
      have hd : (exits M T s t l n k).Nodup := List.Pairwise.filter _ List.nodup_range
      apply disjoint_flatMap hd
      · intro d _
        exact List.Pairwise.map _
          (fun _ _ hne he => hne (Trace.go.inj he).2.2.2) (ih t _ _)
      intro d e x hx hy
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨u,_,h⟩ := List.mem_map.mp hy
      exact (Trace.go.inj h).2.1.symm
    intro a b x hx hy
    obtain ⟨d,_,he⟩ := List.mem_flatMap.mp hx
    obtain ⟨e,_,hf⟩ := List.mem_flatMap.mp hy
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨u,_,h⟩ := List.mem_map.mp hf
    exact (Trace.go.inj h).1.symm

/-- The finite-alphabet Cauchy product in one bidegree, for a fixed
nonempty list of strict transitions. -/
theorem coefficient_step (M T : Nat) (s t : State) (ts : List State) (n k : Nat) :
    (expand M T s (t::ts) n k).length =
      ((stays M T s n k).map fun l =>
        ((exits M T s t l n k).map fun d =>
          (expand M T t ts (n-(l.sum+d)) (k-(l.length+1))).length).sum).sum := by
  rw [expand]
  simp only [List.length_flatMap,List.length_map]

theorem coefficient_stop (M T : Nat) (s : State) (n k : Nat) :
    (expand M T s [] n k).length = (last M T s n k).length := by
  rw [expand,List.length_map]

/-- Sum the expansions of all accepting paths from a given state. -/
noncomputable def paths (M T : Nat) (cs : List Constraint) (s : State)
    (n k : Nat) : List Trace :=
  (skeletons M T cs s).flatMap fun ts => expand M T s ts n k

theorem paths_nodup (M T : Nat) (cs : List Constraint) (s : State) (n k : Nat) :
    (paths M T cs s n k).Nodup := by
  apply disjoint_flatMap (skeletons_nodup _ _ _ _) (fun _ _ => expand_nodup _ _ _ _ _ _)
  intro a b x ha hb
  exact (mem_expand.mp ha).2.1.symm.trans (mem_expand.mp hb).2.1

theorem mem_paths {cs : List Constraint} {n k : Nat} (hs : s ∈ states M T) :
    q ∈ paths M T cs s n k ↔
      q.Valid M T s ∧ accepts cs (q.finish s) ∧ q.weight = n ∧ q.parts = k := by
  rw [paths,List.mem_flatMap]
  constructor
  · rintro ⟨ts,hsk,h⟩
    obtain ⟨hv,rfl,hn,hk⟩ := mem_expand.mp h
    exact ⟨hv,(finish_iff hv).mp (mem_skeletons.mp hsk).2,hn,hk⟩
  rintro ⟨hv,ha,hn,hk⟩
  exact ⟨q.route,covers hv hs ha,mem_expand.mpr ⟨hv,rfl,hn,hk⟩⟩

theorem words_nodup (M T : Nat) (cs : List Constraint) (s : State) (n k : Nat)
    (hs : s ∈ states M T) : ((paths M T cs s n k).map Trace.word).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (paths_nodup _ _ _ _ _ _)
  intro u v hu hv hne he
  have h := recompress ((mem_paths hs).mp hu).1
  rw [he,recompress ((mem_paths hs).mp hv).1] at h
  exact hne h.symm

/-- Expanding independent path factors gives exactly the accepted words,
up to order, and every such word appears only once. -/
theorem path_bijection (M T : Nat) (cs : List Constraint) (s : State) (n k : Nat)
    (hs : s ∈ states M T) :
    ((paths M T cs s n k).map Trace.word).Perm
      (Series.words (step M T) (accepts cs) s n k) := by
  apply (List.perm_ext_iff_of_nodup (words_nodup _ _ _ _ _ _ hs)
    (Series.words_nodup _ _ _ _ _)).mpr
  intro w
  rw [List.mem_map,Series.mem_words]
  constructor
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨hv,ha,hn,hk⟩ := (mem_paths hs).mp hr
    rw [endpoint hv]
    exact ⟨Trace.positive hv,r.conservation.1.trans hn,r.conservation.2.trans hk,ha⟩
  rintro ⟨hw,hn,hk,ha⟩
  let r := compress M T s w
  have hv := compress_valid M T s hw
  have he : r.word = w := decompress M T s w
  refine ⟨r,(mem_paths hs).mpr ⟨hv,?_,?_,?_⟩,he⟩
  · rw [← endpoint hv, he]
    exact ha
  · rw [← r.conservation.1,he,hn]
  rw [← r.conservation.2,he,hk]

/-- Length/cycle coefficient of the permutation series as a finite sum
over skeletons. Each summand is given by coefficient_step and coefficient_stop. -/
theorem expansion (cs : List Constraint) (n k : Nat) :
    Enumeration.counts cs n k =
    let M := Enumeration.size cs
    let T := Enumeration.cutoff cs
    (((skeletons M T cs initial).map fun ts =>
      (expand M T initial ts n k).length).sum : Int) := by
  let M := Enumeration.size cs
  let T := Enumeration.cutoff cs
  have hs : initial ∈ states M T := Loops.finite_states M T []
  have h := (path_bijection M T cs initial n k hs).length_eq
  rw [List.length_map,paths,List.length_flatMap] at h
  rw [Enumeration.transfer]
  exact congrArg Int.ofNat h.symm

/-- Even before truncating in a bidegree, the path index is exact.
Every listed skeleton has an accepted witness using just its strict
transitions. Thus no summand is identically zero. -/
theorem skeleton_witness {cs : List Constraint} {ts : List State}
    (h : Skeleton M T cs s ts) :
    ∃ q : Trace, q.Valid M T s ∧ q.route = ts ∧ accepts cs (q.finish s) ∧
      q.parts = ts.length := by
  induction ts generalizing s with
  | nil => exact ⟨.stop [],by simp [Trace.Valid,Stays],rfl,h,rfl⟩
  | cons t ts ih =>
    obtain ⟨_,⟨d,hd⟩,ht⟩ := h
    obtain ⟨r,hv,he,ha,hk⟩ := ih ht
    exact ⟨.go [] d t r,⟨by simp [Stays],hd,hv⟩,by simp [Trace.route,he],ha,
      by simp [Trace.parts,hk,Nat.add_comm]⟩

theorem skeleton_nonzero {cs : List Constraint} {ts : List State}
    (h : ts ∈ skeletons M T cs s) :
    ∃ n, 0 < (expand M T s ts n ts.length).length := by
  obtain ⟨r,hv,he,_,hk⟩ := skeleton_witness (mem_skeletons.mp h).2
  have hm : r ∈ expand M T s ts r.weight ts.length :=
    mem_expand.mpr ⟨hv,he,rfl,hk⟩
  exact ⟨r.weight,List.length_pos_of_mem hm⟩

/-- Every vertex of an indexed path from the initial state is a
reachable accepting state. -/
theorem reachable {cs : List Constraint} {ts : List State}
    (h : ts ∈ skeletons M T cs initial) :
    ∀ t ∈ initial :: ts, ∃ w : List Nat,
      (∀ d ∈ w, 0 < d) ∧ Loops.run M T w = t ∧ accepts cs t := by
  suffices ∀ (u : List State) (v : List Nat), (∀ d ∈ v, 0 < d) →
      Skeleton M T cs (Loops.run M T v) u →
      ∀ t ∈ Loops.run M T v :: u, ∃ w : List Nat,
        (∀ d ∈ w, 0 < d) ∧ Loops.run M T w = t ∧ accepts cs t from
    this ts [] (by simp) (mem_skeletons.mp h).2
  intro u
  induction u with
  | nil =>
    intro v hv hs t ht
    have he := List.mem_singleton.mp ht
    subst t
    exact ⟨v,hv,rfl,hs⟩
  | cons b u ih =>
    intro v hv hs t ht
    obtain ⟨safe,⟨d,hd,he,_⟩,rest⟩ := hs
    rcases List.mem_cons.mp ht with rfl | hu
    · exact ⟨v,hv,rfl,safe⟩
    have hw : ∀ a ∈ v ++ [d], 0 < a := by
      intro a ha
      rcases List.mem_append.mp ha with old | last'
      · exact hv _ old
      exact (List.mem_singleton.mp last').symm ▸ hd
    have hx := ih (v ++ [d]) hw
    rw [Loops.advance,he] at hx
    exact hx rest t hu

open Classical in
noncomputable def labels (M T : Nat) (s : State) (n : Nat) : List Nat :=
  (List.range (n+1)).filter fun d => decide (Loop M T s d)

theorem mem_labels {n d : Nat} :
    d ∈ labels M T s n ↔ d ≤ n ∧ Loop M T s d := by
  classical
  simp only [labels,List.mem_filter,List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq]

theorem last_zero (M T : Nat) (s : State) (n : Nat) :
    (last M T s n 0).length = if n = 0 then 1 else 0 := by
  have he : (last M T s n 0).Perm (if n = 0 then [[]] else []) := by
    have hn : (last M T s n 0).Nodup := List.Pairwise.filter _ (stays_nodup _ _ _ _ _)
    apply (List.perm_ext_iff_of_nodup hn (by split <;> simp)).mpr
    intro l
    rw [mem_last]
    split <;> cases l <;> simp_all [Stays] <;> omega
  rw [he.length_eq]
  split <;> rfl

/-- First-letter expansion of the loop factor in every bidegree.
Equivalently, the factor is the geometric series in
y times the sum of x^d for loop labels d. -/
theorem geometric_factor (M T : Nat) (s : State) (n k : Nat) :
    (last M T s n (k+1)).length =
      ((labels M T s n).map fun d => (last M T s (n-d) k).length).sum := by
  have nodup (i j : Nat) : (last M T s i j).Nodup :=
    List.Pairwise.filter _ (stays_nodup _ _ _ _ _)
  let words (d : Nat) := (last M T s (n-d) k).map (List.cons d)
  have nd : ((labels M T s n).flatMap words).Nodup := by
    have h : (labels M T s n).Nodup := List.Pairwise.filter _ List.nodup_range
    apply disjoint_flatMap h
    · exact fun d _ => List.Pairwise.map _
        (fun _ _ hne he => hne (List.cons.inj he).2) (nodup _ _)
    intro a b l ha hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,he⟩ := List.mem_map.mp hb
    exact (List.cons.inj he).1.symm
  have he : (last M T s n (k+1)).Perm ((labels M T s n).flatMap words) := by
    apply (List.perm_ext_iff_of_nodup (nodup _ _) nd).mpr
    intro l
    rw [mem_last,List.mem_flatMap]
    constructor
    · cases l with
      | nil => simp
      | cons d l =>
        rintro ⟨h,hs,hl⟩
        rw [List.sum_cons] at hs
        rw [List.length_cons] at hl
        refine ⟨d,mem_labels.mpr ⟨by omega,h _ List.mem_cons_self⟩,List.mem_map.mpr
          ⟨l,mem_last.mpr ⟨?_,by omega,by omega⟩,rfl⟩⟩
        exact fun x hx => h x (List.mem_cons_of_mem _ hx)
    rintro ⟨d,hd,h⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨hn,he⟩ := mem_labels.mp hd
    obtain ⟨ht,hs,hl⟩ := mem_last.mp hv
    rw [List.sum_cons,List.length_cons]
    exact ⟨List.forall_mem_cons.mpr ⟨he,ht⟩,by omega,by omega⟩
  rw [he.length_eq]
  simp only [words,List.length_flatMap,List.length_map]

end Paths
end
section
-- Maximal.lean
/-!
A maximal alphabet on which all words are accepted occurs as the complete
set of positive loop labels of a reachable accepting state. Lists are
compared by membership throughout, so order and repetitions are immaterial.
-/
namespace Maximal

open Model
open Automaton (Constraint)
open Enumeration (size cutoff bounds cutoff_pos)
open Loops (run step accepts Effective)

abbrev Safe := Alphabet.Safe
def Positive (D : List Nat) : Prop := ∀ d ∈ D, 0 < d

/-- The language of a positive alphabet, as tested by one reachable state. -/
def LoopSet (cs : List Constraint) (D : List Nat) : Prop :=
  ∃ w : List Nat, Positive w ∧ accepts cs (run (size cs) (cutoff cs) w) ∧
    ∀ d, d ∈ D ↔ 0 < d ∧
      step (size cs) (cutoff cs) (run (size cs) (cutoff cs) w) d =
        run (size cs) (cutoff cs) w

def MaxSafe (cs : List Constraint) (D : List Nat) : Prop :=
  D ≠ [] ∧ Positive D ∧ Safe cs D ∧
    ∀ E : List Nat, Positive E → Safe cs E → D ⊆ E → E ⊆ D

def MaxLoop (cs : List Constraint) (D : List Nat) : Prop :=
  D ≠ [] ∧ LoopSet cs D ∧ ∀ E : List Nat, LoopSet cs E → D ⊆ E → E ⊆ D

variable {cs : List Constraint} {D E : List Nat}

theorem loop_positive (h : LoopSet cs D) : Positive D := by
  obtain ⟨_, _, _, mem⟩ := h
  exact fun d hd => ((mem d).mp hd).1

theorem loop_bounded (eff : Effective cs) (h : LoopSet cs D) :
    ∀ d ∈ D, d < cutoff cs := by
  obtain ⟨_, _, ok, mem⟩ := h
  intro d hd
  exact Nat.lt_of_not_ge fun large =>
    Loops.reachable_no_tail_loop (bounds cs) eff ok large ((mem d).mp hd).2

theorem data (eff : Effective cs) (ne : D ≠ []) (h : LoopSet cs D) :
    ∃ N, Spectrum.Data D N ∧ N < cutoff cs := by
  have pos := loop_positive h
  have bound := loop_bounded eff h
  obtain ⟨_, _, _, mem⟩ := h
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil D ne
  have one := (mem 1).mpr ⟨Nat.zero_lt_one, Loops.one_loop ((mem d).mp hd).2⟩
  exact ⟨D.max ne, ⟨one, List.max_mem ne, fun a ha => ⟨pos a ha, List.le_max_of_mem ha⟩⟩,
    bound _ (List.max_mem ne)⟩

/-- A sequence of strict moves chosen from D must stop by the rank
bound. At the terminal state all of D consists of self-loops. -/
private theorem settle (M T : Nat) (D : List Nat) :
    ∃ w : List Nat, w ⊆ D ∧ ∀ d ∈ D, step M T (run M T w) d = run M T w := by
  suffices ∀ k : Nat, ∀ v : List Nat, v ⊆ D → Loops.rank M T (run M T v) = k →
      ∃ w : List Nat, w ⊆ D ∧ ∀ d ∈ D, step M T (run M T w) d = run M T w from
    this _ [] (by simp) rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro v hv eq
    by_cases strict : ∃ d ∈ D, step M T (run M T v) d ≠ run M T v
    · obtain ⟨d, hd, change⟩ := strict
      have next : v ++ [d] ⊆ D := List.append_subset.mpr ⟨hv, by simpa⟩
      apply ih _ _ _ next rfl
      rw [Loops.advance, ← eq]
      exact Loops.rank_drop (Loops.finite_states M T v) change
    exact ⟨v, hv, fun d hd => Classical.byContradiction fun change =>
      strict ⟨d, hd, change⟩⟩

/-- An effective family has a finite list of all the positive loop
labels at each reachable accepting state. -/
theorem loop_list (eff : Effective cs) {w : List Nat}
    (ok : accepts cs (run (size cs) (cutoff cs) w)) :
    ∃ E : List Nat, ∀ d, d ∈ E ↔ 0 < d ∧
      step (size cs) (cutoff cs) (run (size cs) (cutoff cs) w) d =
        run (size cs) (cutoff cs) w := by
  classical
  let s := run (size cs) (cutoff cs) w
  let loop := fun d => 0 < d ∧ step (size cs) (cutoff cs) s d = s
  refine ⟨(List.range (cutoff cs)).filter (fun d => decide (loop d)), ?_⟩
  intro d
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun hd => ⟨Nat.lt_of_not_ge (fun big =>
    Loops.reachable_no_tail_loop (bounds cs) eff ok big hd.2), hd⟩⟩

theorem safe_to_loop (eff : Effective cs) (pos : Positive D) (safe : Safe cs D) :
    ∃ E, LoopSet cs E ∧ D ⊆ E := by
  obtain ⟨w, sub, fixed⟩ := settle (size cs) (cutoff cs) D
  have pw : Positive w := fun d hd => pos d (sub hd)
  have ok := (Loops.recognizes cs _ _ (bounds cs) w (cutoff_pos cs) pw).mpr
    (safe w (fun _ h => sub h))
  obtain ⟨E, mem⟩ := loop_list eff ok
  exact ⟨E, ⟨w, pw, ok, mem⟩, fun {d} hd => (mem d).mpr ⟨pos d hd, fixed d hd⟩⟩

/-- A word on loop labels can be appended to the reaching prefix.
Dropping the prefix preserves avoidance. -/
theorem loop_safe (h : LoopSet cs D) : Safe cs D := by
  have pos := loop_positive h
  obtain ⟨w, pw, ok, mem⟩ := h
  intro v sub
  have pv : Positive v := fun d hd => pos d (sub d hd)
  have both : Positive (w ++ v) := List.forall_mem_append.mpr ⟨pw, pv⟩
  have fixed : v.foldl (step (size cs) (cutoff cs)) (run (size cs) (cutoff cs) w) =
      run (size cs) (cutoff cs) w := by
    clear pv both
    induction v with
    | nil => rfl
    | cons d v ih =>
      rw [List.foldl_cons, ((mem d).mp (sub d List.mem_cons_self)).2]
      exact ih (fun a ha => sub a (List.mem_cons_of_mem _ ha))
  have same : run (size cs) (cutoff cs) (w ++ v) = run (size cs) (cutoff cs) w := by
    rw [run, List.foldl_append]
    exact fixed
  have ok' := (Loops.recognizes cs _ _ (bounds cs) (w ++ v) (cutoff_pos cs) both).mp
    (same.symm ▸ ok)
  intro c hc hit
  exact ok' c hc (Automaton.lift_sublist (List.sublist_append_right w v) hit)

/-- Inclusion-maximal nonempty safe alphabets and inclusion-maximal
nonempty loop alphabets coincide, as sets of lengths. -/
theorem maximal_iff (eff : Effective cs) : MaxSafe cs D ↔ MaxLoop cs D := by
  constructor
  · rintro ⟨ne, pos, safe, maximal⟩
    obtain ⟨E, loops, sub⟩ := safe_to_loop eff pos safe
    have back := maximal E (loop_positive loops) (loop_safe loops) sub
    obtain ⟨w, pw, ok, mem⟩ := loops
    refine ⟨ne, ⟨w, pw, ok, fun d => ?_⟩, ?_⟩
    · exact Iff.trans ⟨fun h => sub h, fun h => back h⟩ (mem d)
    exact fun A hA => maximal A (loop_positive hA) (loop_safe hA)
  rintro ⟨ne, loops, maximal⟩
  refine ⟨ne, loop_positive loops, loop_safe loops, ?_⟩
  intro A pos safe sub
  obtain ⟨B, hb, ab⟩ := safe_to_loop eff pos safe
  exact ab.trans (maximal B hb (sub.trans ab))

private theorem smaller (h : Safe cs E) (sub : D ⊆ E) : Safe cs D :=
  fun w hw => h w (fun d hd => sub (hw d hd))

/-- Scan any finite list of candidates. Never adding a letter rejected
earlier is sound because safety is hereditary. -/
private theorem scan (xs : List Nat) (pos : Positive D) (safe : Safe cs D) :
    ∃ E : List Nat, D ⊆ E ∧ Positive E ∧ Safe cs E ∧
      ∀ d ∈ xs, 0 < d → d ∉ E → ¬ Safe cs (d :: E) := by
  induction xs generalizing D with
  | nil => exact ⟨D, List.Subset.refl _, pos, safe, by simp⟩
  | cons d xs ih =>
    by_cases add : 0 < d ∧ Safe cs (d :: D)
    · have p : Positive (d :: D) := List.forall_mem_cons.mpr ⟨add.1, pos⟩
      obtain ⟨E, sub, pe, se, full⟩ := ih p add.2
      refine ⟨E, (List.subset_cons_self d D).trans sub, pe, se, ?_⟩
      intro x hx px missing
      rcases List.mem_cons.mp hx with rfl | old
      · exact (missing (sub List.mem_cons_self)).elim
      exact full x old px missing
    obtain ⟨E, sub, pe, se, full⟩ := ih pos safe
    refine ⟨E, sub, pe, se, ?_⟩
    intro x hx px missing larger
    rcases List.mem_cons.mp hx with rfl | old
    · exact add ⟨px, smaller larger (List.cons_subset.mpr
        ⟨List.mem_cons_self, List.subset_cons_of_subset _ sub⟩)⟩
    exact full x old px missing larger

/-- Only the candidates below the clipping cutoff have to be scanned. -/
theorem extend_safe (eff : Effective cs) (ne : D ≠ []) (pos : Positive D)
    (safe : Safe cs D) : ∃ E : List Nat, D ⊆ E ∧ MaxSafe cs E := by
  obtain ⟨E, sub, pe, se, full⟩ := scan (List.range (cutoff cs)) pos safe
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil D ne
  refine ⟨E, sub, List.ne_nil_of_mem (sub hd), pe, se, ?_⟩
  intro A pa sa ea x hx
  obtain ⟨B, loops, ab⟩ := safe_to_loop eff pa sa
  have small := loop_bounded eff loops x (ab hx)
  apply Classical.byContradiction
  intro missing
  exact full x (List.mem_range.mpr small) (pa x hx) missing
    (smaller sa (List.cons_subset.mpr ⟨hx, ea⟩))

/-- Every nonempty self-loop alphabet extends to a maximal one. -/
theorem extend (eff : Effective cs) (ne : D ≠ []) (loops : LoopSet cs D) :
    ∃ E : List Nat, D ⊆ E ∧ MaxLoop cs E := by
  obtain ⟨E, sub, max⟩ := extend_safe eff ne (loop_positive loops) (loop_safe loops)
  exact ⟨E, sub, (maximal_iff eff).mp max⟩

theorem cannot_add (h : MaxSafe cs D) : ∀ d : Nat, 0 < d → d ∉ D → ¬ Safe cs (d :: D) := by
  obtain ⟨_, pos, _, full⟩ := h
  intro d hd missing larger
  have pe : Positive (d :: D) := List.forall_mem_cons.mpr ⟨hd, pos⟩
  exact missing (full _ pe larger (List.subset_cons_self d D) List.mem_cons_self)

/-- Extract the finite arithmetic classification from any maximal loop
alphabet, using the same family as in the language recognized above. -/
theorem normalized_of_max_loop (eff : Effective cs) (h : MaxLoop cs D) :
    ∃ N, Spectrum.Data D N ∧ N < cutoff cs ∧ Spectrum.Normalized D N := by
  obtain ⟨N, hd, lt⟩ := data eff h.1 h.2.1
  have max := (maximal_iff eff).mpr h
  exact ⟨N, hd, lt, Alphabet.normalized_of_maximal hd max.2.2.1 (cannot_add max)⟩

end Maximal
end
section
-- PowerTests.lean
namespace PowerTests

open Model

/-- The order gap refers to the least bound for actual permutation powers,
not just the congruence model. -/
theorem quartic (C m : Nat) (hm : 12000000 * (C+1)^4 ≤ m) :
    C * Landau.g m < Delay.H m :=
  Quantitative.quartic Delay.lower C m hm

theorem diverges (C : Nat) : ∃ n₀, ∀ m ≥ n₀, C * Landau.g m < Delay.H m :=
  Limit.diverges Delay.lower C

/-- Short hosts suffice to realize every first occurrence up to P(m). -/
theorem compress {m e : Nat} {σ : Nat → Nat} {w : List Nat}
    (hw : ∀ d ∈ w, 0 < d) (he : 0 < e) (hb : e ≤ FiniteTests.P m)
    (occ : Emb m σ w.sum (blocks e w))
    (first : ∀ z, 0 < z → z < e → ¬ Emb m σ w.sum (blocks z w)) :
    ∃ v : List Nat, v.length ≤ m ∧ (∀ d ∈ v, 0 < d ∧ d ≤ FiniteTests.P m + m) ∧
      Emb m σ v.sum (blocks e v) ∧
      (∀ z, 0 < z → z < e → ¬ Emb m σ v.sum (blocks z v)) := by
  obtain ⟨u,hu,sub,hit⟩ := Automaton.thin occ
  let T := FiniteTests.P m + m
  refine ⟨u.map (fun d => min d T), by simpa, ?_, (Automaton.clip (by unfold T; omega)).mp hit, ?_⟩
  · intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    have := hw a (sub.subset ha)
    unfold T; omega
  · intro z hz hze hm
    apply first z hz hze
    exact Automaton.lift_sublist sub ((Automaton.clip (T:=T) (by unfold T; omega)).mpr hm)

end PowerTests
end

section
namespace MixedFormula
open Model Series

def step (s d : Nat) : Nat :=
  if d ∈ [1,2,5] then s else if d ∈ [3,9,10] then min (s+1) 2 else 2

def accept (s : Nat) : Prop := s < 2

private theorem state (w : List Nat) (s : Nat) :
    accept (w.foldl step s) ↔
      (∀ d ∈ w, d ∈ [1,2,5] ∨ Mixed.exceptional d) ∧
      s + Realize.count Mixed.exceptional w < 2 := by
  induction w generalizing s with
  | nil => simp [accept,Realize.count]
  | cons d w ih =>
    rw [List.foldl_cons,ih,Realize.count_cons,List.forall_mem_cons]
    by_cases h : d ∈ [1,2,5]
    · have no : ¬ Mixed.exceptional d := by
        simp [Mixed.exceptional] at *;omega
      simp [step,h,no]
    · by_cases g : Mixed.exceptional d
      · have k : d ∈ [3,9,10] := g
        simp only [step,h,g,k,ite_true,ite_false,or_true,true_and]
        exact and_congr_right' (by omega)
      · have k : d ∉ [3,9,10] := g
        simp only [step,h,g,k,ite_false,or_self,false_and]
        grind

noncomputable def F (s : Nat) : Seq := Series.count step accept s

theorem transfer : Enumeration.counts (Realize.family Mixed.t [Mixed.u] 2) = F 0 := by
  funext n k
  simp only [Enumeration.counts,Enumeration.enumerate,List.length_map,F,Series.count]
  congr 1
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (Series.words_nodup _ _ _ _ _)
    (Series.words_nodup _ _ _ _ _)).mpr
  intro w
  change w ∈ Enumeration.accepted (Realize.family Mixed.t [Mixed.u] 2) n k ↔ _
  rw [Enumeration.mem_accepted,Series.mem_words,state,Nat.zero_add]
  refine and_congr_right (fun hw => ?_)
  exact and_congr_right' (and_congr_right' (Mixed.exact_chain hw))

private theorem dead : F 2 = zero := by
  funext n k
  have empty : Series.words step accept 2 n k = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w h
    have := ((state w 2).mp (Series.mem_words.mp h).2.2.2).2
    omega
  simp [F,Series.count,empty,zero]

def D (f : Seq) : Seq := plus (plus (shift 1 1 f) (shift 2 1 f)) (shift 5 1 f)
def E (f : Seq) : Seq := plus (plus (shift 3 1 f) (shift 9 1 f)) (shift 10 1 f)
def Q (f : Seq) : Seq := minus f (D f)

private theorem polyE : Poly E := .add (.add (.mono 3 1) (.mono 9 1)) (.mono 10 1)
private theorem normQ : Normal Q := by
  refine ⟨.sub .one (.add (.add (.mono 1 1) (.mono 2 1)) (.mono 5 1)),?_⟩
  intro f
  simp [Q,D,shift,plus,minus]

private theorem shiftZero (d : Nat) : shift d 1 zero = zero := by
  funext n k
  simp [shift,zero]

private theorem trunc (s : Nat) :
    allParts (fun d => F (step s d)) = pieces (fun d => F (step s d)) 10 := by
  apply normal_injective (P:=diff) ⟨.sub .one (.mono 1 0),fun _ => by simp [diff,minus,shift]⟩
  have tail (d : Nat) (hd : 11 ≤ d) : F (step s d) = zero := by
    rw [show step s d = 2 by simp [step];grind,dead]
  rw [geometric _ (T:=11) (by decide) (fun d hd => (tail d hd).trans (tail 11 (by decide)).symm)]
  change plus _ (shift 11 1 (F (step s 11))) = _
  rw [tail 11 (by decide),shiftZero]
  funext n k
  simp [plus,zero]

private theorem letters (s : Nat) :
    pieces (fun d => F (step s d)) 10 = plus (D (F s)) (E (F (min (s+1) 2))) := by
  simp [pieces,step,dead,shiftZero]
  funext n k
  simp only [D,E,plus,zero]
  omega

private theorem row (s : Nat) (hs : s < 2) :
    Q (F s) = plus delta (E (F (min (s+1) 2))) := by
  have h : F s = plus delta (plus (D (F s)) (E (F (min (s+1) 2)))) := by
    rw [← letters,← trunc,← show start (accept s) = delta by simp [start,accept,hs]]
    exact Series.first_part step accept s
  funext n k
  have eq := congrFun (congrFun h n) k
  simp only [Q,minus,plus] at *
  omega

theorem two_rows :
    Q (F 1) = delta ∧ Q (F 0) = plus delta (E (F 1)) := by
  constructor
  · have H := row 1 (by decide)
    rw [show min (1+1) 2 = 2 by decide,dead] at H
    rw [H]
    funext n k
    simp [plus,E,shiftZero,zero]
  · exact row 0 (by decide)

/-- For every bidegree, the permutation counts are the unique solution of
  (1-y(x+x²+x⁵))² F = 1-y(x+x²+x⁵) + y(x³+x⁹+x¹⁰). -/
theorem fraction (f : Seq) :
    f = Enumeration.counts (Realize.family Mixed.t [Mixed.u] 2) ↔
      Q (Q f) = plus (Q delta) (E delta) := by
  rw [transfer]
  have eq : Q (Q (F 0)) = plus (Q delta) (E delta) := by
    rw [two_rows.2]
    have distrib (a b : Seq) : Q (plus a b) = plus (Q a) (Q b) := by
      funext i j
      simp only [Q,D,minus,plus,shift]
      split <;> split <;> split <;> omega
    rw [distrib,Series.commute normQ.1 polyE,two_rows.1]
  exact ⟨fun h => h.symm ▸ eq,fun h =>
    normal_injective normQ (normal_injective normQ (h.trans eq.symm))⟩

end MixedFormula
end

namespace PowersGF
open Series
open Automaton (Constraint)
open Classical

noncomputable def letter (A : Nat → Prop) (f : Seq) (d : Nat) : Seq :=
  if A d then f else zero

noncomputable def Y (A : Nat → Prop) (f : Seq) : Seq := allParts (letter A f)

noncomputable def Q (D : List Nat) (f : Seq) : Seq :=
  minus f (Y (fun d => d ∈ D) f)

noncomputable def step (D : List Nat) (E : Nat → Prop) (h d : Nat) :=
  if d ∈ D then h else if E d then h-1 else 0

def accept (h : Nat) : Prop := 0 < h

noncomputable def F (D : List Nat) (E : Nat → Prop) (h : Nat) : Seq :=
  Series.count (step D E) accept h

variable {D : List Nat} {E : Nat → Prop}

private theorem recognize (disj : ∀ d, E d → d ∉ D) (w : List Nat) (h : Nat) :
    accept (w.foldl (step D E) h) ↔ Realize.language D E h w := by
  induction w generalizing h with
  | nil => simp [Realize.language,Realize.count,accept]
  | cons d w ih =>
    rw [List.foldl_cons,ih]
    unfold Realize.language
    rw [List.forall_mem_cons,Realize.count_cons]
    by_cases a : d ∈ D
    · have : ¬ E d := fun b => disj d b a
      simp [step,a,this]
    · by_cases b : E d
      · simp only [step,a,b,ite_true,ite_false,or_true,true_and]
        exact and_congr_right' (by omega)
      simp [step,a,b]

theorem transfer {cs : List Constraint} {h : Nat} (disj : ∀ d, E d → d ∉ D)
    (recog : ∀ w, (∀ d ∈ w, 0 < d) → (Realize.avoids cs w ↔ Realize.language D E h w)) :
    Enumeration.counts cs = F D E h := by
  funext n k
  simp only [Enumeration.counts,Enumeration.enumerate,List.length_map,F,Series.count]
  congr 1
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (Series.words_nodup _ _ _ _ _)
    (Series.words_nodup _ _ _ _ _)).mpr
  intro w
  change w ∈ Enumeration.accepted cs n k ↔ _
  rw [Enumeration.mem_accepted,Series.mem_words,recognize disj]
  exact and_congr_right fun hw => and_congr_right' (and_congr_right' (recog w hw))

private theorem dead (disj : ∀ d, E d → d ∉ D) : F D E 0 = zero := by
  funext n k
  have empty : Series.words (step D E) accept 0 n k = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    have := ((recognize disj w 0).mp (Series.mem_words.mp hw).2.2.2).2
    omega
  simp [F,Series.count,empty,zero]

private theorem distribute (u v w : Nat → Seq) (eq : ∀ d, u d = plus (v d) (w d)) :
    allParts u = plus (allParts v) (allParts w) := by
  have aux (n m k : Nat) : pieces u n m k = pieces v n m k + pieces w n m k := by
    induction n with
    | zero => simp [pieces,zero]
    | succ n ih =>
      simp only [pieces,plus,shift,eq]
      split <;> omega
  exact funext fun n => funext fun k => aux n n k

theorem recurrence (disj : ∀ d, E d → d ∉ D) (h : Nat) :
    Q D (F D E (h+1)) = plus delta (Y E (F D E h)) := by
  have eq : F D E (h+1) =
      plus delta (plus (Y (fun d => d ∈ D) (F D E (h+1))) (Y E (F D E h))) := by
    have f := Series.first_part (step D E) accept (h+1)
    rw [show start (accept (h+1)) = delta by simp [start,accept]] at f
    refine f.trans (congrArg (plus delta) ?_)
    apply distribute
    intro d
    change F D E (step D E (h+1) d) = _
    by_cases a : d ∈ D
    · have no : ¬ E d := fun b => disj d b a
      funext n k
      simp [step,letter,a,no,plus,zero]
    · by_cases b : E d
      · funext n k
        simp [step,letter,a,b,plus,zero]
      funext n k
      simp [step,letter,a,b,dead disj,plus,zero]
  funext n k
  have t := congrFun (congrFun eq n) k
  simp only [Q,minus,plus] at *
  omega


noncomputable def truncate (A : Nat → Prop) (m : Nat) (f : Seq) : Seq :=
  pieces (letter A f) m

private theorem poly (A : Nat → Prop) (m : Nat) : Poly (truncate A m) := by
  induction m with
  | zero => exact .zero
  | succ m ih =>
    have next : Poly (fun f => letter A f (m+1)) := by
      by_cases h : A (m+1)
      · simp only [letter,h,ite_true];exact .one
      simp only [letter,ite_eq_right h];exact .zero
    exact .add ih (.mul (.mono (m+1) 1) next)

private theorem exact_trunc (A : Nat → Prop) (m n k : Nat) (f : Seq) (h : n ≤ m) :
    truncate A m f n k = Y A f n k := by
  induction h with
  | refl => rfl
  | @step m h ih =>
    change n ≤ m at h
    change pieces _ m n k = _ at ih
    simp only [truncate,pieces,plus,shift,ite_eq_right
      (by omega : ¬ (m+1 ≤ n ∧ 1 ≤ k)),ih,Int.add_zero]

private theorem local_coeff (A : Nat → Prop) (m n k : Nat) {f g : Seq}
    (h : ∀ i, i ≤ n → ∀ j, j < k → f i j = g i j) :
    truncate A m f n k = truncate A m g n k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change pieces _ m n k = pieces _ m n k at ih
    simp only [truncate,pieces,plus,shift,ih]
    split
    · by_cases ha : A (m+1)
      · simp only [letter,ha,ite_true,h (n-(m+1)) (by omega) (k-1) (by omega)]
      simp only [letter,ite_eq_right ha]
    rfl

private theorem comp (A B : Nat → Prop) (n k : Nat) (f : Seq) :
    Y A (Y B f) n k = truncate A n (truncate B n f) n k :=
  local_coeff A n n k (fun i hi j _ => (exact_trunc B n i j f hi).symm)

theorem commute (A B : Nat → Prop) (f : Seq) : Y A (Y B f) = Y B (Y A f) := by
  funext n k
  rw [comp,comp B,Series.commute (poly A n) (poly B n)]

private theorem add (A : Nat → Prop) (f g : Seq) :
    Y A (plus f g) = plus (Y A f) (Y A g) := by
  apply distribute
  intro d
  by_cases h : A d
  · simp [letter,h]
  funext n k
  simp [letter,h,plus,zero]

private theorem sub (A : Nat → Prop) (f g : Seq) :
    Y A (minus f g) = minus (Y A f) (Y A g) := by
  have hh := add A (minus f g) g
  rw [show plus (minus f g) g = f by funext n k;simp [plus,minus]] at hh
  funext n k
  have h := congrFun (congrFun hh n) k
  simp only [plus,minus] at *
  omega

private theorem subQ (D : List Nat) (f g : Seq) :
    Q D (minus f g) = minus (Q D f) (Q D g) := by
  unfold Q
  rw [sub]
  funext n k
  simp only [minus]
  omega

theorem injective (D : List Nat) : Function.Injective (Q D) := by
  intro f g h
  have aux : ∀ k n, f n k = g n k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro n
      have eq := congrFun (congrFun h n) k
      have t : Y (fun d => d ∈ D) f n k = Y (fun d => d ∈ D) g n k :=
        local_coeff _ n n k (fun i _ j hj => ih j hj i)
      simp only [Q,minus,t] at eq
      omega
  exact funext fun n => funext fun k => aux k n

def power (P : Seq → Seq) : Nat → Seq → Seq
  | 0, f => f
  | n+1, f => P (power P n f)

private theorem move (P : Seq → Seq) (n : Nat) (f : Seq) :
    power P n (P f) = power P (n+1) f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power,ih];rfl

private theorem pull (D : List Nat) (E : Nat → Prop) (n : Nat) (f : Seq) :
    power (Q D) n (Y E f) = Y E (power (Q D) n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power,power,ih]
    change minus _ (Y _ (Y _ _)) = Y _ (minus _ _)
    rw [sub,commute]

noncomputable def term (D : List Nat) (E : Nat → Prop) (j : Nat) :=
  minus (F D E (j+1)) (F D E j)

private theorem firstTerm (disj : ∀ d, E d → d ∉ D) : Q D (term D E 0) = delta := by
  have z : Y E zero = zero := by
    have eq := add E zero zero
    rw [show plus zero zero = zero by funext n k;simp [plus,zero]] at eq
    funext n k
    have h := congrFun (congrFun eq n) k
    simp only [plus,zero] at *
    omega
  have h : term D E 0 = F D E 1 := by
    unfold term
    rw [dead disj]
    funext n k
    simp [minus,zero]
  rw [h,recurrence disj,dead disj,z]
  funext n k
  simp [plus,zero]

theorem fraction (disj : ∀ d, E d → d ∉ D) (j : Nat) (f : Seq) :
    f = term D E j ↔ power (Q D) (j+1) f = power (Y E) j delta := by
  have eq : power (Q D) (j+1) (term D E j) = power (Y E) j delta := by
    induction j with
    | zero => exact firstTerm disj
    | succ j ih =>
      have stepEq : Q D (term D E (j+1)) = Y E (term D E j) := by
        unfold term
        rw [subQ,recurrence disj,recurrence disj,sub]
        funext n k
        simp only [minus,plus]
        omega
      rw [← move,stepEq,pull,ih,power]
  have inj (n : Nat) : Function.Injective (power (Q D) n) := by
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih => exact fun _ _ h => ih (injective D h)
  exact ⟨fun h => h.symm ▸ eq,fun h => inj _ (h.trans eq.symm)⟩

def sum (t : Nat → Seq) : Nat → Seq
  | 0 => zero
  | h+1 => plus (sum t h) (t h)

theorem formula {cs : List Constraint} {h : Nat}
    (disj : ∀ d, E d → d ∉ D)
    (recog : ∀ w, (∀ d ∈ w, 0 < d) → (Realize.avoids cs w ↔ Realize.language D E h w))
    (f : Seq) :
    f = Enumeration.counts cs ↔
      ∃ t : Nat → Seq, (∀ j, power (Q D) (j+1) (t j) = power (Y E) j delta) ∧
        f = sum t h := by
  have telescope (n : Nat) : F D E n = sum (term D E) n := by
    induction n with
    | zero => exact dead disj
    | succ n ih =>
      rw [sum,← ih,term]
      funext i j
      simp only [plus,minus]
      omega
  rw [transfer disj recog,telescope]
  constructor
  · intro eq
    exact ⟨term D E,fun j => (fraction disj j _).mp rfl,eq⟩
  · rintro ⟨t,ht,eq⟩
    rwa [show t = term D E from funext fun j => (fraction disj j _).mpr (ht j)] at eq

theorem realization {N : Nat} (hd : Spectrum.Data D N) (hc : Spectrum.Normalized D N) :
    ∃ E : Nat → Prop, Realize.admissible D N E ∧
      ∀ h, 0 < h → ∃ cs : List Constraint, Realize.legal cs N ∧ Loops.Effective cs ∧
        (∀ A : List Nat, (∀ d ∈ A, 0 < d) → (Alphabet.Safe cs A ↔ A ⊆ D)) ∧
        ∀ f : Seq, f = Enumeration.counts cs ↔
          ∃ t : Nat → Seq, (∀ j, power (Q D) (j+1) (t j) = power (Y E) j delta) ∧
            f = sum t h := by
  obtain ⟨E,he,h⟩ := Realize.spectrum hd hc
  refine ⟨E,he,?_⟩
  intro n hn
  obtain ⟨cs,a,b,c,d⟩ := h n hn
  exact ⟨cs,a,b,c,formula (fun i hi => (he.2.1 i hi).2) d⟩

end PowersGF
