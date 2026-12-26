module
public import Std
@[expose] public section
section
namespace Landau
def order : List Nat → Nat
  | [] => 1
  | d :: l => Nat.lcm d (order l)
theorem order_spec (l : List Nat) (n : Nat) : order l ∣ n ↔ ∀ d ∈ l, d ∣ n := by sorry
theorem order_pos {l : List Nat} (h : ∀ d ∈ l, 0 < d) : 0 < order l := by sorry
def Achieved (n a : Nat) := ∃ l : List Nat, (∀ d ∈ l, 2 ≤ d) ∧ l.sum ≤ n ∧ order l = a
theorem maximum (n : Nat) : ∃ a, Achieved n a ∧ ∀ b, Achieved n b → b ≤ a := by sorry
noncomputable def g (n : Nat) := Classical.choose (maximum n)
theorem g_spec (n : Nat) : ∃ l : List Nat, (∀ d ∈ l, 2 ≤ d) ∧ l.sum ≤ n ∧ order l = g n := by sorry
theorem le_g {l : List Nat} {n : Nat} (h : ∀ d ∈ l, 2 ≤ d) (hs : l.sum ≤ n) : order l ≤ g n := by sorry
theorem g_monotone {m n : Nat} (h : m ≤ n) : g m ≤ g n := by sorry
theorem g_pos (n : Nat) : 0 < g n := by sorry
theorem self_le_g (n : Nat) : n ≤ g n := by sorry
theorem g_partition (n : Nat) : (∃ l : List Nat, (∀ d ∈ l, 0 < d) ∧ l.sum = n ∧ order l = g n) ∧ (∀ l : List Nat, (∀ d ∈ l, 0 < d) → l.sum = n → order l ≤ g n) := by sorry
theorem subexponential (K : Nat) (hk : 0 < K) : ∃ A : Nat, ∀ n, g n ^ K ≤ A * 2 ^ n := by sorry
theorem unbounded_ratio {H : Nat → Nat} (lower : ∀ l : List Nat, (∀ d ∈ l, 2 ≤ d) → ∀ r : Nat, r + 2 ≤ order l → (r+1)*order l-1 ≤ H (l.sum+2*r)) : ∀ C n0 : Nat, ∃ m ≥ n0, C*g m < H m := by sorry
end Landau
end
section
namespace Model
def join (d : Nat) (p q : Nat → Nat) (i : Nat) := if i < d then p i else d + q (i-d)
def rot (d e i : Nat) := (i + e) % d
def blocks (e : Nat) : List Nat → Nat → Nat
  | [] => id
  | d :: ds => join d (rot d e) (blocks e ds)
def power (p : Nat → Nat) : Nat → Nat → Nat
  | 0, i => i
  | e + 1, i => p (power p e i)
def Emb (m : Nat) (p : Nat → Nat) (n : Nat) (q : Nat → Nat) : Prop := ∃ f : Nat → Nat, (∀ i, i < m → f i < n) ∧ (∀ i j, i < j → j < m → f i < f j) ∧ (∀ i j, i < m → j < m → (p i < p j ↔ q (f i) < q (f j)))
end Model
end
section
open Model
namespace Single
theorem formula {d e i : Nat} (hi : i < d) : rot d e i = if i < d - e % d then i + e % d else i + e % d - d := by sorry
theorem cut {k : Nat} {f : Nat → Nat} (hf : ∀ i j, i < j → j < k → f i < f j) (t : Nat) : ∃ a, a ≤ k ∧ ∀ i, i < k → (f i < t ↔ i < a) := by sorry
theorem space {k : Nat} {f : Nat → Nat} (hf : ∀ i j, i < j → j < k → f i < f j) {i j : Nat} (hij : i ≤ j) (hj : j < k) : f i + j ≤ f j + i := by sorry
def shape (a i j : Nat) : Prop := (i < a ∧ j < a ∧ i < j) ∨ (a ≤ i ∧ j < a) ∨ (a ≤ i ∧ a ≤ j ∧ i < j)
theorem cmp {k d e a : Nat} {f : Nat → Nat} (h1 : ∀ i, i < k → f i < d) (h2 : ∀ i j, i < j → j < k → f i < f j) (h3 : ∀ i, i < k → (f i < d - e % d ↔ i < a)) {i j : Nat} (hi : i < k) (hj : j < k) : rot d e (f i) < rot d e (f j) ↔ shape a i j := by sorry
theorem fit {k d e a : Nat} {p : Nat → Nat} (hd : 0 < d) (S : ∀ i j, i < k → j < k → (p i < p j ↔ shape a i j)) (L : a ≤ d - e % d) (R : k - a ≤ e % d) : Emb k p d (rot d e) := by sorry
theorem single {k d e : Nat} {p : Nat → Nat} (hk : 0 < k) (h : Emb k p d (rot d e)) : ∃ A : List Nat, A.length + 1 ≤ k ∧ (∀ a ∈ A, a < d ∧ (a ≤ A.length ∨ d - a ≤ A.length)) ∧ (∀ a ∈ A, e % d ≠ a % d) ∧ ∀ z, (∀ a ∈ A, z % d ≠ a % d) → Emb k p d (rot d z) := by sorry
end Single
end
section
namespace Compact
abbrev Test := List (Nat → Prop)
def Good (t : Test) : Prop := ∀ p ∈ t, ∃ N : Nat, ∀ n ≥ N, p n
inductive Hit : Test → List Nat → Prop where
  | nil {w} : Hit [] w
  | skip {t w x} : Hit t w → Hit t (x :: w)
  | keep {p : Nat → Prop} {t x w} : p x → Hit t w → Hit (p :: t) (x :: w)
universe u
theorem finite_subfamily {ι : Type u} (F : ι → List Nat → Prop) (h : ∀ i w, F i w → ∃ t, Good t ∧ Hit t w ∧ ∀ v, Hit t v → F i v) : ∃ s : List ι, ∀ w, (∃ i, F i w) ↔ (∃ i ∈ s, F i w) := by sorry
theorem finite_avoidance {ι : Type u} (F : ι → List Nat → Prop) (h : ∀ i w, F i w → ∃ t, Good t ∧ Hit t w ∧ ∀ v, Hit t v → F i v) : ∃ s : List ι, ∀ w, (∀ i, ¬ F i w) ↔ (∀ i ∈ s, ¬ F i w) := by sorry
theorem finite_tests {ι : Type u} (t : ι → Test) (h : ∀ i, Good (t i)) : ∃ s : List ι, ∀ w, (∃ i, Hit (t i) w) ↔ (∃ i ∈ s, Hit (t i) w) := by sorry
end Compact
end
section
namespace Assign
open Model
theorem assemble {m k d e n : Nat} {p q : Nat → Nat} (cross : ∀ i j, i < k → k ≤ j → j < m → p i < p j) (left : Emb k p d (rot d e)) (right : Emb (m-k) (fun i => p (k+i)) n q) : Emb m p (d+n) (join d (rot d e) q) := by sorry
theorem split_cross {m d n e : Nat} {p q : Nat → Nat} (h : Emb m p (d+n) (join d (rot d e) q)) : ∃ k, k ≤ m ∧ Emb k p d (rot d e) ∧ Emb (m-k) (fun i => p (k+i)) n q ∧ (∀ i j, i < k → k ≤ j → j < m → p i < p j) := by sorry
theorem split_join {m d n e : Nat} {p q : Nat → Nat} (h : Emb m p (d+n) (join d (rot d e) q)) : ∃ k, k ≤ m ∧ Emb k p d (rot d e) ∧ Emb (m-k) (fun i => p (k+i)) n q ∧ ∀ {D N E : Nat} {Q : Nat → Nat}, Emb k p D (rot D E) → Emb (m-k) (fun i => p (k+i)) N Q → Emb m p (D+N) (join D (rot D E) Q) := by sorry
theorem assignment (single : ∀ {k d e : Nat} {p : Nat → Nat}, 0 < k → Emb k p d (rot d e) → ∃ A : List Nat, A.length + 1 ≤ k ∧ (∀ a ∈ A, a < d ∧ (a ≤ A.length ∨ d - a ≤ A.length)) ∧ (∀ a ∈ A, e % d ≠ a % d) ∧ ∀ z, (∀ a ∈ A, z % d ≠ a % d) → Emb k p d (rot d z)) {m : Nat} {p : Nat → Nat} {w : List Nat} {e : Nat} (h : Emb m p w.sum (blocks e w)) : ∃ xs : List (Nat × List Nat), (∀ b ∈ xs, 0 < b.1) ∧ (xs.map (fun b => b.2.length + 1)).sum ≤ m ∧ (∀ b ∈ xs, ∀ a ∈ b.2, a < b.1 ∧ (a ≤ b.2.length ∨ b.1-a ≤ b.2.length)) ∧ (∀ b ∈ xs, ∀ a ∈ b.2, e % b.1 ≠ a % b.1) ∧ ∀ z, (∀ b ∈ xs, ∀ a ∈ b.2, z % b.1 ≠ a % b.1) → Emb m p w.sum (blocks z w) := by sorry
end Assign
end
section
namespace Boundary
def Permutes (n : Nat) (p : Nat → Nat) : Prop := (∀ i, i < n → p i < n) ∧ (∀ i j, i < n → j < n → p i = p j → i = j) ∧ (∀ j, j < n → ∃ i, i < n ∧ p i = j)
def power (p : Nat → Nat) : Nat → Nat → Nat
  | 0, i => i
  | e + 1, i => p (power p e i)
def Avoids312 (n : Nat) (p : Nat → Nat) : Prop := ¬ ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p b < p c ∧ p c < p a
def HeightAtMostThree (n : Nat) (p : Nat → Nat) : Prop := ¬ ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧ p d < p c ∧ p c < p b ∧ p b < p a
def HeightAtLeastThree (n : Nat) (p : Nat → Nat) : Prop := ∃ a b c, a < b ∧ b < c ∧ c < n ∧ p c < p b ∧ p b < p a
def Contains4132 (n : Nat) (p : Nat → Nat) : Prop := ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧ p b < p d ∧ p d < p c ∧ p c < p a
def expand (k j : Nat) := if j < k then j else j + 1
def compress (k i : Nat) := if i < k then i else i - 1
def wrap (n v : Nat) := if v < n then v else v - n
def turn (k e i : Nat) := if i = k then k else expand k (wrap (2 * k - 1) (compress k i + e))
def root (k : Nat) := turn k 1
theorem power_eq_turn {k e i : Nat} (hk : 2 ≤ k) (hi : i < 2 * k) (he : e ≤ k) : power (root k) e i = turn k e i := by sorry
theorem permutes_root {k : Nat} (hk : 2 ≤ k) : Permutes (2 * k) (root k) := by sorry
theorem avoids312_root {k : Nat} (hk : 2 ≤ k) : Avoids312 (2 * k) (root k) := by sorry
theorem height_root {k : Nat} (hk : 2 ≤ k) : HeightAtMostThree (2 * k) (root k) ∧ HeightAtLeastThree (2 * k) (root k) := by sorry
theorem avoids_early {k e : Nat} (hk : 2 ≤ k) (he : e < k) : ¬ Contains4132 (2 * k) (power (root k) e) := by sorry
theorem hit_at_k {k : Nat} (hk : 2 ≤ k) : Contains4132 (2 * k) (power (root k) k) := by sorry
theorem firstHit_4132 {k : Nat} (hk : 2 ≤ k) : Permutes (2 * k) (root k) ∧ Avoids312 (2 * k) (root k) ∧ HeightAtMostThree (2 * k) (root k) ∧ HeightAtLeastThree (2 * k) (root k) ∧ (∀ e, e < k → ¬ Contains4132 (2 * k) (power (root k) e)) ∧ Contains4132 (2 * k) (power (root k) k) := by sorry
theorem no_finite_tests_4132 : ¬ ∃ L : List Nat, ∀ (n : Nat) (p : Nat → Nat), Permutes n p → Avoids312 n p → HeightAtMostThree n p → ((∀ e ∈ L, ¬ Contains4132 n (power p e)) ↔ (∀ e, 0 < e → ¬ Contains4132 n (power p e))) := by sorry
end Boundary
end
section
namespace Decompose
open Model
open Boundary (Permutes Avoids312 HeightAtLeastThree)
theorem blocks_zero (w : List Nat) (i : Nat) : blocks 0 w i = i := by sorry
theorem blocks_step (w : List Nat) (e i : Nat) : blocks 1 w (blocks e w i) = blocks (e + 1) w i := by sorry
theorem power_blocks (w : List Nat) (e i : Nat) : Model.power (blocks 1 w) e i = blocks e w i := by sorry
theorem representation {n : Nat} {p : Nat → Nat} (hp : Permutes n p) (h3 : Avoids312 n p) (h2 : ¬ HeightAtLeastThree n p) : ∃ w : List Nat, w.sum = n ∧ (∀ d ∈ w, 0 < d) ∧ ∀ e i, i < n → Model.power p e i = Model.blocks e w i := by sorry
theorem converse {w : List Nat} (hw : ∀ d ∈ w, 0 < d) : Permutes w.sum (blocks 1 w) ∧ Avoids312 w.sum (blocks 1 w) ∧ ¬ HeightAtLeastThree w.sum (blocks 1 w) ∧ ∀ e i, Model.power (blocks 1 w) e i = blocks e w i := by sorry
theorem unique {v w : List Nat} (hv : ∀ d ∈ v, 0 < d) (hw : ∀ d ∈ w, 0 < d) (hn : v.sum = w.sum) (he : ∀ i, i < v.sum → blocks 1 v i = blocks 1 w i) : v = w := by sorry
theorem representation_unique {n : Nat} {p : Nat → Nat} {v w : List Nat} (hv : v.sum = n ∧ (∀ d ∈ v, 0 < d) ∧ ∀ e i, i < n → Model.power p e i = Model.blocks e v i) (hw : w.sum = n ∧ (∀ d ∈ w, 0 < d) ∧ ∀ e i, i < n → Model.power p e i = Model.blocks e w i) : v = w := by sorry
end Decompose
end
section
open Model Compact
namespace FiniteTests
theorem enlarge {k d e D : Nat} {p : Nat → Nat} (h : Emb k p d (rot d e)) (hD : e + d < D) : Emb k p D (rot D e) := by sorry
def letters (e : Nat) (w : List Nat) : Test :=
  w.map fun d D => D = d ∨ e + d < D
theorem good (e : Nat) (w : List Nat) : Good (letters e w) := by sorry
theorem hit_self (e : Nat) (w : List Nat) : Hit (letters e w) w := by sorry
theorem skip {m e d : Nat} {p : Nat → Nat} {w : List Nat} (h : Emb m p w.sum (blocks e w)) : Emb m p (d::w).sum (blocks e (d::w)) := by sorry
theorem lift {m e : Nat} {p : Nat → Nat} {w v : List Nat}
    (hv : Hit (letters e w) v) (h : Emb m p w.sum (blocks e w)) :
    Emb m p v.sum (blocks e v) := by sorry
universe u
theorem finite_words {ι : Type u} (m e : ι → Nat) (pat : ι → Nat → Nat) : ∃ s : List ι, ∀ w : List Nat, (∀ i, ¬ Emb (m i) (pat i) w.sum (blocks (e i) w)) ↔ (∀ i ∈ s, ¬ Emb (m i) (pat i) w.sum (blocks (e i) w)) := by sorry
theorem same {n m : Nat} {p q r : Nat → Nat} (h : ∀ i, i < n → q i = r i) : Emb m p n q ↔ Emb m p n r := by sorry
theorem finite_permutations {ι : Type u} (m e : ι → Nat) (pat : ι → Nat → Nat) : ∃ s : List ι, ∀ (n : Nat) (p : Nat → Nat), Boundary.Permutes n p → Boundary.Avoids312 n p → ¬ Boundary.HeightAtLeastThree n p → ((∀ i, ¬ Emb (m i) (pat i) n (power p (e i))) ↔ (∀ i ∈ s, ¬ Emb (m i) (pat i) n (power p (e i)))) := by sorry
end FiniteTests
end
section
open Model Compact
namespace Forced
def peak (k i : Nat) := if i = 0 then k-1 else i-1
def pat : List Nat → Nat → Nat
  | [] => id
  | k :: l => join k (peak k) (pat l)
theorem char {k d e : Nat} (hk : 2 ≤ k) : Emb k (peak k) d (rot d e) ↔ k-1 ≤ e%d ∧ 0 < d := by sorry
theorem split {k d e : Nat} {l w : List Nat} (hk : 2 ≤ k) (h : Emb (k::l).sum (pat (k::l)) (d::w).sum (blocks e (d::w))) : Emb (k::l).sum (pat (k::l)) w.sum (blocks e w) ∨ ((k-1 ≤ e%d ∧ 0 < d) ∧ Emb l.sum (pat l) w.sum (blocks e w)) := by sorry
theorem paste {k d e : Nat} {l w : List Nat} (hk : 2 ≤ k) (hd : k-1 ≤ e%d ∧ 0 < d) (h : Emb l.sum (pat l) w.sum (blocks e w)) : Emb (k::l).sum (pat (k::l)) (d::w).sum (blocks e (d::w)) := by sorry
theorem hit {l w : List Nat} {e : Nat} (hl : ∀ k ∈ l, 2 ≤ k) : Emb l.sum (pat l) w.sum (blocks e w) ↔ Hit (l.map fun k d => k-1 ≤ e%d ∧ 0 < d) w := by sorry
theorem length_hit {t w} (h : Hit t w) : t.length ≤ w.length := by sorry
inductive Pair (e : Nat) : List Nat → List Nat → Prop where
  | nil : Pair e [] []
  | cons {k d : Nat} {l w : List Nat} : (k-1 ≤ e%d ∧ 0 < d) → Pair e l w → Pair e (k::l) (d::w)
theorem forced {l w : List Nat} {e : Nat} (hl : ∀ k ∈ l, 2 ≤ k) (hw : l.length = w.length) : Emb l.sum (pat l) w.sum (blocks e w) ↔ Pair e l w := by sorry
end Forced
end
section
open Model Forced
namespace Delay
theorem perm {l : List Nat} (hl : ∀ k ∈ l, 2 ≤ k) : Boundary.Permutes l.sum (pat l) := by sorry
def extra (L : Nat) : Nat → List Nat
  | 0 => []
  | r+1 => ((r+1)*L-1) :: extra L r
theorem extra_length (L r : Nat) : (extra L r).length = r := by sorry
theorem extra_pos {L : Nat} (h : 2 ≤ L) (r : Nat) : ∀ d ∈ extra L r, 0 < d := by sorry
theorem on_diag {e k : Nat} (h : 2 ≤ k) : k-1 ≤ e%k ↔ k ∣ e+1 := by sorry
theorem blockers {e L r : Nat} (hL : 2 ≤ L) : Pair e (List.replicate r 2) (extra L r) ↔ ∀ j, 1 ≤ j → j ≤ r → ¬ (j*L-1) ∣ e := by sorry
theorem diagonal {l v w : List Nat} {e : Nat} (hl : ∀ d ∈ l, 2 ≤ d) : Pair e (l ++ v) (l ++ w) ↔ (∀ d ∈ l, d ∣ e+1) ∧ Pair e v w := by sorry
def hit (l : List Nat) (L r e : Nat) := Emb (l ++ List.replicate r 2).sum (pat (l ++ List.replicate r 2)) (l ++ extra L r).sum (blocks e (l ++ extra L r))
theorem shapes {l : List Nat} (hl : ∀ d ∈ l, 2 ≤ d) (r : Nat) : ∀ d ∈ l ++ List.replicate r 2, 2 ≤ d := by sorry
theorem hitting {l : List Nat} {L r e : Nat} (hl : ∀ d ∈ l, 2 ≤ d) (lord : ∀ x, L ∣ x ↔ ∀ d ∈ l, d ∣ x) (hL : 2 ≤ L) : hit l L r e ↔ L ∣ e+1 ∧ ∀ j, 1 ≤ j → j ≤ r → ¬ (j*L-1) ∣ e := by sorry
theorem delay {l : List Nat} {L r : Nat} (hl : ∀ d ∈ l, 2 ≤ d) (lord : ∀ x, L ∣ x ↔ ∀ d ∈ l, d ∣ x) (hr : r+2 ≤ L) : hit l L r ((r+1)*L-1) ∧ ∀ e, hit l L r e → (r+1)*L-1 ≤ e := by sorry
end Delay
end
section
namespace Window
def Success (xs : List (Nat × List Nat)) (j : Nat) : Prop := ∀ b ∈ xs, ∀ a ∈ b.2, j % b.1 ≠ a % b.1
def AffineSuccess (xs : List (Nat × List Nat × Nat × Nat)) (j : Nat) : Prop := ∀ b ∈ xs, ∀ a ∈ b.2.1, (b.2.2.1 + b.2.2.2 * j) % b.1 ≠ a % b.1
theorem affine (xs : List (Nat × List Nat × Nat × Nat)) (hd : ∀ b ∈ xs, 0 < b.1) (h : ∃ j, AffineSuccess xs j) : ∃ j, j < (xs.map (fun b => b.2.1.length + 1)).prod ∧ AffineSuccess xs j := by sorry
theorem progression (xs : List (Nat × List Nat)) (A B : Nat) (hd : ∀ b ∈ xs, 0 < b.1) (h : ∃ j, Success xs (A + B*j)) : ∃ j, j < (xs.map (fun b => b.2.length + 1)).prod ∧ Success xs (A + B*j) := by sorry
theorem first (xs : List (Nat × List Nat)) (hd : ∀ b ∈ xs, 0 < b.1) (h : ∃ j, Success xs j) : ∃ j, j < (xs.map (fun b => b.2.length + 1)).prod ∧ Success xs j := by sorry
end Window
end
section
open Model
namespace FiniteTests
def products : Nat → Nat → List Nat
  | 0, _ => [1]
  | t+1, m => 1 :: (List.range m).flatMap fun i =>
    (products t (m-(i+1))).map fun p => (i+1)*p
theorem products_spec (t m p : Nat) : p ∈ products t m ↔ ∃ l : List Nat, (∀ a ∈ l, 0 < a) ∧ l.length ≤ t ∧ l.sum ≤ m ∧ l.prod = p := by sorry
def P (m : Nat) := (products m m).max (by cases m <;> simp [products])
theorem P_spec (m : Nat) : (∃ l : List Nat, (∀ a ∈ l, 0 < a) ∧ l.sum = m ∧ l.prod = P m) ∧ ∀ l : List Nat, (∀ a ∈ l, 0 < a) → l.sum ≤ m → l.prod ≤ P m := by sorry
theorem window_word (A B : Nat) {m : Nat} {p : Nat → Nat} {w : List Nat} (h : ∃ j, Emb m p w.sum (blocks (A+B*j) w)) : ∃ j, j < P m ∧ Emb m p w.sum (blocks (A+B*j) w) := by sorry
theorem progression {n m : Nat} {p σ : Nat → Nat} (A B : Nat) (hp : Boundary.Permutes n p) (h3 : Boundary.Avoids312 n p) (h2 : ¬ Boundary.HeightAtLeastThree n p) : (∀ j, ¬ Emb m σ n (power p (A+B*j))) ↔ (∀ j, j < P m → ¬ Emb m σ n (power p (A+B*j))) := by sorry
end FiniteTests
end
section
open Model
namespace Delay
def Bound (m t : Nat) : Prop := ∀ (n : Nat) (q p : Nat → Nat), Boundary.Permutes m q → Boundary.Permutes n p → Boundary.Avoids312 n p → ¬ Boundary.HeightAtLeastThree n p → (∃ e, 0 < e ∧ Emb m q n (power p e)) → ∃ e, 0 < e ∧ e ≤ t ∧ Emb m q n (power p e)
theorem bound_exists (m : Nat) : Bound m (FiniteTests.P m) := by sorry
theorem minimum (m : Nat) : ∃ t, Bound m t ∧ ∀ s, Bound m s → t ≤ s := by sorry
noncomputable def H (m : Nat) := Classical.choose (minimum m)
theorem H_spec (m : Nat) : Bound m (H m) ∧ ∀ s, Bound m s → H m ≤ s := by sorry
theorem upper (m : Nat) : H m ≤ FiniteTests.P m := by sorry
theorem lower (l : List Nat) (hl : ∀ d ∈ l, 2 ≤ d) (r : Nat) (hr : r+2 ≤ Landau.order l) : (r+1)*Landau.order l-1 ≤ H (l.sum+2*r) := by sorry
theorem arbitrarily_large_ratio (C n₀ : Nat) : ∃ m ≥ n₀, C * Landau.g m < H m := by sorry
end Delay
end
section
namespace Rigid
open Model
open Boundary (Permutes)
def lead (p : Nat → Nat) : Nat → Nat → Nat
  | 0 => p
  | r+1 => join 2 (Forced.peak 2) (lead p r)
theorem valid {w : List Nat} (hw : ∀ d ∈ w, 0 < d) (u r : Nat) : Permutes (2*r+w.sum) (lead (blocks u w) r) := by sorry
theorem full {w : List Nat} (hw : ∀ d ∈ w, 0 < d) (u e : Nat) : Emb w.sum (blocks u w) w.sum (blocks e w) ↔ ∀ d ∈ w, e%d = u%d := by sorry
theorem split {d n e p} {w : List Nat} (h : Emb (2+n) (join 2 (Forced.peak 2) p) (d+w.sum) (join d (rot d e) (blocks e w))) : Emb (2+n) (join 2 (Forced.peak 2) p) w.sum (blocks e w) ∨ (¬ d ∣ e) ∧ Emb n p w.sum (blocks e w) := by sorry
theorem force {v w : List Nat} (hv : ∀ d ∈ v, 0 < d) (hw : ∀ d ∈ w, 0 < d) (u e : Nat) : Emb (2*v.length+w.sum) (lead (blocks u w) v.length) (v++w).sum (blocks e (v++w)) ↔ (∀ d ∈ v, ¬ d ∣ e) ∧ ∀ d ∈ w, e%d = u%d := by sorry
end Rigid
end
section
namespace Transfer
open Model Landau
def Clear (ds : List Nat) (x : Nat) : Prop := ∀ d ∈ ds, ¬ d ∣ x
def Run (ds : List Nat) (b y : Nat) : Prop := Clear ds (b+y) ∧ ∀ j, j < y → ¬ Clear ds (b+j)
def First (m A e : Nat) : Prop := ∃ (n : Nat) (q p : Nat → Nat), Boundary.Permutes m q ∧ Boundary.Permutes n p ∧ Boundary.Avoids312 n p ∧ ¬ Boundary.HeightAtLeastThree n p ∧ A ≤ e ∧ Emb m q n (power p e) ∧ ∀ f, A ≤ f → f < e → ¬ Emb m q n (power p f)
theorem lower {m e} (h : First m 1 e) : e ≤ Delay.H m := by sorry
theorem embed_run {ds w : List Nat} {Q R z b y A : Nat}
    (hd : ∀ d ∈ ds, 1 < d) (hw : ∀ d ∈ w, 0 < d) (hQ : 0 < Q)
    (hL : order w = Q*R) (lo : A ≤ Q*z) (hi : Q*z < A+order w)
    (run : Run ds b y) (matchTests : ∀ j, Clear ds (z+R*j) ↔ Clear ds (b+j)) :
    First (w.sum+2*ds.length) A (Q*z+order w*y) := by sorry
theorem ordinary {ds w : List Nat} {P Q R b y : Nat} (hd : ∀ d ∈ ds, 1 < d) (hw : ∀ d ∈ w, 0 < d) (hQ : 0 < Q) (hL : order w = Q*R) (hP : 0 < P) (hdv : ∀ d ∈ ds, d ∣ P) (hr : P ≤ R) (hc : ∀ d ∈ ds, Nat.Coprime d R) (run : Run ds b y) : ∃ z, 0 < z ∧ z ≤ P ∧ First (w.sum+2*ds.length) 1 (Q*z+order w*y) ∧ order w*y < Delay.H (w.sum+2*ds.length) := by sorry
theorem translated {ds : List Nat} {b y : Nat} (n : Nat) (hd : ∀ d ∈ ds, 1 < d) (hb : 0 < b) (run : Run ds b y) : ∃ A, 0 < A ∧ First (n+2*ds.length) A (A+g n*(y+1)-1) := by sorry
end Transfer
end
section
namespace Limit
open Landau
theorem remove {l : List Nat} {d : Nat} (hd : d ∈ l) : ∃ u : List Nat, l.sum = d + u.sum ∧ ∀ x, x ∈ l ↔ x = d ∨ x ∈ u := by sorry
theorem coprime_two {x : Nat} (h : ¬ 2 ∣ x) : x.Coprime 2 := by sorry
theorem coprime_three {x : Nat} (h : ¬ 3 ∣ x) : x.Coprime 3 := by sorry
theorem large_multiple (B : Nat) : ∃ N : Nat, ∀ n ≥ N, ∀ l : List Nat, (∀ x ∈ l, 2 ≤ x) → l.sum ≤ n → order l = g n → ∃ d ∈ l, B < d ∧ (2 ∣ d ∨ 3 ∣ d) := by sorry
theorem pad (k : Nat) (hk : 2 ≤ k) : ∃ b : List Nat, b.sum = k ∧ ∀ a ∈ b, a = 2 ∨ a = 3 := by sorry
theorem fixed_loss (r : Nat) : ∃ N : Nat, ∀ n ≥ N, ∃ w : List Nat, (∀ d ∈ w, 2 ≤ d) ∧ w.sum + 2*r = n ∧ g n ≤ 3*order w := by sorry
theorem diverges {H : Nat → Nat} (lower : ∀ l : List Nat, (∀ d ∈ l, 2 ≤ d) → ∀ r : Nat, r + 2 ≤ order l → (r+1)*order l-1 ≤ H (l.sum+2*r)) (C : Nat) : ∃ n0, ∀ n ≥ n0, C * g n < H n := by sorry
end Limit
end
section
namespace Quantitative
open Landau
theorem power_below {p B : Nat} (hp : 1 < p) (hb : 0 < B) : ∃ a : Nat, p^a ≤ B ∧ B < p^(a+1) := by sorry
theorem trim_power {p x a b V : Nat} (hp : 1 < p) (prime : ∀ d, ¬ p ∣ d → d.Coprime p) (hx : 0 < x) (small : x < p^(b+1)) (div : x ∣ p^a * V) : x ∣ p^b * V := by sorry
theorem large_multiple {B n : Nat} (hb : 0 < B) (hn : (24*(B*B)) * (24*(B*B)) + 2*(24*(B*B)) ≤ n) : ∃ l : List Nat, (∀ x ∈ l, 2 ≤ x) ∧ l.sum ≤ n ∧ order l = g n ∧ ∃ d ∈ l, B < d ∧ (2 ∣ d ∨ 3 ∣ d) := by sorry
def threshold (r : Nat) := 24*((4*r+4)*(4*r+4))
theorem fixed_loss {r n : Nat} (hn : threshold r * threshold r + 2 * threshold r ≤ n) : ∃ w : List Nat, (∀ d ∈ w, 2 ≤ d) ∧ w.sum + 2*r = n ∧ g n ≤ 3*order w := by sorry
theorem quartic {H : Nat → Nat} (lower : ∀ l : List Nat, (∀ d ∈ l, 2 ≤ d) → ∀ r : Nat, r + 2 ≤ order l → (r+1)*order l-1 ≤ H (l.sum+2*r)) (C n : Nat) (hn : 12000000 * (C+1)^4 ≤ n) : C * g n < H n := by sorry
end Quantitative
end
section
namespace Transfer
open Landau
def Prime (p : Nat) := 1 < p ∧ ∀ d, ¬ p ∣ d → d.Coprime p
theorem split_order {ds v : List Nat} (hd : ∀ d ∈ ds, Prime d) (hv : ∀ d ∈ v, 0 < d) (hs : 0 < v.sum) : ∃ Q R, 0 < Q ∧ order v = Q*R ∧ Q ≤ v.sum^ds.length ∧ ∀ d ∈ ds, Nat.Coprime d R := by sorry
theorem prime_window {n b y P : Nat} {ds : List Nat} (hn : 0 < n) (hd : ∀ d ∈ ds, Prime d) (hP : 0 < P) (dv : ∀ d ∈ ds, d ∣ P) (room : P*n^ds.length ≤ g n) (run : Run ds b y) : g n*y < Delay.H (n+2*ds.length) := by sorry
theorem example_1308 : First 23 1 1308 := by sorry
end Transfer
end
section
namespace Spectrum
structure Test where
  e : Nat
  a : Nat
  b : Nat
  deriving DecidableEq
def Test.Valid (t : Test) : Prop := 0 < t.a ∧ 0 < t.b ∧ t.b ≤ t.e
def Test.Pass (t : Test) (d : Nat) : Prop := t.b ≤ t.e % d ∧ t.a ≤ d - t.e % d
def Represents (D : List Nat) (L : List Test) : Prop := L ≠ [] ∧ (∀ t ∈ L, t.Valid) ∧ ∀ d, 0 < d → (d ∈ D ↔ ∀ t ∈ L, ¬ t.Pass d)
def Data (D : List Nat) (N : Nat) : Prop := 1 ∈ D ∧ N ∈ D ∧ ∀ d ∈ D, 0 < d ∧ d ≤ N
def period : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (period n) (n + 1)
def Witness (D : List Nat) (c e : Nat) : Prop := 0 < e % c ∧ ∀ d ∈ D, e % d < e % c ∨ d - e % d < c - e % c
def Criterion (D : List Nat) (N : Nat) : Prop := ∀ c, 0 < c → c ≤ N → c ∉ D → ∃ e, 0 < e ∧ e ≤ period N ∧ Witness D c e
def Normalized (D : List Nat) (N : Nat) : Prop := ∀ c, 0 < c → c ≤ N → c ∉ D → ∃ X, 0 < X ∧ X ≤ period N ∧ X % c = c - 1 ∧ ∀ d ∈ D, X % d < c - 1
def Test.normalize (t : Test) : Test := ⟨t.e + (t.a - 1), 1, t.b + (t.a - 1)⟩
def check (D : List Nat) (N : Nat) : Bool := Nat.allLTTR (N + 1) fun c _ => (c == 0) || D.contains c || Nat.anyLTTR (period N + 1) fun X _ => decide (0 < X) && decide (X % c = c - 1) && D.all (fun d => decide (X % d < c - 1))
def DivisorClosed (D : List Nat) : Prop := ∀ d ∈ D, ∀ c, 0 < c → c ∣ d → c ∈ D
def obstruction : List Nat := [1, 2, 3, 5, 10, 15]
end Spectrum
end
section
namespace Automaton
open Model
abbrev State := List Nat → Prop
def initial : State := fun v => v = []
def step (M T : Nat) (s : State) (d : Nat) : State := fun v => s v ∨ ∃ u, s u ∧ u.length < M ∧ v = u ++ [min d T]
def run (M T : Nat) (w : List Nat) : State := w.foldl (step M T) initial
def words : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | M+1, T => [] :: (List.range (T+1)).flatMap fun d => (words M T).map (d :: ·)
def subsets : List (List Nat) → List State
  | [] => [fun _ => False]
  | x :: xs => subsets xs ++ (subsets xs).map (fun s v => v = x ∨ s v)
def states (M T : Nat) := subsets (words M T)
def capacity : Nat → Nat → Nat
  | 0, _ => 1
  | M+1, T => (T+1) * capacity M T + 1
structure Constraint where
  m : Nat
  e : Nat
  p : Nat → Nat
def accepts (cs : List Constraint) (s : State) : Prop := ∀ c ∈ cs, ∀ v, s v → ¬ Emb c.m c.p v.sum (blocks c.e v)
def limits : List Constraint → Nat × Nat
  | [] => (0, 0)
  | c :: cs => (max c.m (limits cs).1, max (c.e + c.m) (limits cs).2)
end Automaton
end
section
namespace Loops
open Model
abbrev State := Automaton.State
abbrev Constraint := Automaton.Constraint
abbrev initial := Automaton.initial
abbrev accepts := Automaton.accepts
abbrev states := Automaton.states
def step (M T : Nat) (s : State) (d : Nat) : State := fun v => Automaton.step M T s d v ∨ Automaton.step M T s 1 v
def run (M T : Nat) (w : List Nat) : State := w.foldl (step M T) initial
open Classical in
noncomputable def missing (s : State) (xs : List (List Nat)) := xs.filter fun v => decide (¬ s v)
noncomputable def rank (M T : Nat) (s : State) : Nat := (missing s (Automaton.words M T)).length
def Effective (cs : List Constraint) : Prop := ∃ c ∈ cs, ∃ w : List Nat, (∀ d ∈ w, 0 < d) ∧ Emb c.m c.p w.sum (blocks c.e w)
end Loops
end
section
namespace Alphabet
open Model
open Automaton (Constraint)
def Safe (cs : List Constraint) (D : List Nat) : Prop := ∀ w : List Nat, (∀ d ∈ w, d ∈ D) → ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w)
end Alphabet
end
section
namespace Series
abbrev Seq := Nat → Nat → Int
variable {α : Type}
open Classical in
noncomputable def words (step : α → Nat → α) (accept : α → Prop) :
    α → Nat → Nat → List (List Nat)
  | s, n, 0 => if n = 0 ∧ accept s then [[]] else []
  | s, n, k+1 => (List.range n).flatMap fun i =>
      (words step accept (step s (i+1)) (n-(i+1)) k).map (List.cons (i+1))
noncomputable def count (step : α → Nat → α) (accept : α → Prop) (s : α) : Seq := fun n k => ((words step accept s n k).length : Int)
def zero : Seq := fun _ _ => 0
def delta : Seq := fun n k => if n = 0 ∧ k = 0 then 1 else 0
def plus (f g : Seq) : Seq := fun n k => f n k + g n k
def minus (f g : Seq) : Seq := fun n k => f n k - g n k
def shift (d b : Nat) (f : Seq) : Seq := fun n k => if d ≤ n ∧ b ≤ k then f (n-d) (k-b) else 0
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
def Rational (f : Seq) : Prop := ∃ Q P : Seq → Seq, Normal Q ∧ Poly P ∧ Q f = P delta
def diff (f : Seq) : Seq := f -ₛ shift 1 0 f
def pieces (f : Nat → Seq) : Nat → Seq
  | 0 => zero
  | t+1 => pieces f t +ₛ shift (t+1) 1 (f (t+1))
def allParts (f : Nat → Seq) : Seq := fun n k => pieces f n n k
open Classical in
noncomputable def start (p : Prop) : Seq := if p then delta else zero
def System (step : α → Nat → α) (accept : α → Prop) (states : List α) (T : Nat) (F : α → Seq) : Prop := ∀ s ∈ states, diff (F s) = diff (start (accept s)) +ₛ (diff (pieces (fun d => F (step s d)) (T-1)) +ₛ shift T 1 (F (step s T)))
end Series
end
section
namespace Enumeration
open Model
open Boundary (Permutes Avoids312 HeightAtLeastThree)
open Automaton (Constraint limits)
def minimum (p : Nat → Nat) (i : Nat) : Prop := ∀ e, i ≤ power p e i
open Classical in
noncomputable def cycles (n : Nat) (p : Nat → Nat) : Nat := ((List.range n).filter fun i => decide (minimum p i)).length
def oneLine (n : Nat) (p : Nat → Nat) : List Nat := (List.range n).map p
def base (n : Nat) (p : Nat → Nat) : Prop := Permutes n p ∧ Avoids312 n p ∧ ¬ HeightAtLeastThree n p
def avoids (cs : List Constraint) (n : Nat) (p : Nat → Nat) : Prop := ∀ c ∈ cs, ¬ Emb c.m c.p n (power p c.e)
def size (cs : List Constraint) : Nat := (limits cs).1
def cutoff (cs : List Constraint) : Nat := max 1 (limits cs).2
noncomputable def accepted (cs : List Constraint) (n k : Nat) : List (List Nat) := Series.words (Loops.step (size cs) (cutoff cs)) (Loops.accepts cs) Loops.initial n k
noncomputable def enumerate (cs : List Constraint) (n k : Nat) : List (List Nat) := (accepted cs n k).map (fun w => oneLine n (blocks 1 w))
noncomputable def counts (cs : List Constraint) : Series.Seq := fun n k => ((enumerate cs n k).length : Int)
universe u
variable {ι : Type u}
def avoidsAll (m e : ι → Nat) (pat : ι → Nat → Nat) (n : Nat) (p : Nat → Nat) : Prop := ∀ i, ¬ Emb (m i) (pat i) n (power p (e i))
open Classical in
noncomputable def family (m e : ι → Nat) (pat : ι → Nat → Nat) (n k : Nat) : List (List Nat) := (enumerate [] n k).filter fun v => decide (∃ p, base n p ∧ cycles n p = k ∧ avoidsAll m e pat n p ∧ oneLine n p = v)
def constraints (m e : ι → Nat) (pat : ι → Nat → Nat) (is : List ι) : List Constraint := is.map fun i => ⟨m i,e i,pat i⟩
noncomputable def familyCounts (m e : ι → Nat) (pat : ι → Nat → Nat) : Series.Seq := fun n k => ((family m e pat n k).length : Int)
end Enumeration
end
section
namespace Realize
open Model Spectrum
open Automaton (Constraint)
open Compact (Hit)
open Classical in
noncomputable def count (P : Nat → Prop) (w : List Nat) : Nat := (w.filter fun d => decide (P d)).length
def repeated (t : Test) (h : Nat) : Constraint :=
  let shape := List.replicate h (t.a + t.b)
  ⟨shape.sum, t.normalize.e, Forced.pat shape⟩
def family (t : Test) (ts : List Test) (h : Nat) : List Constraint := repeated t h :: ts.map (fun s => repeated s 1)
def valid (c : Constraint) : Prop := 0 < c.e ∧ 0 < c.m ∧ Boundary.Permutes c.m c.p
def avoids (cs : List Constraint) (w : List Nat) : Prop := ∀ c ∈ cs, ¬ Emb c.m c.p w.sum (blocks c.e w)
def exceptional (t : Test) (ts : List Test) (d : Nat) : Prop := 0 < d ∧ t.Pass d ∧ ∀ s ∈ ts, ¬ s.Pass d
def language (D : List Nat) (E : Nat → Prop) (h : Nat) (w : List Nat) : Prop := (∀ d ∈ w, d ∈ D ∨ E d) ∧ count E w < h
def admissible (D : List Nat) (N : Nat) (E : Nat → Prop) : Prop := (∃ d, E d) ∧ (∀ d, E d → 0 < d ∧ d ∉ D) ∧ ((∀ d, E d ↔ 0 < d ∧ d ∉ D) ∨ (∀ d, E d → d ≤ period N))
def legal (cs : List Constraint) (N : Nat) : Prop := cs ≠ [] ∧ ∀ c ∈ cs, valid c ∧ c.e ≤ period N
structure Gaps where
  front : List Nat
  rest : List (Nat × List Nat)
def Gaps.word (R : Gaps) : List Nat := R.front ++ R.rest.flatMap (fun z => z.1 :: z.2)
def Gaps.fits (R : Gaps) (D : List Nat) (E : Nat → Prop) : Prop := (∀ d ∈ R.front, d ∈ D) ∧ ∀ z ∈ R.rest, E z.1 ∧ ∀ d ∈ z.2, d ∈ D
def parse (D : List Nat) : List Nat → Gaps
  | [] => ⟨[], []⟩
  | d :: w =>
    let R := parse D w
    if d ∈ D then ⟨d :: R.front, R.rest⟩
    else ⟨[], (d, R.front) :: R.rest⟩
noncomputable def gapList (cs : List Constraint) (D : List Nat) (n k : Nat) : List Gaps := (Enumeration.accepted cs n k).map (parse D)
end Realize
end
section
namespace Examples
open Model
end Examples
end
section
namespace Increasing
open Model Landau
def cap (e d : Nat) : Nat := max (d-e%d) (e%d)
def slots (e : Nat) (w : List Nat) : Nat := (w.map (cap e)).sum
theorem can_select {m e : Nat} {w : List Nat} (hw : ∀ d ∈ w, 0 < d) (h : m ≤ slots e w) : Emb m id w.sum (blocks e w) := by sorry
theorem capacity {m e : Nat} {w : List Nat} (hw : ∀ d ∈ w, 0 < d) : Emb m id w.sum (blocks e w) ↔ m ≤ slots e w := by sorry
theorem pigeon (n : Nat) (f : Nat → Nat) (hf : ∀ i, i ≤ n → f i < n) : ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by sorry
theorem near_multiple {d r b : Nat} (hd : 0 < d) (h : d ≤ b*(r+1)) (L : Nat) : ∃ j, 0 < j ∧ j ≤ b ∧ d ≤ cap (j*L) d + r := by sorry
theorem enough {m : Nat} {w : List Nat} (hw : ∀ d ∈ w, 0 < d) (hs : m ≤ w.sum) : ∃ e, 0 < e ∧ e ≤ g m ∧ m ≤ slots e w := by sorry
def Window (m t : Nat) : Prop := ∀ n, m ≤ n → ∀ p, Boundary.Permutes n p → Boundary.Avoids312 n p → ¬ Boundary.HeightAtLeastThree n p → ∃ e, 0 < e ∧ e ≤ t ∧ Emb m id n (power p e)
theorem exact_window (m : Nat) : Window m (g m) ∧ ∀ t, Window m t → g m ≤ t := by sorry
end Increasing
end
section
namespace Sieve
open Model
theorem centered {n m e : Nat} {p σ : Nat → Nat} (hp : Boundary.Permutes n p) (h3 : Boundary.Avoids312 n p) (h2 : ¬ Boundary.HeightAtLeastThree n p) (hit : Emb m σ n (power p e)) : ∃ xs : List (Nat × List Nat), (∀ b ∈ xs, 0 < b.1) ∧ (xs.map (fun b => b.2.length + 1)).sum ≤ m ∧ (∀ b ∈ xs, ∀ a ∈ b.2, a < b.1 ∧ (a ≤ b.2.length ∨ b.1 - a ≤ b.2.length)) ∧ Window.Success xs e ∧ ∀ z, Window.Success xs z → Emb m σ n (power p z) := by sorry
theorem shift {a d m k : Nat} (hd : a < d) (hs : a ≤ k ∨ d-a ≤ k) (hk : k < m) : ∃ x, x < 2*m ∧ x ≤ m+k ∧ m ≤ x+k ∧ ∀ y, (m+y) % d = x % d ↔ y % d = a % d := by sorry
theorem pullback {A g c u i j : Nat} (hg : 0 < g) (hc : Nat.Coprime u c) : (A+g*c*i) % (g*u) = (A+g*c*j) % (g*u) ↔ i % u = j % u := by sorry
theorem reduce_modulus {A B d i j : Nat} (hd : 0 < d) : (A+B*i) % d = (A+B*j) % d ↔ i % (d / d.gcd B) = j % (d / d.gcd B) := by sorry
theorem common_projection {A g c u d D i j x : Nat} (hg : 0 < g) (hc : Nat.Coprime u c) (hd : g*u ∣ d) (hD : g*u ∣ D) (hi : (A+g*c*i)%d = x%d) (hj : (A+g*c*j)%D = x%D) : i%u = j%u := by sorry
theorem next_digit {A g c u p m : Nat} (hg : 0 < g) (hu : 2*m < u) (hp : 1 < p) (hc : Nat.Coprime p c) (j : Nat) : ∃ t, t % u = j % u ∧ ∀ i, i % (u*p) = t % (u*p) → ∀ d, g*(u*p) ∣ d → ∀ x, x < 2*m → (A+g*c*i)%d ≠ x%d := by sorry
end Sieve
end
section
namespace Descents
open Model Transfer
def target (r : Nat) := Rigid.lead (blocks 1 []) r
def Hit (r n : Nat) (p : Nat → Nat) (e : Nat) := Emb (2*r) (target r) n (power p e)
def AP (r t : Nat) : Prop := ∀ (n : Nat) (p : Nat → Nat), Boundary.Permutes n p → Boundary.Avoids312 n p → ¬ Boundary.HeightAtLeastThree n p → ∀ A B, 0 < A → 0 < B → (∃ j, Hit r n p (A+B*j)) → ∃ j, j < t ∧ Hit r n p (A+B*j)
def Jacobsthal (r t : Nat) : Prop := ∀ ps : List Nat, ps.length ≤ r → (∀ p ∈ ps, Prime p) → ∀ b, 0 < b → ∃ j, j < t ∧ Clear ps (b+j)
theorem pattern (r : Nat) : Boundary.Permutes (2*r) (target r) := by sorry
theorem active {w : List Nat} {r e : Nat} (hw : ∀ d ∈ w, 0 < d) : Emb (2*r) (target r) w.sum (blocks e w) ↔ ∃ v : List Nat, v.Sublist w ∧ v.length = r ∧ Clear v e := by sorry
theorem ordinary {n r e : Nat} {p : Nat → Nat} (hp : Boundary.Permutes n p) (h3 : Boundary.Avoids312 n p) (h2 : ¬ Boundary.HeightAtLeastThree n p) (hit : Hit r n p e) : Hit r n p 1 := by sorry
theorem exact (r t : Nat) : AP r t ↔ Jacobsthal r t := by sorry
theorem finite (r : Nat) : Jacobsthal r (2^r) := by sorry
theorem least (r : Nat) : ∃ t, Jacobsthal r t ∧ ∀ u, Jacobsthal r u → t ≤ u := by sorry
noncomputable def J (r : Nat) := Classical.choose (least r)
theorem sharp (r : Nat) : AP r (J r) ∧ (∀ t, AP r t → J r ≤ t) ∧ J r ≤ 2^r := by sorry
theorem longest (r : Nat) : ∃ (ps : List Nat) (b y : Nat), ps.length = r ∧ (∀ p ∈ ps, Prime p) ∧ 0 < b ∧ Run ps b y ∧ y+1 = J r := by sorry
theorem spaced (n r : Nat) : ∃ A, 0 < A ∧ First (n+2*r) A (A+Landau.g n*J r-1) := by sorry
end Descents
end
section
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
theorem survival_bounds {xs} (h : valid xs) : 0 ≤ survival xs ∧ survival xs ≤ 1 := by sorry
theorem indicator (xs : List Bool) : survival (xs.map (fun b => if b then 1 else 0)) = if true ∈ xs then 0 else 1 := by sorry
theorem brackets {xs} (h : valid xs) (s : Nat) : (cut xs s ≤ survival xs ∧ survival xs ≤ cut xs (s+1)) ∨ (cut xs (s+1) ≤ survival xs ∧ survival xs ≤ cut xs s) := by sorry
theorem gap (xs : List Rat) (s : Nat) : (s%2=0 → cut xs s - cut xs (s+1) = term xs (s+1)) ∧ (s%2=1 → cut xs (s+1) - cut xs s = term xs (s+1)) := by sorry
theorem moment {xs} (h : valid xs) (s : Nat) : fac s * term xs s ≤ mass xs ^ s := by sorry
end Brun
end
section
namespace Mixed
open Model Realize Spectrum
def t : Test := ⟨5,1,2⟩
def u : Test := ⟨10,1,2⟩
def exceptional (d : Nat) : Prop := d ∈ [3,9,10]
end Mixed
end
section
namespace Paths
open Loops (State Constraint step states rank accepts initial)
def Loop (M T : Nat) (s : State) (d : Nat) : Prop := 0 < d ∧ step M T s d = s
def Stays (M T : Nat) (s : State) (l : List Nat) : Prop := ∀ d ∈ l, Loop M T s d
def Edge (M T : Nat) (s t : State) (d : Nat) : Prop := 0 < d ∧ step M T s d = t ∧ t ≠ s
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
variable {M T : Nat} {s : State} {q : Trace}
end Trace
variable {M T : Nat} {s : State} {q : Trace}
open Classical in
noncomputable def compress (M T : Nat) (s : State) : List Nat → Trace
  | [] => .stop []
  | d :: w =>
    if step M T s d = s then (compress M T s w).push [d]
    else .go [] d (step M T s d) (compress M T (step M T s d) w)
open Classical in
noncomputable def dedup {α : Type} : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs
def upTo {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => [] :: xs.flatMap fun x => (upTo xs k).map (List.cons x)
def Skeleton (M T : Nat) (cs : List Constraint) (s : State) : List State → Prop
  | [] => accepts cs s
  | t :: ts => accepts cs s ∧ (∃ d, Edge M T s t d) ∧ Skeleton M T cs t ts
open Classical in
noncomputable def skeletons (M T : Nat) (cs : List Constraint) (s : State) : List (List State) := (dedup (upTo (states M T) (rank M T s))).filter fun ts => decide (Skeleton M T cs s ts)
open Classical in
noncomputable def stays (M T : Nat) (s : State) (n k : Nat) : List (List Nat) := (dedup (upTo (List.range (n+1)) k)).filter fun l => decide (Stays M T s l ∧ l.sum ≤ n)
open Classical in
noncomputable def exits (M T : Nat) (s t : State) (l : List Nat) (n k : Nat) : List Nat := (List.range (n+1)).filter fun d => decide (Edge M T s t d ∧ l.sum + d ≤ n ∧ l.length + 1 ≤ k)
open Classical in
noncomputable def last (M T : Nat) (s : State) (n k : Nat) : List (List Nat) := (stays M T s n k).filter fun l => decide (l.sum = n ∧ l.length = k)
noncomputable def expand (M T : Nat) (s : State) :
    List State → Nat → Nat → List Trace
  | [], n, k => (last M T s n k).map Trace.stop
  | t :: ts, n, k =>
    (stays M T s n k).flatMap fun l =>
      (exits M T s t l n k).flatMap fun d =>
        (expand M T t ts (n-(l.sum+d)) (k-(l.length+1))).map (Trace.go l d t)
noncomputable def paths (M T : Nat) (cs : List Constraint) (s : State) (n k : Nat) : List Trace := (skeletons M T cs s).flatMap fun ts => expand M T s ts n k
open Classical in
noncomputable def labels (M T : Nat) (s : State) (n : Nat) : List Nat := (List.range (n+1)).filter fun d => decide (Loop M T s d)
end Paths
end
section
namespace Maximal
open Model
open Automaton (Constraint)
open Enumeration (size cutoff)
open Loops (run step accepts Effective)
abbrev Safe := Alphabet.Safe
def Positive (D : List Nat) : Prop := ∀ d ∈ D, 0 < d
def LoopSet (cs : List Constraint) (D : List Nat) : Prop := ∃ w : List Nat, Positive w ∧ accepts cs (run (size cs) (cutoff cs) w) ∧ ∀ d, d ∈ D ↔ 0 < d ∧ step (size cs) (cutoff cs) (run (size cs) (cutoff cs) w) d = run (size cs) (cutoff cs) w
def MaxSafe (cs : List Constraint) (D : List Nat) : Prop := D ≠ [] ∧ Positive D ∧ Safe cs D ∧ ∀ E : List Nat, Positive E → Safe cs E → D ⊆ E → E ⊆ D
def MaxLoop (cs : List Constraint) (D : List Nat) : Prop := D ≠ [] ∧ LoopSet cs D ∧ ∀ E : List Nat, LoopSet cs E → D ⊆ E → E ⊆ D
variable {cs : List Constraint} {D E : List Nat}
end Maximal
end
section
namespace PowerTests
open Model
theorem quartic (C m : Nat) (hm : 12000000 * (C+1)^4 ≤ m) : C * Landau.g m < Delay.H m := by sorry
theorem diverges (C : Nat) : ∃ n₀, ∀ m ≥ n₀, C * Landau.g m < Delay.H m := by sorry
theorem compress {m e : Nat} {σ : Nat → Nat} {w : List Nat} (hw : ∀ d ∈ w, 0 < d) (he : 0 < e) (hb : e ≤ FiniteTests.P m) (occ : Emb m σ w.sum (blocks e w)) (first : ∀ z, 0 < z → z < e → ¬ Emb m σ w.sum (blocks z w)) : ∃ v : List Nat, v.length ≤ m ∧ (∀ d ∈ v, 0 < d ∧ d ≤ FiniteTests.P m + m) ∧ Emb m σ v.sum (blocks e v) ∧ (∀ z, 0 < z → z < e → ¬ Emb m σ v.sum (blocks z v)) := by sorry
end PowerTests
end
