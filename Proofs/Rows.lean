module
public import Proofs.Scan
@[expose] public section
section
namespace Profiles
open Model

def parts : Nat → Nat → Nat → List (List Nat)
  | 0, s, _ => if s = 0 then [[]] else []
  | fuel+1, s, k =>
    if s = 0 then [[]] else
    (List.range' k (s+1-k)).flatMap fun i =>
      (parts fuel (s-i) i).map (List.cons i)

theorem contains {xs : List Nat} {s k f : Nat} (sum : xs.sum = s)
    (bound : ∀ i ∈ xs, k ≤ i) (sorted : xs.Pairwise (· ≤ ·))
    (pos : 0 < k) (fuel : s ≤ f) : xs ∈ parts f s k := by
  induction f generalizing xs s k with
  | zero =>
    cases xs with
    | nil => simp [parts,← sum]
    | cons a l =>
      have := bound a List.mem_cons_self
      rw [List.sum_cons] at sum
      omega
  | succ f ih =>
    cases xs with
    | nil => simp [parts,← sum]
    | cons a l =>
      have ha := bound a List.mem_cons_self
      rw [List.sum_cons] at sum
      rw [parts,ite_eq_right (show s ≠ 0 by omega)]
      obtain ⟨hb,hl⟩ := List.pairwise_cons.mp sorted
      exact List.mem_flatMap.mpr ⟨a,by rw [List.mem_range'_1];omega,
        List.mem_map.mpr ⟨l,ih (by omega) hb hl (by omega) (by omega),rfl⟩⟩

theorem canonical {xs : List Nat} (pos : ∀ i ∈ xs, 0 < i) :
    ∃ ys ∈ parts xs.sum xs.sum 1, ys.Perm xs := by
  let le := fun a b : Nat => decide (a ≤ b)
  have p := List.mergeSort_perm xs le
  have pw := List.pairwise_mergeSort (le:=le)
    (by intros; simp only [le,decide_eq_true_eq] at *; omega)
    (by intros; simp only [le,Bool.or_eq_true,decide_eq_true_eq]; omega) xs
  simp only [le,decide_eq_true_eq] at pw
  exact ⟨_,contains p.sum_nat (fun i h => pos i (p.mem_iff.mp h)) pw
    (by decide) (Nat.le_refl _),p⟩

theorem order_perm {xs ys : List Nat} (p : xs.Perm ys) :
    Landau.order xs = Landau.order ys := by
  have h (l : List Nat) : ∀ d ∈ l, d ∣ Landau.order l :=
    (Landau.order_spec l _).mp (Nat.dvd_refl _)
  exact Nat.dvd_antisymm ((Landau.order_spec xs _).mpr fun i m => h ys i (p.mem_iff.mp m))
    ((Landau.order_spec ys _).mpr fun i m => h xs i (p.mem_iff.mpr m))

def verify (m g p : Nat) (v w : List Nat) : Bool :=
  (v.all (fun i => 0 < i)) && v.sum == m && Landau.order v == g &&
  (w.all (fun i => 0 < i)) && w.sum == m && w.prod == p &&
  (parts m m 1).all (fun l => decide (Landau.order l ≤ g ∧ l.prod ≤ p))

theorem certified {m g p : Nat} {v w : List Nat} (cert : verify m g p v w) :
    Landau.g m = g ∧ FiniteTests.P m = p := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at cert
  obtain ⟨⟨⟨⟨⟨⟨hv,sv⟩,gv⟩,hw⟩,sw⟩,pw⟩,test⟩ := cert
  have check (l : List Nat) (hl : ∀ i ∈ l, 0 < i) (s : l.sum = m) :
      Landau.order l ≤ g ∧ l.prod ≤ p := by
    obtain ⟨x,hx,pm⟩ := canonical hl
    rw [s] at hx
    simpa only [order_perm pm,pm.prod_nat] using test x hx
  obtain ⟨⟨a,ha,sa,ga⟩,gmax⟩ := Landau.g_partition m
  obtain ⟨⟨b,hb,sb,pb⟩,pmax⟩ := FiniteTests.P_spec m
  exact ⟨Nat.le_antisymm (ga ▸ (check a ha sa).1) (gv ▸ gmax v hv sv),
    Nat.le_antisymm (pb ▸ (check b hb sb).2) (pw ▸ pmax w hw (Nat.le_of_eq sw))⟩

end Profiles
end
section
namespace Rows
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem bounds1 : Landau.g 1 = 1 ∧ FiniteTests.P 1 = 1 :=
  Profiles.certified (v:=[1]) (w:=[1]) (by decide +kernel)
theorem bounds2 : Landau.g 2 = 2 ∧ FiniteTests.P 2 = 2 :=
  Profiles.certified (v:=[2]) (w:=[2]) (by decide +kernel)
theorem bounds3 : Landau.g 3 = 3 ∧ FiniteTests.P 3 = 3 :=
  Profiles.certified (v:=[3]) (w:=[3]) (by decide +kernel)
theorem bounds4 : Landau.g 4 = 4 ∧ FiniteTests.P 4 = 4 :=
  Profiles.certified (v:=[4]) (w:=[4]) (by decide +kernel)
theorem bounds5 : Landau.g 5 = 6 ∧ FiniteTests.P 5 = 6 :=
  Profiles.certified (v:=[2,3]) (w:=[2,3]) (by decide +kernel)
theorem bounds6 : Landau.g 6 = 6 ∧ FiniteTests.P 6 = 9 :=
  Profiles.certified (v:=[6]) (w:=[3,3]) (by decide +kernel)
theorem bounds7 : Landau.g 7 = 12 ∧ FiniteTests.P 7 = 12 :=
  Profiles.certified (v:=[3,4]) (w:=[3,4]) (by decide +kernel)
theorem bounds8 : Landau.g 8 = 15 ∧ FiniteTests.P 8 = 18 :=
  Profiles.certified (v:=[3,5]) (w:=[2,3,3]) (by decide +kernel)
theorem bounds9 : Landau.g 9 = 20 ∧ FiniteTests.P 9 = 27 :=
  Profiles.certified (v:=[4,5]) (w:=[3,3,3]) (by decide +kernel)
theorem bounds10 : Landau.g 10 = 30 ∧ FiniteTests.P 10 = 36 :=
  Profiles.certified (v:=[2,3,5]) (w:=[3,3,4]) (by decide +kernel)
theorem bounds11 : Landau.g 11 = 30 ∧ FiniteTests.P 11 = 54 :=
  Profiles.certified (v:=[5,6]) (w:=[2,3,3,3]) (by decide +kernel)
theorem bounds12 : Landau.g 12 = 60 ∧ FiniteTests.P 12 = 81 :=
  Profiles.certified (v:=[3,4,5]) (w:=[3,3,3,3]) (by decide +kernel)
theorem bounds13 : Landau.g 13 = 60 ∧ FiniteTests.P 13 = 108 :=
  Profiles.certified (v:=[1,3,4,5]) (w:=[3,3,3,4]) (by decide +kernel)
theorem bounds14 : Landau.g 14 = 84 ∧ FiniteTests.P 14 = 162 :=
  Profiles.certified (v:=[3,4,7]) (w:=[2,3,3,3,3]) (by decide +kernel)
theorem bounds15 : Landau.g 15 = 105 ∧ FiniteTests.P 15 = 243 :=
  Profiles.certified (v:=[3,5,7]) (w:=[3,3,3,3,3]) (by decide +kernel)
end Rows
end
section
namespace ScanCheck
open Model

def testShape (k : Nat) (p : Nat → Nat) (a : Nat) : Bool :=
  (List.range k).all fun i => (List.range k).all fun j =>
    decide (p i < p j ↔ ((i < a ∧ j < a ∧ i < j) ∨ (a ≤ i ∧ j < a) ∨
                           (a ≤ i ∧ a ≤ j ∧ i < j)))

def fits (k : Nat) (p : Nat → Nat) (d e : Nat) : Bool :=
  (List.range (k+1)).any fun a =>
    decide (a ≤ d - e%d ∧ k-a ≤ e%d) && testShape k p a

theorem exact_fit {k d e : Nat} {p : Nat → Nat} (hd : 0 < d) :
    fits k p d e ↔ Emb k p d (rot d e) := by
  simp only [fits,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    testShape,List.all_eq_true]
  constructor
  · rintro ⟨a,_,⟨l,r⟩,t⟩
    exact Single.fit hd (fun i j hi hj => t i hi j hj) l r
  · rintro ⟨f,h1,h2,h3⟩
    obtain ⟨a,ha,C⟩ := Single.cut h2 (d - e%d)
    refine ⟨a,by omega,⟨?_,?_⟩,?_⟩
    · by_cases hz : a = 0
      · omega
      have := Single.space h2 (i:=0) (j:=a-1) (by omega) (by omega)
      have := C (a-1) (by omega)
      omega
    · by_cases h : a = k
      · omega
      have := Single.space h2 (i:=a) (j:=k-1) (by omega) (by omega)
      have := C a (by omega)
      have := h1 (k-1) (by omega)
      omega
    · intro i hi j hj
      exact (h3 i j hi hj).trans (Single.cmp h1 h2 C hi hj)

def allowed (m : Nat) (p : Nat → Nat) (i : Nat) : Bool :=
  (List.range i).all fun a =>
    (List.range' i (m-i)).all fun b => decide (p a < p b)

theorem cut_test {m : Nat} {p : Nat → Nat} {k : Nat} (h : k ≤ m) :
    allowed m p k ↔ PrefixScan.Cut m p k := by
  simp only [allowed,List.all_eq_true,List.mem_range,List.mem_range'_1,decide_eq_true_eq]
  exact ⟨fun g => ⟨h,fun a b ha hb hc => g a ha b ⟨hb,by omega⟩⟩,
    fun g a ha b hb => g.2 a b ha hb.1 (by omega)⟩

def best (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => if f (k+1) then k+1 else best f k

theorem best_spec {f : Nat → Bool} (h : f 0) (m : Nat) :
    best f m ≤ m ∧ f (best f m) ∧ ∀ t, t ≤ m → f t → t ≤ best f m := by
  induction m with
  | zero => exact ⟨Nat.le_refl _,h,fun t ht _ => ht⟩
  | succ m ih =>
    rw [best]
    split
    · next hy => exact ⟨Nat.le_refl _,hy,fun _ ht _ => ht⟩
    · next hn =>
      refine ⟨by omega,ih.2.1,?_⟩
      intro t ht hf
      apply ih.2.2 t _ hf
      by_cases he : t = m+1
      · exact False.elim (hn (he ▸ hf))
      omega

def advance (m : Nat) (p : Nat → Nat) (d e : Nat) : Nat :=
  best (fun k => decide (k ≤ d) && allowed m p k && fits k p d e) m

theorem longest {m d e : Nat} {p : Nat → Nat} (hd : 0 < d) :
    PrefixScan.Furthest m p d e (advance m p d e) := by
  let f := fun k => decide (k ≤ d) && allowed m p k && fits k p d e
  have hf (k : Nat) (hk : k ≤ m) : f k ↔ PrefixScan.Feasible m p d e k := by
    simp only [f,Bool.and_eq_true,decide_eq_true_eq,cut_test hk,exact_fit hd]
    refine ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨?_,h.1⟩,h.2⟩⟩
    obtain ⟨_,bound,inc,_⟩ := h.2
    by_cases hz : k = 0
    · omega
    have := Single.space inc (i:=0) (j:=k-1) (by omega) (by omega)
    have := bound (k-1) (by omega)
    omega
  have base : f 0 := (hf 0 (by omega)).mpr
    ⟨⟨by omega,fun _ _ h => by omega⟩,id,fun _ h => by omega,
      fun _ _ _ h => by omega,fun _ _ h => by omega⟩
  obtain ⟨h,t,b⟩ := best_spec base m
  exact ⟨(hf _ h).mp t,fun i hi => b i hi.1.1 ((hf _ hi.1.1).mpr hi)⟩

def run (e : Nat) : List Nat → Nat → (Nat → Nat) → Bool
  | [], m, _ => m == 0
  | d :: w, m, p =>
    let k := advance m p d e
    run e w (m-k) (fun i => p (k+i))

theorem run_spec (e : Nat) (w : List Nat) (m : Nat) (p : Nat → Nat)
    (h : ∀ d ∈ w, 0 < d) : run e w m p ↔ Emb m p w.sum (blocks e w) := by
  induction w generalizing m p with
  | nil => rw [← PrefixScan.correct,PrefixScan.Accept,run,beq_iff_eq]
  | cons d w ih =>
    obtain ⟨hd,hw⟩ := List.forall_mem_cons.mp h
    rw [run,List.sum_cons,blocks,PrefixScan.advance (longest (m:=m) (p:=p) (e:=e) hd)]
    exact ih _ _ hw

def perm (m : Nat) (p : Nat → Nat) : Bool :=
  (List.range m).all fun i =>
    decide (p i < m) &&
    ((List.range m).all fun j => decide (p i = p j → i = j)) &&
    ((List.range m).any fun j => p j == i)

theorem perm_spec {m : Nat} {p : Nat → Nat} (hp : perm m p) :
    Boundary.Permutes m p := by
  simp only [perm,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    List.any_eq_true,beq_iff_eq] at hp
  exact ⟨fun i hi => (hp i hi).1.1,fun i j hi hj => (hp i hi).1.2 j hj,fun i hi => (hp i hi).2⟩

def first (m : Nat) (p : Nat → Nat) (w : List Nat) (t : Nat) : Bool :=
  decide (0 < t) && perm m p && w.all (fun d => 0 < d) && run t w m p &&
    (List.range' 1 (t-1)).all (fun e => !(run e w m p))

theorem lower {m t : Nat} {p : Nat → Nat} {w : List Nat}
    (ok : first m p w t) : t ≤ Delay.H m := by
  simp only [first,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range'_1,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨ht,hp⟩,hw⟩,hit⟩,early⟩ := ok
  obtain ⟨permutes,avoids,height,eq⟩ := Decompose.converse hw
  have iff (e : Nat) : Emb m p w.sum (power (blocks 1 w) e) ↔ run e w m p :=
    (FiniteTests.same (fun i _ => eq e i)).trans (run_spec e w m p hw).symm
  obtain ⟨z,hz,b,h⟩ := (Delay.H_spec m).1 w.sum p (blocks 1 w) (perm_spec hp)
    permutes avoids height ⟨t,ht,(iff t).mpr hit⟩
  by_cases sub : z < t
  · have he := early z ⟨hz,by omega⟩
    have yes := (iff z).mp h
    rw [he] at yes
    contradiction
  omega

end ScanCheck
end
section
namespace Certificates
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
theorem lower1 : 1 ≤ Delay.H 1 :=
  ScanCheck.lower (p:=fun i => ([0] : List Nat)[i]?.getD 0)
    (w:=[1]) (by decide +kernel)
theorem lower2 : 2 ≤ Delay.H 2 :=
  ScanCheck.lower (p:=fun i => ([0, 1] : List Nat)[i]?.getD 0)
    (w:=[2]) (by decide +kernel)
theorem lower3 : 3 ≤ Delay.H 3 :=
  ScanCheck.lower (p:=fun i => ([0, 1, 2] : List Nat)[i]?.getD 0)
    (w:=[3]) (by decide +kernel)
theorem lower4 : 4 ≤ Delay.H 4 :=
  ScanCheck.lower (p:=fun i => ([0, 1, 2, 3] : List Nat)[i]?.getD 0)
    (w:=[4]) (by decide +kernel)
theorem lower5 : 6 ≤ Delay.H 5 :=
  ScanCheck.lower (p:=fun i => ([0, 1, 2, 3, 4] : List Nat)[i]?.getD 0)
    (w:=[2, 3]) (by decide +kernel)
theorem lower6 : 7 ≤ Delay.H 6 :=
  ScanCheck.lower (p:=fun i => ([1, 0, 5, 2, 3, 4] : List Nat)[i]?.getD 0)
    (w:=[3, 4]) (by decide +kernel)
theorem lower7 : 12 ≤ Delay.H 7 :=
  ScanCheck.lower (p:=fun i => ([0, 1, 2, 3, 4, 5, 6] : List Nat)[i]?.getD 0)
    (w:=[3, 4]) (by decide +kernel)
theorem lower8 : 17 ≤ Delay.H 8 :=
  ScanCheck.lower (p:=fun i => ([1, 0, 4, 2, 3, 7, 5, 6] : List Nat)[i]?.getD 0)
    (w:=[2, 3, 5]) (by decide +kernel)
theorem lower9 : 23 ≤ Delay.H 9 :=
  ScanCheck.lower (p:=fun i => ([1, 0, 4, 2, 3, 8, 5, 6, 7] : List Nat)[i]?.getD 0)
    (w:=[2, 3, 5]) (by decide +kernel)
theorem lower10 : 35 ≤ Delay.H 10 :=
  ScanCheck.lower (p:=fun i => ([2, 0, 1, 5, 3, 4, 9, 6, 7, 8] : List Nat)[i]?.getD 0)
    (w:=[3, 11, 4]) (by decide +kernel)
theorem lower11 : 47 ≤ Delay.H 11 :=
  ScanCheck.lower (p:=fun i => ([2, 0, 1, 6, 3, 4, 5, 10, 7, 8, 9] : List Nat)[i]?.getD 0)
    (w:=[3, 4, 11]) (by decide +kernel)
theorem lower12 : 68 ≤ Delay.H 12 :=
  ScanCheck.lower (p:=fun i => ([2, 0, 1, 4, 5, 3, 7, 6, 8, 9, 10, 11] : List Nat)[i]?.getD 0)
    (w:=[3, 5, 8, 4]) (by decide +kernel)
theorem lower13 : 92 ≤ Delay.H 13 :=
  ScanCheck.lower (p:=fun i => ([2, 0, 1, 4, 3, 5, 6, 7, 8, 10, 11, 12, 9] : List Nat)[i]?.getD 0)
    (w:=[3, 8, 4, 5]) (by decide +kernel)
theorem lower14 : 119 ≤ Delay.H 14 :=
  ScanCheck.lower (p:=fun i => ([3, 0, 1, 2, 6, 4, 5, 11, 7, 8, 9, 10, 13, 12] : List Nat)[i]?.getD 0)
    (w:=[4, 3, 5, 59]) (by decide +kernel)
theorem lower15 : 179 ≤ Delay.H 15 :=
  ScanCheck.lower (p:=fun i => ([2, 0, 1, 6, 3, 4, 5, 11, 7, 8, 9, 10, 14, 12, 13] : List Nat)[i]?.getD 0)
    (w:=[3, 4, 5, 59]) (by decide +kernel)
end Certificates
end
