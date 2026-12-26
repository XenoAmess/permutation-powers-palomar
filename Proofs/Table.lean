module
public import Proofs.Rows
@[expose] public section
section
namespace Exclude
open Model

/-- Integer masks use bit z for exponent z. The low interval contains the
  possible shift within a single block, before repeating it periodically. -/
def band (a n : Nat) := (2^n - 1) <<< a

def base (k d b : Nat) :=
  if b = 0 then (2^(d-k+1)-1) ||| band k (d-k)
  else band b (d-k+1)

def repeatMask : Nat → Nat × Nat → Nat
  | 0, p => p.2
  | n+1, p => repeatMask n (p.1+p.1, p.2 ||| (p.2 <<< p.1))

def mask (k d b : Nat) := repeatMask 8 (d,base k d b)

def options (k z : Nat) : List Nat :=
  ((List.range' k z).flatMap fun d => (List.range k).map fun b => mask k d b).filter
    (fun h => !(h.testBit z))

def cache : Nat → Nat → List Nat
  | 0, z => options 0 z
  | k+1, 0 => options (k+1) 0
  | k+1, z+1 => options (k+1) (z+1)

theorem cache_eq (k z : Nat) : cache k z = options k z := by
  cases k <;> cases z <;> rfl

def largest (xs : List Nat) : Nat := xs.foldr max 0

def pivot (xs : List Nat) (v : Nat) : Nat :=
  let s := v - v % (2^(max 1 (largest xs-1)))
  (s ^^^ (s-1)).log2

def test (B : Nat) : Nat → List Nat → Nat → Bool
  | 0, _, v => decide (v < 2^(B+1) ∨ 1 < v % 2^(B+1))
  | n+1, xs, v =>
    if v < 2^(B+1) then true else
    let z := pivot xs v
    decide (0 < z ∧ z ≤ B ∧ largest xs ≤ z+1) && v.testBit z &&
      xs.eraseDups.all (fun k => (cache k z).all
        fun h => test B n (xs.erase k) (v &&& h))

def exclude (B : Nat) (xs : List Nat) :=
  test B xs.length xs (2^(xs.prod+1)-1)

def check (m B : Nat) :=
  (Profiles.parts m m 1).all fun xs =>
    if xs.prod ≤ B then true else decide (xs.prod ≤ 255) && exclude B xs


theorem band_spec (a n i : Nat) :
    (band a n).testBit i ↔ a ≤ i ∧ i < a+n := by
  simp only [band,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem base_spec {k d b : Nat} (hk : k ≤ d) (hb : b < k) (i : Nat) :
    (base k d b).testBit i ↔ i < d ∧ Masks.ok (k,d,b) i := by
  by_cases h : b = 0
  · simp only [base,h,ite_true,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
      Bool.or_eq_true,decide_eq_true_eq,band_spec,Masks.ok]
    by_cases g : i < d
    · rw [Nat.mod_eq_of_lt g];omega
    omega
  · simp only [base,ite_eq_right h,band_spec,Masks.ok]
    by_cases g : i < d
    · rw [Nat.mod_eq_of_lt g];omega
    omega

private theorem repeat_ok {k d b l u : Nat} (div : d ∣ l)
    (h : ∀ i, u.testBit i ↔ i < l ∧ Masks.ok (k,d,b) i) (n i : Nat) :
    (repeatMask n (l,u)).testBit i ↔ i < 2^n*l ∧ Masks.ok (k,d,b) i := by
  induction n generalizing l u with
  | zero => simpa only [repeatMask,Nat.pow_zero,Nat.one_mul] using h i
  | succ n ih =>
    have h2 (j) : (u ||| u <<< l).testBit j ↔ j < l+l ∧ Masks.ok (k,d,b) j := by
      simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
        decide_eq_true_eq,h]
      by_cases hj : j < l
      · simp [hj,show ¬ j ≥ l by omega,show j < l+l by omega]
      have e : (j-l)%d = j%d := by
        calc
          _ = ((j-l)+l)%d := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd div,Nat.add_zero,Nat.mod_mod]
          _ = _ := by rw [Nat.sub_add_cancel (by omega)]
      have t : Masks.ok (k,d,b) (j-l) ↔ Masks.ok (k,d,b) j := by simp only [Masks.ok,e]
      rw [t]
      simp only [hj,false_and,false_or,show j ≥ l by omega,true_and]
      exact and_congr_left' (by omega)
    rw [repeatMask,ih (Nat.dvd_add div div) h2,Nat.pow_succ,Nat.mul_assoc,Nat.two_mul]

theorem mask_spec {k d b i : Nat} (hk : k ≤ d) (hb : b < k) (hi : i ≤ 255) :
    (mask k d b).testBit i ↔ Masks.ok (k,d,b) i := by
  rw [mask,repeat_ok (Nat.dvd_refl d) (base_spec hk hb)]
  exact and_iff_right (by rw [show (2:Nat)^8 = 256 by decide];omega)

theorem branches {k d b z : Nat} (hk : k ≤ d) (hb : b < k) (hz : z ≤ 255)
    (large : k ≤ z+1) (bad : ¬ Masks.ok (k,d,b) z) : mask k d b ∈ options k z := by
  have bound : d < k+z := by
    by_cases h : d < k+z
    · exact h
    apply False.elim
    apply bad
    simp only [Masks.ok,Nat.mod_eq_of_lt (show z < d by omega)]
    split <;> omega
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨d,List.mem_range'_1.mpr ⟨hk,bound⟩,
    List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩⟩,
    by simp only [Bool.not_eq_true'];exact Bool.eq_false_iff.mpr (fun h => bad ((mask_spec hk hb hz).mp h))⟩

theorem largest_bound {xs : List Nat} {k : Nat} (h : k ∈ xs) : k ≤ largest xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [show largest (a::xs) = max a (largest xs) from rfl]
    rcases List.mem_cons.mp h with rfl|hx
    · omega
    · have := ih hx; omega

/-- At a node, v contains t as well as all surviving earlier exponents.
A passing check rules out every assignment covering the required bits. -/
theorem sound {B t fuel v : Nat} {xs : List Nat} {need : Nat → Prop}
    (bt : B < t) (lim : t ≤ 255) (bit : v.testBit t)
    (req : ∀ z, 0 < z → z ≤ B → v.testBit z → need z)
    (size : xs.length ≤ fuel) (cert : test B fuel xs v) : ¬ Masks.cover t xs need := by
  induction fuel generalizing xs v need with
  | zero =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp only [test,decide_eq_true_eq] at cert
    rcases cert with lt|gt
    · have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show B+1 ≤ t by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt h2)] at bit
      contradiction
    let z := (v % 2^(B+1)).log2
    have nz : v % 2^(B+1) ≠ 0 := by omega
    have hz : 0 < z := by
      by_cases lt : z < 1
      · have := (Nat.log2_lt nz).mp lt
        simp at this
        omega
      omega
    have ok : (v % 2^(B+1)).testBit z := Nat.testBit_log2 nz
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at ok
    rintro ⟨ys,h,_,c⟩
    have nil : ys = [] := List.map_eq_nil_iff.mp h.eq_nil
    obtain ⟨u,hu,_⟩ := c z (req z hz (by omega) ok.2)
    simp [nil] at hu
  | succ n ih =>
    have hi : ¬ v < 2^(B+1) := by
      intro h
      have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show B+1 ≤ t by omega)
      have no := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h h2)
      rw [no] at bit
      contradiction
    simp only [test,ite_eq_right hi,Bool.and_eq_true,decide_eq_true_eq,
      List.all_eq_true,List.mem_eraseDups,cache_eq] at cert
    let z := pivot xs v
    obtain ⟨⟨⟨pos,small,lg⟩,here⟩,pass⟩ := cert
    intro c
    obtain ⟨⟨k,d,b⟩,mem,mx,bad,rest⟩ := (Masks.branch (req z pos small here)).mp c
    obtain ⟨_,hk,_,hb,good⟩ := mx.1
    have hlarge : k ≤ z+1 := Nat.le_trans (largest_bound mem) lg
    have hm := branches hk hb (show z ≤ 255 by omega) hlarge bad
    apply ih (xs:=xs.erase k) (v:=v &&& mask k d b) _ _ _ (pass k mem _ hm) rest
    · rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨bit,(mask_spec hk hb lim).mpr good⟩
    · intro j hj low hv
      rw [Nat.testBit_and,Bool.and_eq_true] at hv
      exact ⟨req j hj low hv.1,(mask_spec hk hb (by omega)).mp hv.2⟩
    · rw [List.length_erase_of_mem mem]; omega

theorem profile {m B t : Nat} {w : List Nat} {p : Nat → Nat}
    (ht : 0 < t) (hit : Emb m p w.sum (blocks t w))
    (early : ∀ z, 0 < z → z < t → ¬ Emb m p w.sum (blocks z w)) (cert : check m B) :
    t ≤ B := by
  obtain ⟨sizes,s,hp,positive,cover⟩ := Masks.upper ht hit early
  obtain ⟨l,mem,perm⟩ := Profiles.canonical positive
  rw [s] at mem
  have tp : t ≤ l.prod := by rw [perm.prod_nat]; exact hp
  by_cases h : t ≤ B
  · exact h
  have cert' := List.all_eq_true.mp cert l mem
  simp only [ite_eq_right (show ¬ l.prod ≤ B by omega),Bool.and_eq_true,decide_eq_true_eq,
    exclude] at cert'
  have lim := cert'.1
  have bit : (2^(l.prod+1)-1 : Nat).testBit t := by
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq];omega
  have c : Masks.cover t l (fun z => 0 < z ∧ z < t) := by
    obtain ⟨ys,p1,all,r⟩ := cover
    exact ⟨ys,p1.trans perm.symm,all,r⟩
  exact False.elim (sound (by omega : B < t) (by omega) bit
    (fun z pos le _ => ⟨pos,by omega⟩) (Nat.le_refl _) cert'.2 c)

theorem upper {m B : Nat} (cert : check m B) : Delay.H m ≤ B := by
  apply (Delay.H_spec m).2
  intro n q p _ hp h3 h2 hit
  obtain ⟨w,rfl,_,eq⟩ := Decompose.representation hp h3 h2
  obtain ⟨u,hu,h⟩ := hit
  have conv (e) := FiniteTests.same (m:=m) (p:=q) (fun i hi => eq e i hi)
  suffices ∀ t, 0 < t → Emb m q w.sum (blocks t w) →
      ∃ e, 0 < e ∧ e ≤ B ∧ Emb m q w.sum (power p e) from
    this u hu ((conv _).mp h)
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht he
    by_cases h' : ∃ z, 0 < z ∧ z < t ∧ Emb m q w.sum (blocks z w)
    · obtain ⟨z,pz,lt,hit⟩ := h'
      exact ih z lt pz hit
    exact ⟨t,ht,profile ht he (fun z a b c => h' ⟨z,a,b,c⟩) cert,(conv t).mpr he⟩

def profiles (m B : Nat) := (Profiles.parts m m 1).filter (fun l => B < l.prod)

theorem assemble {m B : Nat} {ls : List (List Nat)} (eq : profiles m B = ls)
    (h : ∀ l ∈ ls, l.prod ≤ 255 ∧ exclude B l) : check m B := by
  unfold check
  apply List.all_eq_true.mpr
  intro l hl
  split
  · rfl
  next hlt =>
    have mem : l ∈ ls := eq ▸ (List.mem_filter.mpr
      ⟨hl,decide_eq_true (show B < l.prod by omega)⟩ : l ∈ profiles m B)
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true (h l mem).1,(h l mem).2⟩

end Exclude
end
section
namespace TableOne
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000


theorem row1 : Landau.g 1 = 1 ∧ Delay.H 1 = 1 ∧ FiniteTests.P 1 = 1 := by
  refine ⟨Rows.bounds1.1,Nat.le_antisymm ?_ Certificates.lower1,Rows.bounds1.2⟩
  exact Nat.le_trans (Delay.upper 1) (Nat.le_of_eq Rows.bounds1.2)


theorem row2 : Landau.g 2 = 2 ∧ Delay.H 2 = 2 ∧ FiniteTests.P 2 = 2 := by
  refine ⟨Rows.bounds2.1,Nat.le_antisymm ?_ Certificates.lower2,Rows.bounds2.2⟩
  exact Nat.le_trans (Delay.upper 2) (Nat.le_of_eq Rows.bounds2.2)


theorem row3 : Landau.g 3 = 3 ∧ Delay.H 3 = 3 ∧ FiniteTests.P 3 = 3 := by
  refine ⟨Rows.bounds3.1,Nat.le_antisymm ?_ Certificates.lower3,Rows.bounds3.2⟩
  exact Nat.le_trans (Delay.upper 3) (Nat.le_of_eq Rows.bounds3.2)


theorem row4 : Landau.g 4 = 4 ∧ Delay.H 4 = 4 ∧ FiniteTests.P 4 = 4 := by
  refine ⟨Rows.bounds4.1,Nat.le_antisymm ?_ Certificates.lower4,Rows.bounds4.2⟩
  exact Nat.le_trans (Delay.upper 4) (Nat.le_of_eq Rows.bounds4.2)


theorem row5 : Landau.g 5 = 6 ∧ Delay.H 5 = 6 ∧ FiniteTests.P 5 = 6 := by
  refine ⟨Rows.bounds5.1,Nat.le_antisymm ?_ Certificates.lower5,Rows.bounds5.2⟩
  exact Nat.le_trans (Delay.upper 5) (Nat.le_of_eq Rows.bounds5.2)

private theorem checked6_0 : Exclude.exclude 7 [2, 2, 2] := by decide +kernel
private theorem checked6_1 : Exclude.exclude 7 [2, 4] := by decide +kernel
private theorem checked6_2 : Exclude.exclude 7 [3, 3] := by decide +kernel

theorem row6 : Landau.g 6 = 6 ∧ Delay.H 6 = 7 ∧ FiniteTests.P 6 = 9 := by
  refine ⟨Rows.bounds6.1,Nat.le_antisymm ?_ Certificates.lower6,Rows.bounds6.2⟩
  apply Exclude.upper
  apply Exclude.assemble (ls:=[[2, 2, 2], [2, 4], [3, 3]]) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked6_0⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked6_1⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked6_2⟩,?_⟩
  simp


theorem row7 : Landau.g 7 = 12 ∧ Delay.H 7 = 12 ∧ FiniteTests.P 7 = 12 := by
  refine ⟨Rows.bounds7.1,Nat.le_antisymm ?_ Certificates.lower7,Rows.bounds7.2⟩
  exact Nat.le_trans (Delay.upper 7) (Nat.le_of_eq Rows.bounds7.2)

private theorem checked8_0 : Exclude.exclude 17 [2, 3, 3] := by decide +kernel

theorem row8 : Landau.g 8 = 15 ∧ Delay.H 8 = 17 ∧ FiniteTests.P 8 = 18 := by
  refine ⟨Rows.bounds8.1,Nat.le_antisymm ?_ Certificates.lower8,Rows.bounds8.2⟩
  apply Exclude.upper
  apply Exclude.assemble (ls:=[[2, 3, 3]]) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked8_0⟩,?_⟩
  simp

private theorem checked9_0 : Exclude.exclude 23 [2, 2, 2, 3] := by decide +kernel
private theorem checked9_1 : Exclude.exclude 23 [2, 3, 4] := by decide +kernel
private theorem checked9_2 : Exclude.exclude 23 [3, 3, 3] := by decide +kernel

theorem row9 : Landau.g 9 = 20 ∧ Delay.H 9 = 23 ∧ FiniteTests.P 9 = 27 := by
  refine ⟨Rows.bounds9.1,Nat.le_antisymm ?_ Certificates.lower9,Rows.bounds9.2⟩
  apply Exclude.upper
  apply Exclude.assemble (ls:=[[2, 2, 2, 3], [2, 3, 4], [3, 3, 3]]) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked9_0⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked9_1⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked9_2⟩,?_⟩
  simp

private theorem checked10_0 : Exclude.exclude 35 [2, 2, 3, 3] := by decide +kernel
private theorem checked10_1 : Exclude.exclude 35 [3, 3, 4] := by decide +kernel

theorem row10 : Landau.g 10 = 30 ∧ Delay.H 10 = 35 ∧ FiniteTests.P 10 = 36 := by
  refine ⟨Rows.bounds10.1,Nat.le_antisymm ?_ Certificates.lower10,Rows.bounds10.2⟩
  apply Exclude.upper
  apply Exclude.assemble (ls:=[[2, 2, 3, 3], [3, 3, 4]]) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked10_0⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked10_1⟩,?_⟩
  simp

private theorem checked11_0 : Exclude.exclude 47 [2, 2, 2, 2, 3] := by decide +kernel
private theorem checked11_1 : Exclude.exclude 47 [2, 2, 3, 4] := by decide +kernel
private theorem checked11_2 : Exclude.exclude 47 [2, 3, 3, 3] := by decide +kernel
private theorem checked11_3 : Exclude.exclude 47 [3, 4, 4] := by decide +kernel

theorem row11 : Landau.g 11 = 30 ∧ Delay.H 11 = 47 ∧ FiniteTests.P 11 = 54 := by
  refine ⟨Rows.bounds11.1,Nat.le_antisymm ?_ Certificates.lower11,Rows.bounds11.2⟩
  apply Exclude.upper
  apply Exclude.assemble (ls:=[[2, 2, 2, 2, 3], [2, 2, 3, 4], [2, 3, 3, 3], [3, 4, 4]]) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked11_0⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked11_1⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked11_2⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked11_3⟩,?_⟩
  simp

private theorem checked12_0 : Exclude.exclude 68 [2, 2, 2, 3, 3] := by decide +kernel
private theorem checked12_1 : Exclude.exclude 68 [2, 3, 3, 4] := by decide +kernel
private theorem checked12_2 : Exclude.exclude 68 [3, 3, 3, 3] := by decide +kernel

theorem row12 : Landau.g 12 = 60 ∧ Delay.H 12 = 68 ∧ FiniteTests.P 12 = 81 := by
  refine ⟨Rows.bounds12.1,Nat.le_antisymm ?_ Certificates.lower12,Rows.bounds12.2⟩
  apply Exclude.upper
  apply Exclude.assemble (ls:=[[2, 2, 2, 3, 3], [2, 3, 3, 4], [3, 3, 3, 3]]) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked12_0⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked12_1⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked12_2⟩,?_⟩
  simp

private theorem checked13_0 : Exclude.exclude 92 [2, 2, 2, 2, 2, 3] := by decide +kernel
private theorem checked13_1 : Exclude.exclude 92 [2, 2, 2, 3, 4] := by decide +kernel
private theorem checked13_2 : Exclude.exclude 92 [2, 2, 3, 3, 3] := by decide +kernel
private theorem checked13_3 : Exclude.exclude 92 [2, 3, 4, 4] := by decide +kernel
private theorem checked13_4 : Exclude.exclude 92 [3, 3, 3, 4] := by decide +kernel

theorem row13 : Landau.g 13 = 60 ∧ Delay.H 13 = 92 ∧ FiniteTests.P 13 = 108 := by
  refine ⟨Rows.bounds13.1,Nat.le_antisymm ?_ Certificates.lower13,Rows.bounds13.2⟩
  apply Exclude.upper
  apply Exclude.assemble (ls:=[[2, 2, 2, 2, 2, 3], [2, 2, 2, 3, 4], [2, 2, 3, 3, 3], [2, 3, 4, 4], [3, 3, 3, 4]]) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked13_0⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked13_1⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked13_2⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked13_3⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked13_4⟩,?_⟩
  simp

private theorem checked14_0 : Exclude.exclude 119 [2, 2, 2, 2, 2, 2, 2] := by decide +kernel
private theorem checked14_1 : Exclude.exclude 119 [2, 2, 2, 2, 2, 4] := by decide +kernel
private theorem checked14_2 : Exclude.exclude 119 [2, 2, 2, 2, 3, 3] := by decide +kernel
private theorem checked14_3 : Exclude.exclude 119 [2, 2, 2, 3, 5] := by decide +kernel
private theorem checked14_4 : Exclude.exclude 119 [2, 2, 2, 4, 4] := by decide +kernel
private theorem checked14_5 : Exclude.exclude 119 [2, 2, 3, 3, 4] := by decide +kernel
private theorem checked14_6 : Exclude.exclude 119 [2, 3, 3, 3, 3] := by decide +kernel
private theorem checked14_7 : Exclude.exclude 119 [2, 3, 4, 5] := by decide +kernel
private theorem checked14_8 : Exclude.exclude 119 [2, 4, 4, 4] := by decide +kernel
private theorem checked14_9 : Exclude.exclude 119 [3, 3, 3, 5] := by decide +kernel
private theorem checked14_10 : Exclude.exclude 119 [3, 3, 4, 4] := by decide +kernel

theorem row14 : Landau.g 14 = 84 ∧ Delay.H 14 = 119 ∧ FiniteTests.P 14 = 162 := by
  refine ⟨Rows.bounds14.1,Nat.le_antisymm ?_ Certificates.lower14,Rows.bounds14.2⟩
  apply Exclude.upper
  apply Exclude.assemble (ls:=[[2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 4], [2, 2, 2, 2, 3, 3], [2, 2, 2, 3, 5], [2, 2, 2, 4, 4], [2, 2, 3, 3, 4], [2, 3, 3, 3, 3], [2, 3, 4, 5], [2, 4, 4, 4], [3, 3, 3, 5], [3, 3, 4, 4]]) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked14_0⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked14_1⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked14_2⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked14_3⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked14_4⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked14_5⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked14_6⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked14_7⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked14_8⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked14_9⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked14_10⟩,?_⟩
  simp

private theorem checked15_0 : Exclude.exclude 179 [2, 2, 2, 2, 2, 2, 3] := by decide +kernel
private theorem checked15_1 : Exclude.exclude 179 [2, 2, 2, 2, 3, 4] := by decide +kernel
private theorem checked15_2 : Exclude.exclude 179 [2, 2, 2, 3, 3, 3] := by decide +kernel
private theorem checked15_3 : Exclude.exclude 179 [2, 2, 3, 3, 5] := by decide +kernel
private theorem checked15_4 : Exclude.exclude 179 [2, 2, 3, 4, 4] := by decide +kernel
private theorem checked15_5 : Exclude.exclude 179 [2, 3, 3, 3, 4] := by decide +kernel
private theorem checked15_6 : Exclude.exclude 179 [3, 3, 3, 3, 3] := by decide +kernel
private theorem checked15_7 : Exclude.exclude 179 [3, 3, 4, 5] := by decide +kernel
private theorem checked15_8 : Exclude.exclude 179 [3, 4, 4, 4] := by decide +kernel

theorem row15 : Landau.g 15 = 105 ∧ Delay.H 15 = 179 ∧ FiniteTests.P 15 = 243 := by
  refine ⟨Rows.bounds15.1,Nat.le_antisymm ?_ Certificates.lower15,Rows.bounds15.2⟩
  apply Exclude.upper
  apply Exclude.assemble (ls:=[[2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 3, 4], [2, 2, 2, 3, 3, 3], [2, 2, 3, 3, 5], [2, 2, 3, 4, 4], [2, 3, 3, 3, 4], [3, 3, 3, 3, 3], [3, 3, 4, 5], [3, 4, 4, 4]]) (by decide +kernel)
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked15_0⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked15_1⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked15_2⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked15_3⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked15_4⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked15_5⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked15_6⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked15_7⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨by decide,checked15_8⟩,?_⟩
  simp

theorem candidates :
    (∀ e : Nat, 0 < e → e ≤ 179 →
      (2 ≤ e%3 ∧ 3 ≤ e%4 ∧ 4 ≤ e%5 ↔ e = 59 ∨ e = 119 ∨ e = 179)) ∧
    59%59 = 0 ∧ 119%59 = 1 ∧ 179%59 = 2 := by
  refine ⟨?_,by decide⟩
  have v : ∀ e : Fin 180, 0 < e.val →
      (2 ≤ e.val%3 ∧ 3 ≤ e.val%4 ∧ 4 ≤ e.val%5 ↔
       e.val = 59 ∨ e.val = 119 ∨ e.val = 179) := by decide +kernel
  exact fun e pos le => v ⟨e,by omega⟩ pos

end TableOne
end
