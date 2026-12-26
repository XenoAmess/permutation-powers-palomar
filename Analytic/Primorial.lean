module
public import PowerTests
@[expose] public section

/-! Jacobsthal runs for a primorial, and the translation of arbitrary
one-class covers to simultaneous zero classes. -/
namespace Primorial
open Transfer Classical

noncomputable def primes (x : Nat) : List Nat :=
  (List.range (x+1)).filter (fun p => decide (Prime p))

theorem mem {p x} : p ∈ primes x ↔ p ≤ x ∧ Prime p := by
  simp [primes,Nat.lt_succ_iff]

theorem unique (x : Nat) : (primes x).Nodup :=
  List.nodup_range.sublist (List.filter_sublist)

noncomputable def P (x : Nat) := (primes x).prod

private theorem divides {ds : List Nat} {p : Nat} (h : p ∈ ds) : p ∣ ds.prod := by
  induction ds with
  | nil => simp at h
  | cons d ds ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl | a
    · exact Nat.dvd_mul_right _ _
    exact Nat.dvd_mul_left_of_dvd (ih a) _

private theorem pos {ds : List Nat} (hp : ∀ p ∈ ds, Prime p) : 0 < ds.prod := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at hp
    exact Nat.mul_pos (Nat.lt_trans (by decide) hp.1.1) (ih hp.2)

private theorem prod_clear {ds : List Nat} (hp : ∀ p ∈ ds, Prime p) (k : Nat) :
    Nat.Coprime k ds.prod ↔ Clear ds k := by
  induction ds with
  | nil => simp [Clear]
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at hp
    rw [List.prod_cons,Nat.coprime_mul_iff_right,ih hp.2]
    have u : Nat.Coprime k d ↔ ¬ d ∣ k :=
      ⟨fun h a => (Nat.ne_of_gt hp.1.1) (h.symm.eq_one_of_dvd a),hp.1.2 k⟩
    simp only [u,Clear,List.forall_mem_cons]

theorem coprime (x k : Nat) : Nat.Coprime k (P x) ↔ Clear (primes x) k :=
  prod_clear (fun _ h => (mem.mp h).2) k

private theorem solve {p c : Nat} (pos : 0 < p) (cp : p.Coprime c) (a r : Nat) :
    ∃ b, 0 < b ∧ (a+c*b)%p = r%p := by
  let f := fun i => if i = 0 then r%p else (a+c*i)%p
  have bound (i) (_ : i ≤ p) : f i < p := by unfold f;split <;> exact Nat.mod_lt _ pos
  obtain ⟨i,b,lt,le,eq⟩ := Increasing.pigeon p f bound
  have bp : 0 < b := by omega
  refine ⟨b,bp,?_⟩
  simp [f,show b ≠ 0 by omega] at eq
  split at eq
  · exact eq.symm
  · have h := (Sieve.pullback (A:=a) (g:=1) (i:=i) (j:=b) (by decide) cp).mp (by simpa using eq)
    rw [Nat.mod_eq_of_lt (by omega : i < p)] at h
    by_cases be : b = p
    · rw [be,Nat.mod_self] at h;omega
    rw [Nat.mod_eq_of_lt (by omega : b < p)] at h
    omega

theorem crt {ds : List Nat} (hp : ∀ p ∈ ds, Prime p) (nd : ds.Nodup) (r : Nat → Nat) :
    ∃ b, 0 < b ∧ ∀ p ∈ ds, b%p = r p%p := by
  induction ds with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons p ds ih =>
    simp only [List.forall_mem_cons] at hp
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨a,ha,eq⟩ := ih hp.2 nd
    have co : p.Coprime ds.prod := by
      apply (prod_clear hp.2 p).mpr
      intro q mq dv
      have pn : ¬ p ∣ q := fun rev => ne (Nat.dvd_antisymm rev dv ▸ mq)
      exact (Nat.ne_of_gt (hp.2 q mq).1) ((hp.1.2 q pn).eq_one_of_dvd dv)
    obtain ⟨k,_,sol⟩ := solve (Nat.lt_trans (by decide) hp.1.1) co a (r p)
    refine ⟨a+ds.prod*k,by omega,?_⟩
    intro q mq
    rcases List.mem_cons.mp mq with rfl|h
    · exact sol
    have dv := Nat.dvd_mul_right_of_dvd (divides h) k
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,Nat.add_zero,Nat.mod_mod,eq q h]

def Gap (x y : Nat) : Prop :=
  ∃ b, 0 < b ∧ ∀ j, j < y → ¬ Nat.Coprime (b+j) (P x)

def Cover (x y : Nat) : Prop :=
  ∃ r : Nat → Nat, ∀ j, j < y → ∃ p, p ≤ x ∧ Prime p ∧ p ∣ r p + j

theorem translate (x y : Nat) : Cover x y ↔ Gap x y := by
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨b,bp,eq⟩ := crt (ds:=primes x) (fun _ h => (mem.mp h).2) (unique x) r
    refine ⟨b,bp,?_⟩
    intro j hj co
    obtain ⟨p,l,h,d⟩ := hr j hj
    have m := mem.mpr ⟨l,h⟩
    apply (coprime x _).mp co p m
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,eq _ m,← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd d
  · rintro ⟨b,_,bad⟩
    refine ⟨fun _ => b,?_⟩
    intro j hj
    apply Classical.byContradiction
    intro hn
    apply bad j hj
    apply (coprime x _).mpr
    exact fun p h d => hn ⟨p,(mem.mp h).1,(mem.mp h).2,d⟩

def Window (x t : Nat) := ∀ b, 0 < b → ∃ j, j < t ∧ (b+j).Coprime (P x)

theorem least (x : Nat) :
    ∃ t, Window x t ∧ ∀ u, Window x u → t ≤ u := by
  have h : Window x (2^(primes x).length) := by
    intro b pos
    obtain ⟨j,l,c⟩ := Descents.finite _ (primes x) (Nat.le_refl _)
      (fun _ h => (mem.mp h).2) b pos
    exact ⟨j,l,(coprime _ _).mpr c⟩
  suffices ∀ k, Window x k → ∃ t, Window x t ∧ ∀ u, Window x u → t ≤ u from this _ h
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases h : ∃ j, j < k ∧ Window x j
    · obtain ⟨j,jl,w⟩ := h
      exact ih j jl w
    exact ⟨k,hk,fun u hu => Nat.le_of_not_lt fun lt => h ⟨u,lt,hu⟩⟩

noncomputable def J (x : Nat) := Classical.choose (least x)
noncomputable def Y (x : Nat) := J x - 1

theorem longest (x : Nat) :
    (∃ b, 0 < b ∧ Run (primes x) b (Y x)) ∧ J x = Y x + 1 ∧
    ∀ y, Gap x y ↔ y ≤ Y x := by
  obtain ⟨win,minimal⟩ : Window x (J x) ∧ ∀ u, Window x u → J x ≤ u :=
    Classical.choose_spec (least x)
  obtain ⟨j,l,_⟩ := win 1 (by decide)
  have eq : J x = Y x + 1 := by unfold Y;omega
  have ex : Gap x (Y x) := by
    apply Classical.byContradiction
    intro bad
    have w : Window x (Y x) := by
      intro b bp
      apply Classical.byContradiction
      intro fail
      exact bad ⟨b,bp,fun i hi h => fail ⟨i,hi,h⟩⟩
    have := minimal _ w
    omega
  obtain ⟨b,bp,no⟩ := ex
  refine ⟨⟨b,bp,?_,fun i hi c => no i hi ((coprime x _).mpr c)⟩,eq,?_⟩
  · obtain ⟨i,hi,c⟩ := win b bp
    have e : i = Y x := by
      have : ¬ i < Y x := fun h => no i h c
      omega
    exact (coprime x _).mp (e ▸ c)
  · intro y
    constructor
    · rintro ⟨a,ap,bad⟩
      obtain ⟨i,hi,c⟩ := win a ap
      have : ¬ i < y := fun h => bad i h c
      omega
    · exact fun hy => ⟨b,bp,fun i hi => no i (Nat.lt_of_lt_of_le hi hy)⟩

theorem gain {n x : Nat} (hn : 0 < n) (room : P x*n^(primes x).length ≤ Landau.g n) :
    Landau.g n * Y x < Delay.H (n+2*(primes x).length) := by
  obtain ⟨b,_,run⟩ := (longest x).1
  have h : ∀ p ∈ primes x, Prime p := fun _ m => (mem.mp m).2
  exact prime_window hn h (pos h) (fun _ m => divides m) room run

private theorem factor {q : Nat} (hq : 1 < q) : ∃ p, Prime p ∧ p ∣ q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases sub : ∃ d, 1 < d ∧ d < q ∧ d ∣ q
    · obtain ⟨d,hd,lt,dq⟩ := sub
      obtain ⟨p,hp,pd⟩ := ih d lt hd
      exact ⟨p,hp,Nat.dvd_trans pd dq⟩
    refine ⟨q,⟨hq,?_⟩,Nat.dvd_refl _⟩
    intro d nd
    have pos := Nat.gcd_pos_of_pos_right d (show 0 < q by omega)
    have dv := Nat.gcd_dvd_right d q
    have le := Nat.le_of_dvd (show 0 < q by omega) dv
    have ne : d.gcd q ≠ q := by
      intro h
      exact nd (h ▸ Nat.gcd_dvd_left d q : q ∣ d)
    have : ¬ 1 < d.gcd q := fun gt => sub ⟨_,gt,by omega,dv⟩
    unfold Nat.Coprime
    omega

theorem baseline (x : Nat) : x-1 ≤ Y x := by
  apply ((longest x).2.2 _).mp
  apply (translate _ _).mp
  refine ⟨fun _ => 2,?_⟩
  intro j hj
  obtain ⟨p,h,d⟩ := factor (show 1 < 2+j by omega)
  have := Nat.le_of_dvd (show 0 < 2+j by omega) d
  exact ⟨p,by omega,h,d⟩

end Primorial
