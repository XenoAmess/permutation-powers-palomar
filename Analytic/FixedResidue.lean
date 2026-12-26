module
public import PrimeBudget
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
noncomputable section
namespace FixedResidue
open PrimeBudget Finset

def q (B d : ℕ) := d / d.gcd B

def G (B p : ℕ) := p^(B.factorization p)

theorem positive {d : ℕ} (B : ℕ) (hd : 0 < d) : 0 < q B d :=
  Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d B)) (Nat.gcd_pos_of_pos_left B hd)

theorem active {p B d n : ℕ} (hp : p.Prime) (hb : 0 < B) (hd : 0 < d)
    (hn : 0 < n) (h : p^n ∣ q B d) : G B p * p^n ∣ d := by
  have v := (hp.pow_dvd_iff_le_factorization (positive B hd).ne').mp h
  rw [q,Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hd.ne' hb.ne',Finsupp.tsub_apply,Finsupp.inf_apply] at v
  rw [G,← pow_add,hp.pow_dvd_iff_le_factorization hd.ne']
  omega

theorem decompose {p B : ℕ} (hp : p.Prime) (hb : 0 < B) :
    ∃ c, B = G B p * c ∧ p.Coprime c := by
  have dv : G B p ∣ B := (hp.pow_dvd_iff_le_factorization hb.ne').mpr le_rfl
  obtain ⟨c,eq⟩ := dv
  refine ⟨c,eq,hp.coprime_iff_not_dvd.mpr ?_⟩
  intro h
  have hi : p^(B.factorization p + 1) ∣ B := by
    rw [pow_succ]
    exact dvd_trans (Nat.mul_dvd_mul_left (G B p) h) (dvd_of_eq eq.symm)
  have := (hp.pow_dvd_iff_le_factorization hb.ne').mp hi
  omega


theorem common {p B d D n A i j x : ℕ} (hp : p.Prime) (hb : 0 < B) (hd : 0 < d) (hD : 0 < D)
    (hn : 0 < n) (h : p^n ∣ q B d) (H : p^n ∣ q B D)
    (hi : A+B*i ≡ x [MOD d]) (hj : A+B*j ≡ x [MOD D]) : i ≡ j [MOD p^n] := by
  have u := ((Nat.ModEq.of_dvd (active hp hb hd hn h) hi).trans
    (Nat.ModEq.of_dvd (active hp hb hD hn H) hj).symm).add_left_cancel' A
  obtain ⟨c,eq,co⟩ := decompose hp hb
  have v : G B p * (c*i) ≡ G B p * (c*j) [MOD G B p * p^n] := by
    rw [← mul_assoc,← mul_assoc,← eq];exact u
  have pos : 0 < G B p := Nat.pow_pos hp.pos
  exact Nat.ModEq.cancel_left_of_coprime (co.pow_left _)
    (Nat.ModEq.mul_left_cancel' pos.ne' v)

def Clean (m A B p t : ℕ) : Prop :=
  ∀ i, i ≡ t [MOD p^(level m p+1)] →
    ∀ d, 0 < d → p^(level m p+1) ∣ q B d →
      ∀ x, x < 2*m → ¬ A+B*i ≡ x [MOD d]

theorem lift {m B p : ℕ} (hp : p.Prime) (hm : 0 < m) (hb : 0 < B) (A j : ℕ) :
    ∃ t, t ≡ j [MOD p^level m p] ∧ Clean m A B p t := by
  by_cases safe : Clean m A B p j
  · exact ⟨j,Nat.ModEq.refl _,safe⟩
  let u := p^level m p
  have big : 2*m < u := (power hp hm).1
  have pos : 0 < u := by omega
  have pv : u ∣ p^(level m p+1) := by rw [pow_succ];exact dvd_mul_right _ _
  have sh : j+u ≡ j [MOD u] := by simp [Nat.ModEq]
  refine ⟨j+u,sh,?_⟩
  intro i ei d hd dv x hx hi
  unfold Clean at safe
  push Not at safe
  obtain ⟨k,ek,D,hD,Dv,y,hy,hk⟩ := safe
  have co : i ≡ k [MOD u] := ((ei.of_dvd pv).trans sh).trans (ek.of_dvd pv).symm
  have ae := (co.mul_left B).add_left A
  have eq : x ≡ y [MOD u] := by
    have ud : u ∣ d := dvd_trans (dvd_trans pv dv) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d B))
    have uD : u ∣ D := dvd_trans (dvd_trans pv Dv) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left D B))
    exact ((hi.of_dvd ud).symm.trans ae).trans (hk.of_dvd uD)
  have same : x = y := by
    change x%u = y%u at eq
    rwa [Nat.mod_eq_of_lt (by omega : x < u),Nat.mod_eq_of_lt (by omega : y < u)] at eq
  subst y
  have fail := (ei.symm.trans (common hp hb hd hD (Nat.succ_pos _) dv Dv hi hk)).trans ek
  have z : u ≡ 0 [MOD p^(level m p+1)] :=
    Nat.ModEq.add_left_cancel' j (by simpa using fail)
  have dd := Nat.dvd_of_mod_eq_zero (show u % p^(level m p+1) = 0 by simpa [Nat.ModEq] using z)
  have le := Nat.le_of_dvd pos dd
  rw [pow_succ] at le
  have z' := Nat.mul_lt_mul_of_pos_left hp.one_lt pos
  rw [Nat.mul_one] at z'
  exact Nat.not_le_of_gt z' le

theorem prescribe {m B : ℕ} {U : Finset ℕ}
    (hp : ∀ p ∈ U, Nat.Prime p) (hm : 0 < m) (hb : 0 < B) (A j : ℕ) :
    ∃ a, a < M m U ∧ ∀ t p, p ∈ U →
      (a + M m U*t ≡ j [MOD p^level m p]) ∧ Clean m A B p (a+M m U*t) := by
  classical
  have ex : ∀ p : ℕ, ∃ a, p ∈ U → (a ≡ j [MOD p^level m p] ∧ Clean m A B p a) := by
    intro p
    by_cases h : p ∈ U
    · obtain ⟨a,e,z⟩ := lift (hp p h) hm hb A j
      exact ⟨a,fun _ => ⟨e,z⟩⟩
    exact ⟨0,fun a => (h a).elim⟩
  choose f hf using ex
  let g := fun p => p^(level m p+1)
  have pos (p) (e : p ∈ U) : g p ≠ 0 := (Nat.pow_pos (hp p e).pos).ne'
  have pw : Set.Pairwise (U : Set ℕ) (Function.onFun Nat.Coprime g) := by
    intro p h q k ne
    exact (((Nat.coprime_primes (hp p h) (hp q k)).mpr ne).pow_left _).pow_right _
  let a := Nat.chineseRemainderOfFinset f g U pos pw
  refine ⟨a.val,Nat.chineseRemainderOfFinset_lt_prod f g pos pw,?_⟩
  intro t p mem
  have dv : g p ∣ M m U := Finset.dvd_prod_of_mem g mem
  have c : a.val + M m U*t ≡ a.val [MOD g p] := by
    simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv t)]
  have e := c.trans (a.property p mem)
  obtain ⟨b,w⟩ := hf p mem
  refine ⟨(e.of_dvd (by unfold g;rw [pow_succ];exact dvd_mul_right _ _)).trans b,?_⟩
  exact fun i h => w i (h.trans e)


theorem join {Q i j : ℕ} (hq : 0 < Q)
    (h : ∀ p ∈ Q.primeFactors, i ≡ j [MOD p^(Q.factorization p)]) :
    i ≡ j [MOD Q] := by
  have aux (a b : ℕ) (lt : a < b)
      (e : ∀ p ∈ Q.primeFactors, a ≡ b [MOD p^(Q.factorization p)]) :
      a ≡ b [MOD Q] := by
    apply (Nat.modEq_iff_dvd' lt.le).mpr
    apply (Nat.factorization_prime_le_iff_dvd hq.ne' (by omega)).mp
    intro p hp
    by_cases d : p ∣ Q
    · apply (hp.pow_dvd_iff_le_factorization (by omega : b-a ≠ 0)).mp
      exact (e p (Nat.mem_primeFactors.mpr ⟨hp,d,hq.ne'⟩)).dvd'
    simp [Nat.factorization_eq_zero_of_not_dvd d]
  rcases lt_trichotomy i j with lt|eq|gt
  · exact aux i j lt h
  · exact eq ▸ Nat.ModEq.refl _
  · exact (aux j i gt (fun p a => (h p a).symm)).symm

theorem protect {A B x d i j m : ℕ} {U : Finset ℕ}
    (hd : 0 < d) (hx : x < 2*m) (ho : ¬ A+B*j ≡ x [MOD d])
    (pre : ∀ p ∈ U, (i ≡ j [MOD p^level m p]) ∧ Clean m A B p i)
    (all : (q B d).primeFactors ⊆ U) :
    ¬ A+B*i ≡ x [MOD d] := by
  intro hit
  have e : i ≡ j [MOD q B d] := by
    apply join (positive B hd)
    intro p h
    obtain ⟨eq,clean⟩ := pre p (all h)
    by_cases k : (q B d).factorization p ≤ level m p
    · exact eq.of_dvd (pow_dvd_pow p k)
    have dv := ((Nat.mem_primeFactors.mp h).1.pow_dvd_iff_le_factorization
      (positive B hd).ne').mpr (show level m p + 1 ≤ (q B d).factorization p by omega)
    exact (clean i (Nat.ModEq.refl _) d hd dv x hx hit).elim
  have lifted : A+B*i ≡ A+B*j [MOD d] := by
    let g := d.gcd B
    have eq := e.mul_left' g
    have h1 : g * q B d = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    rw [h1] at eq
    have eq' := eq.mul_left (B/g)
    rw [← mul_assoc,← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right d B)] at eq'
    exact eq'.add_left _
  exact ho (lifted.symm.trans hit)

def residual (B d : ℕ) (U : Finset ℕ) :=
  ∏ p ∈ (q B d).primeFactors \ U, p


theorem support {B d : ℕ} (hd : 0 < d) {U : Finset ℕ} :
    residual B d U ∣ q B d ∧ Outside (q B d) U (residual B d U) := by
  have sub : (q B d).primeFactors \ U ⊆ (q B d).primeFactors := sdiff_subset
  have dv : residual B d U ∣ q B d := by
    apply dvd_trans _ (Nat.prod_primeFactors_dvd _)
    exact Finset.prod_dvd_prod_of_subset _ _ (fun i => i) sub
  refine ⟨dv,Nat.pos_of_dvd_of_pos dv (positive _ hd),?_⟩
  intro p hp
  constructor
  · intro h
    refine ⟨dvd_trans h dv,?_⟩
    intro hU
    apply (hp.coprime_iff_not_dvd.mp ?_) h
    apply Nat.coprime_prod_right_iff.mpr
    intro b hb
    obtain ⟨prime,nu⟩ := mem_sdiff.mp hb
    exact (Nat.coprime_primes hp (Nat.mem_primeFactors.mp prime).1).mpr (by
      intro e; exact nu (e ▸ hU))
  · rintro ⟨dv,n⟩
    have u := Nat.mem_primeFactors.mpr ⟨hp,dv,(positive _ hd).ne'⟩
    exact Finset.dvd_prod_of_mem (fun x => x) (mem_sdiff.mpr ⟨u,n⟩)

theorem unit {p m : ℕ} {U : Finset ℕ} (pr : ∀ p ∈ U, Nat.Prime p)
    (hp : p.Prime) (h : p ∉ U) : p.Coprime (M m U) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro b hb
  exact ((Nat.coprime_primes hp (pr b hb)).mpr (fun e => h (e ▸ hb))).pow_right _

theorem coprime {B d m : ℕ} {U : Finset ℕ} (pr : ∀ p ∈ U, Nat.Prime p) :
    (residual B d U).Coprime (M m U) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p h
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  exact unit pr (Nat.mem_primeFactors.mp u).1 v

theorem supported {B d : ℕ} {U : Finset ℕ} (hd : 0 < d)
    (one : residual B d U = 1) : (q B d).primeFactors ⊆ U := by
  intro p hp
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  by_contra n
  have h := ((support (B:=B) (U:=U) hd).2.2 p pr).mpr ⟨dv,n⟩
  rw [one] at h
  exact pr.ne_one (Nat.eq_one_of_dvd_one h)


theorem coincidence {A B x d i j : ℕ} (hd : 0 < d)
    (hi : A+B*i ≡ x [MOD d]) (hj : A+B*j ≡ x [MOD d]) :
    i ≡ j [MOD q B d] := by
  have h := (hi.trans hj.symm).add_left_cancel' A
  have g := Nat.gcd_pos_of_pos_left B hd
  apply Nat.ModEq.cancel_left_of_coprime (Nat.coprime_div_gcd_div_gcd g)
  apply Nat.ModEq.mul_left_cancel' g.ne'
  rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left d B),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right d B)]
  exact h

theorem one_class {A B d x a m : ℕ} {U : Finset ℕ} (pr : ∀ p ∈ U, Nat.Prime p) (hd : 0 < d) :
    ∃ b, ∀ t, A+B*(a+M m U*t) ≡ x [MOD d] → t ≡ b [MOD residual B d U] := by
  by_cases hit : ∃ t, A+B*(a+M m U*t) ≡ x [MOD d]
  · obtain ⟨b,hb⟩ := hit
    refine ⟨b,fun t ht => ?_⟩
    have e := coincidence hd ht hb
    exact Nat.ModEq.cancel_left_of_coprime (coprime pr)
      ((e.of_dvd (support hd).1).add_left_cancel' a)
  exact ⟨0,fun t h => (hit ⟨t,h⟩).elim⟩

theorem one_projection {A B x p m a : ℕ} {U : Finset ℕ}
    (pr : ∀ p ∈ U, Nat.Prime p) (hb : 0 < B) (hp : p.Prime) (nu : p ∉ U) :
    ∃ b, b < p ∧ ∀ d, 0 < d → p ∣ q B d → ∀ t, A+B*(a+M m U*t) ≡ x [MOD d] →
      t % p = b := by
  by_cases hit : ∃ d, 0 < d ∧ p ∣ q B d ∧ ∃ t, A+B*(a+M m U*t) ≡ x [MOD d]
  · obtain ⟨D,hD,H,v,w⟩ := hit
    refine ⟨v%p,Nat.mod_lt _ hp.pos,?_⟩
    intro d hd h t e
    have c := common hp hb hd hD (n:=1) (by decide) (by simpa) (by simpa) e w
    rw [pow_one] at c
    exact Nat.ModEq.cancel_left_of_coprime (unit pr hp nu) (c.add_left_cancel' a)
  exact ⟨0,hp.pos,fun d hd dv t h => (hit ⟨d,hd,dv,t,h⟩).elim⟩

end FixedResidue
