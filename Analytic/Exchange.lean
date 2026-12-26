module
public import Increments
@[expose] public section
noncomputable section
namespace Exchange
open Finset OrderCost Champion Real Landau Increments

def Up (r : ℝ) (p : ℕ) : Prop :=
  Nat.Prime p ∧ r*log p < p ∧ (p:ℝ) - r*log p ≤ r/log r ∧
  9*(r*log r) ≤ 10*(p:ℝ) ∧ 10*(p:ℝ) ≤ 12*(r*log r)

def Down (r : ℝ) (q : ℕ) : Prop :=
  Nat.Prime q ∧ 3 ≤ q ∧ (q:ℝ)^2-q < r*log q ∧
  r*log q < (q:ℝ)^2*(q-1) ∧ r*log q - ((q:ℝ)^2-q) ≤ r/log r ∧
  4*(r*log r) ≤ 10*(q:ℝ)^2 ∧ 10*(q:ℝ)^2 ≤ 6*(r*log r)

def Stock : Prop := ∀ᶠ r : ℝ in Filter.atTop, ∃ s t : Finset ℕ,
  20*log r ≤ s.card ∧ 20*log r ≤ t.card ∧ (∀ p ∈ s, Up r p) ∧ (∀ q ∈ t, Down r q)

theorem one_step {q : ℕ} (hq : q.Prime) :
    (bump q 1:ℝ) = (q:ℝ)^2 - q := by
  simp only [bump,one_ne_zero,ite_false,pow_one,Nat.cast_mul,Nat.cast_sub hq.pos,Nat.cast_one]
  ring

theorem up_exp {r : ℝ} {a p : ℕ} (h : Best r a) (hp : Up r p) :
    a.factorization p = 0 := by
  by_contra z
  have m := sub_upper h hp.1 (Nat.pos_of_ne_zero z)
  have eq : bump p 0 = p := by simp [bump]
  have le : (p:ℝ) ≤ bump p (a.factorization p-1) := by
    exact_mod_cast eq.symm.trans_le (mono hp.1 (Nat.zero_le _))
  exact hp.2.1.not_ge (le.trans m)

theorem down_exp {r : ℝ} {a q : ℕ} (h : Best r a) (hq : Down r q) :
    a.factorization q = 2 := by
  obtain ⟨p,_,lo,hi,_⟩ := hq
  by_cases small : a.factorization q ≤ 1
  · have e := add_lower h p
    have v : (bump q (a.factorization q):ℝ) ≤ bump q 1 := by exact_mod_cast mono p small
    rw [one_step p] at v
    exact (lo.not_ge (e.trans v)).elim
  by_contra z
  have m := sub_upper h p (by omega)
  have le : (bump q 2:ℝ) ≤ bump q (a.factorization q-1) :=
    by exact_mod_cast mono p (show 2 ≤ a.factorization q-1 by omega)
  have e : (bump q 2:ℝ) = (q:ℝ)^2*(q-1) := by
    simp only [bump,show (2:ℕ) ≠ 0 by decide,ite_false,Nat.cast_mul,Nat.cast_sub p.pos,
      Nat.cast_pow,Nat.cast_one]
  rw [e] at le
  exact hi.not_ge (le.trans m)

theorem log_gain {r : ℝ} {p q u : ℕ} (hp : Up r p) (hq : Down r q) (hu : Down r u) :
    1/4 ≤ log p-log q-log u ∧ log p-log q-log u ≤ 3 := by
  have pp : (0:ℝ) < p := by exact_mod_cast hp.1.pos
  have qp : (0:ℝ) < q := by exact_mod_cast hq.1.pos
  have up : (0:ℝ) < u := by exact_mod_cast hu.1.pos
  have e : 2*(p:ℝ) ≥ 3*q*(u:ℝ) := by
    nlinarith [hp.2.2.2.1,hq.2.2.2.2.2.2,hu.2.2.2.2.2.2,sq_nonneg ((q:ℝ)-u)]
  have f : (p:ℝ) ≤ 3*q*(u:ℝ) := by
    rcases le_total (q:ℝ) u with h|h
    · nlinarith [hp.2.2.2.2,hq.2.2.2.2.2.1]
    · nlinarith [hp.2.2.2.2,hu.2.2.2.2.2.1]
  have i : 0 < (q:ℝ)*u := by positivity
  have z := Real.log_le_sub_one_of_pos (div_pos i pp)
  have y := Real.log_le_sub_one_of_pos (div_pos pp i)
  rw [log_div i.ne' pp.ne',log_mul qp.ne' up.ne'] at z
  rw [log_div pp.ne' i.ne',log_mul qp.ne' up.ne'] at y
  have c : (q:ℝ)*u/p ≤ 2/3 := (div_le_iff₀ pp).mpr (by linarith)
  have d : (p:ℝ)/(q*u) ≤ 3 := (div_le_iff₀ i).mpr (by linarith)
  constructor <;> linarith

theorem step {r : ℝ} {p q u x : ℕ}
    (hp : Up r p) (hq : Down r q) (hu : Down r u)
    (e : q ≠ u) (xp : x.factorization p = 0)
    (xq : x.factorization q = 2) (xu : x.factorization u = 2) :
    ∃ y : ℕ, 0 < y ∧ log x + 1/4 ≤ log y ∧ log y ≤ log x + 3 ∧
      score r x - score r y ≤ 3 * (r/log r) ∧
      ∀ j, j ≠ p → j ≠ q → j ≠ u → y.factorization j = x.factorization j := by
  have pq : p ≠ q := fun h => by subst p; omega
  have pu : p ≠ u := fun h => by subst p; omega
  obtain ⟨b,bp,hb⟩ := occurs (show 0 < x.factorization q by omega)
  have bq : b.factorization q = 1 := by rw [hb,fac bp hq.1] at xq; omega
  rw [hb,other bp hq.1 e.symm] at xu
  obtain ⟨c,cp,hc⟩ := occurs (show 0 < b.factorization u by omega)
  have cu : c.factorization u = 1 := by rw [hc,fac cp hu.1] at xu; omega
  rw [hb,other bp hq.1 pq,hc,other cp hu.1 pu] at xp
  have la : log x = log b + log q := by
    rw [hb,Nat.cast_mul,log_mul (by exact_mod_cast bp.ne') (by exact_mod_cast hq.1.ne_zero)]
  have lb : log b = log c + log u := by
    rw [hc,Nat.cast_mul,log_mul (by exact_mod_cast cp.ne') (by exact_mod_cast hu.1.ne_zero)]
  have lc : log ((c*p:ℕ):ℝ) = log c + log p := by
    rw [Nat.cast_mul,log_mul (by exact_mod_cast cp.ne') (by exact_mod_cast hp.1.ne_zero)]
  obtain ⟨lg,ug⟩ := log_gain hp hq hu
  refine ⟨c*p, Nat.mul_pos cp hp.1.pos, by linarith, by linarith, ?_,?_⟩
  · have sa := change_score bp hq.1 r
    have sb := change_score cp hu.1 r
    have sc := change_score cp hp.1 r
    rw [← hb,bq,one_step hq.1] at sa
    rw [← hc,cu,one_step hu.1] at sb
    rw [xp,show bump p 0 = p by simp [bump]] at sc
    linarith only [sa,sb,sc,hp.2.2.1,hq.2.2.2.2.1,hu.2.2.2.2.1]
  · intro j jp jq ju
    rw [other cp hp.1 jp,hb,other bp hq.1 jq,hc,other cp hu.1 ju]

end Exchange
