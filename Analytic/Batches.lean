module
public import PowerTests
@[expose] public section
namespace Batches
open Model Boundary FiniteTests

theorem cycle {d : Nat} (h : 0 < d) :
    Permutes d (blocks 1 [d]) ∧ Avoids312 d (blocks 1 [d]) ∧
    ¬ HeightAtLeastThree d (blocks 1 [d]) ∧
    ∀ e, (∀ i, i < d → Model.power (blocks 1 [d]) e i = i) ↔ d ∣ e := by
  obtain ⟨a,b,c,w⟩ := Decompose.converse (w := [d]) (by simpa using h)
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at a b c
  refine ⟨a,b,c,fun e => ⟨fun t => ?_,fun he i hi => ?_⟩⟩
  · have u := t 0 h
    rw [w] at u
    exact Nat.dvd_of_mod_eq_zero (by simpa [blocks,join,rot,h] using u)
  · rw [w]
    simp only [blocks,join,ite_eq_left hi,rot]
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd he,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hi]

def listed (l : List Nat) (r : List (Nat × Nat)) (e : Nat) :=
  e ∈ l ∨ ∃ a ∈ r, ∃ j, e = a.1+a.2*j

def finiteList (m : Nat) (l : List Nat) (r : List (Nat × Nat)) :=
  l ++ r.flatMap fun a => (List.range (P m)).map fun j => a.1+a.2*j

theorem entries (m : Nat) (l : List Nat) (r : List (Nat × Nat)) (e : Nat) :
    e ∈ finiteList m l r ↔ e ∈ l ∨ ∃ a ∈ r, ∃ j < P m, e = a.1+a.2*j := by
  simp [finiteList,eq_comm]

theorem finite_union (m : Nat) (l : List Nat) (r : List (Nat × Nat)) :
    (∀ e ∈ finiteList m l r, listed l r e) ∧
    ∀ n p σ, Permutes n p → Avoids312 n p → ¬ HeightAtLeastThree n p →
      ((∀ e, listed l r e → ¬ Emb m σ n (Model.power p e)) ↔
        ∀ e ∈ finiteList m l r, ¬ Emb m σ n (Model.power p e)) := by
  have sub : ∀ e ∈ finiteList m l r, listed l r e := by
    intro e h
    rcases (entries _ _ _ _).mp h with g|⟨a,b,j,_,c⟩
    · exact .inl g
    · exact .inr ⟨a,b,j,c⟩
  refine ⟨sub,fun n p σ hp h3 h2 => ⟨fun t e h => t e (sub e h),?_⟩⟩
  rintro t e (g|⟨a,b,j,rfl⟩)
  · exact t e ((entries _ _ _ _).mpr (.inl g))
  · exact (FiniteTests.progression (m:=m) (σ:=σ) a.1 a.2 hp h3 h2).mpr
      (fun k hk => t _ ((entries _ _ _ _).mpr (.inr ⟨a,b,k,hk,rfl⟩))) j

theorem split (E : Nat → Prop) (t b : Nat) (hb : 0 < b)
    (per : ∀ e, t ≤ e → (E (e+b) ↔ E e)) :
    ∃ l r, ∀ e, E e ↔ listed l r e := by
  classical
  let l := (List.range t).filter fun e => decide (E e)
  let u := (List.range (t+b)).filter fun e => decide (t ≤ e ∧ E e)
  have rep (a : Nat) (ha : t ≤ a) (j : Nat) : E (a+b*j) ↔ E a := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,per _ (by omega)]
      exact ih
  refine ⟨l,u.map fun e => (e,b),fun e => ⟨fun h => ?_,?_⟩⟩
  · by_cases he : e < t
    · exact .inl (by simp [l,he,h])
    let a := t+(e-t)%b
    have ha : t ≤ a := Nat.le_add_right _ _
    have hl : a < t+b := Nat.add_lt_add_left (Nat.mod_lt _ hb) t
    have eq : e = a + b*((e-t)/b) := by
      unfold a
      rw [Nat.add_assoc,Nat.mod_add_div]
      omega
    have ea := (rep a ha ((e-t)/b)).mp (eq ▸ h)
    exact .inr ⟨(a,b),List.mem_map.mpr ⟨a,by simp [u,hl,ha,ea],rfl⟩,(e-t)/b,eq⟩
  · rintro (g|⟨v,hv,j,rfl⟩)
    · exact of_decide_eq_true (List.mem_filter.mp g).2
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
      have h : t ≤ a ∧ E a := of_decide_eq_true (List.mem_filter.mp ha).2
      exact (rep a h.1 j).mpr h.2

theorem periodic (E : Nat → Prop) (t b : Nat) (hb : 0 < b)
    (per : ∀ e, t ≤ e → (E (e+b) ↔ E e)) (m : Nat) :
    ∃ w : List Nat, (∀ e ∈ w, E e) ∧
      ∀ n p σ, Permutes n p → Avoids312 n p → ¬ HeightAtLeastThree n p →
      ((∀ e, E e → ¬ Emb m σ n (Model.power p e)) ↔ ∀ e ∈ w, ¬ Emb m σ n (Model.power p e)) := by
  obtain ⟨l,r,q⟩ := split E t b hb per
  simp only [q]
  exact ⟨_,finite_union m l r⟩

end Batches
