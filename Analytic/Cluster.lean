module
public import FixedResidue
public import LargeClasses

@[expose] public section
noncomputable section
namespace Cluster
open FixedResidue PrimeBudget IntervalSieve Finset

def palette (m : ℕ) (f : ℕ → ℕ → ℕ) (p : ℕ) :=
  (Icc (m + 1 - K m / 4) (m + K m / 4 - 1)).image (f p)

theorem few (m : ℕ) (f : ℕ → ℕ → ℕ) (p : ℕ) :
    2*(palette m f p).card ≤ K m := by
  have h := Finset.card_image_le (f:=f p) (s:=Icc (m+1-K m/4) (m+K m/4-1))
  rw [Nat.card_Icc] at h
  unfold palette
  by_cases b : m = 0
  · subst m;simp [K]
  omega

def add (p b : ℕ) : List Test → List Test
  | [] => [(p,{b})]
  | (u,S)::l => if p = u then (u,insert b S)::l else (u,S)::add p b l

def merges : List (ℕ × ℕ) → List Test
  | [] => []
  | (p,b)::l => add p b (merges l)

def fits (m : ℕ) (f : ℕ → ℕ → ℕ) (d : Test) :=
  Nat.Prime d.1 ∧ K m < d.1 ∧ d.2 ⊆ palette m f d.1 ∧ ∀ b ∈ d.2, b < d.1

def fitsOne (m : ℕ) (f : ℕ → ℕ → ℕ) (d : ℕ × ℕ) :=
  Nat.Prime d.1 ∧ K m < d.1 ∧ d.2 ∈ palette m f d.1 ∧ d.2 < d.1

theorem projects (p b : ℕ) (l : List Test) :
    (add p b l).map Prod.fst = if p ∈ l.map Prod.fst then l.map Prod.fst
      else (l.map Prod.fst).concat p := by
  induction l with
  | nil => simp [add]
  | cons d l ih =>
    obtain ⟨u,S⟩ := d
    by_cases h : p = u
    · simp [add,h]
    simp [add,h,ih]
    split <;> simp_all

theorem weight (p b : ℕ) (l : List Test) :
    wt (add p b l) ≤ wt l + 1 := by
  induction l with
  | nil => simp [add,wt]
  | cons d l ih =>
    obtain ⟨u,S⟩ := d
    rw [add]
    split <;> simp only [wt]
    · have := Finset.card_insert_le b S;omega
    omega

theorem avoid {p b i : ℕ} {l : List Test} (h : Safe (add p b l) i) :
    i % p ≠ b ∧ Safe l i := by
  induction l with
  | nil => simpa [Safe,add] using h
  | cons d l ih =>
    obtain ⟨u,S⟩ := d
    by_cases e : p = u
    · subst u
      simp only [Safe,add,↓reduceIte,List.forall_mem_cons,mem_insert] at h ⊢
      tauto
    rw [add,ite_eq_right e] at h
    obtain ⟨bad,s⟩ := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    exact ⟨bad, List.forall_mem_cons.mpr ⟨h _ List.mem_cons_self,s⟩⟩


theorem fit_add {m : ℕ} {f : ℕ → ℕ → ℕ} {p b : ℕ} {l : List Test}
    (h : fitsOne m f (p,b)) (hl : ∀ d ∈ l, fits m f d) :
    ∀ d ∈ add p b l, fits m f d := by
  obtain ⟨hp,hk,hs,hb⟩ := h
  induction l with
  | nil =>
    simp only [add,List.forall_mem_singleton]
    exact ⟨hp,hk,singleton_subset_iff.mpr hs,by simpa⟩
  | cons d l ih =>
    obtain ⟨u,S⟩ := d
    obtain ⟨g,t⟩ := List.forall_mem_cons.mp hl
    rw [add]
    split
    · rename_i e;subst u
      obtain ⟨_,_,sub,le⟩ := g
      refine List.forall_mem_cons.mpr ⟨⟨hp,hk,insert_subset hs sub,?_⟩,t⟩
      intro x hx
      rcases mem_insert.mp hx with rfl|e
      · exact hb
      exact le _ e
    exact List.forall_mem_cons.mpr ⟨g,ih t⟩

theorem collect {m : ℕ} {f : ℕ → ℕ → ℕ} {w : List (ℕ × ℕ)}
    (h : ∀ d ∈ w, fitsOne m f d) :
    wt (merges w) ≤ w.length ∧ ((merges w).map Prod.fst).Nodup ∧
    (∀ d ∈ merges w, fits m f d) ∧
    ∀ i, Safe (merges w) i → ∀ d ∈ w, i%d.1 ≠ d.2 := by
  induction w with
  | nil => simp [merges,wt]
  | cons d w ih =>
    obtain ⟨p,b⟩ := d
    obtain ⟨e,hs⟩ := List.forall_mem_cons.mp h
    obtain ⟨u,v,t,a⟩ := ih hs
    rw [merges]
    refine ⟨(weight _ _ _).trans (by simp;omega),?_,fit_add e t,?_⟩
    · rw [projects];split
      · exact v
      · rename_i h
        rw [List.concat_eq_append,List.nodup_append]
        refine ⟨v,by simp,?_⟩
        intro x hx y hy eq
        have := List.mem_singleton.mp hy
        subst x;subst y;exact h hx
    · intro i hi
      obtain ⟨first,rem⟩ := avoid hi
      exact List.forall_mem_cons.mpr ⟨first,a i rem⟩

theorem total_mass {m : ℕ} (hm : 256 ≤ m) {f : ℕ → ℕ → ℕ} {l : List Test}
    (fit : ∀ d ∈ l, fits m f d) : mass l ≤ (wt l:ℝ)/K m := by
  induction l with
  | nil => simp [mass,wt]
  | cons d l ih =>
    obtain ⟨p,S⟩ := d
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp fit
    rw [wt,mass,Nat.cast_add,add_div]
    have pos : 0 < K m := by have := (sizes hm).2.1;omega
    exact add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (Nat.cast_le.mpr u.2.1.le)) (ih v)


theorem survive {m : ℕ} (hm : 256 ≤ m) {f : ℕ → ℕ → ℕ} {w z : List (ℕ × ℕ)}
    (h : ∀ d ∈ w, fitsOne m f d) (cost : w.length ≤ m)
    (big : ∀ d ∈ z, 16*m^2 < d.1) (num : z.length ≤ m) :
    ∃ i, i < (m+1)^(2*S m+5) ∧ (∀ d ∈ w, i%d.1 ≠ d.2) ∧
      ∀ d ∈ z, i%d.1 ≠ d.2%d.1 := by
  obtain ⟨u,nodup,fit,avoidall⟩ := collect h
  have pre : ∀ d ∈ merges w, d.1.Prime ∧ 4 ≤ d.1 ∧ ∀ b ∈ d.2, b < d.1 := by
    intro d hd
    obtain ⟨pr,hk,_,le⟩ := fit d hd
    exact ⟨pr,by have := (sizes hm).2.1;omega,le⟩
  have pw : (merges w).Pairwise (fun x y => x.1.Coprime y.1) := by
    have nd : (merges w).Pairwise (fun x y => x.1 ≠ y.1) := List.pairwise_map.mp nodup
    exact nd.imp_of_mem (fun u v ne => (Nat.coprime_primes (fit _ u).1 (fit _ v).1).mpr ne)
  have half : ∀ d ∈ merges w, freq d ≤ 1/2 := by
    intro d hd
    obtain ⟨pr,hk,sub,_⟩ := fit d hd
    have pos : (0:ℝ) < d.1 := by exact_mod_cast pr.pos
    unfold freq
    rw [div_le_iff₀ pos]
    have eq : 2*d.2.card ≤ d.1 := by
      have r := card_le_card sub
      have := few m f d.1
      omega
    linarith [show (2:ℝ) * d.2.card ≤ d.1 by exact_mod_cast eq]
  have a := (total_mass hm fit).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (u.trans cost)) (Nat.cast_nonneg (K m)))
  obtain ⟨i,hi,h1,h2⟩ := LargeClasses.survivor (by omega : 0 < m) pre pw half (u.trans cost)
    a (depth hm).1 num big
  exact ⟨i,hi,avoidall _ h1,h2⟩

end Cluster
