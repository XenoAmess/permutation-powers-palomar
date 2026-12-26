module
public import Attain
@[expose] public section
noncomputable section
namespace Routes
open Classical Loops
open Enumeration (size cutoff cutoff_pos bounds)
open scoped PowerSeries

def live (cs : List Constraint) (q : State) :=
  accepts cs q ∧ ∃ w : List ℕ, Maximal.Positive w ∧ run (size cs) (cutoff cs) w = q

def D (cs : List Constraint) (q : State) :=
  Ordinary.keys (step (size cs) (cutoff cs)) q (cutoff cs) q

def W (cs : List Constraint) (q t : State) :=
  Ordinary.W (step (size cs) (cutoff cs)) q (cutoff cs) t

def G (cs : List Constraint) (q : State) :=
  Ordinary.F (step (size cs) (cutoff cs)) (accepts cs) q

def exits (cs : List Constraint) (q : State) :=
  ((states (size cs) (cutoff cs)).toFinset.erase q).filter
    (fun t => accepts cs t ∧ ∃ d, Paths.Edge (size cs) (cutoff cs) q t d)

def count (cs : List Constraint) (r : ℝ) (q : State) :=
  if Rates.L (D cs q) r = 1 then (1:ℕ) else 0

def late (cs : List Constraint) (r : ℝ) (q t : State) :=
  if r = 1 ∧ step (size cs) (cutoff cs) q (cutoff cs) = t then (1:ℕ) else 0

def height (cs : List Constraint) (r : ℝ) (q : State) (ts : List State) : ℕ :=
  List.rec (motive:=fun _ => State → ℕ) (count cs r)
    (fun t _ rest s => count cs r s + (rest t + late cs r s t)) ts q

private theorem stop_height (cs : List Constraint) (r : ℝ) (q : State) :
    height cs r q [] = count cs r q := rfl

private theorem step_height (cs : List Constraint) (r : ℝ) (q t : State) (ts : List State) :
    height cs r q (t::ts) = count cs r q + (height cs r t ts + late cs r q t) := rfl

variable {cs : List Constraint} {q t : State} {r : ℝ}

theorem state (a : live cs q) : q ∈ states (size cs) (cutoff cs) := by
  obtain ⟨_,w,_,rfl⟩ := a
  exact finite_states _ _ _

theorem mem (a : live cs q) :
    t ∈ exits cs q ↔ accepts cs t ∧ ∃ d, Paths.Edge (size cs) (cutoff cs) q t d := by
  rw [exits,Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,d,_,e,ne⟩
  rw [Finset.mem_erase,List.mem_toFinset]
  exact ⟨ne,e ▸ closed (state a) d⟩

theorem advance (a : live cs q) (b : t ∈ exits cs q) :
    live cs t ∧ rank (size cs) (cutoff cs) t < rank (size cs) (cutoff cs) q := by
  obtain ⟨safe,d,p,e,ne⟩ := (mem a).mp b
  have l := rank_drop (state a) (d:=d) (e ▸ ne)
  rw [e] at l
  obtain ⟨_,w,hw,hw'⟩ := a
  exact ⟨⟨safe,w++[d],by
    intro i hi
    rcases List.mem_append.mp hi with g|g
    · exact hw i g
    · rw [List.mem_singleton.mp g];exact p,by rw [Loops.advance,hw',e]⟩,l⟩

theorem labels (eff : Effective cs) (a : live cs q) (d : ℕ) :
    d ∈ D cs q ↔ Paths.Loop (size cs) (cutoff cs) q d := by
  rw [D,Ordinary.keys,Finset.mem_filter,Finset.mem_Icc]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  obtain ⟨safe,w,_,rfl⟩ := a
  have := Paths.loop_bound (bounds cs) eff (contains_empty _ _ w) safe h
  omega

theorem one (eff : Effective cs) (a : live cs q) (ne : (D cs q).Nonempty) :
    1 ∈ D cs q := by
  obtain ⟨d,h⟩ := ne
  exact (labels eff a 1).mpr (Paths.loop_one ((labels eff a d).mp h))

theorem dead (x : ¬accepts cs t) : G cs t = 0 := by
  apply Ordinary.no_words
  intro w hw
  clear hw
  induction w generalizing t with
  | nil => exact x
  | cons d w ih => exact ih (absorbing_rejection _ (size cs) (cutoff cs) _ d x)

theorem decompose (eff : Effective cs) (a : live cs q) :
    G cs q = Factors.loops (D cs q) *
      (1 + ∑ t ∈ exits cs q, G cs t * W cs q t) := by
  have n : step (size cs) (cutoff cs) q (cutoff cs) ≠ q := by
    obtain ⟨safe,w,_,rfl⟩ := a
    exact reachable_no_tail_loop (bounds cs) eff safe le_rfl
  let S := (states (size cs) (cutoff cs)).toFinset
  have g := Ordinary.decompose (step (size cs) (cutoff cs)) (accepts cs) q
    (cutoff_pos cs) (fun d hd => constant_tail _ _ _ hd) S
    (fun d _ _ => List.mem_toFinset.mpr (closed (state a) d))
    a.1 (List.mem_toFinset.mpr (state a)) n
  refine g.trans ?_
  change Factors.loops (D cs q) * (1 + ∑ t ∈ S.erase q, G cs t * W cs q t) = _
  congr 2
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro t ht hx
  change t ∉ exits cs q at hx
  rw [mem a] at hx
  by_cases b : accepts cs t
  · have z : W cs q t = 0 := Ordinary.zero_weight _ (cutoff_pos cs)
      (fun d hd _ e => hx ⟨b,d,hd,e,(Finset.mem_erase.mp ht).1⟩)
    rw [z,mul_zero]
  · rw [dead b,zero_mul]

theorem edge_form (hr : 0 < r) (le : r ≤ 1) (a : live cs q) (b : t ∈ exits cs q) :
    Shape.Form r (late cs r q t) (PowerSeries.rescale r (W cs q t)) := by
  apply Factors.edge_form hr le
  obtain ⟨d,p,e,_⟩ := ((mem a).mp b).2
  by_cases c : cutoff cs ≤ d
  · exact .inr ((constant_tail _ _ _ c).symm.trans e)
  · exact .inl ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),e⟩⟩

theorem one_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ⟦X⟧} {g : ι → ℕ}
    (u : ∀ i ∈ s, Shape.Form r (g i) (f i)) :
    Shape.Form r (s.sup g) (1 + ∑ i ∈ s, f i) := by
  have o : Shape.Form r 0 1 := by simpa using
    (Shape.poly (r:=r) (P:=(1:Polynomial ℝ)) (by simp))
  rcases s.eq_empty_or_nonempty with e|e
  · subst s; simpa
  apply Shape.add o _ (Nat.zero_le _)
  exact Shape.sum u (fun _ hi => Finset.le_sup hi)
    (by obtain ⟨i,hi,h⟩ := Finset.exists_mem_eq_sup s e g;exact ⟨i,hi,h.symm⟩)

def Best (cs : List Constraint) (r : ℝ) (q : State) (h : ℕ) :=
  (∃ ts, Paths.Skeleton (size cs) (cutoff cs) cs q ts ∧ height cs r q ts = h) ∧
  ∀ ts, Paths.Skeleton (size cs) (cutoff cs) cs q ts → height cs r q ts ≤ h

theorem maximum (a : live cs q) {k : State → ℕ} (u : ∀ t ∈ exits cs q, Best cs r t (k t)) :
    Best cs r q (count cs r q + (exits cs q).sup (fun t => k t + late cs r q t)) := by
  constructor
  · rcases (exits cs q).eq_empty_or_nonempty with e|e
    · exact ⟨[],a.1,by simp [height,e]⟩
    obtain ⟨t,b,h⟩ := Finset.exists_mem_eq_sup _ e (fun t => k t + late cs r q t)
    obtain ⟨ts,p,eq⟩ := (u t b).1
    refine ⟨t::ts,⟨a.1,((mem a).mp b).2,p⟩,?_⟩
    rw [step_height,eq,h]
  · rintro (_|⟨t,ts⟩) v
    · rw [stop_height];omega
    obtain ⟨_,p,g⟩ := v
    have safe : accepts cs t := by cases ts <;> simp only [Paths.Skeleton] at g <;> tauto
    have b := (mem a).mpr ⟨safe,p⟩
    rw [step_height]
    exact Nat.add_le_add_left (le_trans (Nat.add_le_add_right ((u t b).2 _ g) _)
      (Finset.le_sup (f:=fun t => k t + late cs r q t) b)) _

theorem path_bound {q : State} (eff : Effective cs) (hr : 0 < r) (le : r ≤ 1)
    (ok : ∀ t, live cs t → Rates.L (D cs t) r ≤ 1) (a : live cs q) :
    ∃ h : ℕ, Best cs r q h ∧ Shape.Form r h (PowerSeries.rescale r (G cs q)) := by
  have sub (t) (b : t ∈ exits cs q) :
      ∃ h : ℕ, Best cs r t h ∧ Shape.Form r h (PowerSeries.rescale r (G cs t)) := by
    have lt := (advance a b).2
    exact path_bound eff hr le ok (advance a b).1
  choose! k hk using sub
  refine ⟨_,maximum (k:=k) a (fun t b => (hk t b).1),?_⟩
  rw [decompose eff a,map_mul,map_add,map_one,map_sum]
  apply Shape.multiply
  · exact Factors.loop_form hr (Ordinary.no_zero _ _ _ _) (one eff a) (ok _ a)
  · apply one_sum
    intro t b
    rw [map_mul]
    exact Shape.multiply (hk t b).2 (edge_form hr le a b)
termination_by rank (size cs) (cutoff cs) q
end Routes
