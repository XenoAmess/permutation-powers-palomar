module
public import Ordinary
public import PowersGF

@[expose] public section
noncomputable section
namespace Attain
open Classical
open Ordinary Factors Series
open scoped PowerSeries

def part (E : ℕ → Prop) (T : ℕ) := (Finset.Icc 1 (T-1)).filter E

theorem y {f : Series.Seq} (a : Proper f) {E : ℕ → Prop} {T : ℕ} (ht : 0 < T)
    (stable : ∀ d, T ≤ d → (E d ↔ E T)) :
    series (PowersGF.Y E f) = series f * edge (part E T) T (E T) := by
  have p (i) : Proper (PowersGF.letter E f i) := by
    unfold PowersGF.letter
    split
    · exact a
    · intro n k _
      rfl
  have st (d : ℕ) (hd : T ≤ d) : PowersGF.letter E f d = PowersGF.letter E f T := by
    simp [PowersGF.letter,stable d hd]
  have z : series Series.zero = 0 := by
    ext n
    simp [series,val,Series.zero]
  rw [PowersGF.Y,Ordinary.all p ht st]
  simp only [edge,alphabet,part,mul_add,Finset.mul_sum,Finset.sum_filter]
  have eq (d) : series (PowersGF.letter E f d) = if E d then series f else 0 := by
    by_cases h : E d <;> simp [PowersGF.letter,h,z]
  simp only [eq,ite_mul,mul_ite,zero_mul,mul_zero,mul_assoc]

theorem minus (f g : Series.Seq) :
    series (Series.minus f g) = series f - series g := by
  ext n
  simp [series,val,Series.minus,Finset.sum_sub_distrib]

theorem initial : series Series.delta = 1 := by
  simpa [start] using start_series True

theorem empty (D : List ℕ) (E : ℕ → Prop) : series (PowersGF.F D E 0) = 0 := by
  apply Ordinary.no_words
  intro w hw
  clear hw
  have e : w.foldl (PowersGF.step D E) 0 = 0 := by
    induction w with
    | nil => rfl
    | cons d w ih =>
      rw [List.foldl_cons]
      have v : PowersGF.step D E 0 d = 0 := by simp [PowersGF.step]
      rw [v]
      exact ih
  simp [PowersGF.accept,e]

variable {D : List ℕ} {N : ℕ} {E : ℕ → Prop}

theorem regularity (hd : Spectrum.Data D N) (he : Realize.admissible D N E) :
    ∃ T : ℕ, 0 < T ∧ (∀ d ∈ D, d < T) ∧ (∀ d, T ≤ d → (E d ↔ E T)) ∧
    ((part E T).Nonempty ∨ E T) := by
  let T := N + Spectrum.period N + 1
  have ht : 0 < T := by omega
  have small (d) (h : d ∈ D) : d < T := by have := (hd.2.2 _ h).2;omega
  have st (d) (g : T ≤ d) : E d ↔ E T := by
    rcases he.2.2 with a|a
    · have dn : d ∉ D := fun h => (small d h).not_ge g
      have tn : T ∉ D := fun h => lt_irrefl _ (small T h)
      simp [a,dn,tn,ht,show 0 < d by omega]
    · have un (x) (b : T ≤ x) : ¬E x := by intro e;have := a x e;omega
      simp [un d g,un T le_rfl]
  refine ⟨T,ht,small,st,?_⟩
  obtain ⟨d,e⟩ := he.1
  by_cases b : T ≤ d
  · exact Or.inr ((st _ b).mp e)
  · have := (he.2.1 d e).1
    exact Or.inl ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),e⟩⟩

theorem combine (hd : Spectrum.Data D N) (he : Realize.admissible D N E) {T : ℕ}
    (ht : 0 < T) (small : ∀ d ∈ D, d < T) (st : ∀ d, T ≤ d → (E d ↔ E T)) (h : ℕ) :
    series (PowersGF.F D E h) = realize D.toFinset (part E T) T (E T) h := by
  have z : 0 ∉ D.toFinset := by
    intro g
    exact Nat.lt_irrefl 0 (hd.2.2 0 (List.mem_toFinset.mp g)).1
  have sd (d) (td : T ≤ d) : d ∉ D := fun g => (small d g).not_ge td
  have sd' (d) (td : T ≤ d) : (d ∈ D ↔ T ∈ D) := by simp [sd _ td,sd T le_rfl]
  have ed : part (fun d => d ∈ D) T = D.toFinset := by
    ext i
    simp only [part,Finset.mem_filter,Finset.mem_Icc,List.mem_toFinset]
    refine ⟨fun f => f.2,fun g => ⟨?_,g⟩⟩
    have := small _ g
    have := (hd.2.2 _ g).1
    omega
  have p (i) : Proper (PowersGF.F D E i) := Ordinary.proper _ _ _
  induction h with
  | zero => simp [empty,realize]
  | succ h ih =>
    have q := congrArg series (PowersGF.recurrence (D:=D) (E:=E)
      (fun i g => (he.2.1 _ g).2) h)
    rw [PowersGF.Q,minus,y (p _) ht sd',ed,plus_series,initial,y (p _) ht st,ih] at q
    have ne : edge D.toFinset T (T ∈ D) = alphabet D.toFinset := by
      simp [edge,sd T le_rfl]
    rw [ne,← mul_one_sub] at q
    have g := congrArg (fun x => x * loops D.toFinset) q
    simp only [mul_assoc,mul_comm (1-alphabet D.toFinset),loops_id z,mul_one] at g
    have g' : series (PowersGF.F D E (h+1)) =
        (1 + realize D.toFinset (part E T) T (E T) h * edge (part E T) T (E T)) *
        loops D.toFinset := by simpa [mul_assoc] using g
    rw [g']
    unfold realize
    rw [add_mul,one_mul,Finset.sum_range_succ' (n:=h),Finset.sum_mul,Finset.sum_mul]
    simp only [pow_zero,one_mul,pow_one,zero_add]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ _ j,pow_succ _ (j+1)]
    ring

def Count (cs : List Automaton.Constraint) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), ((Enumeration.enumerate cs n k).length : ℝ)

theorem coefficient (cs : List Automaton.Constraint) (n : ℕ) :
    PowerSeries.coeff n (series (Enumeration.counts cs)) = Count cs n := by
  simp [series,val,Enumeration.counts,Count]

def Growth (cs : List Automaton.Constraint) (r : ℝ) (h : ℕ) :=
  ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun n : ℕ => r^n * Count cs n / (n:ℝ)^h)
    Filter.atTop (nhds c)

theorem sufficiency (hd : Spectrum.Data D N) (hc : Spectrum.Normalized D N)
    (size : 2 ≤ D.toFinset.card) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Rates.L D.toFinset r = 1 ∧
      (∀ s : ℝ, 0 < s → Rates.L D.toFinset s = 1 → s = r) ∧
      ∀ h : ℕ, ∃ cs : List Automaton.Constraint, Realize.legal cs N ∧ Loops.Effective cs ∧
        (∀ A : List ℕ, (∀ d ∈ A, 0 < d) → (Alphabet.Safe cs A ↔ A ⊆ D)) ∧ Growth cs r h := by
  have one := List.mem_toFinset.mpr hd.1
  have pos (d) (g : d ∈ D.toFinset) := (hd.2.2 d (List.mem_toFinset.mp g)).1
  obtain ⟨r,hr,lt,v,unique⟩ := Rates.root one pos size
  obtain ⟨E,he,b⟩ := Realize.spectrum hd hc
  obtain ⟨T,ht,small,st,ne⟩ := regularity hd he
  refine ⟨r,hr,lt,v,unique,fun h => ?_⟩
  obtain ⟨cs,l,eff,safe,k⟩ := b (h+1) (by omega)
  refine ⟨cs,l,eff,safe,?_⟩
  have eq : series (Enumeration.counts cs) = realize D.toFinset (part E T) T (E T) (h+1) := by
    rw [PowersGF.transfer (D:=D) (E:=E) (fun _ g => (he.2.1 _ g).2) k,
      combine hd he ht small st]
  have t := Factors.realized (T:=T) hr lt (fun g => Nat.lt_irrefl 0 (pos _ g)) one v ne h
  simp_rw [← eq,coefficient] at t
  exact t
end Attain
