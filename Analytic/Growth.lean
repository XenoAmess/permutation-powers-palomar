module
public import Routes

@[expose] public section
noncomputable section
namespace Growth
open Classical Loops Routes
open Enumeration (size cutoff bounds)
open scoped PowerSeries

def proper (cs : List Constraint) := ∀ c ∈ cs, 0 < c.m

def Exp (cs : List Constraint) := ∃ q, live cs q ∧ 2 ≤ (D cs q).card

def Minimal (cs : List Constraint) (r : ℝ) :=
  0 < r ∧ r < 1 ∧ (∃ q, live cs q ∧ Rates.L (D cs q) r = 1) ∧
    ∀ q, live cs q → Rates.L (D cs q) r ≤ 1

variable {cs : List Constraint} {q : State} {r : ℝ}

theorem initial_live (a : proper cs) : live cs initial := by
  refine ⟨?_,[],by simp [Maximal.Positive],rfl⟩
  rintro c hc v hv ⟨f,h,_⟩
  change v = [] at hv
  subst v
  exact Nat.not_lt_zero _ (h 0 (a _ hc))

theorem small (eff : Effective cs) (a : live cs q) (lt : (D cs q).card < 2) :
    D cs q = ∅ ∨ D cs q = {1} := by
  rcases (D cs q).eq_empty_or_nonempty with e|ne
  · exact .inl e
  · exact .inr (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Routes.one eff a ne))
      (by rw [Finset.card_singleton];omega)).symm

theorem minimum (eff : Effective cs) (ex : Exp cs) : ∃ r, Minimal cs r := by
  let S := (states (size cs) (cutoff cs)).toFinset.filter (fun q => live cs q ∧ 2 ≤ (D cs q).card)
  have mem (q) : q ∈ S ↔ live cs q ∧ 2 ≤ (D cs q).card := by
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp (fun g => List.mem_toFinset.mpr (state g.1))
  have ne : S.Nonempty := by obtain ⟨q,h⟩ := ex;exact ⟨q,(mem q).mpr h⟩
  have root (t) (ht : t ∈ S) : ∃ s, 0 < s ∧ s < 1 ∧ Rates.L (D cs t) s = 1 := by
    obtain ⟨a,b⟩ := (mem t).mp ht
    obtain ⟨s,h,l,e,_⟩ := Rates.root (Routes.one eff a (Finset.card_pos.mp (by omega)))
      (fun i hi => ((labels eff a i).mp hi).1) b
    exact ⟨s,h,l,e⟩
  choose! f g using root
  obtain ⟨t,ht,best⟩ := Finset.exists_min_image S f ne
  obtain ⟨p,l,e⟩ := g t ht
  refine ⟨f t,p,l,⟨t,((mem t).mp ht).1,e⟩,fun q a => ?_⟩
  by_cases b : 2 ≤ (D cs q).card
  · have hq := (mem q).mpr ⟨a,b⟩
    rw [← (g q hq).2.2]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ p.le (best _ hq) i
  rcases small eff a (by omega) with z|z
  · simp [z,Rates.L]
  · simpa [z,Rates.L] using l.le

theorem least (eff : Effective cs) (m : Minimal cs r)
    (a : live cs q) {s : ℝ} (p : 0 < s) (v : Rates.L (D cs q) s = 1) : r ≤ s := by
  have ne : (D cs q).Nonempty := Finset.ne_empty_iff_nonempty.mp (by intro e; simp [e,Rates.L] at v)
  exact le_of_not_gt fun lt =>
    (Rates.increasing (Routes.one eff a ne) p.le lt).not_ge (by rw [v];exact m.2.2.2 _ a)

theorem touch (q : State) (t : Paths.Trace) (cs : List Constraint) (r : ℝ) :
    Routes.count cs r (t.finish q) ≤ height cs r q t.route := by
  induction t generalizing q with
  | stop => simp [Paths.Trace.finish,Paths.Trace.route,height]
  | go l d b t ih =>
    change Routes.count cs r (t.finish b) ≤ Routes.count cs r q + (height cs r b t.route + late cs r q b)
    have := ih b
    omega

theorem positive (m : Minimal cs r) {h : ℕ} (b : Best cs r initial h) : 0 < h := by
  obtain ⟨q,⟨a,w,p,rfl⟩,eq⟩ := m.2.2.1
  let t := Paths.compress (size cs) (cutoff cs) initial w
  have v := Paths.compress_valid (size cs) (cutoff cs) initial p
  have e : run (size cs) (cutoff cs) w = t.finish initial := by
    have g := Paths.endpoint v
    rw [Paths.decompress] at g
    exact g
  rw [e] at a eq
  have g := (touch initial t cs r).trans (b.2 _ ((Paths.finish_iff v).mpr a))
  simp [Routes.count,eq] at g
  omega

theorem original (cs : List Constraint) :
    G cs initial = Ordinary.series (Enumeration.counts cs) := by
  rw [Enumeration.transfer]; rfl

theorem exponential (a : proper cs) (eff : Effective cs) (ex : Exp cs) :
    ∃ r : ℝ, Minimal cs r ∧ ∃ h : ℕ, Best cs r initial (h+1) ∧ Attain.Growth cs r h := by
  obtain ⟨r,m⟩ := minimum eff ex
  obtain ⟨h,b,f⟩ := path_bound eff m.1 m.2.1.le m.2.2.2 (initial_live a)
  cases h with
  | zero => exact False.elim (Nat.lt_irrefl _ (positive m b))
  | succ k =>
    refine ⟨r,m,k,b,?_⟩
    rw [original] at f
    have g := Shape.growth f
    simp_rw [Attain.coefficient] at g
    exact g

theorem remaining (a : proper cs) (eff : Effective cs) (ex : ¬Exp cs) :
    (∀ q, live cs q → D cs q = ∅ ∨ D cs q = {1}) ∧
    (∀ q, live cs q → Routes.count cs 1 q = if D cs q = {1} then 1 else 0) ∧
    ((Best cs 1 initial 0 ∧ ∀ᶠ n in Filter.atTop, Attain.Count cs n = 0) ∨
    ∃ h : ℕ, Best cs 1 initial (h+1) ∧ ∃ P : Polynomial ℝ, P.natDegree = h ∧
      ∀ᶠ n in Filter.atTop, Attain.Count cs n = P.eval (n:ℝ)) := by
  have alt (q) (b : live cs q) := small eff b (lt_of_not_ge fun l => ex ⟨q,b,l⟩)
  have ok (q) (b : live cs q) : Rates.L (D cs q) 1 ≤ 1 := by
    rcases alt q b with e|e <;> simp [e,Rates.L]
  refine ⟨alt,?_,?_⟩
  · intro q b
    rcases alt q b with e|e <;> simp [Routes.count,e,Rates.L]
  obtain ⟨h,b,f⟩ := path_bound eff one_pos le_rfl ok (initial_live a)
  rw [original,PowerSeries.rescale_one] at f
  change Shape.Form 1 h (Ordinary.series (Enumeration.counts cs)) at f
  cases h with
  | zero =>
    have g := Shape.finite f
    simp_rw [Attain.coefficient] at g
    exact Or.inl ⟨b,g⟩
  | succ h =>
    obtain ⟨P,d,g⟩ := Shape.eventually_poly f
    simp_rw [Attain.coefficient] at g
    exact Or.inr ⟨h,b,P,d,g⟩
end Growth
