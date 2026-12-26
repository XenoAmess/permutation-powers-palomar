module
public import Growth
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace SpectrumLimit
open Classical Loops Routes Filter Topology
open Enumeration (size cutoff)
open scoped PowerSeries

variable {cs : List Constraint} {q : State} {r : ℝ}

theorem maximal (eff : Effective cs) (m : Growth.Minimal cs r) (a : live cs q)
    (e : Rates.L (D cs q) r = 1) :
    Maximal.MaxLoop cs (D cs q).toList := by
  have n : (D cs q).Nonempty := Finset.ne_empty_iff_nonempty.mp
    (by intro v; simp [v,Rates.L] at e)
  have loop : Maximal.LoopSet cs (D cs q).toList := by
    obtain ⟨safe,w,h,hq⟩ := a
    refine ⟨w,h,by rwa [hq],fun d => ?_⟩
    rw [hq,Finset.mem_toList]
    exact labels eff ⟨safe,w,h,hq⟩ d
  refine ⟨?_,loop,?_⟩
  · simpa using Finset.ne_empty_iff_nonempty.mpr n
  rintro E ⟨w,p,b,k⟩ sub d hd
  let t := run (size cs) (cutoff cs) w
  have v : live cs t := ⟨b,w,p,rfl⟩
  have eq (i) : i ∈ E ↔ i ∈ D cs t := (k i).trans (labels eff v i).symm
  have le : D cs q ⊆ D cs t :=
    fun i hi => (eq _).mp (sub (Finset.mem_toList.mpr hi))
  by_contra h
  have ne : (D cs t \ D cs q).Nonempty :=
    ⟨d,Finset.mem_sdiff.mpr ⟨(eq d).mp hd,fun g => h (Finset.mem_toList.mpr g)⟩⟩
  have bigger : Rates.L (D cs q) r < Rates.L (D cs t) r := by
    unfold Rates.L
    rw [← Finset.sum_sdiff le (f:=fun i => r^i)]
    exact lt_add_of_pos_left _ (Finset.sum_pos (fun i _ => pow_pos m.1 i) ne)
  exact bigger.not_ge (by rw [e];exact m.2.2.2 _ v)

def Rate (cs : List Constraint) (x : ℝ) :=
  Tendsto (fun n : ℕ => (Attain.Count cs n) ^ ((1:ℝ) / n)) atTop (𝓝 x)


theorem rate {h : ℕ} (hr : 0 < r) (a : Attain.Growth cs r h) : Rate cs r⁻¹ := by
  obtain ⟨c,hc,t⟩ := a
  have u := t.rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl hc.ne')
  have v := (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).pow h
  have s := (u.mul v).div_const r
  rw [Real.rpow_zero,one_pow,mul_one,one_div] at s
  apply s.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0 < (n:ℝ) := by positivity
  have b : 0 ≤ Attain.Count cs n := by unfold Attain.Count; positivity
  have eq : ((n:ℝ)^h) ^ (1/(n:ℝ)) = ((n:ℝ)^(1/(n:ℝ)))^h := by
    rw [← Real.rpow_natCast_mul p.le,mul_comm,Real.rpow_mul_natCast p.le]
  rw [one_div] at eq
  simp only [Function.comp_apply,Real.div_rpow (mul_nonneg (pow_pos hr n).le b)
      (pow_pos p h).le,Real.mul_rpow (pow_pos hr n).le b,eq,one_div,
    Real.pow_rpow_inv_natCast hr.le hn.ne']
  rw [div_mul_cancel₀ _ (by positivity),mul_div_cancel_left₀ _ hr.ne']

theorem no_exp (a : Growth.proper cs) (eff : Effective cs) (ex : ¬Growth.Exp cs) :
    Rate cs 0 ∨ Rate cs 1 := by
  have ok (q) (b : live cs q) : Rates.L (D cs q) 1 ≤ 1 := by
    rcases (Growth.remaining a eff ex).1 q b with e|e <;> simp [e,Rates.L]
  obtain ⟨h,_,f⟩ := path_bound eff one_pos le_rfl ok (Growth.initial_live a)
  rw [Growth.original] at f
  cases h with
  | zero =>
    rw [PowerSeries.rescale_one] at f
    change Shape.Form 1 0 (Ordinary.series (Enumeration.counts cs)) at f
    have g := Shape.finite f
    simp_rw [Attain.coefficient] at g
    left
    apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
    filter_upwards [g,eventually_gt_atTop 0] with n e hn
    rw [e,Real.zero_rpow (by positivity)]
  | succ h =>
    have g := Shape.growth f
    simp_rw [Attain.coefficient] at g
    exact .inr (by simpa using rate (cs:=cs) (h:=h) one_pos g)

theorem necessary {x : ℝ} (a : Growth.proper cs) (eff : Effective cs) (hx : 1 < x)
    (lim : Rate cs x) :
    ∃ L : List ℕ, ∃ N, Spectrum.Data L N ∧ Spectrum.Normalized L N ∧
      2 ≤ L.toFinset.card ∧ Maximal.MaxLoop cs L ∧
      ∃ r : ℝ, 0 < r ∧ Rates.L L.toFinset r = 1 ∧ x = r⁻¹ := by
  have ex : Growth.Exp cs := by
    by_contra n
    rcases no_exp a eff n with e|e
    · exact (lt_trans zero_lt_one hx).ne' (tendsto_nhds_unique lim e)
    · exact hx.ne' (tendsto_nhds_unique lim e)
  obtain ⟨r,m,h,_,g⟩ := Growth.exponential a eff ex
  obtain ⟨q,b,e⟩ := m.2.2.1
  have max := maximal eff m b e
  obtain ⟨N,d,_,c⟩ := Maximal.normalized_of_max_loop eff max
  refine ⟨_,N,d,c,?_,max,r,m.1,by simpa using e,tendsto_nhds_unique lim (rate m.1 g)⟩
  rw [Finset.toList_toFinset]
  by_contra! small
  rcases Growth.small eff b small with z|z
  · simp [z,Rates.L] at e
  · exact m.2.1.ne (by simpa [z,Rates.L] using e)

theorem spectrum {x : ℝ} (hx : 1 < x) :
    (∃ cs : List Constraint, (∀ c ∈ cs, Realize.valid c) ∧ Effective cs ∧ Rate cs x) ↔
      ∃ L : List ℕ, ∃ N, Spectrum.Data L N ∧ Spectrum.Normalized L N ∧
        2 ≤ L.toFinset.card ∧ ∃ r : ℝ, 0 < r ∧ Rates.L L.toFinset r = 1 ∧ x = r⁻¹ := by
  constructor
  · rintro ⟨cs,p,b,l⟩
    obtain ⟨L,N,d,c,k,_,e⟩ := necessary (fun t a => (p t a).2.1) b hx l
    exact ⟨L,N,d,c,k,e⟩
  · rintro ⟨L,N,d,c,k,r,p,e,rfl⟩
    obtain ⟨s,hs,_,_,u,f⟩ := Attain.sufficiency d c k
    obtain ⟨cs,m,b,_,g⟩ := f 0
    rw [u r p e]
    exact ⟨cs,fun t h => (m.2 t h).1,b,rate hs g⟩

theorem arbitrary (L : List ℕ) (N : ℕ) (d : Spectrum.Data L N) (c : Spectrum.Normalized L N)
    (k : 2 ≤ L.toFinset.card) (p : 0 < r) (e : Rates.L L.toFinset r = 1) (h : ℕ) :
    ∃ cs : List Constraint, Realize.legal cs N ∧ Effective cs ∧
      Rate cs r⁻¹ ∧ Attain.Growth cs r h := by
  obtain ⟨s,hs,_,_,u,f⟩ := Attain.sufficiency d c k
  obtain ⟨cs,m,b,_,g⟩ := f h
  rw [u r p e]
  exact ⟨cs,m,b,rate hs g,g⟩
end SpectrumLimit
