module
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Vandermonde
@[expose] public section
noncomputable section
namespace Unity
open Finset

abbrev Row := ℕ × List ℕ × ℕ × ℕ
def root (d : ℕ) := Complex.exp (2 * Real.pi * Complex.I / d)
def piece (z : ℂ) (c b : ℕ) (s : List ℕ) (j : ℕ) :=
  (s.map fun a => z^(c+b*j) - z^a).prod
def value (xs : List Row) (j : ℕ) :=
  (xs.map fun r => piece (root r.1) r.2.2.1 r.2.2.2 r.2.1 j).prod
def hits (xs : List Row) (j : ℕ) :=
  ∀ r ∈ xs, ∀ a ∈ r.2.1, (r.2.2.1 + r.2.2.2 * j) % r.1 ≠ a % r.1
def budget (xs : List Row) := (xs.map fun r => r.2.1.length + 1).prod
def Span (s : Finset ℂ) (f : ℕ → ℂ) :=
  ∃ v : ℂ → ℂ, ∀ j, f j = ∑ z ∈ s, v z * z^j

theorem primitive {d : ℕ} (h : 0 < d) : IsPrimitiveRoot (root d) d :=
  Complex.isPrimitiveRoot_exp d h.ne'

theorem phase {d : ℕ} (h : 0 < d) (i a : ℕ) :
    (root d)^i = (root d)^a ↔ i%d = a%d := by
  rw [(primitive h).isOfFinOrder h.ne' |>.pow_inj_mod, ← (primitive h).eq_orderOf]

theorem detects (xs : List Row) (hd : ∀ r ∈ xs, 0 < r.1) (j : ℕ) :
    value xs j ≠ 0 ↔ hits xs j := by
  simp only [value,piece,ne_eq,List.prod_eq_zero_iff,List.mem_map,not_exists,not_and,hits]
  exact forall_congr' fun r => forall_congr' fun hr => forall_congr' fun a =>
    forall_congr' fun _ => not_congr (sub_eq_zero.trans (phase (hd r hr) _ _))

theorem collect {ι : Type} (s : Finset ι) (p v : ι → ℂ) {t : Finset ℂ}
    (h : ∀ i ∈ s, p i ∈ t) :
    Span t (fun j => ∑ i ∈ s, v i * p i ^ j) := by
  refine ⟨fun z => ∑ i ∈ s with p i = z, v i, fun j => ?_⟩
  beta_reduce
  rw [← sum_fiberwise_of_maps_to h (fun i => v i * p i ^ j)]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem constant : Span {1} (fun _ => 1) := by
  exact ⟨fun _ => 1,by simp⟩

theorem shift {s t : Finset ℂ} {f : ℕ → ℂ} (h : Span s f) (a b : ℂ)
    (ht : ∀ z ∈ s, b*z ∈ t) : Span t (fun j => a*b^j*f j) := by
  obtain ⟨v,ev⟩ := h
  have g := collect s (fun z => b*z) (fun z => a*v z) ht
  convert g using 1
  funext j
  rw [ev,mul_sum]
  exact sum_congr rfl fun z _ => by rw [mul_pow]; ring

theorem difference {s : Finset ℂ} {f g : ℕ → ℂ} (h : Span s f) (k : Span s g) :
    Span s (fun j => f j - g j) := by
  obtain ⟨v,ev⟩ := h
  obtain ⟨w,ew⟩ := k
  exact ⟨fun z => v z - w z, fun j => by simp only [ev,ew,sub_mul,sum_sub_distrib]⟩

theorem powers (z : ℂ) (c b : ℕ) (s : List ℕ) :
    Span ((range (s.length+1)).image (fun k => (z^b)^k)) (piece z c b s) := by
  induction s with
  | nil => simpa [show piece z c b [] = fun _ => 1 by funext; simp [piece]] using constant
  | cons a s ih =>
    let t := (range (s.length+2)).image (fun k => (z^b)^k)
    have e : Span t (fun j => z^c * (z^b)^j * piece z c b s j) := by
      apply shift ih
      intro u hu
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨k+1,mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hk)),pow_succ' _ _⟩
    have d : Span t (fun j => z^a * 1^j * piece z c b s j) := by
      apply shift ih
      intro u hu
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk)),(one_mul _).symm⟩
    change Span t _
    convert difference e d using 1
    funext j
    simp [piece,pow_add,pow_mul,sub_mul]

theorem multiply {s t : Finset ℂ} {f g : ℕ → ℂ} (h : Span s f) (k : Span t g) :
    ∃ u : Finset ℂ, u.card ≤ s.card * t.card ∧ Span u (fun j => f j * g j) := by
  obtain ⟨v,ev⟩ := h
  obtain ⟨w,ew⟩ := k
  let p := fun i : ℂ × ℂ => i.1 * i.2
  refine ⟨(s ×ˢ t).image p,card_image_le.trans (le_of_eq (card_product _ _)),?_⟩
  have e := collect (s ×ˢ t) p (fun i => v i.1 * w i.2) (fun i hi => mem_image_of_mem p hi)
  convert e using 1
  funext j
  rw [ev,ew,sum_mul_sum,sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [p,mul_pow]
  ring

theorem expand (xs : List Row) :
    ∃ s : Finset ℂ, s.card ≤ budget xs ∧ Span s (value xs) := by
  induction xs with
  | nil => exact ⟨{1},by simp [budget],by rw [show value [] = fun _ => 1 by funext; simp [value]]; exact constant⟩
  | cons r xs ih =>
    obtain ⟨t,ht,g⟩ := ih
    obtain ⟨s,hs,f⟩ := multiply (powers (root r.1) r.2.2.1 r.2.2.2 r.2.1) g
    exact ⟨s,hs.trans (Nat.mul_le_mul (card_image_le.trans (le_of_eq (card_range _))) ht),f⟩

theorem coefficients (s : Finset ℂ) (v : ℂ → ℂ)
    (h : ∀ j < s.card, (∑ z ∈ s, v z * z^j) = 0) : ∀ z ∈ s, v z = 0 := by
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have inj : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  have zero : (fun i => v (e i)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj
    intro j
    rw [← h j.val j.isLt]
    exact (e.sum_comp (fun z => v z.val * z.val ^ j.val)).trans (Finset.sum_attach s (fun x => v x * x ^ j.val))
  intro z hz
  simpa using congrFun zero (e.symm ⟨z,hz⟩)

theorem affine (xs : List Row) (hd : ∀ r ∈ xs, 0 < r.1) (h : ∃ j, hits xs j) :
    ∃ j, j < budget xs ∧ hits xs j := by
  obtain ⟨s,b,v,e⟩ := expand xs
  by_contra! bad
  have k : ∀ z ∈ s, v z = 0 := by
    apply coefficients
    intro j hj
    rw [← e]
    exact not_ne_iff.mp (mt (detects xs hd j).mp (bad j (hj.trans_le b)))
  obtain ⟨j,hj⟩ := h
  apply (detects xs hd j).mpr hj
  rw [e]
  exact sum_eq_zero fun z hz => by rw [k z hz,zero_mul]

end Unity
