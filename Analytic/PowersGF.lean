module
public import PowerTests
@[expose] public section

/-! Coefficient interpretation of formula (9). Length sets may be infinite. -/
namespace PowersGF
open Series
open Automaton (Constraint)
open Classical

noncomputable def letter (A : Nat → Prop) (f : Seq) (d : Nat) : Seq :=
  if A d then f else zero

noncomputable def Y (A : Nat → Prop) (f : Seq) : Seq := allParts (letter A f)

noncomputable def Q (D : List Nat) (f : Seq) : Seq :=
  minus f (Y (fun d => d ∈ D) f)

noncomputable def step (D : List Nat) (E : Nat → Prop) (h d : Nat) :=
  if d ∈ D then h else if E d then h-1 else 0

def accept (h : Nat) : Prop := 0 < h

noncomputable def F (D : List Nat) (E : Nat → Prop) (h : Nat) : Seq :=
  Series.count (step D E) accept h

variable {D : List Nat} {E : Nat → Prop}

private theorem recognize (disj : ∀ d, E d → d ∉ D) (w : List Nat) (h : Nat) :
    accept (w.foldl (step D E) h) ↔ Realize.language D E h w := by
  induction w generalizing h with
  | nil => simp [Realize.language,Realize.count,accept]
  | cons d w ih =>
    rw [List.foldl_cons,ih]
    unfold Realize.language
    rw [List.forall_mem_cons,Realize.count_cons]
    by_cases a : d ∈ D
    · have : ¬ E d := fun b => disj d b a
      simp [step,a,this]
    · by_cases b : E d
      · simp only [step,a,b,ite_true,ite_false,or_true,true_and]
        exact and_congr_right' (by omega)
      simp [step,a,b]

theorem transfer {cs : List Constraint} {h : Nat} (disj : ∀ d, E d → d ∉ D)
    (recog : ∀ w, (∀ d ∈ w, 0 < d) → (Realize.avoids cs w ↔ Realize.language D E h w)) :
    Enumeration.counts cs = F D E h := by
  funext n k
  simp only [Enumeration.counts,Enumeration.enumerate,List.length_map,F,Series.count]
  congr 1
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (Series.words_nodup _ _ _ _ _)
    (Series.words_nodup _ _ _ _ _)).mpr
  intro w
  change w ∈ Enumeration.accepted cs n k ↔ _
  rw [Enumeration.mem_accepted,Series.mem_words,recognize disj]
  exact and_congr_right fun hw => and_congr_right' (and_congr_right' (recog w hw))

private theorem dead (disj : ∀ d, E d → d ∉ D) : F D E 0 = zero := by
  funext n k
  have empty : Series.words (step D E) accept 0 n k = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    have := ((recognize disj w 0).mp (Series.mem_words.mp hw).2.2.2).2
    omega
  simp [F,Series.count,empty,zero]

private theorem distribute (u v w : Nat → Seq) (eq : ∀ d, u d = plus (v d) (w d)) :
    allParts u = plus (allParts v) (allParts w) := by
  have aux (n m k : Nat) : pieces u n m k = pieces v n m k + pieces w n m k := by
    induction n with
    | zero => simp [pieces,zero]
    | succ n ih =>
      simp only [pieces,plus,shift,eq]
      split <;> omega
  exact funext fun n => funext fun k => aux n n k

theorem recurrence (disj : ∀ d, E d → d ∉ D) (h : Nat) :
    Q D (F D E (h+1)) = plus delta (Y E (F D E h)) := by
  have eq : F D E (h+1) =
      plus delta (plus (Y (fun d => d ∈ D) (F D E (h+1))) (Y E (F D E h))) := by
    have f := Series.first_part (step D E) accept (h+1)
    rw [show start (accept (h+1)) = delta by simp [start,accept]] at f
    refine f.trans (congrArg (plus delta) ?_)
    apply distribute
    intro d
    change F D E (step D E (h+1) d) = _
    by_cases a : d ∈ D
    · have no : ¬ E d := fun b => disj d b a
      funext n k
      simp [step,letter,a,no,plus,zero]
    · by_cases b : E d
      · funext n k
        simp [step,letter,a,b,plus,zero]
      funext n k
      simp [step,letter,a,b,dead disj,plus,zero]
  funext n k
  have t := congrFun (congrFun eq n) k
  simp only [Q,minus,plus] at *
  omega


noncomputable def truncate (A : Nat → Prop) (m : Nat) (f : Seq) : Seq :=
  pieces (letter A f) m

private theorem poly (A : Nat → Prop) (m : Nat) : Poly (truncate A m) := by
  induction m with
  | zero => exact .zero
  | succ m ih =>
    have next : Poly (fun f => letter A f (m+1)) := by
      by_cases h : A (m+1)
      · simp only [letter,h,ite_true];exact .one
      simp only [letter,ite_eq_right h];exact .zero
    exact .add ih (.mul (.mono (m+1) 1) next)

private theorem exact_trunc (A : Nat → Prop) (m n k : Nat) (f : Seq) (h : n ≤ m) :
    truncate A m f n k = Y A f n k := by
  induction h with
  | refl => rfl
  | @step m h ih =>
    change n ≤ m at h
    change pieces _ m n k = _ at ih
    simp only [truncate,pieces,plus,shift,ite_eq_right
      (by omega : ¬ (m+1 ≤ n ∧ 1 ≤ k)),ih,Int.add_zero]

private theorem local_coeff (A : Nat → Prop) (m n k : Nat) {f g : Seq}
    (h : ∀ i, i ≤ n → ∀ j, j < k → f i j = g i j) :
    truncate A m f n k = truncate A m g n k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change pieces _ m n k = pieces _ m n k at ih
    simp only [truncate,pieces,plus,shift,ih]
    split
    · by_cases ha : A (m+1)
      · simp only [letter,ha,ite_true,h (n-(m+1)) (by omega) (k-1) (by omega)]
      simp only [letter,ite_eq_right ha]
    rfl

private theorem comp (A B : Nat → Prop) (n k : Nat) (f : Seq) :
    Y A (Y B f) n k = truncate A n (truncate B n f) n k :=
  local_coeff A n n k (fun i hi j _ => (exact_trunc B n i j f hi).symm)

theorem commute (A B : Nat → Prop) (f : Seq) : Y A (Y B f) = Y B (Y A f) := by
  funext n k
  rw [comp,comp B,Series.commute (poly A n) (poly B n)]

private theorem add (A : Nat → Prop) (f g : Seq) :
    Y A (plus f g) = plus (Y A f) (Y A g) := by
  apply distribute
  intro d
  by_cases h : A d
  · simp [letter,h]
  funext n k
  simp [letter,h,plus,zero]

private theorem sub (A : Nat → Prop) (f g : Seq) :
    Y A (minus f g) = minus (Y A f) (Y A g) := by
  have hh := add A (minus f g) g
  rw [show plus (minus f g) g = f by funext n k;simp [plus,minus]] at hh
  funext n k
  have h := congrFun (congrFun hh n) k
  simp only [plus,minus] at *
  omega

private theorem subQ (D : List Nat) (f g : Seq) :
    Q D (minus f g) = minus (Q D f) (Q D g) := by
  unfold Q
  rw [sub]
  funext n k
  simp only [minus]
  omega

theorem injective (D : List Nat) : Function.Injective (Q D) := by
  intro f g h
  have aux : ∀ k n, f n k = g n k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro n
      have eq := congrFun (congrFun h n) k
      have t : Y (fun d => d ∈ D) f n k = Y (fun d => d ∈ D) g n k :=
        local_coeff _ n n k (fun i _ j hj => ih j hj i)
      simp only [Q,minus,t] at eq
      omega
  exact funext fun n => funext fun k => aux k n

def power (P : Seq → Seq) : Nat → Seq → Seq
  | 0, f => f
  | n+1, f => P (power P n f)

private theorem move (P : Seq → Seq) (n : Nat) (f : Seq) :
    power P n (P f) = power P (n+1) f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power,ih];rfl

private theorem pull (D : List Nat) (E : Nat → Prop) (n : Nat) (f : Seq) :
    power (Q D) n (Y E f) = Y E (power (Q D) n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power,power,ih]
    change minus _ (Y _ (Y _ _)) = Y _ (minus _ _)
    rw [sub,commute]

noncomputable def term (D : List Nat) (E : Nat → Prop) (j : Nat) :=
  minus (F D E (j+1)) (F D E j)

private theorem firstTerm (disj : ∀ d, E d → d ∉ D) : Q D (term D E 0) = delta := by
  have z : Y E zero = zero := by
    have eq := add E zero zero
    rw [show plus zero zero = zero by funext n k;simp [plus,zero]] at eq
    funext n k
    have h := congrFun (congrFun eq n) k
    simp only [plus,zero] at *
    omega
  have h : term D E 0 = F D E 1 := by
    unfold term
    rw [dead disj]
    funext n k
    simp [minus,zero]
  rw [h,recurrence disj,dead disj,z]
  funext n k
  simp [plus,zero]

theorem fraction (disj : ∀ d, E d → d ∉ D) (j : Nat) (f : Seq) :
    f = term D E j ↔ power (Q D) (j+1) f = power (Y E) j delta := by
  have eq : power (Q D) (j+1) (term D E j) = power (Y E) j delta := by
    induction j with
    | zero => exact firstTerm disj
    | succ j ih =>
      have stepEq : Q D (term D E (j+1)) = Y E (term D E j) := by
        unfold term
        rw [subQ,recurrence disj,recurrence disj,sub]
        funext n k
        simp only [minus,plus]
        omega
      rw [← move,stepEq,pull,ih,power]
  have inj (n : Nat) : Function.Injective (power (Q D) n) := by
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih => exact fun _ _ h => ih (injective D h)
  exact ⟨fun h => h.symm ▸ eq,fun h => inj _ (h.trans eq.symm)⟩

def sum (t : Nat → Seq) : Nat → Seq
  | 0 => zero
  | h+1 => plus (sum t h) (t h)

theorem formula {cs : List Constraint} {h : Nat}
    (disj : ∀ d, E d → d ∉ D)
    (recog : ∀ w, (∀ d ∈ w, 0 < d) → (Realize.avoids cs w ↔ Realize.language D E h w))
    (f : Seq) :
    f = Enumeration.counts cs ↔
      ∃ t : Nat → Seq, (∀ j, power (Q D) (j+1) (t j) = power (Y E) j delta) ∧
        f = sum t h := by
  have telescope (n : Nat) : F D E n = sum (term D E) n := by
    induction n with
    | zero => exact dead disj
    | succ n ih =>
      rw [sum,← ih,term]
      funext i j
      simp only [plus,minus]
      omega
  rw [transfer disj recog,telescope]
  constructor
  · intro eq
    exact ⟨term D E,fun j => (fraction disj j _).mp rfl,eq⟩
  · rintro ⟨t,ht,eq⟩
    rwa [show t = term D E from funext fun j => (fraction disj j _).mpr (ht j)] at eq

theorem realization {N : Nat} (hd : Spectrum.Data D N) (hc : Spectrum.Normalized D N) :
    ∃ E : Nat → Prop, Realize.admissible D N E ∧
      ∀ h, 0 < h → ∃ cs : List Constraint, Realize.legal cs N ∧ Loops.Effective cs ∧
        (∀ A : List Nat, (∀ d ∈ A, 0 < d) → (Alphabet.Safe cs A ↔ A ⊆ D)) ∧
        ∀ f : Seq, f = Enumeration.counts cs ↔
          ∃ t : Nat → Seq, (∀ j, power (Q D) (j+1) (t j) = power (Y E) j delta) ∧
            f = sum t h := by
  obtain ⟨E,he,h⟩ := Realize.spectrum hd hc
  refine ⟨E,he,?_⟩
  intro n hn
  obtain ⟨cs,a,b,c,d⟩ := h n hn
  exact ⟨cs,a,b,c,formula (fun i hi => (he.2.1 i hi).2) d⟩

end PowersGF
