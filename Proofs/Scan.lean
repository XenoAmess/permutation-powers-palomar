module
public import PowerTests
@[expose] public section
namespace PrefixScan
open Model

/-- Cut positions are measured relative to the remaining pattern. -/
def Cut (m : Nat) (p : Nat → Nat) (k : Nat) : Prop :=
  k ≤ m ∧ ∀ i j, i < k → k ≤ j → j < m → p i < p j

theorem cut_iff {m k : Nat} {p : Nat → Nat} (hp : Boundary.Permutes m p) (hk : k ≤ m) :
    Cut m p k ↔ ∀ i, i < m → (i < k ↔ p i < k) := by
  constructor
  · intro h i hi
    constructor
    · intro small
      have sub : List.range (p i+1) ⊆ (List.range k).map p := by
        intro y hy
        have := List.mem_range.mp hy
        have := hp.1 i hi
        obtain ⟨j,hj,hp'⟩ := hp.2.2 y (by omega)
        refine List.mem_map.mpr ⟨j,List.mem_range.mpr ?_,hp'⟩
        by_cases H : j < k
        · exact H
        have := h.2 i j small (by omega) hj
        omega
      have := List.nodup_range.length_le_of_subset sub
      simp only [List.length_map,List.length_range] at this
      omega
    · intro small
      by_cases H : i < k
      · exact H
      have sub : (List.range k).map p ⊆ List.range (p i) := by
        intro y hy
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        exact List.mem_range.mpr (h.2 j i (List.mem_range.mp hj) (by omega) hi)
      have nd : ((List.range k).map p).Nodup := by
        apply List.pairwise_map.mpr
        refine List.Pairwise.imp_of_mem ?_ List.nodup_range
        intro a b ha hb ne eq
        exact ne (hp.2.1 a b (Nat.lt_of_lt_of_le (List.mem_range.mp ha) hk)
          (Nat.lt_of_lt_of_le (List.mem_range.mp hb) hk) eq)
      have := nd.length_le_of_subset sub
      simp only [List.length_map,List.length_range] at this
      omega
  · intro h
    refine ⟨hk,?_⟩
    intro i j hi hj hm
    have := h i (by omega)
    have := h j hm
    omega

def Feasible (m : Nat) (p : Nat → Nat) (d e k : Nat) : Prop :=
  Cut m p k ∧ Emb k p d (rot d e)

def Furthest (m : Nat) (p : Nat → Nat) (d e k : Nat) : Prop :=
  Feasible m p d e k ∧ ∀ j, Feasible m p d e j → j ≤ k

theorem exists_furthest (m : Nat) (p : Nat → Nat) (d e : Nat) :
    ∃ k, Furthest m p d e k := by
  classical
  let xs := (List.range (m+1)).filter (fun i => decide (Feasible m p d e i))
  have mem (i : Nat) : i ∈ xs ↔ Feasible m p d e i := by
    simp only [xs,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le h.1.1,h⟩⟩
  have hz : 0 ∈ xs := (mem 0).mpr
    ⟨⟨by omega,fun i _ hi => by omega⟩,id,fun _ h => by omega,
      fun _ _ _ h => by omega,fun _ _ h => by omega⟩
  have hn : xs ≠ [] := by intro h; rw [h] at hz; simp at hz
  exact ⟨xs.max hn,(mem _).mp (List.max_mem hn),fun j hj =>
    List.le_max_of_mem ((mem j).mpr hj)⟩

theorem discard {m a b n : Nat} {p q : Nat → Nat} (h : a ≤ b)
    (occ : Emb (m-a) (fun i => p (a+i)) n q) :
    Emb (m-b) (fun i => p (b+i)) n q := by
  obtain ⟨f,hf,inc,ord⟩ := occ
  refine ⟨fun i => f (b-a+i),fun i hi => hf _ (by omega),?_,?_⟩
  · intro i j ij hj
    exact inc _ _ (by omega) (by omega)
  · intro i j hi hj
    have hs := ord (b-a+i) (b-a+j) (by omega) (by omega)
    dsimp only at hs
    rwa [show a+(b-a+i) = b+i by omega,show a+(b-a+j) = b+j by omega] at hs

theorem advance {m k d e n : Nat} {p q : Nat → Nat} (h : Furthest m p d e k) :
    Emb m p (d+n) (join d (rot d e) q) ↔ Emb (m-k) (fun i => p (k+i)) n q := by
  constructor
  · intro occ
    obtain ⟨j,hj,l,r,c⟩ := Assign.split_cross occ
    exact discard (h.2 j ⟨⟨hj,c⟩,l⟩) r
  · exact Assign.assemble h.1.1.2 h.1.2

def Accept (e : Nat) : List Nat → Nat → (Nat → Nat) → Prop
  | [], m, _ => m = 0
  | d :: w, m, p =>
    ∃ k, Furthest m p d e k ∧ Accept e w (m-k) (fun i => p (k+i))

theorem correct (e : Nat) (w : List Nat) (m : Nat) (p : Nat → Nat) :
    Accept e w m p ↔ Emb m p w.sum (blocks e w) := by
  induction w generalizing m p with
  | nil =>
    rw [Accept,List.sum_nil,blocks]
    constructor
    · rintro rfl
      exact ⟨id,fun _ h => by omega,fun _ _ _ h => by omega,fun _ _ h => by omega⟩
    · rintro ⟨f,hf,_⟩
      by_cases h : m = 0
      · exact h
      have := hf 0 (by omega)
      omega
  | cons d w ih =>
    rw [Accept,List.sum_cons,blocks]
    constructor
    · rintro ⟨k,hk,ht⟩
      exact (advance hk).mpr ((ih _ _).mp ht)
    · intro h
      obtain ⟨k,hk⟩ := exists_furthest m p d e
      exact ⟨k,hk,(ih _ _).mpr ((advance hk).mp h)⟩

end PrefixScan
namespace Masks
open Model

/-- Entries are the selected length, the capped host length and the
number selected after the wrap. Zero denotes the increasing shape. -/
abbrev Piece := Nat × Nat × Nat

def ok (u : Piece) (e : Nat) : Prop :=
  let k := u.1
  let d := u.2.1
  let b := u.2.2
  if b = 0 then k ≤ e % d ∨ k ≤ d - e % d
  else b ≤ e % d ∧ k - b ≤ d - e % d

def valid (t : Nat) (u : Piece) : Prop :=
  0 < u.1 ∧ u.1 ≤ u.2.1 ∧ u.2.1 ≤ t + u.1 ∧ u.2.2 < u.1 ∧ ok u t

theorem cap {k d e t b : Nat} (hk : 0 < k) (he : e ≤ t) :
    ok (k,min d (t+k),b) e ↔ ok (k,d,b) e := by
  by_cases h : d ≤ t + k
  · rw [Nat.min_eq_left h]
  rw [Nat.min_eq_right (by omega : t+k ≤ d)]
  simp only [ok,Nat.mod_eq_of_lt (show e < t+k by omega),Nat.mod_eq_of_lt (show e < d by omega)]
  split <;> omega

theorem piece {k d t : Nat} {p : Nat → Nat} (hk : 0 < k)
    (h : Emb k p d (rot d t)) :
    ∃ b, valid t (k,min d (t+k),b) ∧
      ∀ e, e ≤ t → ok (k,min d (t+k),b) e → Emb k p d (rot d e) := by
  obtain ⟨f,h1,h2,h3⟩ := h
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) (h1 0 hk)
  have hr := Nat.mod_lt t hd
  obtain ⟨a,ha,C⟩ := Single.cut h2 (d - t % d)
  have S := fun i j hi hj => (h3 i j hi hj).trans (Single.cmp h1 h2 C hi hj)
  have L : a ≤ d - t % d := by
    by_cases hz : a = 0
    · omega
    have := Single.space h2 (i:=0) (j:=a-1) (by omega) (by omega)
    have := C (a-1) (by omega)
    omega
  have R : k - a ≤ t % d := by
    by_cases hz : a = k
    · omega
    have := Single.space h2 (i:=a) (j:=k-1) (by omega) (by omega)
    have := C a (by omega)
    have := h1 (k-1) (by omega)
    omega
  by_cases hA : a = 0 ∨ a = k
  · refine ⟨0,⟨hk,by dsimp; omega,by dsimp; omega,hk,?_⟩,?_⟩
    · rw [cap hk (Nat.le_refl t)]
      simp only [ok,ite_true]
      omega
    · intro e he ho
      rw [cap hk he] at ho
      simp only [ok,ite_true] at ho
      rcases ho with left|right
      · apply Single.fit (a:=0) hd _ (by omega) (by omega)
        intro i j hi hj
        rw [S i j hi hj]
        unfold Single.shape
        omega
      · apply Single.fit (a:=k) hd _ right (by omega)
        intro i j hi hj
        rw [S i j hi hj]
        unfold Single.shape
        omega
  · refine ⟨k-a,⟨hk,by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩,?_⟩
    · rw [cap hk (Nat.le_refl t)]
      simp only [ok,ite_eq_right (by omega : k-a ≠ 0)]
      omega
    · intro e he ho
      rw [cap hk he] at ho
      simp only [ok,ite_eq_right (by omega : k-a ≠ 0)] at ho
      exact Single.fit hd S (by omega) (by omega)

private theorem collect {m t : Nat} {w : List Nat} {p : Nat → Nat}
    (h : Emb m p w.sum (blocks t w)) :
    ∃ ys : List Piece, (ys.map Prod.fst).sum = m ∧ (∀ u ∈ ys, valid t u) ∧
      (∀ z, z ≤ t → (∀ u ∈ ys, ok u z) → Emb m p w.sum (blocks z w)) ∧
      ∃ xs : List (Nat × List Nat), (∀ u ∈ xs, 0 < u.1) ∧ Window.Success xs t ∧
        (xs.map (fun u => u.2.length+1)).prod ≤ (ys.map Prod.fst).prod ∧
        ∀ z, Window.Success xs z → Emb m p w.sum (blocks z w) := by
  induction w generalizing m p with
  | nil =>
    have hm : m = 0 := by
      obtain ⟨_,hf,_⟩ := h
      by_cases he : m = 0
      · exact he
      have := hf 0 (by omega)
      simp at this
    exact ⟨[],by simp [hm],by simp,fun _ _ _ => h,[],by simp,by simp [Window.Success],
      by simp, fun _ _ => h⟩
  | cons d w ih =>
    simp only [blocks,List.sum_cons] at h ⊢
    obtain ⟨k,hk,left,right,glue⟩ := Assign.split_join h
    obtain ⟨ys,hy,v,run,xs,pos,pass,prod,all⟩ := ih right
    by_cases zero : k = 0
    · subst k
      exact ⟨ys,by omega,v,fun z hz h' =>
        glue ⟨id,by simp,by simp,by simp⟩ (run z hz h'),xs,pos,pass,prod,
        fun z h' => glue ⟨id,by simp,by simp,by simp⟩ (all z h')⟩
    have kp : 0 < k := by omega
    obtain ⟨b,bv,useB⟩ := piece kp left
    obtain ⟨A,sz,_,good,useA⟩ := Single.single kp left
    have hd : 0 < d := by
      obtain ⟨_,hf,_⟩ := left
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hf 0 kp)
    let u : Piece := (k,min d (t+k),b)
    refine ⟨u::ys,?_,?_,?_,(d,A)::xs,?_,?_,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons,u];omega
    · exact List.forall_mem_cons.mpr ⟨bv,v⟩
    · intro z hz h'
      obtain ⟨l,r⟩ := List.forall_mem_cons.mp h'
      exact glue (useB z hz l) (run z hz r)
    · exact List.forall_mem_cons.mpr ⟨hd,pos⟩
    · exact List.forall_mem_cons.mpr ⟨good,pass⟩
    · simp only [List.map_cons,List.prod_cons,u]
      exact Nat.mul_le_mul sz prod
    · intro z hz
      obtain ⟨l,r⟩ := List.forall_mem_cons.mp hz
      exact glue (useA z l) (all z r)

theorem first_cover {m t : Nat} {w : List Nat} {p : Nat → Nat}
    (ht : 0 < t) (hit : Emb m p w.sum (blocks t w))
    (early : ∀ z, 0 < z → z < t → ¬ Emb m p w.sum (blocks z w)) :
    ∃ ys : List Piece, (ys.map Prod.fst).sum = m ∧ t ≤ (ys.map Prod.fst).prod ∧
      (∀ u ∈ ys, valid t u) ∧ ∀ z, 0 < z → z < t → ∃ u ∈ ys, ¬ ok u z := by
  obtain ⟨ys,hy,v,run,xs,pos,pass,prod,all⟩ := collect hit
  have h : ∃ j, Window.Success xs (1+1*j) := ⟨t-1,by rwa [show 1+1*(t-1) = t by omega]⟩
  obtain ⟨j,hj,okj⟩ := Window.progression xs 1 1 pos h
  have lower : t ≤ 1+1*j := Nat.le_of_not_gt fun hlt =>
    early _ (by omega) hlt (all _ okj)
  refine ⟨ys,hy,by omega,v,?_⟩
  intro z hz lt
  apply Classical.byContradiction
  intro bad
  exact early z hz lt (run z (by omega) (fun u hu =>
    Classical.byContradiction (fun no => bad ⟨u,hu,no⟩)))

def dominates (t : Nat) (u v : Piece) : Prop :=
  ∀ z, 0 < z → z < t → ¬ ok v z → ¬ ok u z

def maximal (t : Nat) (u : Piece) : Prop :=
  valid t u ∧ ∀ v, valid t v → v.1 = u.1 → dominates t v u → dominates t u v

private theorem improve (t : Nat) (u : Piece) (hu : valid t u) (ys : List Piece) :
    ∃ v, valid t v ∧ v.1 = u.1 ∧ dominates t v u ∧
      ∀ w ∈ ys, valid t w → w.1 = u.1 → dominates t w v → dominates t v w := by
  have trans {a b c} (h : dominates t a b) (g : dominates t b c) : dominates t a c :=
    fun z p q r => h z p q (g z p q r)
  induction ys with
  | nil => exact ⟨u,hu,rfl,fun _ _ _ h => h,by simp⟩
  | cons w ys ih =>
    obtain ⟨v,hv,eq,hvu,best⟩ := ih
    by_cases hw : valid t w ∧ w.1 = u.1 ∧ dominates t w v
    · refine ⟨w,hw.1,hw.2.1,trans hw.2.2 hvu,?_⟩
      intro a ha h e d
      rcases List.mem_cons.mp ha with rfl|ha
      · exact fun _ _ _ H => H
      · exact trans hw.2.2 (best a ha h e (trans d hw.2.2))
    · refine ⟨v,hv,eq,hvu,?_⟩
      intro a ha h e d
      rcases List.mem_cons.mp ha with rfl|ha
      · exact False.elim (hw ⟨h,e,d⟩)
      · exact best a ha h e d

theorem retain {t : Nat} {u : Piece} (hu : valid t u) :
    ∃ v, maximal t v ∧ v.1 = u.1 ∧ dominates t v u := by
  let ys : List Piece := (List.range (t+u.1+1)).flatMap fun d =>
    (List.range u.1).map fun b => (u.1,d,b)
  obtain ⟨v,hv,e,d,best⟩ := improve t u hu ys
  refine ⟨v,⟨hv,?_⟩,e,d⟩
  intro w hw eq dw
  have we := eq.trans e
  apply best w _ hw we dw
  obtain ⟨k,d,b⟩ := w
  obtain ⟨_,_,h1,h2,_⟩ := hw
  dsimp at h1 h2 we
  exact List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨b,List.mem_range.mpr (by omega),by rw [we]⟩⟩

def cover (t : Nat) (sizes : List Nat) (need : Nat → Prop) : Prop :=
  ∃ ys : List Piece, (ys.map Prod.fst).Perm sizes ∧ (∀ u ∈ ys, maximal t u) ∧
    ∀ z, need z → ∃ u ∈ ys, ¬ ok u z

private theorem reduce (t : Nat) (ys : List Piece) (h : ∀ u ∈ ys, valid t u) :
    ∃ vs : List Piece, vs.map Prod.fst = ys.map Prod.fst ∧ (∀ v ∈ vs, maximal t v) ∧
      ∀ u ∈ ys, ∃ v ∈ vs, dominates t v u := by
  induction ys with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons u ys ih =>
    obtain ⟨hu,hr⟩ := List.forall_mem_cons.mp h
    obtain ⟨v,m,e,d⟩ := retain hu
    obtain ⟨vs,eq,all,r⟩ := ih hr
    refine ⟨v::vs,by simp [e,eq],List.forall_mem_cons.mpr ⟨m,all⟩,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨v,List.mem_cons_self,d⟩
    obtain ⟨b,hb,g⟩ := r a ha
    exact ⟨b,List.mem_cons_of_mem _ hb,g⟩

theorem upper {m t : Nat} {w : List Nat} {p : Nat → Nat}
    (ht : 0 < t) (hit : Emb m p w.sum (blocks t w))
    (early : ∀ z, 0 < z → z < t → ¬ Emb m p w.sum (blocks z w)) :
    ∃ sizes : List Nat, sizes.sum = m ∧ t ≤ sizes.prod ∧ (∀ k ∈ sizes, 0 < k) ∧
      cover t sizes (fun z => 0 < z ∧ z < t) := by
  obtain ⟨ys,s,pd,valids,c⟩ := first_cover ht hit early
  obtain ⟨vs,eq,all,r⟩ := reduce t ys valids
  refine ⟨ys.map Prod.fst,s,pd,?_,vs,by rw [eq],all,?_⟩
  · intro k hk
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hk
    exact (valids u hu).1
  · intro z hz
    obtain ⟨u,hu,no⟩ := c z hz.1 hz.2
    obtain ⟨v,hv,d⟩ := r u hu
    exact ⟨v,hv,d z hz.1 hz.2 no⟩

theorem branch {t z : Nat} {sizes : List Nat} {need : Nat → Prop} (hn : need z) :
    cover t sizes need ↔ ∃ u : Piece, u.1 ∈ sizes ∧ maximal t u ∧ ¬ ok u z ∧
      cover t (sizes.erase u.1) (fun j => need j ∧ ok u j) := by
  constructor
  · rintro ⟨ys,perm,all,c⟩
    obtain ⟨u,hu,hz⟩ := c z hn
    have split := List.perm_cons_erase hu
    have pm := (split.map Prod.fst).symm.trans perm
    have mem := pm.mem_iff.mp List.mem_cons_self
    refine ⟨u,mem,all u hu,hz,ys.erase u,
      (pm.trans (List.perm_cons_erase mem)).cons_inv,fun v hv => all v (List.mem_of_mem_erase hv),?_⟩
    intro j hj
    obtain ⟨v,hv,no⟩ := c j hj.1
    exact ⟨v,(List.mem_erase_of_ne (show v ≠ u from fun h => no (h.symm ▸ hj.2))).mpr hv,no⟩
  · rintro ⟨u,mem,m,_,ys,pm,all,c⟩
    refine ⟨u::ys,(pm.cons u.1).trans (List.perm_cons_erase mem).symm,
      List.forall_mem_cons.mpr ⟨m,all⟩,?_⟩
    intro j hj
    by_cases h : ok u j
    · obtain ⟨v,hv,no⟩ := c j ⟨hj,h⟩
      exact ⟨v,List.mem_cons_of_mem _ hv,no⟩
    · exact ⟨u,List.mem_cons_self,h⟩

end Masks
