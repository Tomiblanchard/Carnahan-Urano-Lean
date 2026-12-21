module
public import Coordinates
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel

@[expose] public section


namespace MoonshineReview

variable {I K L : Type*} [Field K] [AddCommGroup L]

def Off (x t : I → K) : Prop := ∀ a : K, x ≠ a • t

theorem Off.apart {x t : I → K} (h : Off x t) : Apart x t := by
  intro a b linear
  by_contra ha
  apply h (a⁻¹ * -b)
  funext j
  rw [Pi.smul_apply,smul_eq_mul,mul_assoc,neg_mul,
    ← eq_neg_of_add_eq_zero_left (linear j),inv_mul_cancel_left₀ ha]

theorem Off.flip {x t : I → K} (h : Off t x) (hx : x ≠ 0) : Off x t := by
  intro a e
  by_cases ha : a = 0
  · rw [ha,zero_smul] at e
    exact hx e
  · apply h a⁻¹
    rw [e,inv_smul_smul₀ ha]

/-- At most three labels enter a detour. Four independent short directions suffice. -/
theorem spare (f : Fin 4 → (I → K)) (q : Fin 4 → I)
    (probe : ∀ i j, f i (q j) = if i=j then 1 else 0)
    (x a t : I → K) :
    ∃ i, Off (x+f i) a ∧ Off (x+f i+a) t ∧ Off (f i) (a+x+t) := by
  classical
  let F : Finset (I → K) := {x,a,t}
  let B := Submodule.span K (F : Set (I → K))
  have hx : x ∈ B := Submodule.subset_span (by simp [F])
  have ha : a ∈ B := Submodule.subset_span (by simp [F])
  have ht : t ∈ B := Submodule.subset_span (by simp [F])
  have exists_out : ∃ i, f i ∉ B := by
    by_contra! full
    let g (i : Fin 4) : B := ⟨f i,full i⟩
    have lin : LinearIndependent K g := by
      rw [Fintype.linearIndependent_iff]
      intro r e i
      have e' := congrArg B.subtype e
      have e'' := congrFun (show ∑ j, r j • f j = 0 by simpa [g] using e') (q i)
      simpa [Finset.sum_apply,probe] using e''
    have low := LinearIndependent.fintype_card_le_finrank lin
    rw [Fintype.card_fin] at low
    have up : Module.finrank K B ≤ F.card := by
      simpa using finrank_span_le_card (R:=K) (F : Set (I → K))
    have card : F.card ≤ 3 := by
      dsimp [F]
      exact (Finset.card_insert_le ..).trans
        (Nat.succ_le_succ ((Finset.card_insert_le ..).trans
          (Nat.succ_le_succ (le_of_eq (Finset.card_singleton ..)))))
    omega
  obtain ⟨i,hi⟩ := exists_out
  refine ⟨i,?_,?_,?_⟩
  · intro b h
    exact hi ((B.add_mem_iff_right hx).mp (h ▸ B.smul_mem b ha))
  · intro b h
    have hh : x+f i+a ∈ B := by rw [h]; exact B.smul_mem b ht
    exact hi ((B.add_mem_iff_right hx).mp ((B.add_mem_iff_left ha).mp hh))
  · intro b h
    apply hi
    rw [h]
    exact B.smul_mem b (B.add_mem (B.add_mem ha hx) ht)

theorem return_step {x t : I → K} (h : Off x t) : Off (x+t) (-t) := by
  intro a eq
  apply h (-a-1)
  calc
    x = (x+t)-t := by abel
    _ = (-a-1) • t := by rw [eq]; module

theorem reach
    (label : L →+ (I → K)) (S : L → Prop) (neg : ∀ x, S x → S (-x))
    (spokes : Fin 4 → L) (q : Fin 4 → I)
    (mem : ∀ i, S (spokes i))
    (probe : ∀ i j, label (spokes i) (q j) = if i=j then 1 else 0)
    (P : L → Prop) (base : ∀ t, S t → P t)
    (next : ∀ x t, P x → S t → Apart (label x) (label t) → P (x+t))
    (word : List L) (hw : ∀ x ∈ word, S x) :
    ∀ t, S t → label (word.sum + t) ≠ 0 → P (word.sum+t) := by
  induction word with
  | nil =>
    intro t st _
    simpa using base t st
  | cons a rest ih =>
    intro t st hn
    let m := rest.sum
    let d := a + m + t
    change label d ≠ 0 at hn
    change P d
    obtain ⟨i,first,second,third⟩ :=
      spare (fun i => label (spokes i)) q probe (label m) (label a) (label t)
    let c := spokes i
    have fst : Off (label (m+c)) (label a) := by
      rw [map_add]; exact first
    have snd : Off (label (m+c+a)) (label t) := by
      rw [map_add,map_add]; exact second
    have thd : Off (label c) (label d) := by
      dsimp [d]; rw [map_add,map_add]; exact third
    have last : Apart (label (m+c+a+t)) (label (-c)) := by
      rw [show m+c+a+t = d+c by dsimp [d]; abel,map_add,map_neg]
      exact (return_step (thd.flip hn)).apart
    have hm : label (m+c) ≠ 0 := by simpa using fst 0
    have start := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) c (mem i) hm
    have via := next (m+c) a start (hw a List.mem_cons_self) fst.apart
    have via' := next _ t via st snd.apart
    have via'' := next _ (-c) via' (neg c (mem i)) last
    rwa [show m+c+a+t+ -c=d by dsimp [d]; abel] at via''


theorem each_target
    (lab lab' : L →+ (I → K)) (S : L → Prop) (neg : ∀ x, S x → S (-x))
    (words : ∀ y : L, ∃ w : List L, (∀ t ∈ w, S t) ∧ w.sum = y)
    (spokes : Fin 4 → L) (q : Fin 4 → I) (mem : ∀ i, S (spokes i))
    (probe : ∀ i j, lab (spokes i) (q j) = if i=j then 1 else 0)
    (probe' : ∀ i j, lab' (spokes i) (q j) = if i=j then 1 else 0)
    (P : L → Prop) (base : ∀ t, S t → P t)
    (step : ∀ x t, P x → S t →
       (Apart (lab x) (lab t) ∨ Apart (lab' x) (lab' t) ∨
       ((∀ i, lab x i = -lab t i) ∧ (∀ j, lab' x j = -lab' t j))) → P (x+t))
    (y : L) : P y := by
  have plain (z : L) (hz : lab z ≠ 0) : P z := by
    obtain ⟨w,hw,eq⟩ := words (z-spokes 0)
    have endpt : w.sum + spokes 0 = z := by rw [eq,sub_add_cancel]
    rw [← endpt]
    exact reach lab S neg spokes q mem probe P base
      (fun x a h ha e => step x a h ha (Or.inl e)) w hw (spokes 0) (mem 0)
      (by rwa [endpt])
  by_cases hy : lab y = 0
  · obtain ⟨i,h,-⟩ := spare (fun i => lab' (spokes i)) q probe' 0 (lab' y) 0
    rw [zero_add] at h
    have nonzero : lab (y-spokes i) ≠ 0 := by
      intro e
      have hi := congrFun e (q i)
      simp [hy,probe] at hi
    have progress := plain _ nonzero
    rw [← sub_add_cancel y (spokes i)]
    apply step _ _ progress (mem i)
    by_cases hy' : lab' y = 0
    · right; right; simp [hy,hy']
    · right; left
      apply Off.apart
      intro a eq
      rw [map_sub] at eq
      apply h.flip hy' (a+1)
      rw [sub_eq_iff_eq_add.mp eq,add_smul,one_smul]
  · exact plain y hy

#print axioms Off.apart
#print axioms spare
#print axioms return_step
#print axioms reach
#print axioms each_target
end MoonshineReview
