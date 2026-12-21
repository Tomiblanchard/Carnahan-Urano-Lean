module
public import SignedModes
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Tactic.Module
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section


namespace MoonshineReview
variable {I K : Type*} [Field K]

/-- Indistinguishability by the off-diagonal units and diagonal differences. -/
structure Hidden (x y u v : I → K) : Prop where
  off : ∀ i j, i ≠ j → x i * y j = u i * v j
  diag : ∀ i j, x i * y i - x j * y j = u i * v i - u j * v j

private def det₃ (a b c d e f g h i : K) :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

private theorem low_rank (x y u v : I → K) (i j k : I) :
    let m : I → I → K := fun r s => x r * y s - u r * v s
    det₃ (m i i) (m i j) (m i k) (m j i) (m j j) (m j k) (m k i) (m k j) (m k k) = 0 := by
  simp only [det₃]
  ring

theorem no_hidden_scalar {x y u v : I → K}
    (size : ∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k) (h : Hidden x y u v) :
    ∀ a b, x a * y b = u a * v b := by
  obtain ⟨i,j,k,ij,ik,jk⟩ := size
  let D := x i * y i - u i * v i
  have same (a : I) : x a * y a - u a * v a = D := by
    dsimp [D]
    linear_combination h.diag a i
  have off (a b : I) (ne : a ≠ b) : x a * y b - u a * v b = 0 := sub_eq_zero.mpr (h.off a b ne)
  have z := low_rank x y u v i j k
  dsimp only at z
  rw [same i, same j, same k, off i j ij, off j i ij.symm, off i k ik, off k i ik.symm,
       off j k jk, off k j jk.symm] at z
  have hzero : D = 0 := by
    simp [det₃] at z
    exact z
  intro a b
  by_cases ab : a = b
  · subst b; exact sub_eq_zero.mp ((same a).trans hzero)
  · exact h.off _ _ ab

/-- A directed independence test. The two coordinates can split over a prime. -/
def Apart (x t : I → K) : Prop :=
  ∀ a b : K, (∀ i, a*x i + b*t i = 0) → a=0

def shift (x t : I → K) (a : K) (i : I) := x i + a * t i

private theorem first {x y t u : I → K} {a b : K}
    (ind : Apart x t) (hu : ∃ i, u i ≠ 0) (hb : b ≠ 1)
    (same : ∀ i j, shift x t 1 i * shift y u 1 j = shift x t a i * shift y u b j) :
    False := by
  obtain ⟨j, uj⟩ := hu
  apply mul_ne_zero (sub_ne_zero.mpr (Ne.symm hb)) uj
  apply ind _ ((1-a)*y j+(1-a*b)*u j)
  intro i
  have h := same i j
  unfold shift at h
  linear_combination h

/-- No collision with a nonaligned rotation, including a last step to zero. -/
theorem aligned (x y t u : I → K) (a b : K)
    (size : ∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k)
    (ha : a ≠ 1) (hb : b ≠ 1) (ht : ∃ i, t i ≠ 0) (hu : ∃ i, u i ≠ 0)
    (ok : Apart x t ∨ Apart y u ∨ ((∀ i, x i = -t i) ∧ (∀ j, y j = -u j))) :
    ¬Hidden (shift x t 1) (shift y u 1) (shift x t a) (shift y u b) := by
  intro h
  have eq := no_hidden_scalar size h
  rcases ok with ind|ind|⟨hx,hy⟩
  · exact first ind hu hb eq
  · exact first ind ht ha (a := b) fun i j => by
      rw [mul_comm,eq,mul_comm]
  · obtain ⟨i, hi⟩ := ht
    obtain ⟨j, hj⟩ := hu
    have z := eq i j
    simp only [shift,hx,hy,one_mul,neg_add_cancel,zero_mul] at z
    apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha) hi) (mul_ne_zero (sub_ne_zero.mpr hb) hj)
    linear_combination -z


/-- Raising scalar tests to a prime power loses no distinctions. -/
theorem raised {p : ℕ} [ExpChar K p] (b : ℕ) {x y : K} (h : x ≠ y) :
    x^(p^b) ≠ y^(p^b) := by
  intro eq
  have h₁ : (x-y)^(p^b) = 0 := by
    rw [sub_pow_expChar_pow_of_commute p b (Commute.all x y),eq,sub_self]
  exact pow_ne_zero _ (sub_ne_zero.mpr h) h₁

/-- Project an orbit sum by two, possibly different, separating tests. -/
theorem select_one {V : Type*} [AddCommGroup V] [Module K V]
    (W : Submodule K V) (g h : V →ₗ[K] V) (u v w : V)
    (a b c d e : K) (ab : a ≠ b) (de : d ≠ e)
    (gu : g u = a • u) (gv : g v = b • v) (gw : g w = c • w)
    (hu : h u = d • u) (hw : h w = e • w)
    (pg : ∀ t ∈ W, g t ∈ W) (ph : ∀ t ∈ W, h t ∈ W)
    (s : u + v + w ∈ W) : u ∈ W := by
  have s₁ := W.sub_mem (pg _ s) (W.smul_mem b s)
  have s₂ : (a-b) • u + (c-b) • w ∈ W := by
    convert s₁ using 1
    rw [map_add,map_add,gu,gv,gw]
    module
  have s₃ := W.sub_mem (ph _ s₂) (W.smul_mem e s₂)
  have s₄ : ((a-b)*(d-e)) • u ∈ W := by
    convert s₃ using 1
    rw [map_add,map_smul,map_smul,hu,hw]
    module
  have nz := mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr de)
  simpa only [inv_smul_smul₀ nz] using W.smul_mem ((a-b)*(d-e))⁻¹ s₄

section Selection
variable {V : Type*} [AddCommGroup V] [Module K V]
local notation "Ix" => Fin 12

/-- The aligned and the two undesired orbit sums may have arbitrary oscillator
    parts. Only the eigenvalues of the two zero modes are specified on their
    individual summands. -/
def OrbitAt (u w : ℤ → Ix → Module.End K V) (x y : Ix → K) (v : V) : Prop :=
  ∃ (f : Fin 3 → V) (a b : Fin 3 → K), v = ∑ i, f i ∧
    (∀ i, a i * b i = 1) ∧
    (∀ i j, u 0 j (f i) = (a i * y j) • f i) ∧
    (∀ i j, w 0 j (f i) = (b i * x j) • f i)

private def readAt (x y : Ix → K) (i j k : Ix) :=
  x j * y i - if i = j then x k * y k else 0

private theorem find_test {x y t r : Ix → K} (hn : ¬ Hidden x y t r) :
    ∃ i j k : Ix, i ≠ k ∧ j ≠ k ∧ readAt x y i j k ≠ readAt t r i j k := by
  by_contra! h
  apply hn
  constructor
  · intro i j ij
    obtain ⟨k, hj, hi⟩ := twelve j i
    simpa [readAt,Ne.symm ij] using h j i k hj hi
  · intro i j
    by_cases ij : i=j
    · simp [ij]
    · simpa [readAt] using h i i j ij ij

private theorem OrbitAt.read {u w : ℤ → Ix → Module.End K V}
    {x y : Ix → K} {v : V} (e : OrbitAt u w x y v)
    (i j k : Ix) (d : ℕ) :
    ((cut (normal u w) i j k 0)^d) v = (readAt x y i j k)^d • v := by
  have pair (r s : Ix) : normal u w 0 r s v = (x s * y r) • v := by
    obtain ⟨f,a,b,h,inv,hu,hw⟩ := e
    rw [h,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [normal,lt_self_iff_false,↓reduceIte,mul_apply_eq_comp,hw,map_smul,hu,smul_smul]
    rw [show b l * x s * (a l * y r) = x s * y r by
      calc
        _ = a l * b l * (x s * y r) := by ring
        _ = _ := by rw [inv,one_mul]]
  have line : cut (normal u w) i j k 0 v = readAt x y i j k • v := by
    by_cases e : i=j
    · simp [cut,readAt,e,pair,sub_smul]
    · simp [cut,readAt,e,pair]
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,line,smul_smul,pow_succ]

theorem isolate_step {u w : ℤ → Ix → Module.End K V}
    {G : ℤ → Submodule K V} (H : Oscillators G u w)
    (p : ℕ) [ExpChar K p] [ExpChar (Module.End K V) p]
    (hp : 1 < p) (b : ℕ) (h : ℤ) (hb : h < ((p^b:ℕ):ℤ))
    (s : Finset ℤ) (hz : 0 ∈ s) (W : Submodule K V) (hw : W ≤ G h)
    (initial : ∀ i j k, i ≠ k → j ≠ k → ∀ v ∈ W,
        band K s 0 (cut (normal u w) i j k) v ∈ W)
    (x y t r : Ix → K) (a c : K) (ha : a ≠ 1) (hc : c ≠ 1)
    (ht : ∃ i, t i ≠ 0) (hr : ∃ i, r i ≠ 0)
    (ok : Apart x t ∨ Apart y r ∨ ((∀ i, x i = -t i) ∧ (∀ j, y j = -r j)))
    (v₀ v₁ v₂ : V)
    (o₀ : OrbitAt u w (shift x t 1) (shift y r 1) v₀)
    (o₁ : OrbitAt u w (shift x t a) (shift y r c) v₁)
    (o₂ : OrbitAt u w (shift x t c) (shift y r a) v₂)
    (total : v₀ + v₁ + v₂ ∈ W) : v₀ ∈ W := by
  have sz : ∃ i j k : Ix, i ≠ j ∧ i ≠ k ∧ j ≠ k := ⟨0,1,2,by decide⟩
  obtain ⟨i,j,k,hi,hj,ne⟩ := find_test (aligned x y t r a c sz ha hc ht hr ok)
  obtain ⟨m,n,l,hm,hn,ne'⟩ := find_test (aligned x y t r c a sz hc ha ht hr ok)
  exact select_one W _ _ v₀ v₁ v₂ _ _ _ _ _ (raised (p:=p) b ne) (raised (p:=p) b ne')
    (o₀.read i j k (p^b)) (o₁.read i j k (p^b)) (o₂.read i j k (p^b))
    (o₀.read m n l (p^b)) (o₂.read m n l (p^b))
    (fun v h' => from_grading H p hp b h hb s hz W hw initial i j k hi hj v h')
    (fun v h' => from_grading H p hp b h hb s hz W hw initial m n l hm hn v h') total

end Selection

#print axioms no_hidden_scalar
#print axioms aligned
#print axioms raised
#print axioms select_one
#print axioms isolate_step
end MoonshineReview
