module
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section


/- Projection on a graded Heisenberg representation. The last theorem
   uses only the grading, oscillators and degree-zero stability on the chosen
   submodule. It derives the required brackets and kills all nonzero tails.
   The VOA identifications of these operators are in the written proof. -/
namespace MoonshineReview
open Finset
open scoped Classical

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A] [DecidableEq I]

def band (K : Type*) [Field K] [Algebra K A] (s : Finset ℤ)
    (a : ℕ) (f : ℤ → A) : A := ∑ n ∈ s, (n : K)^a • f n

def entry (H : ℤ → I → I → A) (i j : I) (n : ℤ) := H n i j

/-- Either an off-diagonal unit or a diagonal difference. -/
def cut (H : ℤ → I → I → A) (i j k : I) (n : ℤ) :=
  H n i j - if i = j then H n k k else 0

theorem band_step (s : Finset ℤ) (a : ℕ) (f g h : ℤ → A)
    (br : ∀ n ∈ s, ∀ m ∈ s,
      f n * g m - g m * f n = if n = m then (n : K) • h n else 0) :
    band K s 0 f * band K s a g - band K s a g * band K s 0 f =
      band K s (a+1) h := by
  simp only [band, pow_zero, one_smul]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Eq.trans (Finset.sum_eq_single_of_mem n hn ?_)
  · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub,
        br n hn n hn, ite_eq_left rfl, smul_smul, pow_succ]
  · intro m hm hmn
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub,
        br n hn m hm, ite_eq_right (Ne.symm hmn), smul_zero]

theorem all_bands (S : Subalgebra K A) (s : Finset ℤ) (H : ℤ → I → I → A)
    (enough : ∀ i j : I, ∃ k, i ≠ k ∧ j ≠ k)
    (initial : ∀ i j k, i ≠ k → j ≠ k → band K s 0 (cut H i j k) ∈ S)
    (br : ∀ i j k, i ≠ k → j ≠ k → ∀ n ∈ s, ∀ m ∈ s,
      H n i k * H m k j - H m k j * H n i k =
        if n = m then (n : K) • cut H i j k n else 0)
    (a : ℕ) : ∀ i j k, i ≠ k → j ≠ k → band K s a (cut H i j k) ∈ S := by
  induction a with
  | zero => exact initial
  | succ a ih =>
    intro i j k hik hjk
    obtain ⟨u, hiu, hku⟩ := enough i k
    obtain ⟨v, hkv, hjv⟩ := enough k j
    have left := initial i k u hiu hku
    have right := ih k j v hkv hjv
    have e := band_step (K := K) s a (entry H i k) (entry H k j)
      (cut H i j k) (br i j k hik hjk)
    rw [← e]
    have h₁ : cut H i k u = entry H i k := by ext n; simp [cut, entry, hik]
    have h₂ : cut H k j v = entry H k j := by ext n; simp [cut, entry, Ne.symm hjk]
    rw [h₁] at left
    rw [h₂] at right
    exact S.sub_mem (S.mul_mem left right) (S.mul_mem right left)

theorem twelve : ∀ i j : Fin 12, ∃ k, i ≠ k ∧ j ≠ k := by decide


private theorem filter_scalar (p : ℕ) [ExpChar K p] (hp : 1 < p) (n : ℤ)
    (nz : (n : K) ≠ 0) : (n : K)^(p-1) = 1 := by
  have hf : (n : K)^p = (n : K) := map_intCast (frobenius K p) n
  apply mul_right_cancel₀ nz
  rw [← pow_succ, Nat.sub_add_cancel (le_of_lt hp), hf, one_mul]

theorem retained (S : Subalgebra K A) (s : Finset ℤ) (p : ℕ) [ExpChar K p]
    (hp : 1 < p) (f : ℤ → A) (start : band K s 0 f ∈ S)
    (late : band K s (p-1) f ∈ S) :
    ∑ n ∈ s with ((n : ℤ) : K) = 0, f n ∈ S := by
  classical
  have iden : (∑ n ∈ s with ((n : ℤ) : K) = 0, f n) =
      band K s 0 f - band K s (p-1) f := by
    rw [Finset.sum_filter, band, band, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro n _
    by_cases hn : (n : K) = 0
    · simp [hn,zero_pow (show p-1 ≠ 0 by omega)]
    · simp [hn,filter_scalar p hp n hn]
  rw [iden]
  exact S.sub_mem start late

theorem commute_pow_sum {p : ℕ} [ExpChar A p] (b : ℕ) (s : Finset ℤ) (f : ℤ → A)
    (comm : ∀ n ∈ s, ∀ m ∈ s, Commute (f n) (f m)) :
    (∑ n ∈ s, f n)^(p^b) = ∑ n ∈ s, (f n)^(p^b) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero b (show p ≠ 0 from expChar_ne_zero A p))]
  | @insert a s ha ih =>
    have rest := Finset.subset_insert a s
    have hh : Commute (f a) (∑ i ∈ s, f i) :=
      Commute.sum_right s f _ (fun i hi => comm a (mem_insert_self ..) i (rest hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_expChar_pow_of_commute p b hh,
      ih (fun i hi j hj => comm i (rest hi) j (rest hj))]

theorem extract (S : Subalgebra K A) (s : Finset ℤ) (hz : 0 ∈ s) (p : ℕ)
    [ExpChar K p] [ExpChar A p] (hp : 1 < p) (b : ℕ)
    (f : ℤ → A) (start : band K s 0 f ∈ S) (late : band K s (p-1) f ∈ S)
    (comm : ∀ n ∈ s, (n : K) = 0 → ∀ m ∈ s, (m : K) = 0 → Commute (f n) (f m))
    (lower : ∀ n ∈ s, (n : K) = 0 → n ≠ 0 → f n ^ (p^b) = 0) :
    f 0 ^ (p^b) ∈ S := by
  classical
  have e := pow_mem (retained S s p hp f start late) (p^b)
  have hh : ∀ n ∈ s.filter (fun n : ℤ => (n : K) = 0), ∀ m ∈ s.filter (fun n : ℤ => (n : K) = 0),
       Commute (f n) (f m) := by
    intro n hn m hm
    simp only [mem_filter] at hn hm
    exact comm n hn.1 hn.2 m hm.1 hm.2
  rw [commute_pow_sum b _ _ hh, Finset.sum_eq_single_of_mem 0] at e
  · exact e
  · exact mem_filter.mpr ⟨hz, Int.cast_zero⟩
  · intro n hn hn0
    exact lower n (mem_filter.mp hn).1 (mem_filter.mp hn).2 hn0


/-- The elementary signed contraction. Apply on the full space before
    restricting the mode products to a single weight. -/
theorem contraction (u v x y : A) (r t : K)
    (ux : Commute u x) (vy : Commute v y)
    (vx : v*x-x*v = r • (1:A)) (yu : y*u-u*y = t • (1:A)) :
    (u*v)*(x*y)-(x*y)*(u*v) = r • (u*y) - t • (x*v) := by
  have a : (u*v)*(x*y) = (u*x)*(v*y)+r • (u*y) := by
    calc
      _ = u*(v*x)*y := by simp only [mul_assoc]
      _ = _ := by
        rw [sub_eq_iff_eq_add'.mp vx, mul_add, add_mul, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, mul_one]
        simp only [mul_assoc]
  have b : (x*y)*(u*v) = (x*u)*(y*v)+t • (x*v) := by
    calc
      _ = x*(y*u)*v := by simp only [mul_assoc]
      _ = _ := by
        rw [sub_eq_iff_eq_add'.mp yu, mul_add, add_mul, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, mul_one]
        simp only [mul_assoc]
  rw [a,b,ux.eq,vy.eq,add_sub_add_left_eq_sub]

theorem nil_products {p : ℕ} [ExpChar A p] (b : ℕ)
    (u v x y : A) (uv : Commute u v) (xy : Commute x y)
    (both : Commute (u*v) (x*y)) (hv : v^(p^b) = 0) (hy : y^(p^b) = 0) :
    (u*v-x*y)^(p^b) = 0 := by
  rw [sub_pow_expChar_pow_of_commute p b both,uv.mul_pow,xy.mul_pow,hv,hy,mul_zero,mul_zero,sub_self]

theorem projected_test (S : Subalgebra K A) (s : Finset ℤ) (hz : 0 ∈ s)
    (p : ℕ) [ExpChar K p] [ExpChar A p] (hp : 1 < p) (b : ℕ)
    (H : ℤ → Fin 12 → Fin 12 → A)
    (initial : ∀ i j k, i ≠ k → j ≠ k → band K s 0 (cut H i j k) ∈ S)
    (br : ∀ i j k, i ≠ k → j ≠ k → ∀ n ∈ s, ∀ m ∈ s,
      H n i k * H m k j - H m k j * H n i k =
        if n = m then (n : K) • cut H i j k n else 0)
    (i j k : Fin 12) (hi : i ≠ k) (hj : j ≠ k)
    (comm : ∀ n ∈ s, (n : K) = 0 → ∀ m ∈ s, (m : K) = 0 →
      Commute (cut H i j k n) (cut H i j k m))
    (lower : ∀ n ∈ s, (n : K) = 0 → n ≠ 0 → cut H i j k n ^ (p^b) = 0) :
    cut H i j k 0 ^ (p^b) ∈ S :=
  extract S s hz p hp b _ (initial i j k hi hj)
    (all_bands S s H twelve initial br (p-1) i j k hi hj) comm lower


/-- Operators x n i = u_i(-n) and y n j = v_j(n) on the whole space. -/
def normal (x y : ℤ → I → A) (n : ℤ) (i j : I) :=
  if n < 0 then y n j * x n i else x n i * y n j

theorem signed_bracket (x y : ℤ → I → A)
    (xx : ∀ n i m j, Commute (x n i) (x m j))
    (yy : ∀ n i m j, Commute (y n i) (y m j))
    (yx : ∀ n i m j, y n i * x m j - x m j * y n i =
      (if n = m ∧ i = j then (n:K) else 0) • (1:A))
    (i j k : I) (hi : i ≠ k) (hj : j ≠ k) (n m : ℤ) :
    normal x y n i k * normal x y m k j - normal x y m k j * normal x y n i k =
      if n = m then (n:K) • cut (normal x y) i j k n else 0 := by
  have off (a b : I) (hab : a ≠ b) (l : ℤ) : normal x y l a b = x l a * y l b := by
    have eq := yx l b l a
    simp [Ne.symm hab] at eq
    unfold normal
    split
    · exact sub_eq_zero.mp eq
    · rfl
  have on (a : I) (l : ℤ) :
      normal x y l a a = x l a * y l a + (if l < 0 then (l:K) else 0) • (1:A) := by
    have eq := yx l a l a
    simp only [and_self] at eq
    by_cases hl : l < 0
    · simp only [normal,ite_eq_left hl]
      exact sub_eq_iff_eq_add'.mp eq
    · simp [normal,hl]
  rw [off _ _ hi,off _ _ hj.symm,
      contraction _ _ _ _ _ _ (xx n i m k) (yy n k m j) (yx n k m k) (yx m j n i)]
  by_cases nm : n=m
  · subst m
    by_cases ij : i=j
    · subst j
      simp [cut,on,smul_sub]
    · simp [cut,ij,Ne.symm ij,off i j ij]
  · simp [nm,Ne.symm nm]

section Graded
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Work on the entire graded space. A submodule of one weight need only
    be closed under the degree-zero test operators at that weight. -/
def stableOps (W : Submodule K V) : Subalgebra K (Module.End K V) where
  carrier := {f | ∀ v ∈ W, f v ∈ W}
  algebraMap_mem' r v hv := by simpa using W.smul_mem r hv
  add_mem' hf hg v hv := W.add_mem (hf v hv) (hg v hv)
  mul_mem' hf hg v hv := hf _ (hg v hv)
  zero_mem' v _ := W.zero_mem
  one_mem' v hv := hv

private theorem low_power (G : ℤ → Submodule K V) (below : ∀ j < 0, G j = ⊥)
    (h : ℤ) (v : V) (hv : v ∈ G h) (k : ℕ) (hk : h < (k:ℤ))
    (a : Module.End K V) (d : ℤ) (hd : d < 0)
    (motion : ∀ l w, w ∈ G l → a w ∈ G (l+d)) :
    (a^k) v = 0 := by
  have shift (n : ℕ) : (a^n) v ∈ G (h+(n:ℤ)*d) := by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact motion _ _ ih
  have bound : (k:ℤ)*d ≤ (k:ℤ)*(-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have low := shift k
  rw [below _ (by rw [mul_neg_one] at bound; omega), Submodule.mem_bot] at low
  exact low

/-- x n raises the weight by n. y n lowers it by n. -/
structure Oscillators (G : ℤ → Submodule K V) (x y : ℤ → I → Module.End K V) : Prop where
  below : ∀ j < 0, G j = ⊥
  left : ∀ n i l v, v ∈ G l → x n i v ∈ G (l+n)
  right : ∀ n i l v, v ∈ G l → y n i v ∈ G (l+ -n)
  xx : ∀ n i m j, Commute (x n i) (x m j)
  yy : ∀ n i m j, Commute (y n i) (y m j)
  yx : ∀ n i m j, y n i * x m j - x m j * y n i =
      (if n = m ∧ i = j then (n:K) else 0) • (1:Module.End K V)

variable {G : ℤ → Submodule K V} {x y : ℤ → I → Module.End K V}

private theorem Oscillators.zeroComm (H : Oscillators G x y)
    (n m : ℤ) (i j : I) (hn : (n:K) = 0) : Commute (y n i) (x m j) := by
  apply sub_eq_zero.mp
  simpa [hn] using H.yx n i m j

private theorem Oscillators.terms (H : Oscillators G x y)
    (n m : ℤ) (hn : (n:K) = 0) (hm : (m:K) = 0)
    (i j r t : I) : Commute (normal x y n i j) (normal x y m r t) := by
  have a := H.xx n i m r
  have b := (H.zeroComm m n t i hm).symm
  have c := H.zeroComm n m j r hn
  have d := H.yy n j m t
  unfold normal
  split <;> split
  · exact (d.mul_right c).mul_left (b.mul_right a)
  · exact (c.mul_right d).mul_left (a.mul_right b)
  · exact (b.mul_right a).mul_left (d.mul_right c)
  · exact (a.mul_right b).mul_left (c.mul_right d)

private theorem Oscillators.tail (H : Oscillators G x y)
    (h : ℤ) (v : V) (hv : v ∈ G h) (k : ℕ) (hk : h < (k:ℤ))
    (n : ℤ) (hn : (n:K) = 0) (nz : n ≠ 0)
    (i j : I) : ((normal x y n i j)^k) v = 0 := by
  have c := H.zeroComm n n j i hn
  unfold normal
  split
  · rename_i lt
    rw [c.mul_pow, mul_apply_eq_comp,low_power G H.below h v hv k hk _ n lt (H.left n i),map_zero]
  · rw [c.symm.mul_pow, mul_apply_eq_comp,
        low_power G H.below h v hv k hk _ (-n) (by omega) (H.right n j),map_zero]

theorem from_grading {u w : ℤ → Fin 12 → Module.End K V}
    (H : Oscillators G u w) (p : ℕ) [ExpChar K p] [ExpChar (Module.End K V) p]
    (hp : 1 < p) (b : ℕ) (h : ℤ) (hb : h < ((p^b:ℕ):ℤ))
    (s : Finset ℤ) (hz : 0 ∈ s) (W : Submodule K V) (hw : W ≤ G h)
    (initial : ∀ i j k, i ≠ k → j ≠ k → ∀ v ∈ W,
        band K s 0 (cut (normal u w) i j k) v ∈ W)
    (i j k : Fin 12) (hi : i ≠ k) (hj : j ≠ k)
    (v : V) (hv : v ∈ W) :
    ((cut (normal u w) i j k 0)^(p^b)) v ∈ W := by
  let f := cut (normal u w) i j k
  let S := stableOps W
  have hs (a b c : Fin 12) (ha : a ≠ c) (hb' : b ≠ c) :
      band K s 0 (cut (normal u w) a b c) ∈ S := initial a b c ha hb'
  have high := all_bands S s (normal u w) twelve hs
    (fun i j k hi hj n _ m _ => signed_bracket u w H.xx H.yy H.yx i j k hi hj n m)
    (p-1) i j k hi hj
  let z := s.filter fun n : ℤ => (n:K) = 0
  have at_zero : (0:ℤ) ∈ z := mem_filter.mpr ⟨hz,Int.cast_zero⟩
  have main : ∑ n ∈ z, f n ∈ S := retained S s p hp f (hs i j k hi hj) high
  have hcomm : ∀ n ∈ z, ∀ m ∈ z, Commute (f n) (f m) := by
    intro n nm m mm
    have aux := H.terms n m (mem_filter.mp nm).2 (mem_filter.mp mm).2
    by_cases ij : i=j
    · simp only [f,cut,ite_eq_left ij]
      exact ((aux i j i j).sub_right (aux i j k k)).sub_left
        ((aux k k i j).sub_right (aux k k k k))
    · simpa [f,cut,ij] using aux i j i j
  have hv' : ((∑ n ∈ z, f n)^(p^b)) v ∈ W := (S.pow_mem main (p^b)) v hv
  rw [commute_pow_sum b z f hcomm, LinearMap.sum_apply, Finset.sum_eq_single_of_mem 0 at_zero] at hv'
  · exact hv'
  · intro n nm nz
    have hn : (n:K) = 0 := (mem_filter.mp nm).2
    have term := H.tail h v (hw hv) (p^b) hb n hn nz
    by_cases ij : i=j
    · simp only [f,cut,ite_eq_left ij]
      rw [sub_pow_expChar_pow_of_commute p b (H.terms n n hn hn i j k k),
          LinearMap.sub_apply,term,term,sub_zero]
    · simpa [f,cut,ij] using term i j

end Graded
#print axioms contraction
#print axioms signed_bracket
#print axioms band_step
#print axioms all_bands
#print axioms twelve
#print axioms retained
#print axioms commute_pow_sum
#print axioms extract
#print axioms nil_products
#print axioms projected_test
#print axioms from_grading
end MoonshineReview
