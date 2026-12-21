module
/- Reduction at a later inverter. The earlier operations may be arbitrary
   commuting involutions centralizing the order-three map. Lean 4.37. -/
public import Permutation

@[expose] public section


noncomputable section
open LinearMap
namespace IntegralMoonshine
variable {k V W I : Type} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {n : Nat}

/-- The common part U is the image of 1+r+r^2 on F. The first
    inverter occurs at t. All maps hold on the full space. -/
structure Link (F : Family k V n) (U : Family k W n) (t : Fin n) where
  r : Op k V
  i : W →ₗ[k] V
  p : V →ₗ[k] W
  cube : ∀ x, r (r (r x)) = x
  back : ∀ x, p (i x) = x
  proj : ∀ x, i (p x) = x + (r x + r (r x))
  same : ∀ j x, F.op j (i x) = i (U.op j x)
  early : ∀ j, j < t → ∀ x, r (F.op j x) = F.op j (r x)
  turn : ∀ x, F.op t (r (F.op t x)) = r (r x)

namespace Link
variable {F : Family k V n} {U : Family k W n} {t : Fin n}

def ofFixed (hk : (2 : k) = 0)
    (r : Op k V) (R : Fixed r (F.op t) (U.op t))
    (hr : ∀ x, r (r (r x)) = x)
    (h : ∀ j x, F.op j (R.embed x) = R.embed (U.op j x))
    (before : ∀ j, j < t → ∀ x, r (F.op j x) = F.op j (r x))
    (swap : ∀ x, F.op t (r (F.op t x)) = r (r x)) : Link F U t :=
  let p := (R.averaging hr).choose
  have hp := (R.averaging hr).choose_spec
  ⟨r,R.embed,p,hr, fun x => by
    apply R.mono
    rw [hp,R.fixed,R.fixed,twice hk,add_zero],hp,h,before,swap⟩

theorem mono (B : Link F U t) : Function.Injective B.i :=
  Function.LeftInverse.injective B.back

def key (B : Link F U t) (hk : (2 : k) = 0) :
    Fixed B.r (F.op t) (U.op t) where
  embed := B.i
  mono := B.mono
  fixed x := by
    have m (v) : B.r (B.i (B.p v)) = B.i (B.p v) := by
      rw [B.proj,map_add,map_add,B.cube]
      abel
    simpa only [B.back] using m (B.i x)
  full x h := ⟨B.p x, by rw [B.proj,h,h,twice hk,add_zero]⟩
  comm := B.same t

/-- Passing a first centralizer through the common projector. -/
def drop (hk : (2 : k) = 0) {A : Family k V (n+1)} {D : Family k W (n+1)}
    {s : Fin n} (B : Link A D s.succ) :
    Link (A.tail hk (A.fstModel hk)) (D.tail hk (D.fstModel hk)) s := by
  let S := A.fstModel hk
  let T := D.fstModel hk
  have hr := B.early 0 (Fin.succ_pos s)
  have hi (x) : B.i (D.op 0 x) = A.op 0 (B.i x) := (B.same 0 x).symm
  have hp (x) : B.p (A.op 0 x) = D.op 0 (B.p x) := by
    apply B.mono
    rw [hi,B.proj,B.proj,hr,hr,map_add,map_add]
  refine ⟨S.induced S B.r,T.induced S B.i,S.induced T B.p,?_,?_,?_,?_,?_,?_⟩
  · intro x
    change S.induced S B.r (S.induced S B.r (S.p (B.r (S.i x)))) = x
    have e : A.op 0 (B.r (S.i x)) = B.r (S.i x) := by rw [← hr,S.fixI]
    have f : A.op 0 (B.r (B.r (S.i x))) = B.r (B.r (S.i x)) := by rw [← hr,e]
    rw [S.apply_fixed S hk B.r hr e,S.apply_fixed S hk B.r hr f,B.cube,S.retract]
  · intro x
    change S.induced T B.p (S.p (B.i (T.i x))) = x
    rw [S.apply_fixed T hk B.p hp (by rw [← hi,T.fixI]),B.back,T.retract]
  · intro x
    change T.induced S B.i (T.p (B.p (S.i x))) =
      x + (S.p (B.r (S.i x)) + S.induced S B.r (S.p (B.r (S.i x))))
    rw [T.apply_fixed S hk B.i hi (by rw [← hp,S.fixI]),B.proj,
        S.apply_fixed S hk B.r hr (by rw [← hr,S.fixI]),map_add,map_add,S.retract]
  · intro j x
    change S.induced S (A.op j.succ) (S.p (B.i (T.i x))) =
      T.induced S B.i (T.p (D.op j.succ (T.i x)))
    rw [S.apply_fixed S hk _ (A.comm j.succ 0) (by rw [← hi,T.fixI]),B.same,
        T.apply_fixed S hk B.i hi (by rw [D.comm 0 j.succ,T.fixI])]
  · intro j hj x
    change S.induced S B.r (S.p (A.op j.succ (S.i x))) =
      S.induced S (A.op j.succ) (S.p (B.r (S.i x)))
    rw [S.apply_fixed S hk B.r hr (by rw [A.comm 0 j.succ,S.fixI]),
        S.apply_fixed S hk _ (A.comm j.succ 0) (by rw [← hr,S.fixI]),
        B.early j.succ (Fin.succ_lt_succ_iff.mpr hj)]
  · intro x
    change S.induced S (A.op s.succ) (S.induced S B.r (S.p (A.op s.succ (S.i x)))) =
      S.induced S B.r (S.p (B.r (S.i x)))
    have e : A.op 0 (A.op s.succ (S.i x)) = A.op s.succ (S.i x) := by
      rw [A.comm 0 s.succ,S.fixI]
    rw [S.apply_fixed S hk B.r hr e,
      S.apply_fixed S hk _ (A.comm s.succ 0) (by rw [← hr,e]),B.turn,
      S.apply_fixed S hk B.r hr (by rw [← hr,S.fixI])]

theorem agree (hk : (2 : k) = 0) (B : Link F U t) :
    Family.score hk n F = Family.score hk n U := by
  induction n generalizing V W with
  | zero => exact Fin.elim0 t
  | succ n ih =>
    cases t using Fin.cases with
    | zero => exact Family.fixed_score hk F U B.r (B.key hk) B.cube B.turn B.same
    | succ s =>
      rw [Family.score,Family.score]
      exact ih (B.drop hk)

theorem transferred_count (hk : (2 : k) = 0) [Fintype I] [LinearOrder I]
    (B : Link F U t) (G : Moves I n) (C : Link (G.action k) U t) :
    Family.score hk n F = Nat.card G.FixedAll :=
  (B.agree hk).trans ((C.agree hk).symm.trans (G.fixed_count hk))

end Link
#print axioms Link.ofFixed
#print axioms Link.drop
#print axioms Link.agree
#print axioms Link.transferred_count
end IntegralMoonshine
end

/- A direct alternative to Sylow splitting. Lifts of all generators
   except the distinguished one centralize the order-three kernel. -/
namespace IntegralMoonshine.Lift
variable {N B J : Type} [Group N] [Group B] (p : N →* B)
    (ker3 : ∀ a, p a = 1 → a^3 = 1)

include ker3 in
lemma cubing {v : N} (hv : (p v)^2 = 1) :
    p (v^3) = p v ∧ (v^3)^2 = 1 := by
  constructor
  · rw [map_pow,pow_succ,hv,one_mul]
  · rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact ker3 _ (by rw [map_pow,hv])

include ker3 in
lemma unique_over {v w : N} (s : v^2 = 1) (t : w^2=1)
    (central : ∀ a, p a = 1 → Commute v a) (same : p v = p w) : v=w := by
  let a := v⁻¹*w
  have k : p a = 1 := by simp [a,same]
  have vw : v*a=w := by simp [a]
  have q := (central a k).mul_pow 2
  rw [vw,s,t,one_mul] at q
  have h := ker3 a k
  rw [pow_succ,← q,one_mul] at h
  rw [h,mul_one] at vw
  exact vw

include ker3 in
lemma commutes {v w : N} (hv : v^2=1) (central : ∀ a, p a = 1 → Commute v a)
    (comm : Commute (p v) (p w)) : Commute v w := by
  have h : v = w*v*w⁻¹ := by
    apply unique_over p ker3 hv _ central
    · rw [map_mul,map_inv,map_mul,← comm.eq,mul_assoc,mul_inv_cancel,mul_one]
    · rw [sq, mul_assoc, ← mul_assoc w⁻¹, ← mul_assoc w⁻¹,
        inv_mul_cancel,one_mul,← mul_assoc,mul_assoc w v,← sq,hv]
      simp
  exact (eq_mul_inv_iff_mul_eq.mp h)

include ker3 in
theorem lift (onto : Function.Surjective p) (s : J) (u : J → B)
    (square : ∀ i, u i ^ 2 = 1) (pair : ∀ i j, Commute (u i) (u j))
    (central : ∀ i, i ≠ s → ∀ v, p v = u i → ∀ a, p a = 1 → Commute v a) :
    ∃ v : J → N, (∀ i, p (v i) = u i) ∧ (∀ i, v i ^ 2 = 1) ∧
      (∀ i j, Commute (v i) (v j)) := by
  choose w hw using fun i => onto (u i)
  let v := fun i => (w i)^3
  have b (i) : p (v i) = u i ∧ (v i)^2 = 1 := by
    have e := cubing p ker3 (v := w i) (by rw [hw,square])
    exact ⟨e.1.trans (hw i),e.2⟩
  have d (i j) (hi : i ≠ s) : Commute (v i) (v j) :=
    commutes p ker3 (b i).2 (central i hi _ (b i).1) (by rw [(b i).1,(b j).1]; exact pair _ _)
  refine ⟨v,fun i => (b i).1,fun i => (b i).2,?_⟩
  intro i j
  by_cases hi : i=s
  · by_cases hj : j=s
    · rw [hi,hj]
    · exact (d j i hj).symm
  · exact d i j hi

#print axioms lift
end IntegralMoonshine.Lift

