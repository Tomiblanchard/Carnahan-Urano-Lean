module
/- Ordered characteristic-two cohomology, Lean 4.37 and Mathlib.
   The splitting is an actual model for fixed vectors modulo boundaries.
   All vector spaces below are unrestricted unless finite dimensions are stated. -/
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

open LinearMap TensorProduct

noncomputable section
namespace IntegralMoonshine

variable {k V W X A B C : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]

abbrev Op (k V : Type) [Field k] [AddCommGroup V] [Module k V] := V →ₗ[k] V

/-- A vector space model A for H(V,a), with its contraction. -/
structure Model (a : Op k V) (A : Type) [AddCommGroup A] [Module k A] where
  i : A →ₗ[k] V
  p : V →ₗ[k] A
  h : Op k V
  fixI : ∀ x, a (i x) = i x
  fixP : ∀ x, p (a x) = p x
  retract : ∀ x, p (i x) = x
  contract : ∀ x, x - i (p x) = h x + a (h (a x))

lemma twice (hk : (2 : k) = 0) (x : V) : x+x=0 := by
  rw [← two_smul k, hk, zero_smul]

lemma regular (D : Op k V) : ∃ g : Op k V, ∀ x, D (g (D x)) = D x := by
  have h : LinearMap.range D.rangeRestrict = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact fun ⟨_,v,hv⟩ => ⟨v, Subtype.ext hv⟩
  obtain ⟨s,hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective h
  obtain ⟨g,hg⟩ := s.exists_extend
  refine ⟨g,fun x => ?_⟩
  have t : g (D x) = s (D.rangeRestrict x) :=
    DFunLike.congr_fun hg (D.rangeRestrict x)
  rw [t]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (D.rangeRestrict x))

theorem model_exists (hk : (2 : k) = 0) (a : Op k V) (ha : ∀ x, a (a x) = x) :
    ∃ S : Submodule k V, Nonempty (Model a S) := by
  let D : Op k V := LinearMap.id + a
  obtain ⟨g,hg⟩ := regular D
  let f : Op k V := LinearMap.id - (a.comp g + g.comp a)
  have hf (v : V) : f v = v - (a (g v) + g (a v)) := rfl
  have hD (v : V) : D v = v+a v := rfl
  have df (v : V) : a (f v) = f v := by
    have r := hg v
    simp only [hD, map_add] at r
    have z : f v + a (f v) = 0 := by
      rw [hf, map_sub, map_add, ha]
      calc
        _ = (v + a v) - (g v + g (a v) + (a (g v) + a (g (a v)))) := by abel
        _ = 0 := by rw [r, sub_self]
    exact add_left_cancel (z.trans (twice hk (f v)).symm)
  have fd (v : V) : f (a v) = f v := by
    rw [← df v, hf, hf, map_sub, map_add, ha, ha]
    abel
  have fff (x : V) : f (f (f x)) = f (f x) := by
    have t : f (f (f x)) = f (f x - (a (g (f x)) + g (a (f x)))) :=
      congrArg f (hf (f x))
    rw [t, map_sub, map_add, df, fd, twice hk, sub_zero]
  let p := f.comp f
  let H : Op k V := (g.comp a).comp (LinearMap.id+f)
  refine ⟨LinearMap.range p, ⟨⟨(LinearMap.range p).subtype, p.rangeRestrict, H,
    ?_, ?_, ?_, ?_⟩⟩⟩
  · rintro ⟨_,v,rfl⟩
    exact df (f v)
  · intro v
    apply Subtype.ext
    exact congrArg f (fd v)
  · rintro ⟨_,v,rfl⟩
    apply Subtype.ext
    exact (fff (f v)).trans (fff v)
  · intro v
    change v - f (f v) = g (a (v+f v)) + a (g (a (a v+f (a v))))
    rw [fd, map_add a, map_add a, ha, df, map_add g, map_add g, map_add a]
    conv_lhs => rw [hf (f v)]
    have z := hf v
    calc
      _ = v - f v + (a (g (f v)) + g (f v)) := by rw [df]; abel
      _ = _ := by nth_rw 1 [z]; abel

#print axioms model_exists


namespace Model

variable {a : Op k V} {b : Op k W} {c : Op k X}
  (S : Model a A) (T : Model b B) (U : Model c C)

theorem boundary (hk : (2 : k) = 0) (v : V) (hv : a v = v) :
    S.p v = 0 ↔ ∃ u, v = u + a u := by
  constructor
  · intro h
    use S.h v
    simpa only [hv, h, map_zero, sub_zero] using S.contract v
  · rintro ⟨u,rfl⟩
    rw [map_add, S.fixP, twice hk]

theorem same_class (hk : (2 : k) = 0) (v w : V)
    (hv : a v = v) (hw : a w = w) :
    S.p v = S.p w ↔ ∃ u, v-w = u + a u := by
  rw [← sub_eq_zero, ← map_sub, S.boundary hk (v-w) (by rw [map_sub,hv,hw])]

theorem all_classes (x : A) : ∃ v, a v = v ∧ S.p v = x :=
  ⟨S.i x,S.fixI x,S.retract x⟩

def induced (f : V →ₗ[k] W) : A →ₗ[k] B := T.p.comp (f.comp S.i)

theorem apply_fixed (hk : (2 : k) = 0) (f : V →ₗ[k] W) (hf : ∀ x, f (a x) = b (f x))
    {v} (hv : a v = v) : S.induced T f (S.p v) = T.p (f v) := by
  have e := congrArg (T.p.comp f) (S.contract v)
  simp only [hv, LinearMap.comp_apply, map_sub, map_add, hf, T.fixP, twice hk,
    sub_eq_zero] at e
  exact e.symm

theorem id_map : S.induced S LinearMap.id = LinearMap.id := by
  ext v
  exact S.retract v

theorem comp_map (hk : (2 : k) = 0) (f : V →ₗ[k] W) (g : W →ₗ[k] X)
    (hf : ∀ x, f (a x) = b (f x)) (hg : ∀ x, g (b x) = c (g x)) :
    (T.induced U g).comp (S.induced T f) = S.induced U (g.comp f) := by
  ext x
  exact T.apply_fixed U hk g hg (v := f (S.i x)) (by rw [← hf, S.fixI])

/-- Different splittings of the same involution give isomorphic outputs. -/
def change (hk : (2 : k) = 0) (S : Model a A) (T : Model a B) : A ≃ₗ[k] B :=
  LinearEquiv.ofLinearMap (S.induced T LinearMap.id) (T.induced S LinearMap.id)
    (by rw [comp_map T S T hk LinearMap.id LinearMap.id (fun _ => rfl) (fun _ => rfl), LinearMap.id_comp, id_map])
    (by rw [comp_map S T S hk LinearMap.id LinearMap.id (fun _ => rfl) (fun _ => rfl), LinearMap.id_comp, id_map])

def sumModel : Model (LinearMap.prodMap a b) (A × B) where
  i := LinearMap.prodMap S.i T.i
  p := LinearMap.prodMap S.p T.p
  h := LinearMap.prodMap S.h T.h
  fixI x := Prod.ext (S.fixI x.1) (T.fixI x.2)
  fixP x := Prod.ext (S.fixP x.1) (T.fixP x.2)
  retract x := Prod.ext (S.retract x.1) (T.retract x.2)
  contract x := Prod.ext (S.contract x.1) (T.contract x.2)

/-- Contraction on a diagonal tensor action. -/
def tensorModel (_ha : ∀ v, a (a v) = v) (hb : ∀ w, b (b w) = w) :
    Model (TensorProduct.map a b) (A ⊗[k] B) where
  i := TensorProduct.map S.i T.i
  p := TensorProduct.map S.p T.p
  h := TensorProduct.map S.h LinearMap.id + TensorProduct.map (S.i.comp S.p) T.h
  fixI := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [map_tmul, S.fixI, T.fixI]
    | add _ _ hx hy => simp only [map_add,hx,hy]
  fixP := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [map_tmul, S.fixP, T.fixP]
    | add _ _ hx hy => simp only [map_add,hx,hy]
  retract := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [map_tmul, S.retract, T.retract]
    | add _ _ hx hy => simp only [map_add,hx,hy]
  contract := by
    intro w
    induction w using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add] at *
      rw [add_sub_add_comm, hx, hy]
      abel
    | tmul x y =>
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        map_add, map_tmul, hb, S.fixP, S.fixI]
      calc
        _ = (x - S.i (S.p x)) ⊗ₜ[k] y + S.i (S.p x) ⊗ₜ[k] (y - T.i (T.p y)) := by
          rw [sub_tmul,tmul_sub]
          abel
        _ = _ := by rw [S.contract,T.contract,add_tmul,tmul_add]; abel

theorem tensor_natural (ha : ∀ v, a (a v) = v) (hb : ∀ w, b (b w) = w)
    (f : Op k V) (g : Op k W) :
    (S.tensorModel T ha hb).induced (S.tensorModel T ha hb) (TensorProduct.map f g)
      = TensorProduct.map (S.induced S f) (T.induced T g) := by
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul x y => simp only [induced, tensorModel, LinearMap.comp_apply, map_tmul]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem sum_natural (f : Op k V) (g : Op k W) :
    (S.sumModel T).induced (S.sumModel T) (LinearMap.prodMap f g)
      = LinearMap.prodMap (S.induced S f) (T.induced T g) := by
  ext x <;> rfl

theorem tensor_dimension (hk : (2 : k) = 0)
    (ha : ∀ v, a (a v) = v) (hb : ∀ w, b (b w) = w)
    (Z : Model (TensorProduct.map a b) C) (S : Model a A) (T : Model b B) :
    Module.finrank k C = Module.finrank k A * Module.finrank k B :=
  ((change hk Z (S.tensorModel T ha hb)).finrank_eq).trans Module.finrank_tensorProduct

theorem sum_dimension (hk : (2 : k) = 0)
    (Z : Model (LinearMap.prodMap a b) C) (S : Model a A) (T : Model b B)
    [Module.Finite k A] [Module.Finite k B] :
    Module.finrank k C = Module.finrank k A + Module.finrank k B :=
  ((change hk Z (S.sumModel T)).finrank_eq).trans Module.finrank_prod

end Model
#print axioms Model.same_class
#print axioms Model.tensor_natural
#print axioms Model.tensor_dimension
#print axioms Model.sum_dimension


/- An abstract fixed embedding. The only averaging used is over the odd group.
   The action j is transported by restriction; its normalization of r is explicit. -/
structure Fixed (r j : Op k V) (u : Op k W) where
  embed : W →ₗ[k] V
  mono : Function.Injective embed
  fixed : ∀ x, r (embed x) = embed x
  full : ∀ v, r v = v → ∃ x, embed x = v
  comm : ∀ x, j (embed x) = embed (u x)

namespace Fixed

variable {r j : Op k V} {u : Op k W} (F : Fixed r j u)
  (hk : (2 : k) = 0) (hr : ∀ v, r (r (r v)) = v)
  (hj : ∀ v, j (j v) = v) (hjr : ∀ v, j (r (j v)) = r (r v))

include hr in
theorem averaging : ∃ p : V →ₗ[k] W, ∀ v, F.embed (p v) = v + (r v + r (r v)) := by
  obtain ⟨s,hs⟩ := F.embed.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr F.mono)
  refine ⟨s.comp (LinearMap.id + (r + r.comp r)), ?_⟩
  intro v
  have hq : r (v + (r v + r (r v))) = v + (r v + r (r v)) := by
    rw [map_add, map_add, hr]
    abel
  obtain ⟨w,hw⟩ := F.full _ hq
  change F.embed (s (v + (r v + r (r v)))) = _
  rw [← hw]
  exact congrArg F.embed (DFunLike.congr_fun hs w)

include hk hr hj hjr in
theorem transfer (S : Model u A) :
    ∃ T : Model j A, (∀ v, T.i v = F.embed (S.i v)) ∧
      (∀ x, T.p (F.embed x) = S.p x) := by
  obtain ⟨p,hp⟩ := F.averaging hr
  have back (x : W) : p (F.embed x) = x := by
    apply F.mono
    rw [hp, F.fixed, F.fixed, twice hk, add_zero]
  have jrr (x : V) : j (r (r x)) = r (j x) := by
    rw [← hjr, hj]
  have jr (x : V) : j (r x) = r (r (j x)) := by
    rw [← hjr, hj]
  have move (v : V) : p (j v) = u (p v) := by
    apply F.mono
    rw [hp, ← F.comm, hp, map_add, map_add, jrr, jr]
    abel
  refine ⟨⟨F.embed.comp S.i, S.p.comp p, r + F.embed.comp (S.h.comp p),
    ?_,?_,?_,?_⟩,fun _ => rfl,?_⟩
  · intro x
    simp only [LinearMap.comp_apply,F.comm,S.fixI]
  · intro v
    simp only [LinearMap.comp_apply,move,S.fixP]
  · intro v
    simp only [LinearMap.comp_apply,back,S.retract]
  · intro v
    have e := congrArg F.embed (S.contract (p v))
    simp only [map_sub, map_add, ← F.comm] at e
    have d : v - F.embed (p v) = r v + r (r v) := by
      rw [hp]
      have w := twice hk (r v + r (r v))
      apply sub_eq_iff_eq_add.mpr
      rw [add_left_comm, w, add_zero]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, hjr, move]
    calc
      _ = v - F.embed (p v) + (F.embed (p v) - F.embed (S.i (S.p (p v)))) := by abel
      _ = _ := by rw [d,e]; abel
  · intro w
    change S.p (p (F.embed w)) = S.p w
    rw [back]

include hk hr hj hjr in
theorem equivariant (S : Model u A) :
    ∃ T : Model j A, ∀ (g : Op k V) (f : Op k W),
        (∀ x, g (F.embed x) = F.embed (f x)) → T.induced T g = S.induced S f := by
  obtain ⟨T,i,p⟩ := F.transfer hk hr hj hjr S
  refine ⟨T, ?_⟩
  intro g f h
  apply LinearMap.ext
  intro v
  simp only [Model.induced, LinearMap.comp_apply, i, h, p]

end Fixed
#print axioms Fixed.equivariant


end IntegralMoonshine
end

