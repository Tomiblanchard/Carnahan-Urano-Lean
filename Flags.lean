module
/- Iterated (ordered) characteristic-two cohomology, any number of generators.
   Mathlib, Lean 4.37.  Import Tate from the same packet. -/
public import Tate

@[expose] public section


open LinearMap TensorProduct
noncomputable section
namespace IntegralMoonshine
variable {k V W A B : Type} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  {a : Op k V} {b : Op k W}

def Model.equiv (hk : (2 : k) = 0) (S : Model a A) (T : Model b B)
    (e : V ≃ₗ[k] W) (he : ∀ x, e (a x) = b (e x)) : A ≃ₗ[k] B :=
  have hf : ∀ x, e.symm (b x) = a (e.symm x) := by
    intro x
    apply e.injective
    rw [he,e.apply_symm_apply,e.apply_symm_apply]
  LinearEquiv.ofLinearMap (S.induced T e.toLinearMap) (T.induced S e.symm.toLinearMap)
    (by rw [Model.comp_map T S T hk e.symm.toLinearMap e.toLinearMap hf he]
        have t : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
          LinearMap.ext e.apply_symm_apply
        rw [t,Model.id_map])
    (by rw [Model.comp_map S T S hk e.toLinearMap e.symm.toLinearMap he hf]
        have t : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
          LinearMap.ext e.symm_apply_apply
        rw [t,Model.id_map])

theorem Model.equiv_natural (hk : (2 : k) = 0) (S : Model a A) (T : Model b B)
    (e : V ≃ₗ[k] W) (he : ∀ x, e (a x) = b (e x))
    (f : Op k V) (g : Op k W) (hf : ∀ x, f (a x) = a (f x))
    (hg : ∀ x, g (b x) = b (g x)) (h : ∀ x, e (f x) = g (e x)) (v : A) :
    (Model.equiv hk S T e he) (S.induced S f v) =
      T.induced T g (Model.equiv hk S T e he v) := by
  have r : e.toLinearMap.comp f = g.comp e.toLinearMap := LinearMap.ext h
  have u := Model.comp_map S S T hk f e.toLinearMap hf he
  rw [r, ← Model.comp_map S T T hk e.toLinearMap g he hg] at u
  exact DFunLike.congr_fun u v

structure Family (k V : Type) [Field k] [AddCommGroup V] [Module k V] (n : Nat) where
  op : Fin n → Op k V
  inv : ∀ i x, op i (op i x) = x
  comm : ∀ i j x, op i (op j x) = op j (op i x)

namespace Family
variable {n : Nat}

def tail (F : Family k V (n+1)) (hk : (2 : k) = 0)
    (S : Model (F.op 0) A) : Family k A n where
  op i := S.induced S (F.op i.succ)
  inv i := by
    have h := S.comp_map S S hk _ _ (F.comm i.succ 0) (F.comm i.succ 0)
    have t : (F.op i.succ).comp (F.op i.succ) = LinearMap.id :=
      LinearMap.ext (F.inv _)
    rw [t,Model.id_map] at h
    exact DFunLike.congr_fun h
  comm i j := by
    have h := S.comp_map S S hk _ _ (F.comm j.succ 0) (F.comm i.succ 0)
    have t : (F.op i.succ).comp (F.op j.succ) = (F.op j.succ).comp (F.op i.succ) :=
      LinearMap.ext (F.comm _ _)
    rw [t, ← S.comp_map S S hk _ _ (F.comm i.succ 0) (F.comm j.succ 0)] at h
    exact DFunLike.congr_fun h

def fstSpace (F : Family k V (n+1)) (hk : (2 : k) = 0) : Submodule k V :=
  (model_exists hk (F.op 0) (F.inv 0)).choose

def fstModel (F : Family k V (n+1)) (hk : (2 : k) = 0) :
    Model (F.op 0) (F.fstSpace hk) :=
  Classical.choice (model_exists hk (F.op 0) (F.inv 0)).choose_spec

def score (hk : (2 : k) = 0) :
    ∀ (n : Nat) {V : Type} [AddCommGroup V] [Module k V], Family k V n → Nat
  | 0, V, _, _, _ => Module.finrank k V
  | n+1, _, _, _, F => score hk n (F.tail hk (F.fstModel hk))

theorem iso_score (hk : (2 : k) = 0) {n : Nat} (F : Family k V n) (G : Family k W n)
    (e : V ≃ₗ[k] W) (he : ∀ i v, e (F.op i v) = G.op i (e v)) :
    score hk n F = score hk n G := by
  induction n generalizing V W with
  | zero => exact e.finrank_eq
  | succ n ih =>
    rw [score,score]
    exact ih _ _ (Model.equiv hk _ _ e (he 0)) fun i =>
      Model.equiv_natural hk _ _ e (he 0) _ _ (F.comm i.succ 0) (G.comm i.succ 0) (he _)

theorem score_any (F : Family k V (n+1)) (hk : (2 : k) = 0)
    (S : Model (F.op 0) A) : score hk (n+1) F = score hk n (F.tail hk S) := by
  rw [score]
  exact iso_score hk _ _ (Model.equiv hk (F.fstModel hk) S (LinearEquiv.refl k V)
    (fun _ => rfl)) fun i => Model.equiv_natural hk (F.fstModel hk) S
      (LinearEquiv.refl k V) (fun _ => rfl) _ _ (F.comm i.succ 0) (F.comm i.succ 0)
      (fun _ => rfl)


def plus (F : Family k V n) (G : Family k W n) : Family k (V × W) n where
  op i := LinearMap.prodMap (F.op i) (G.op i)
  inv i v := Prod.ext (F.inv i v.1) (G.inv i v.2)
  comm i j v := Prod.ext (F.comm i j v.1) (G.comm i j v.2)

def times (F : Family k V n) (G : Family k W n) : Family k (V ⊗[k] W) n where
  op i := TensorProduct.map (F.op i) (G.op i)
  inv i x := by
    induction x using TensorProduct.inductionOn with
    | tmul v w => simp only [map_tmul,F.inv,G.inv]
    | add x y hx hy => simp only [map_add,hx,hy]
  comm i j x := by
    induction x using TensorProduct.inductionOn with
    | tmul v w => simp only [map_tmul,F.comm i j,G.comm i j]
    | add x y hx hy => simp only [map_add,hx,hy]

def trivialFam (k V : Type) [Field k] [AddCommGroup V] [Module k V] (n : Nat) :
    Family k V n where
  op _ := LinearMap.id
  inv _ _ := rfl
  comm _ _ _ := rfl

theorem ext_ops {F G : Family k V n} (h : ∀ i, F.op i = G.op i) : F = G := by
  cases F
  cases G
  congr
  exact funext h

theorem additive (hk : (2 : k) = 0) [Module.Finite k V] [Module.Finite k W]
    (F : Family k V n) (G : Family k W n) :
    score hk n (F.plus G) = score hk n F + score hk n G := by
  induction n generalizing V W with
  | zero => exact Module.finrank_prod
  | succ n ih =>
    let S := F.fstModel hk
    let T := G.fstModel hk
    rw [(F.plus G).score_any hk (S.sumModel T), F.score_any hk S, G.score_any hk T]
    have r : ((F.plus G).tail hk (S.sumModel T)) =
        (F.tail hk S).plus (G.tail hk T) :=
      ext_ops fun i => S.sum_natural T _ _
    rw [r,ih]

theorem multiplicative (hk : (2 : k) = 0) (F : Family k V n) (G : Family k W n) :
    score hk n (F.times G) = score hk n F * score hk n G := by
  induction n generalizing V W with
  | zero => exact Module.finrank_tensorProduct
  | succ n ih =>
    let S := F.fstModel hk
    let T := G.fstModel hk
    let H := S.tensorModel T (F.inv 0) (G.inv 0)
    rw [(F.times G).score_any hk H, F.score_any hk S, G.score_any hk T]
    have r : ((F.times G).tail hk H) = (F.tail hk S).times (G.tail hk T) :=
      ext_ops fun i => S.tensor_natural T (F.inv 0) (G.inv 0) _ _
    rw [r,ih]

theorem trivial_value (hk : (2 : k) = 0) (V : Type) [AddCommGroup V] [Module k V] (n : Nat) :
    score hk n (trivialFam k V n) = Module.finrank k V := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let S : Model (LinearMap.id : Op k V) V :=
      ⟨LinearMap.id, LinearMap.id, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl, by simp⟩
    rw [(trivialFam k V (n+1)).score_any hk S]
    exact ih

theorem unit_value (hk : (2 : k) = 0) (n : Nat) :
    score hk n (trivialFam k k n) = 1 := by
  rw [trivial_value,Module.finrank_self]

/-- The value on an ordered family agrees with its value on the common
    order-three fixed subspace.  No condition on the other eigenspaces
    of the remaining generators is needed. -/
theorem fixed_score (hk : (2 : k) = 0)
    (F : Family k V (n+1)) (U : Family k W (n+1)) (r : Op k V)
    (R : Fixed r (F.op 0) (U.op 0))
    (hr : ∀ x, r (r (r x)) = x)
    (hinv : ∀ x, F.op 0 (r (F.op 0 x)) = r (r x))
    (h : ∀ i x, F.op i (R.embed x) = R.embed (U.op i x)) :
    score hk (n+1) F = score hk (n+1) U := by
  let S := U.fstModel hk
  obtain ⟨T,ht⟩ := R.equivariant hk hr (F.inv 0) hinv S
  rw [F.score_any hk T,U.score_any hk S]
  have e : F.tail hk T = U.tail hk S := ext_ops fun i => ht _ _ (h i.succ)
  rw [e]

end Family
#print axioms Family.iso_score
#print axioms Family.additive
#print axioms Family.multiplicative
#print axioms Family.unit_value
#print axioms Family.fixed_score
end IntegralMoonshine
end

