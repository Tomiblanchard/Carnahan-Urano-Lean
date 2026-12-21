module
/- Ordered characteristic-two cohomology for a permuted basis. -/
public import Flags

@[expose] public section

noncomputable section
open Classical
namespace IntegralMoonshine

variable {k I : Type} [Field k] {n : Nat}

structure Moves (I : Type) (n : Nat) where
  f : Fin n → I → I
  inv : ∀ a x, f a (f a x) = x
  comm : ∀ a b x, f a (f b x) = f b (f a x)

namespace Moves
def shift (k : Type) [Field k] (a : I → I) : Op k (I → k) where
  toFun u := fun x => u (a x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def action (F : Moves I n) (k : Type) [Field k] : Family k (I → k) n where
  op i := shift k (F.f i)
  inv i u := funext fun j => congrArg u (F.inv i j)
  comm i j u := funext fun l => congrArg u (F.comm j i l)

abbrev Stay (a : I → I) := {x : I // a x = x}

def extend (k : Type) [Field k] (a : I → I) : (Stay a → k) →ₗ[k] (I → k) where
  toFun u := fun x => if h : a x = x then u ⟨x,h⟩ else 0
  map_add' _ _ := by funext x; split <;> rename_i h <;> simp [h]
  map_smul' _ _ := by funext x; split <;> rename_i h <;> simp [h]

def restrict (k : Type) [Field k] (a : I → I) : (I → k) →ₗ[k] (Stay a → k) where
  toFun u := fun x => u x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def half (k : Type) [Field k] [LinearOrder I] (a : I → I) : Op k (I → k) where
  toFun u := fun x => if x < a x then u x else 0
  map_add' _ _ := by funext x; split <;> rename_i h <;> simp [h]
  map_smul' _ _ := by funext x; split <;> rename_i h <;> simp [h]

def permModel (k : Type) [Field k] [LinearOrder I] (a : I → I)
    (ha : ∀ x, a (a x) = x) : Model (shift k a) (Stay a → k) where
  i := extend k a
  p := restrict k a
  h := half k a
  fixI u := by
    funext x
    change extend k a u (a x) = extend k a u x
    by_cases h : a x = x
    · rw [h]
    · have h' : a (a x) ≠ a x := by rw [ha]; exact Ne.symm h
      simp [extend,h,h']
  fixP u := funext fun x => congrArg u x.property
  retract u := by
    funext x
    simp [restrict,extend,x.property]
  contract u := by
    funext x
    simp only [extend, restrict, half, shift, Pi.sub_apply, Pi.add_apply,
      LinearMap.coe_mk,AddHom.coe_mk,ha]
    rcases lt_trichotomy x (a x) with h|h|h
    · simp [h,h.ne',not_lt_of_ge h.le]
    · simp [← h]
    · simp [h,h.ne,not_lt_of_ge h.le]

def rest (F : Moves I (n+1)) : Moves (Stay (F.f 0)) n where
  f i x := ⟨F.f i.succ x.val, by rw [F.comm 0 i.succ,x.property]⟩
  inv i x := Subtype.ext (F.inv i.succ x.val)
  comm i j x := Subtype.ext (F.comm i.succ j.succ x.val)

theorem remaining [LinearOrder I] (hk : (2 : k) = 0) (F : Moves I (n+1)) :
    (F.action k).tail hk (permModel k (F.f 0) (F.inv 0)) = F.rest.action k := by
  apply Family.ext_ops
  intro i
  apply LinearMap.ext
  intro v
  funext x
  change extend k (F.f 0) v (F.f i.succ x.val) = v (F.rest.f i x)
  have h : F.f 0 (F.f i.succ x.val) = F.f i.succ x.val := by
    rw [F.comm 0 i.succ, x.property]
  simp only [extend,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left h]
  rfl

abbrev FixedAll (F : Moves I n) := {x : I // ∀ i, F.f i x = x}

def nested (F : Moves I (n+1)) : F.rest.FixedAll ≃ F.FixedAll where
  toFun x := ⟨x.val.val, fun i => Fin.cases x.val.property
    (fun j => congrArg Subtype.val (x.property j)) i⟩
  invFun x := ⟨⟨x.val,x.property 0⟩, fun i => Subtype.ext (x.property i.succ)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fixed_count (hk : (2 : k) = 0) [Fintype I] [LinearOrder I] (F : Moves I n) :
    Family.score hk n (F.action k) = Nat.card F.FixedAll := by
  induction n generalizing I with
  | zero =>
    let e : I ≃ F.FixedAll :=
      ⟨fun x => ⟨x,fun i => Fin.elim0 i⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
    rw [Family.score, Module.finrank_pi]
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  | succ n ih =>
    rw [Family.score_any _ hk (permModel k (F.f 0) (F.inv 0)),
      remaining, ih F.rest]
    exact Nat.card_congr F.nested

end Moves
#print axioms Moves.fixed_count
end IntegralMoonshine
end

