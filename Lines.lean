module
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Prime.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Nat.Basic

@[expose] public section


/- The arithmetic of the isolated short characters, and the integral scale.
   The three distances are squared lengths. The form on the source line
   supplies a unit square, and the unsigned degree-one mode supplies 2*c. -/
namespace MoonshineReview

theorem close_orbit (x y z : ℤ) (sum : x+y+z = 24)
    (hx : x=0 ∨ 12 ≤ x) (hy : y=0 ∨ 12 ≤ y) (hz : z=0 ∨ 12 ≤ z) :
    x=0 ∨ y=0 ∨ z=0 := by omega

theorem short_line {L T : Type*} (lab : L → T) (r : L → L)
    (dist : L → L → ℤ) (s t : L)
    (rot : ∀ v, lab (r v) = lab v)
    (sep : ∀ v, dist s v = 0 → s = v)
    (gap : ∀ v, lab s = lab v → dist s v = 0 ∨ 12 ≤ dist s v)
    (total : dist s t + dist s (r t) + dist s (r (r t)) = 24)
    (same : lab s = lab t) :
    s = t ∨ s = r t ∨ s = r (r t) := by
  have h₁ := same.trans (rot t).symm
  have h₂ := h₁.trans (rot (r t)).symm
  rcases close_orbit _ _ _ total (gap t same) (gap (r t) h₁) (gap (r (r t)) h₂) with h|h|h
  · exact Or.inl (sep _ h)
  · exact Or.inr (Or.inl (sep _ h))
  · exact Or.inr (Or.inr (sep _ h))

/-- The two in the self-product cannot simply be cancelled inside the form. -/
theorem unit_scale {R E : Type*} [CommRing R] [Field E]
    (f : R →+* E) (inj : Function.Injective f)
    (primeTwo : Prime (2:R)) (two : (2:E) ≠ 0)
    (c : E) (d u : R) (hd : f d = 2*c)
    (hu : f u = c^2) (unit : IsUnit u) :
    ∃ a : R, IsUnit a ∧ f a = c := by
  have sq : d^2 = 2*(2*u) := by
    apply inj
    rw [map_pow,hd,map_mul,map_mul,hu,map_ofNat]
    ring
  obtain ⟨a, ha⟩ := primeTwo.dvd_of_dvd_pow (show (2:R) ∣ d^2 from ⟨2*u,sq⟩)
  have eq : f a = c := by
    rw [ha,map_mul,map_ofNat] at hd
    exact mul_left_cancel₀ two hd
  have au : a^2 = u := inj (by rw [map_pow,eq,hu])
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp unit
  refine ⟨a,IsUnit.of_mul_eq_one (a*b) ?_,eq⟩
  rw [← mul_assoc,← pow_two,au,hb]

#print axioms close_orbit
#print axioms short_line
#print axioms unit_scale
end MoonshineReview
