module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.GroupTheory.Index
import Group

/-!
# An eta quotient fails to separate orbits

The quotient in the order-sixteen example takes equal values at two inequivalent
points on the positive imaginary axis. The invariance group A contains the
unit translation and a positive lower unipotent. Its intersection with H,
a group of integral matrices, has finite index in A. The theorem concerns
only the explicit function. It makes no assertion about its origin in a VOA.
-/

public section
open Matrix Matrix.SpecialLinearGroup
open ModularForm (eta)

/-- Write F(z) = η(4z) η(8z)³ / (η(2z)² η(16z) η(32z)).
Under the stated invariance and arithmetic hypotheses, some two distinct
A-orbits in the upper half-plane have the same F-value. -/
theorem MoonshineEta.coincidence
    (A H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (hfin : H.relIndex A ≠ 0)
    (hint : ∀ h ∈ H, ∀ i j, ∃ n : ℤ, h i j = n)
    (hT : (Matrix.SpecialLinearGroup.mk !![(1 : ℝ),1;0,1]
      (by norm_num [det_fin_two])) ∈ A)
    (x : ℝ) (hx : 0 < x)
    (hlo : (Matrix.SpecialLinearGroup.mk !![(1 : ℝ),0;x,1]
      (by norm_num [det_fin_two])) ∈ A) :
    let F := fun z : ℂ => eta (4*z)*eta (8*z)^3/(eta (2*z)^2*eta (16*z)*eta (32*z))
    let act := fun (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℂ) =>
      ((g 0 0 : ℂ)*z + g 0 1) / ((g 1 0 : ℂ)*z + g 1 1)
    (∀ g ∈ A, ∀ z : ℂ, 0 < z.im → F (act g z) = F z) →
    ∃ y t : ℝ, 0 < y ∧ 0 < t ∧ F (y*Complex.I) = F (t*Complex.I) ∧
      ∀ g ∈ A, act g (y*Complex.I) ≠ t*Complex.I := by
  exact IntegralMoonshine.Eta.inequivalent A H hfin hint hT x hx hlo
#print axioms MoonshineEta.coincidence
