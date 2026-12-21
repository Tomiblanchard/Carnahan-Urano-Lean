module
/- The second cusp obstruction using traces of powers, Lean 4.37. -/
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section


noncomputable section
namespace IntegralMoonshine.PoleTrace

abbrev M := Matrix (Fin 2) (Fin 2) ℝ
def tr (g : M) := g 0 0 + g 1 1
def det (g : M) := g 0 0*g 1 1 - g 0 1*g 1 0

theorem recurrence (g : M) (h : det g = 1) (n : Nat) :
    tr (g^(n+2)) = tr g * tr (g^(n+1)) - tr (g^n) := by
  calc
    _ = tr g * tr (g^(n+1)) - det g * tr (g^n) := by
      rw [pow_succ,pow_succ]
      simp only [tr,det,Matrix.mul_apply,Fin.sum_univ_two]
      ring
    _ = _ := by rw [h,one_mul]

def num (d : Int) : Nat → Int
  | 0 => 2
  | 1 => d
  | n+2 => d * num d (n+1) - 25 * num d n

theorem rem (d x y : Int) (hd : d = 10-64 ∨ d = 10-256) (hx : x % 5 ≠ 0) :
    (d*x-25*y)%5 ≠ 0 := by
  rcases hd with h|h <;> subst d <;> norm_num <;> omega

theorem denominator (d : Int) (hd : d = 10-64 ∨ d = 10-256) (n : Nat) :
    num d n % 5 ≠ 0 := by
  cases n with
  | zero => rw [num]; decide
  | succ n =>
    induction n with
    | zero => rw [num]; omega
    | succ n ih =>
      rw [num]
      exact rem d _ _ hd ih

theorem scaled (g : M) (hg : det g = 1) (d : Int) (hd : 5*tr g = (d:ℝ)) (n : Nat) :
    (5:ℝ)^n * tr (g^n) = (num d n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [tr, num]
  | one => simpa only [num,pow_one] using hd
  | more n h k =>
    rw [num,recurrence g hg, Int.cast_sub,Int.cast_mul,Int.cast_mul,← h,← k,← hd]
    norm_num
    ring

/-- A matrix with determinant one and the indicated trace has no positive
    power with integral trace. Thus it cannot belong to a finite-index extension
    of a subgroup of the integral modular group. -/
theorem impossible (g : M) (hg : det g = 1) (c : ℝ) (ht : tr g = 2 - c*c)
    (slope : 5*(c*c) = 64 ∨ 5*(c*c) = 256)
    (n : Nat) (z : Int) (hz : tr (g^(n+1)) = (z:ℝ)) : False := by
  have existsD : ∃ d : Int, (d = 10-64 ∨ d = 10-256) ∧ 5*tr g = (d:ℝ) := by
    rcases slope with h|h
    · refine ⟨10-64, Or.inl rfl, ?_⟩
      norm_num
      linarith
    · refine ⟨10-256, Or.inr rfl, ?_⟩
      norm_num
      linarith
  obtain ⟨d,hd,e⟩ := existsD
  have w := scaled g hg d e (n+1)
  rw [hz] at w
  have hi : (5:Int)^(n+1)*z = num d (n+1) := by exact_mod_cast w
  apply denominator d hd (n+1)
  rw [← hi,pow_succ,mul_comm ((5:Int)^n),mul_assoc]
  omega

#print axioms recurrence
#print axioms impossible
end IntegralMoonshine.PoleTrace
end

