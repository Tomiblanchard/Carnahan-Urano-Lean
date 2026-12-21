module
/- The analytic obstruction on the positive imaginary axis, with t=2π Im τ.
   This file assumes the indicated Fourier asymptotics; it does not assume
   a modular subgroup or a classification of modular functions. -/
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter Topology
open scoped Real
noncomputable section
namespace IntegralMoonshine.Cusp

def E (a x : ℝ) : ℂ := ↑(Real.exp (a*x))

theorem mul_E (a b x : ℝ) : E a x * E b x = E (a+b) x := by
  simp only [E, add_mul, Real.exp_add, Complex.ofReal_mul]

theorem decay {a : ℝ} (h : a<0) : Tendsto (E a) atTop (𝓝 0) := by
  have g : Tendsto (fun x : ℝ => a*x) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg h tendsto_id
  have v : Tendsto (fun x : ℝ => (Real.exp (a*x) : ℂ)) atTop (𝓝 ↑(0:ℝ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp g)
  rw [Complex.ofReal_zero] at v
  exact v

theorem smaller {f : ℝ → ℂ} {a b : ℝ} {c : ℂ} (h : b < a)
    (hf : Tendsto (fun t => E a t * f t) atTop (𝓝 c)) :
    Tendsto (fun t => E b t * f t) atTop (𝓝 0) := by
  have h' := (decay (sub_neg.mpr h)).mul hf
  simpa only [← mul_assoc, mul_E, sub_add_cancel, zero_mul] using h'

def Leading (f : ℝ → ℂ) (a : ℝ) (c : ℂ) :=
  Tendsto (fun t => E (-a) t * f t) atTop (𝓝 c)

theorem unique_lead {a b : ℝ} {f : ℝ → ℂ} {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    (ha : Leading f a c) (hb : Leading f b d) : a=b ∧ c=d := by
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (hd (tendsto_nhds_unique hb (smaller (neg_lt_neg h) ha)))
  · subst b
    exact ⟨rfl,tendsto_nhds_unique ha hb⟩
  · exact False.elim (hc (tendsto_nhds_unique ha (smaller (neg_lt_neg h) hb)))

/-- When the pole at zero is identified with infinity by an affine change
    after inversion, its first harmonic is separated from its pole by twice
    the leading rate. A positive early correction contradicts this. -/
theorem obstruct {f : ℝ → ℂ} {m j : ℝ} (hgap : j < m)
    (h : Leading f m 1)
    (early : ∀ᶠ t in atTop, (1 : ℝ)/2 ≤ ‖E j t * (f t - E m t)‖) :
    ¬ ∃ (a : ℝ) (c z : ℂ), c ≠ 0 ∧ Leading f a c ∧
      Tendsto (fun t => E a t * (f t - c * E a t)) atTop (𝓝 z) := by
  rintro ⟨a,c,z,hc,hlead,hnext⟩
  obtain ⟨rfl,rfl⟩ := unique_lead hc one_ne_zero hlead h
  simp only [one_mul] at hnext
  have t := smaller hgap (f := fun t => f t - E a t) hnext
  have hle := ge_of_tendsto t.norm early
  rw [norm_zero] at hle
  norm_num at hle

theorem five_three {f : ℝ → ℂ}
    (h : Leading f 5 1)
    (early : ∀ᶠ t in atTop, (1 : ℝ)/2 ≤ ‖E 3 t * (f t - E 5 t)‖) :
    ¬ ∃ (a : ℝ) (c z : ℂ), c ≠ 0 ∧ Leading f a c ∧
      Tendsto (fun t => E a t * (f t - c * E a t)) atTop (𝓝 z) :=
  obstruct (by norm_num : (3:ℝ)<5) h early

#print axioms unique_lead
#print axioms five_three
end IntegralMoonshine.Cusp
end

