module
/- Direct Mathlib verification of the slope forced by the actual eta quotient.
   No hypothesis about the growth of the eta product. Lean 4.37. -/
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Cusp

@[expose] public section


open Filter
open ModularForm (eta eta_comp_eq_csqrt_I_inv differentiableOn_tprod_one_sub_pow)
open Complex hiding eta
open scoped Real Topology
noncomputable section
namespace IntegralMoonshine.Eta
open Cusp

def F (z : ℂ) := eta (4*z)*eta (8*z)^3/(eta (2*z)^2*eta (16*z)*eta (32*z))
def W (z : ℂ) := -1/(256*z)
def G (z : ℂ) := eta (64*z)*eta (32*z)^3/(eta (128*z)^2*eta (16*z)*eta (8*z))

lemma sqrt2 {z : ℂ} (hz : z ≠ 0) : sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz, sq, ← exp_add, show log z / 2 + log z / 2 = log z by ring, exp_log hz]

lemma eta_S {z : ℂ} (h : 0 < z.im) : eta (-1 / z)^2 = I⁻¹ * z * eta z ^ 2 := by
  have h0 : z ≠ 0 := by intro e; simp [e] at h
  have r : eta (-1/z) = (sqrt I)⁻¹ * (sqrt z * eta z) := eta_comp_eq_csqrt_I_inv h
  rw [r,mul_pow,mul_pow,inv_pow,sqrt2 I_ne_zero,sqrt2 h0,mul_assoc]

lemma cancel (z u v a b c : ℂ) (hz : z ≠ 0) :
    (z*(64:ℂ)*u)*((z*32*v)^3)/((z*128*a)^2*(z*16*b)*(z*8*c)) =
      u*v^3/(a^2*b*c) := by
  have h : (2097152:ℂ) * z^4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
  rw [← mul_div_mul_left (u*v^3) (a^2*b*c) h]
  congr 1 <;> ring

lemma ratio_sq (u v a b c : ℂ) :
    (u*v^3/(a^2*b*c))^2 = u^2*(v^2)^3/((a^2)^2*b^2*c^2) := by
  simp only [div_pow, mul_pow]
  rw [← pow_mul, ← pow_mul v 2 3, Nat.mul_comm 3 2]

set_option maxHeartbeats 400000 in
lemma inversion {z : ℂ} (hz : 0 < z.im) : F (W z)^2 = G z^2 := by
  have nn : z ≠ 0 := by intro e; simp [e] at hz
  have a : 4*W z = -1/(64*z) := by unfold W; field_simp; ring
  have b : 8*W z = -1/(32*z) := by unfold W; field_simp; ring
  have c : 2*W z = -1/(128*z) := by unfold W; field_simp; ring
  have d : 16*W z = -1/(16*z) := by unfold W; field_simp; ring
  have e : 32*W z = -1/(8*z) := by unfold W; field_simp; ring
  have h (n : ℕ) (hp : 0 < n) : 0 < ((n:ℂ)*z).im := by
    simpa using mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hp) hz
  have H (n : ℕ) (hp : 0 < n) :
      eta (-1/((n:ℂ)*z))^2 = (I⁻¹*z)*n*eta ((n:ℂ)*z)^2 := by
    rw [eta_S (h n hp)]
    ring
  have a' := H 64 (by decide)
  have b' := H 32 (by decide)
  have c' := H 128 (by decide)
  have d' := H 16 (by decide)
  have e' := H 8 (by decide)
  norm_num only [Nat.cast_ofNat] at a' b' c' d' e'
  unfold F G
  rw [a,b,c,d,e]
  rw [ratio_sq,ratio_sq,a',b',c',d',e']
  exact cancel (I⁻¹*z) (eta (64*z)^2) (eta (32*z)^2) (eta (128*z)^2)
    (eta (16*z)^2) (eta (8*z)^2) (mul_ne_zero (inv_ne_zero I_ne_zero) nn)

def Growth (f : ℝ → ℂ) (m : ℝ) := ∃ c : ℂ, c ≠ 0 ∧ Leading f m c

namespace Growth
variable {f g : ℝ → ℂ} {m n : ℝ}

lemma unique (h : Growth f m) (i : Growth g n) (he : f =ᶠ[atTop] g) : m=n := by
  obtain ⟨c,hc,hf⟩ := h
  obtain ⟨d,hd,hg⟩ := i
  have a : Leading g m c := (show Tendsto _ _ _ from hf).congr'
    (by filter_upwards [he] with t ht; rw [ht])
  exact (unique_lead hc hd a hg).1

lemma mul (h : Growth f m) (i : Growth g n) : Growth (fun t => f t * g t) (m+n) := by
  obtain ⟨c,hc,hf⟩ := h
  obtain ⟨d,hd,hg⟩ := i
  refine ⟨_,mul_ne_zero hc hd,?_⟩
  unfold Leading at *
  refine (hf.mul hg).congr' (Eventually.of_forall fun x => ?_)
  rw [mul_mul_mul_comm, mul_E,neg_add]

lemma div (h : Growth f m) (i : Growth g n) : Growth (fun t => f t / g t) (m-n) := by
  obtain ⟨c,hc,hf⟩ := h
  obtain ⟨d,hd,hg⟩ := i
  refine ⟨_,div_ne_zero hc hd,?_⟩
  unfold Leading at *
  refine (hf.div hg hd).congr' (Eventually.of_forall fun x => ?_)
  change E (-m) x * f x / (E (-n) x * g x) = _
  rw [mul_div_mul_comm]
  have e : E (-m) x / E (-n) x = E (-(m-n)) x := by
    simp only [E, ← Complex.ofReal_div, ← Real.exp_sub]
    congr 2
    ring
  rw [e]

lemma sqr (h : Growth f m) : Growth (fun t => f t ^ 2) (m+m) := by
  simpa only [sq] using h.mul h

lemma cube (h : Growth f m) : Growth (fun t => f t ^ 3) (m+m+m) := by
  simpa only [pow_succ] using h.sqr.mul h

end Growth

def ray (a b t : ℝ) : ℂ := b + (a:ℂ) * (t:ℂ) * I / (2 * π)
def prod (q : ℂ) := ∏' n : ℕ, (1 - q ^ (n+1))

lemma prod0 : Tendsto prod (𝓝 0) (𝓝 1) := by
  have t : DifferentiableAt ℂ prod 0 :=
    differentiableOn_tprod_one_sub_pow.differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  have p : prod 0=1 := by simp [prod]
  exact p ▸ t.continuousAt.tendsto

lemma param (a b t d l : ℝ) (hl : l ≠ 0) :
    Function.Periodic.qParam l ((d:ℂ)*ray a b t) =
    cexp (2*π*I*d*b/l) * E (-(d*a/l)) t := by
  unfold ray Function.Periodic.qParam E
  rw [ofReal_exp, ← exp_add]
  congr 1
  push_cast
  have pi0 : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring_nf
  simp only [I_sq]
  ring

lemma eta_growth (a b d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    Growth (fun t => eta ((d:ℂ)*ray a b t)) (-(d*a/24)) := by
  have q : Tendsto (fun t => Function.Periodic.qParam 1 ((d:ℂ)*ray a b t)) atTop (𝓝 0) := by
    simp_rw [param a b _ d 1 one_ne_zero]
    simpa only [mul_zero] using ((decay (neg_lt_zero.mpr (show 0 < d*a/1 from
      div_pos (mul_pos hd ha) zero_lt_one))).const_mul (cexp (2*π*I*d*b/(1:ℝ))))
  let c := cexp (2*π*I*d*b/(24:ℝ))
  refine ⟨c,Complex.exp_ne_zero _,?_⟩
  unfold Leading
  have u := (prod0.comp q).const_mul c
  rw [mul_one] at u
  refine u.congr' (Eventually.of_forall fun x => ?_)
  change c * prod _ = E _ x * (Function.Periodic.qParam 24 _ * prod _)
  rw [param a b x d 24 (by norm_num)]
  have e : E (- -(d*a/24)) x * E (-(d*a/24)) x = 1 := by
    rw [mul_E,neg_add_cancel]
    simp [E]
  change c * prod _ = E _ x * (c * E _ x * prod _)
  rw [← mul_assoc, mul_left_comm, e,mul_one]


lemma main_growth (a b : ℝ) (ha : 0<a) :
    Growth (fun t => F (ray a b t)) a := by
  have h := eta_growth a b
  have r := ((h 4 ha (by norm_num)).mul (h 8 ha (by norm_num)).cube).div
    (((h 2 ha (by norm_num)).sqr.mul (h 16 ha (by norm_num))).mul (h 32 ha (by norm_num)))
  norm_num at r
  unfold F
  convert r using 1
  ring

lemma inverse_growth : Growth (fun t => G (ray 1 0 t)) 5 := by
  have h := eta_growth 1 0
  have r := ((h 64 (by norm_num) (by norm_num)).mul (h 32 (by norm_num) (by norm_num)).cube).div
    (((h 128 (by norm_num) (by norm_num)).sqr.mul (h 16 (by norm_num) (by norm_num))).mul
    (h 8 (by norm_num) (by norm_num)))
  norm_num at r
  exact r

lemma ray_pos {t : ℝ} (ht : 0 < t) : 0 < (ray 1 0 t).im := by
  have e : ray 1 0 t = ((t / (2*π) : ℝ):ℂ)*I := by
    unfold ray
    push_cast
    ring
  rw [e, Complex.mul_I_im, ofReal_re]
  exact div_pos ht (mul_pos (by norm_num) Real.pi_pos)

/-- Any affine identification of the two cusps forces slope five. -/
theorem slope (a b : ℝ) (ha : 0<a)
    (h : ∀ t : ℝ, 0<t → F (W (ray 1 0 t)) = F (ray a b t)) : a=5 := by
  have e := (main_growth a b ha).sqr.unique inverse_growth.sqr (by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← h t ht,inversion (ray_pos ht)])
  linarith

#print axioms inversion
#print axioms main_growth
#print axioms inverse_growth
#print axioms slope
end IntegralMoonshine.Eta
end

