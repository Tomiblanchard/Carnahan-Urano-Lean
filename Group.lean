module
/- Group-theoretic end of the argument for the actual eta quotient.
   A finite-index integral subgroup suffices. Lean 4.37. -/
public import Eta
public import PoleTrace
public import Mathlib.GroupTheory.Index

@[expose] public section


open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
noncomputable section
namespace IntegralMoonshine.Eta
open PoleTrace

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℝ
def T : SL := .mk !![1,1;0,1] (by norm_num [det_fin_two])
def value (g : SL) (z : ℂ) :=
  ((g 0 0 : ℂ)*z + g 0 1) / ((g 1 0 : ℂ)*z + g 1 1)

lemma det_one (g : SL) : PoleTrace.det (g : M) = 1 :=
  (Matrix.det_fin_two _).symm.trans g.property

lemma determinant (g : SL) (hz : g 1 1 = 0) : g 0 1 * g 1 0 = -1 := by
  have e : g 0 0*g 1 1 - g 0 1*g 1 0 = 1 := det_one g
  rw [hz,mul_zero] at e
  linarith

lemma c_ne (g : SL) (hz : g 1 1 = 0) : g 1 0 ≠ 0 := by
  intro hc
  have h := determinant g hz
  rw [hc,mul_zero] at h
  norm_num at h

lemma to_ray (g : SL) (hz : g 1 1 = 0) {t : ℝ} (ht : 0<t) :
    value g (W (ray 1 0 t)) = ray (256/(g 1 0 * g 1 0)) (g 0 0/g 1 0) t := by
  have nc := c_ne g hz
  have e : g 0 1 = -1 / g 1 0 := (eq_div_iff nc).mpr (determinant g hz)
  have r : ray 1 0 t ≠ 0 := by intro h; have := ray_pos ht; simp [h] at this
  have n : (g 1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr nc
  calc
    _ = ((g 0 0 : ℂ)/g 1 0) + (256/((g 1 0 : ℂ)*g 1 0)) * ray 1 0 t := by
      unfold value W
      rw [hz,e]
      push_cast
      field_simp [n, r]
      ring
    _ = _ := by unfold ray; push_cast; ring

lemma force_scale (g : SL) (hz : g 1 1 = 0)
    (inv : ∀ z : ℂ, 0 < z.im → F (value g z) = F z) :
    5*(g 1 0*g 1 0) = 256 := by
  have hc := mul_self_pos.mpr (c_ne g hz)
  have s := slope (256/(g 1 0*g 1 0)) (g 0 0/g 1 0) (div_pos (by norm_num) hc) (by
    intro t ht
    rw [← to_ray g hz ht]
    have h : 0 < (W (ray 1 0 t)).im := by
      have pos : 0 < (256 * ray 1 0 t).im := by
        have := ray_pos ht
        norm_num
        positivity
      simpa only [W, neg_div, one_div, inv_neg] using
        (UpperHalfPlane.im_inv_neg_coe_pos (⟨_,pos⟩ : UpperHalfPlane))
    exact (inv _ h).symm)
  exact ((div_eq_iff hc.ne').mp s).symm

lemma trace_product (g : SL) :
    tr ((T * g * T * g⁻¹ : SL) : M) = 2 - g 1 0*g 1 0 := by
  have e : g 0 0*g 1 1 - g 0 1*g 1 0 = 1 := det_one g
  simp only [tr, coe_mul, coe_inv, adjugate_fin_two, Matrix.mul_apply,Fin.sum_univ_two]
  simp [T]
  linarith

/-- No member taking zero to infinity can preserve the actual eta quotient
    in any group containing T with an integral-trace subgroup of finite index. -/
theorem no_identification (A H : Subgroup SL)
    (hfin : H.relIndex A ≠ 0)
    (hint : ∀ h ∈ H, ∃ n : ℤ, tr (h : M) = (n : ℝ))
    (hT : T ∈ A) (g : SL) (hg : g ∈ A) (hz : g 1 1 = 0)
    (inv : ∀ z : ℂ, 0 < z.im → F (value g z) = F z) : False := by
  let v := T * g * T * g⁻¹
  have hv : v ∈ A := A.mul_mem (A.mul_mem (A.mul_mem hT hg) hT) (A.inv_mem hg)
  obtain ⟨n,hn,_,hp⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hfin hv
  obtain ⟨k,hk⟩ := hint _ hp.1
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    rw [coe_pow] at hk
    exact impossible (v : M) (det_one v) (g 1 0) (trace_product g)
      (Or.inr (force_scale g hz inv)) n k hk

#print axioms force_scale
#print axioms trace_product
#print axioms no_identification

/- A collision in the upper half-plane itself. -/
open Filter
open scoped Real Topology ComplexOrder

def vertical (y : ℝ) := (y:ℂ)*Complex.I
def hgt (y : ℝ) := ‖F (vertical y)‖

lemma height_ray (y : ℝ) : ray 1 0 (2*π*y) = vertical y := by
  unfold vertical ray
  push_cast
  have p : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  rw [zero_add]

lemma coe_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ (t:ℂ) :=
  Complex.nonneg_iff.mpr ⟨h,rfl⟩

lemma small_vertical {y : ℝ} (hy : 0<y) :
    W (vertical y) = vertical (1/(256*y)) := by
  have p : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  unfold W vertical
  push_cast
  field_simp [p,Complex.I_ne_zero]
  simp [Complex.I_sq]

lemma eta_nonneg (d : ℝ) {y : ℝ} (hd : 0<d) (hy : 0<y) :
    0 ≤ ModularForm.eta ((d:ℂ)*vertical y) := by
  have u (l : ℝ) (hl : 0 < l) :
      Function.Periodic.qParam l ((d:ℂ)*vertical y) =
        (Real.exp (-(d/l)*(2*π*y)):ℂ) := by
    rw [← height_ray, param 1 0 _ d l hl.ne']
    simp [Cusp.E]
  unfold ModularForm.eta ModularForm.eta_q
  apply mul_nonneg
  · rw [u _ (by norm_num)]
    exact coe_nonneg (Real.exp_pos _).le
  · apply tprod_nonneg
    intro n
    rw [u _ (by norm_num),← Complex.ofReal_pow, ← Complex.ofReal_one,← Complex.ofReal_sub]
    refine coe_nonneg (sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le ?_))
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity))

lemma on_axis {y : ℝ} (hy : 0<y) : F (vertical y) = (hgt y:ℂ) := by
  have u (n : ℕ) (hn : 0<n) := eta_nonneg n (Nat.cast_pos.mpr hn) hy
  have a := u 4 (by decide)
  have b := u 8 (by decide)
  have c := u 2 (by decide)
  have d := u 16 (by decide)
  have e := u 32 (by decide)
  norm_num only [Nat.cast_ofNat,Complex.ofReal_ofNat] at a b c d e
  apply Complex.eq_coe_norm_of_nonneg
  have r := mul_nonneg a (pow_nonneg b 3)
  have s := mul_nonneg (mul_nonneg (pow_nonneg c 2) d) e
  unfold F
  rw [Complex.eq_coe_norm_of_nonneg r,Complex.eq_coe_norm_of_nonneg s,← Complex.ofReal_div]
  exact coe_nonneg (by positivity)

lemma cont_axis {y : ℝ} (hy : 0<y) : ContinuousAt hgt y := by
  have im (d : ℕ) (hd : 0<d) : 0 < ((d:ℂ)*vertical y).im := by
    simpa [vertical] using mul_pos (Nat.cast_pos (α:=ℝ) |>.mpr hd) hy
  have u (d : ℕ) (hd : 0<d) :
      ContinuousAt (fun x => ModularForm.eta ((d:ℂ)*vertical x)) y :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (im d hd)).continuousAt.comp
      (f := fun x => (d:ℂ)*vertical x) (by unfold vertical; fun_prop)
  have a := (u 4 (by decide)).mul ((u 8 (by decide)).pow 3)
  have b := (((u 2 (by decide)).pow 2).mul (u 16 (by decide))).mul (u 32 (by decide))
  have s := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (ModularForm.eta_ne_zero (im 2 (by decide))))
    (ModularForm.eta_ne_zero (im 16 (by decide)))) (ModularForm.eta_ne_zero (im 32 (by decide)))
  have h := (a.div b s).norm
  norm_num only [Nat.cast_ofNat] at h
  exact h

lemma Growth.unbounded {f : ℝ → ℂ} {m : ℝ} (g : Growth f m) (hm : 0<m) :
    Tendsto (fun t => ‖f t‖) atTop atTop := by
  obtain ⟨c,hc,h⟩ := g
  unfold Cusp.Leading at h
  have u := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hm)
  refine (u.atTop_mul_pos (norm_pos_iff.mpr hc) h.norm).congr' (Eventually.of_forall ?_)
  intro t
  change Real.exp (m*t) * ‖Cusp.E (-m) t * f t‖ = _
  rw [norm_mul,Cusp.E,Complex.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc,← Real.exp_add]
  simp

lemma both_ends : Tendsto hgt atTop atTop ∧
    Tendsto (fun y => hgt (1/(256*y))) atTop atTop := by
  have r := tendsto_id.const_mul_atTop (show 0 < 2*π by positivity)
  constructor
  · refine (((main_growth 1 0 zero_lt_one).unbounded zero_lt_one).comp r).congr'
      (Eventually.of_forall ?_)
    intro t
    change ‖F (ray 1 0 (2*π*t))‖ = hgt t
    rw [height_ray]; rfl
  · refine ((inverse_growth.unbounded (by norm_num)).comp r).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    change ‖G (ray 1 0 (2*π*t))‖ = hgt (1/(256*t))
    rw [height_ray,hgt,← small_vertical ht]
    have e := congrArg norm (inversion (z:=vertical t) (by simpa [vertical] using ht))
    rw [norm_pow,norm_pow] at e
    nlinarith [norm_nonneg (G (vertical t)),norm_nonneg (F (W (vertical t)))]

/-- Two heights with the very same complex value and unbounded height ratio. -/
theorem collision (B : ℝ) (hB : 0<B) : ∃ y t : ℝ, 0<y ∧ 1≤t ∧ B*y<1 ∧
    F (vertical y) = F (vertical t) := by
  obtain ⟨hi,lo⟩ := both_ends
  obtain ⟨s,hs,hsB,e⟩ := ((eventually_gt_atTop 0).and
    ((eventually_gt_atTop B).and (lo.eventually (eventually_ge_atTop (hgt 1))))).exists
  let y : ℝ := 1/(256*s)
  have hy : 0<y := by unfold y; positivity
  have by1 : B*y<1 := by
    unfold y
    rw [← mul_div_assoc,mul_one,div_lt_one (by positivity)]
    linarith
  obtain ⟨v,hv,w⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hi.eventually (eventually_ge_atTop (hgt y)))).exists
  have cont : ContinuousOn hgt (Set.Icc 1 v) :=
    fun _ h => (cont_axis (zero_lt_one.trans_le h.1)).continuousWithinAt
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hv cont (show hgt y ∈ Set.Icc _ _ from ⟨e,w⟩)
  exact ⟨y,t,hy,ht.1,by1,by rw [on_axis hy,on_axis (zero_lt_one.trans_le ht.1),eq]⟩


def lower (x : ℝ) : SL := .mk !![1,0;x,1] (by norm_num [det_fin_two])

lemma lower_pow (x : ℝ) (n : Nat) : (lower x)^n = lower (n*x) := by
  induction n with
  | zero =>
    apply Subtype.ext
    simp [lower, Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ,ih]
    apply Subtype.ext
    simp [lower,add_mul]

lemma conjugate_entry (g : SL) (x : ℝ) (n : Nat) :
    (((g*lower x*g⁻¹)^n : SL) : M) 1 0 = n*x*(g 1 1)^2 := by
  have h : (g*lower x*g⁻¹)^n = g*(lower x)^n*g⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,pow_succ]; group
  rw [h,lower_pow]
  simp only [coe_mul,coe_inv,adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  simp [lower]
  ring

lemma bounded_entry (A H : Subgroup SL) (hfin : H.relIndex A ≠ 0)
    (hint : ∀ h ∈ H, ∃ n : ℤ, h 1 0 = n)
    (g : SL) (hg : g ∈ A) (x : ℝ) (hx : 0<x) (hlo : lower x ∈ A) (hd : g 1 1 ≠ 0) :
    1 ≤ (H.relIndex A : ℝ)*x*(g 1 1)^2 := by
  have eq : g*lower x*g⁻¹ ∈ A := A.mul_mem (A.mul_mem hg hlo) (A.inv_mem hg)
  obtain ⟨n,hn,hk,h⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hfin eq
  obtain ⟨z,hz⟩ := hint _ h.1
  rw [conjugate_entry] at hz
  have p : (0:ℝ) < z := by rw [← hz]; positivity
  have pp : (0:ℤ) < z := by exact_mod_cast p
  calc
    _ ≤ (z:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ z from pp)
    _ = _ := hz.symm
    _ ≤ _ := by gcongr

lemma value_relation (g : SL) {y t : ℝ} (hy : 0 < y)
    (hm : value g (vertical y) = vertical t) :
    y = t*((g 1 0)^2*y^2 + (g 1 1)^2) := by
  have h : ((g 1 0:ℂ)*vertical y+g 1 1) ≠ 0 := by
    intro a
    have b := congrArg Complex.re a
    have c := congrArg Complex.im a
    simp [vertical] at b c
    have r := det_one g
    change g 0 0*g 1 1 - g 0 1*g 1 0 = 1 at r
    rw [b,c.resolve_right hy.ne'] at r
    norm_num at r
  have a := (div_eq_iff h).mp hm
  have u := congrArg Complex.re a
  have v := congrArg Complex.im a
  simp [vertical] at u v
  have e : g 0 0*g 1 1 - g 0 1*g 1 0 = 1 := det_one g
  linear_combination -y*e + g 1 1*v - g 1 0*y*u


/-- The concrete eta quotient cannot be one-to-one on the open quotient.
    Take H = Γ₀(N) and x=N for the groups of Conjecture 1.1. -/
theorem inequivalent (A H : Subgroup SL) (hfin : H.relIndex A ≠ 0)
    (hint : ∀ h ∈ H, ∀ i j, ∃ n : ℤ, h i j = n)
    (hT : T ∈ A) (x : ℝ) (hx : 0<x) (hlo : lower x ∈ A)
    (inv : ∀ g ∈ A, ∀ z : ℂ, 0 < z.im → F (value g z) = F z) :
    ∃ y t : ℝ, 0 < y ∧ 0 < t ∧ F (vertical y) = F (vertical t) ∧
      ∀ g ∈ A, value g (vertical y) ≠ vertical t := by
  let B := (H.relIndex A:ℝ)*x
  have hB : 0 < B := by
    have h : 0 < H.relIndex A := Nat.pos_of_ne_zero hfin
    unfold B
    positivity
  obtain ⟨y,t,hy,ht,hby,eq⟩ := collision B hB
  refine ⟨y,t,hy,zero_lt_one.trans_le ht,eq,?_⟩
  intro g hg e
  have htint : ∀ h ∈ H, ∃ n : ℤ, tr (h:M) = (n:ℝ) := by
    intro h hh
    obtain ⟨a,ha⟩ := hint h hh 0 0
    obtain ⟨b,hb⟩ := hint h hh 1 1
    exact ⟨a+b,by rw [tr,ha,hb,Int.cast_add]⟩
  have hd : g 1 1 ≠ 0 := fun z => no_identification A H hfin htint hT g hg z (inv g hg)
  have hb : 1 ≤ B*(g 1 1)^2 := bounded_entry A H hfin (fun h hh => hint h hh 1 0)
    g hg x hx hlo hd
  have hu : (g 1 1)^2 ≤ y := by
    calc
      _ ≤ (g 1 0)^2*y^2 + (g 1 1)^2 := le_add_of_nonneg_left (by positivity)
      _ ≤ t*((g 1 0)^2*y^2 + (g 1 1)^2) := le_mul_of_one_le_left (by positivity) ht
      _ = y := (value_relation g hy e).symm
  exact (not_le.mpr hby) (hb.trans (mul_le_mul_of_nonneg_left hu hB.le))

#print axioms inequivalent


#print axioms collision
#print axioms bounded_entry
#print axioms value_relation
end IntegralMoonshine.Eta
end
