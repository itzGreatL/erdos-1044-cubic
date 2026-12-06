import QuarticModel1044

/-! A refined rational upper bound on a quartic petal. Author: GreatL. -/
namespace Quartic1044
open Polynomial Set MeasureTheory Erdos1044

private noncomputable def major (t : ℝ) := 1-572/1000*t+249/1000*t^2

/-- On each half interval use t = (l + h*y)/(1+y). After clearing
the positive denominator, both positivity certificates have nonnegative coefficients. -/
private lemma major_power {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1 ≤ major t ^ 8 * (1+t)^5 := by
  have interval (l h : ℝ) (hl : l ≤ t) (hh : t < h)
      (cert : ∀ y : ℝ, 0 ≤ y →
        (1+y)^21 ≤ ((1+y)^2-572/1000*(l+h*y)*(1+y)+249/1000*(l+h*y)^2)^8 *
          (1+y+(l+h*y))^5) : 1 ≤ major t ^ 8 * (1+t)^5 := by
    let y := (t-l)/(h-t)
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh.le)
    have eq : t*(1+y) = l+h*y := by dsimp [y]; field_simp [sub_ne_zero.mpr hh.ne']; ring
    have H := cert y hy
    rw [← eq] at H
    rw [show (1+y)^2-572/1000*(t*(1+y))*(1+y)+249/1000*(t*(1+y))^2 =
        major t*(1+y)^2 by unfold major; ring,
      show 1+y+t*(1+y) = (1+t)*(1+y) by ring,mul_pow,mul_pow,← pow_mul] at H
    apply le_of_mul_le_mul_right (a := (1+y)^21) _ (by positivity)
    calc
      _ = (1+y)^21 := one_mul _
      _ ≤ _ := H
      _ = _ := by generalize (1+y) = A; generalize major t = B; generalize (1+t) = C; ring
  by_cases h : t < 1/2
  · apply interval 0 (1/2) ht h
    intro y hy
    apply sub_nonneg.mp
    ring_nf
    positivity
  by_cases h' : t < 1
  · apply interval (1/2) 1 (le_of_not_gt h) h'
    intro y hy
    apply sub_nonneg.mp
    ring_nf
    positivity
  have e : t = 1 := by linarith
  norm_num [e,major]

private lemma rate_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1+t)^(-(5/8):ℝ) ≤ major t := by
  have pos : 0 < 1+t := by linarith
  have qpos : 0 ≤ major t := by unfold major; nlinarith [sq_nonneg t]
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) qpos
  rw [← Real.rpow_mul_natCast pos.le]
  norm_num
  rw [← one_div]
  exact (div_le_iff₀ (pow_pos pos 5)).mpr (major_power ht ht')

theorem model_lt_1387_div_500 : maxBoundaryLength modelQuartic < ENNReal.ofReal (1387/500) := by
  apply model_boundary_le_integral.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
  let F (x : ℝ) := (1+x^3)*(1+x^8)^(-(5/8):ℝ)
  let G (x : ℝ) := (1+x^3)*major (x^8)
  have hf : Continuous F := (by fun_prop : Continuous (fun x : ℝ => 1+x^3)).mul
    (Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity)))
  have hg : Continuous G := by unfold G major; fun_prop
  have H := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (hf.intervalIntegrable (μ := volume) 0 1) (hg.intervalIntegrable 0 1)
    (fun x hx => mul_le_mul_of_nonneg_left (rate_le (by positivity) (pow_le_one₀ hx.1 hx.2))
      (by have := hx.1; positivity : 0 ≤ 1+x^3))
  have expr : G = fun x : ℝ => 1+x^3-(572/1000)*x^8-(572/1000)*x^11+
      (249/1000)*x^16+(249/1000)*x^19 := by funext x; unfold G major; ring
  rw [expr] at H
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [
    intervalIntegral.integral_add,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
    integral_pow,intervalIntegral.integral_const] at H
  have rad : (2:ℝ)^(1/4:ℝ) ≤ 11893/10000 := by
    by_contra! hh
    have pow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11893/10000) hh.le 4
    rw [← Real.rpow_mul_natCast (by norm_num)] at pow
    norm_num at pow
  change 2*(2:ℝ)^(1/4:ℝ)*(∫ x in (0:ℝ)..1, F x) < _
  norm_num at H
  nlinarith [mul_le_mul_of_nonneg_left H (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (1/4:ℝ))]

#print axioms model_lt_1387_div_500
end Quartic1044
