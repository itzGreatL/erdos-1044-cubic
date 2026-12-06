import ConnectedDegree1044

/-! A variance bound for the roots gives an inscribed disk and a fixed-degree comparison.
Author: GreatL. -/

namespace Centroid1044
open Polynomial Set Erdos1044

/-- Translation of the sum of squared distances to the centroid of a finite family. -/
theorem sum_sq_about {n : ℕ} (a : Fin n → ℂ) {c : ℂ}
    (hc : ∑ i, a i = (n:ℂ)*c) (z : ℂ) :
    ∑ i, ‖z-a i‖^2 = (n:ℝ)*‖z-c‖^2 + ∑ i, ‖a i-c‖^2 := by
  have zero : ∑ i, (a i-c) = 0 := by rw [Finset.sum_sub_distrib,hc]; simp
  have re := congrArg Complex.re zero
  have im := congrArg Complex.im zero
  simp only [Complex.re_sum,Complex.im_sum,Complex.zero_re,Complex.zero_im] at re im
  have expn (i : Fin n) : ‖z-a i‖^2 =
      ‖z-c‖^2+‖a i-c‖^2 - (2*(z-c).re*(a i-c).re + 2*(z-c).im*(a i-c).im) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]; ring
  simp_rw [expn]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,re,im,mul_zero,
    add_zero,sub_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- A strict variance bound puts a whole closed disk around the centroid inside the sublevel. -/
theorem centroid_disk {n : ℕ} (a : Fin n → ℂ) {c : ℂ} {r : ℝ}
    (hc : ∑ i, a i = (n:ℂ)*c)
    (hv : ∑ i, ‖a i-c‖^2 < (n:ℝ)*(1-r^2)) :
    Metric.closedBall c r ⊆ {z : ℂ | ‖(∏ i, (X-C (a i))).eval z‖ < 1} := by
  intro z hz
  have ball : ‖z-c‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
  have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ball 2) (Nat.cast_nonneg n (α := ℝ))
  have sumlt : ∑ i, ‖z-a i‖^2 < (n:ℝ) := by rw [sum_sq_about a hc]; nlinarith only [sq,hv]
  have neg : (∑ i, (‖z-a i‖^2-1)) < 0 := by simpa [Finset.sum_sub_distrib] using sub_neg.mpr sumlt
  have prod : ∏ i, ‖z-a i‖^2 ≤ Real.exp (∑ i, (‖z-a i‖^2-1)) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod (fun i _ => sq_nonneg _) (fun i _ => by linarith [Real.add_one_le_exp (‖z-a i‖^2-1)])
  have small := prod.trans_lt (Real.exp_lt_one_iff.mpr neg)
  rw [Finset.prod_pow] at small
  change ‖(∏ i, (X-C (a i))).eval z‖ < 1
  simp only [eval_prod,norm_prod,eval_sub,eval_X,eval_C]
  nlinarith only [small,sq_nonneg ((∏ i, ‖z-a i‖)-1)]

/-- A normalized root variance below three quarters excludes a strict counterexample in every
degree at least four, regardless of how the roots are distributed among components. -/
theorem strict_of_variance {n : ℕ} (hn : 4 ≤ n) (a : Fin n → ℂ) {c : ℂ}
    (hc : ∑ i, a i = (n:ℂ)*c)
    (hv : ∑ i, ‖a i-c‖^2 < (n:ℝ)*(3/4)) :
    maxBoundaryLength (X^n-1) < maxBoundaryLength (∏ i, (X-C (a i))) := by
  have sub := centroid_disk (r := 1/2) a hc (by convert hv using 1; ring)
  have deg : (∏ i, (X-C (a i))).natDegree = n := by
    simp [natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero (a i))]
  have ball := ConnectedDegree1044.disk_bound (by omega) (by norm_num : (0:ℝ) < 1/2) sub
  apply (ConnectedDegree1044.model_lt_1387_div_500 hn).trans_le ((ENNReal.ofReal_le_ofReal ?_).trans ball)
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ (1/2)^2+(1/2)^2),
    Real.sqrt_nonneg ((1/2:ℝ)^2+(1/2)^2)]

/-- The open centroid disk gives the limiting boundary lower bound, including the
case of equality in the variance condition. -/
theorem variance_length {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ) {c : ℂ} {T : ℝ}
    (hT : 0 < T) (hc : ∑ i, a i = (n:ℂ)*c)
    (hv : ∑ i, ‖a i-c‖^2 ≤ (n:ℝ)*(1-T^2/8)) :
    ENNReal.ofReal (2*T) ≤ maxBoundaryLength (∏ i, (X-C (a i))) := by
  let p := ∏ i, (X-C (a i))
  change ENNReal.ofReal (2*T) ≤ maxBoundaryLength p
  by_cases top : maxBoundaryLength p = ⊤
  · rw [top]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal top]
  by_contra! bad
  let t := ((maxBoundaryLength p).toReal/2+T)/2
  have ht : 0 < t := by dsimp [t]; positivity
  have hlt : t < T := by dsimp [t]; linarith
  let r := Real.sqrt (t^2/8)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r^2=t^2/8 := Real.sq_sqrt (by positivity)
  have smaller : 1-T^2/8 < 1-r^2 := by
    rw [hr2]; nlinarith only [mul_pos (sub_pos.mpr hlt) (add_pos hT ht)]
  have sub := centroid_disk (r := r) a hc (hv.trans_lt (mul_lt_mul_of_pos_left smaller (by exact_mod_cast hn)))
  have deg : p.natDegree = n := by
    simp [p,natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero (a i))]
  have ball := ConnectedDegree1044.disk_bound (p := p) (by omega) hr sub
  have scale : Real.sqrt (r^2+r^2) = t/2 := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    rw [hr2]; ring
  rw [scale, ENNReal.ofReal_le_iff_le_toReal top] at ball
  dsimp only [t] at ball
  linarith

/-- For a strict counterexample the normalized variance must exceed 1 - T^2/8,
where T = 2^(1/n) (1+1/n). -/
theorem comparison_of_variance {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ) {c : ℂ}
    (hc : ∑ i, a i = (n:ℂ)*c)
    (hv : ∑ i, ‖a i-c‖^2 ≤ (n:ℝ)*(1-((2:ℝ)^(1/(n:ℝ))*(1+1/(n:ℝ)))^2/8)) :
    maxBoundaryLength (X^n-1) ≤ maxBoundaryLength (∏ i, (X-C (a i))) := by
  have h := variance_length hn a (by positivity) hc hv
  exact (ModelPetal1044.model_bound n hn).trans (by simpa only [mul_assoc] using h)

/-- In the closed unit disk a sufficiently displaced centroid alone guarantees the model bound. -/
theorem comparison_of_centroid {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1)
    {c : ℂ} (hc : ∑ i, a i = (n:ℂ)*c)
    (offset : ((2:ℝ)^(1/(n:ℝ))*(1+1/(n:ℝ)))^2 ≤ 8*‖c‖^2) :
    maxBoundaryLength (X^n-1) ≤ maxBoundaryLength (∏ i, (X-C (a i))) := by
  apply comparison_of_variance hn a hc
  have moment := sum_sq_about a hc 0
  simp only [zero_sub,norm_neg] at moment
  have bound : ∑ i, ‖a i‖^2 ≤ (n:ℝ) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      pow_le_pow_left₀ (norm_nonneg _) (ha i) 2)
    simpa using h
  have prod := mul_le_mul_of_nonneg_left offset (Nat.cast_nonneg n (α := ℝ))
  nlinarith only [prod,moment,bound]

#print axioms variance_length
#print axioms comparison_of_variance
#print axioms comparison_of_centroid
#print axioms strict_of_variance
end Centroid1044
