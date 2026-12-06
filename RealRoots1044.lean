import ConnectedDegree1044
import Higher1044

/-! Uniform fixed-degree comparison for collinear roots. Author: GreatL. -/
namespace RealRoots1044
open Polynomial Set Erdos1044
open scoped BigOperators

private noncomputable def q (a : ℝ) : ℝ := 1+(-1/64-9/10*a+22/25*(1-a^2))/32

private lemma q_pos {a : ℝ} (ha : |a| ≤ 1) : 0 < q a := by
  have h := abs_le.mp ha
  dsimp [q]
  nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (by linarith : 0 ≤ 1+a)]

private lemma tangent {z v : ℝ} (hz : 0 ≤ z) (hv : 0 < v) :
    v^32+32*v^31*(z-v) ≤ z^32 := by
  have hh := one_add_mul_sub_le_pow (by linarith [div_nonneg hz hv.le] : -1 ≤ z/v) 32
  have h := mul_le_mul_of_nonneg_right hh (pow_nonneg hv.le 32)
  rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hv.ne')] at h
  calc
    _ = (1+(32:ℝ)*(z/v-1))*v^32 := by field_simp
    _ ≤ _ := h

/-- A rational majorant for the product at the outer endpoint; both tangent bounds
are checked at exact rational coefficients throughout their intervals. -/
private lemma endpoint_factor {a : ℝ} (ha : |a| ≤ 1) : 139/100-a ≤ (q a)^32 := by
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  by_cases h : a ≤ 19/40
  · apply le_trans _ (tangent (q_pos ha).le (by norm_num : (0:ℝ) < 1027/1000))
    dsimp [q]
    nlinarith only [h,hl,mul_nonneg (by linarith : 0 ≤ a+1) (sub_nonneg.mpr h)]
  · apply le_trans _ (tangent (q_pos ha).le (by norm_num : (0:ℝ) < 39/40))
    dsimp [q]
    nlinarith only [h,hu,mul_nonneg (by linarith : 0 ≤ a-19/40) (sub_nonneg.mpr hu)]

private lemma factor_inner {x a : ℝ} (hx : |x| ≤ 1) (ha : |a| ≤ 1) :
    |x-a| ≤ 1-a*x-(1-|x|)*(1-a^2)/2 := by
  obtain ⟨ax,bx⟩ := abs_le.mp hx
  obtain ⟨aa,ba⟩ := abs_le.mp ha
  have h1 : 0 ≤ 1-a := by linarith
  have h2 : 0 ≤ 1+a := by linarith
  have h3 : 0 ≤ 1-|x| := by linarith
  apply abs_le.mpr
  constructor
  · have h : 0 ≤ (1-a)*(1+x-(1-|x|)*(1+a)/2) := by
      apply mul_nonneg h1
      nlinarith [mul_nonneg h3 h1,le_abs_self x,neg_le_abs x]
    nlinarith
  · have h : 0 ≤ (1+a)*(1-x-(1-|x|)*(1-a)/2) := by
      apply mul_nonneg h2
      nlinarith [mul_nonneg h3 h2,le_abs_self x,neg_le_abs x]
    nlinarith

private lemma prod_sub_exp {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i, f i ≤ Real.exp (∑ i, (f i-1)) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => hf i) (fun i _ => by linarith [Real.add_one_le_exp (f i-1)])

private lemma positive_interval {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hm : 0 ≤ ∑ i, a i)
    {x : ℝ} (hx : 0 < x) (hx' : x < 1) : ∏ i, |x-a i| < 1 := by
  have h (i : Fin n) : |x-a i| < Real.exp (-(a i*x)) := by
    by_cases hzero : a i = 0
    · simp [hzero,abs_of_pos hx,hx']
    · have aux := factor_inner (x := x) (a := a i) (by rw [abs_of_pos hx]; exact hx'.le) (ha i)
      have hi := abs_le.mp (ha i)
      have defic : 0 ≤ (1-|x|)*(1-(a i)^2) := by
        apply mul_nonneg (by rw [abs_of_pos hx]; linarith)
        nlinarith [mul_nonneg (sub_nonneg.mpr hi.2) (by linarith [hi.1] : 0 ≤ 1+a i)]
      linarith [Real.add_one_lt_exp (neg_ne_zero.mpr (mul_ne_zero hzero hx.ne'))]
  have : NeZero n := ⟨by omega⟩
  by_cases hz : ∃ i, x-a i = 0
  · obtain ⟨i,hi⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    norm_num
  calc
    _ < ∏ i, Real.exp (-(a i*x)) := Finset.prod_lt_prod_of_nonempty
      (fun i _ => abs_pos.mpr (fun e => hz ⟨i,e⟩)) (fun i _ => h i) Finset.univ_nonempty
    _ = Real.exp (-((∑ i, a i)*x)) := by rw [← Real.exp_sum,Finset.sum_neg_distrib,Finset.sum_mul]
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hm hx.le])

private theorem interval_of_mean_nonneg {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hm : 0 ≤ ∑ i, a i) :
    ∃ l u : ℝ, 1387/1000 ≤ u-l ∧ ∀ x ∈ Icc l u, ∏ i, |x-a i| < 1 := by
  let M := ∑ i, a i
  let D := ∑ i, (1-(a i)^2)
  have npos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  change 0 ≤ M at hm
  have negPart {x : ℝ} (hx : -1 ≤ x) (hx' : x ≤ 0)
      (h : -x*M - (1+x)/2*D < 0) : ∏ i, |x-a i| < 1 := by
    apply (prod_sub_exp _ (fun i => abs_nonneg _)).trans_lt
    apply Real.exp_lt_one_iff.mpr
    calc
      _ ≤ ∑ i, (-(a i*x) - ((1+x)/2)*(1-(a i)^2)) := Finset.sum_le_sum (fun i _ => by
        have H := factor_inner (x := x) (a := a i) (abs_le.mpr ⟨hx,by linarith⟩) (ha i)
        rw [abs_of_nonpos hx'] at H
        linarith)
      _ = -x*M - (1+x)/2*D := by
        rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.sum_mul,← Finset.mul_sum]
        dsimp [M,D]; ring
      _ < _ := h
  have pastOne {x : ℝ} (hx : 1 ≤ x) (hs : (n:ℝ)*(x-1) < M) : ∏ i, |x-a i| < 1 := by
    apply (prod_sub_exp _ (fun i => abs_nonneg _)).trans_lt
    apply Real.exp_lt_one_iff.mpr
    have e (i : Fin n) : |x-a i|-1 = (x-1)-a i := by
      rw [abs_of_nonneg (by linarith [(abs_le.mp (ha i)).2] : 0 ≤ x-a i)]; ring
    simp_rw [e,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp [M] at hs; linarith
  by_cases good : 22/25*D < 9/10*M+(n:ℝ)/64
  · have Ppos : 0 < ∏ i, q (a i) := Finset.prod_pos (fun i _ => q_pos (ha i))
    have Plt : ∏ i, q (a i) < 1 := by
      apply (prod_sub_exp _ (fun i => (q_pos (ha i)).le)).trans_lt
      apply Real.exp_lt_one_iff.mpr
      have e (i : Fin n) : q (a i)-1 = (-1/64 - 9/10*a i + 22/25*(1-(a i)^2))/32 := by
        dsimp [q]; ring
      simp_rw [e]
      rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      change (_ - 9/10*M + 22/25*D)/32 < 0
      linarith
    refine ⟨1/1000,139/100,by norm_num,fun x hx => ?_⟩
    by_cases hx' : x < 1
    · exact positive_interval hn a ha hm (by linarith [hx.1]) hx'
    calc
      _ ≤ ∏ i, (q (a i))^32 := Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => by
        rw [abs_of_nonneg (by linarith [(abs_le.mp (ha i)).2] : 0 ≤ x-a i)]
        exact (sub_le_sub_right hx.2 _).trans (endpoint_factor (ha i)))
      _ = (∏ i, q (a i))^32 := Finset.prod_pow ..
      _ < _ := pow_lt_one₀ Ppos.le Plt (by decide)
  have dpos : 0 < D := by push Not at good; linarith
  by_cases hM : M ≤ 39/50*D
  · refine ⟨-39/100,999/1000,by norm_num,fun x hx => ?_⟩
    by_cases hx' : 0 < x
    · exact positive_interval hn a ha hm hx' (by linarith [hx.2])
    apply negPart (by linarith [hx.1]) (le_of_not_gt hx')
    nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ -x by linarith),
      mul_nonneg (by linarith [hx.1] : 0 ≤ x+39/100) dpos.le,dpos]
  · have mid : (n:ℝ)*68/1000 ≤ M := by push Not at good hM; linarith
    have md : M ≤ D := by push Not at good; linarith
    refine ⟨-321/1000,1067/1000,by norm_num,fun x hx => ?_⟩
    by_cases hi : 1 ≤ x
    · exact pastOne hi (by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) npos.le])
    by_cases lo : 0 < x
    · exact positive_interval hn a ha hm lo (lt_of_not_ge hi)
    apply negPart (by linarith [hx.1]) (le_of_not_gt lo)
    nlinarith only [mul_nonneg (sub_nonneg.mpr md) (show 0 ≤ -x by linarith),
      mul_nonneg (by linarith [hx.1] : 0 ≤ x+321/1000) dpos.le,dpos]

/-- A closed subinterval of the real sublevel set, independent of the positive degree. -/
theorem long_real_interval {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    ∃ l u : ℝ, 1387/1000 ≤ u-l ∧ ∀ x ∈ Icc l u, ∏ i, |x-a i| < 1 := by
  by_cases hm : 0 ≤ ∑ i, a i
  · exact interval_of_mean_nonneg hn a ha hm
  obtain ⟨l,u,h,H⟩ := interval_of_mean_nonneg hn (fun i => -a i)
    (fun i => by simpa using ha i) (by rw [Finset.sum_neg_distrib]; linarith)
  refine ⟨-u,-l,by linarith,fun x hx => ?_⟩
  have h' := H (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have e (i : Fin n) : |-x - -a i| = |x-a i| := by rw [show -x - -a i = -(x-a i) by ring,abs_neg]
  simpa only [e] using h'

/-- A lower bound for every admissible polynomial whose roots lie on one affine line.
The line with unit direction v consists of the points z satisfying Im(z/v) = b. -/
theorem collinear_lower_bound {p : ℂ[X]} (hp : IsAdmissible p) {v : ℂ} (hv : ‖v‖ = 1)
    {b : ℝ} (line : ∀ z : ℂ, p.IsRoot z → (z/v).im = b) :
    ENNReal.ofReal (1387/500) ≤ maxBoundaryLength p := by
  obtain ⟨n,hn,w,hw,fac⟩ := hp
  have nz : v ≠ 0 := by intro e; simp [e] at hv
  have deg : p.natDegree = n := by
    simp [fac,natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero (w i))]
  let a (i : Fin n) := (w i/v).re
  have ha (i : Fin n) : |a i| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (by simpa [norm_div,hv] using hw i)
  let f (x : ℝ) := v*(⟨x,b⟩:ℂ)
  have cf : Continuous f := by
    have e (x : ℝ) : (⟨x,b⟩:ℂ) = (x:ℂ) + (b:ℂ)*Complex.I := (Complex.re_add_im _).symm
    unfold f; simp_rw [e]; fun_prop
  have repr (i : Fin n) : w i = f (a i) := by
    have root : p.IsRoot (w i) := by
      rw [Polynomial.IsRoot,fac,eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    have h : (⟨a i,b⟩:ℂ) = w i / v := Complex.ext rfl (line _ root).symm
    unfold f; rw [h,mul_comm,div_mul_cancel₀ _ nz]
  have normDiff (x y : ℝ) : ‖f x-f y‖ = |x-y| := by
    unfold f
    rw [← mul_sub,norm_mul,hv,one_mul, show (⟨x,b⟩:ℂ)-⟨y,b⟩ = ((x-y:ℝ):ℂ) by
      apply Complex.ext <;> simp]
    exact Complex.norm_real _
  obtain ⟨l,u,span,H⟩ := long_real_interval hn a ha
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  have sub : f '' Icc l u ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    change ‖p.eval (f x)‖ < 1
    simp only [fac,eval_prod,eval_sub,eval_X,eval_C,norm_prod]
    simpa only [repr,normDiff] using H x hx
  have hlu : l ≤ u := by linarith
  have hl : f l ∈ f '' Icc l u := ⟨l,⟨le_rfl,hlu⟩,rfl⟩
  have hu : f u ∈ f '' Icc l u := ⟨u,⟨hlu,le_rfl⟩,rfl⟩
  have hcomp := (isPreconnected_Icc.image f cf.continuousOn).subset_connectedComponentIn hl sub hu
  have hne : f u ≠ f l := by
    intro eq
    have h := normDiff u l
    rw [eq,sub_self,norm_zero,abs_of_nonneg (sub_nonneg.mpr hlu)] at h
    linarith
  have hlen := ConnectedDegree1044.component_chord (p := p) (by omega) (sub hl) hcomp hne
  rw [normDiff,abs_of_nonneg (sub_nonneg.mpr hlu)] at hlen
  exact (ENNReal.ofReal_le_ofReal (by linarith : 1387/500 ≤ 2*(u-l))).trans hlen

/-- Strict fixed-degree comparison for all collinear root configurations from degree four. -/
theorem fixed_degree_of_collinear {p : ℂ[X]} (hp : IsAdmissible p) (hd : 4 ≤ p.natDegree)
    {v : ℂ} (hv : ‖v‖ = 1) {b : ℝ} (line : ∀ z : ℂ, p.IsRoot z → (z/v).im = b) :
    maxBoundaryLength (X^p.natDegree-1) < maxBoundaryLength p := by
  exact (ConnectedDegree1044.model_lt_1387_div_500 hd).trans_le (collinear_lower_bound hp hv line)

/-- Exact remaining comparison after the separated, collinear, long-chord and
inscribed-disk cases have been removed. -/
theorem fixed_degree_lower_bound_iff_residual (n : ℕ) (hn : 4 ≤ n) :
    (∀ p : ℂ[X], IsAdmissible p → p.natDegree = n →
      maxBoundaryLength (X^n-1) ≤ maxBoundaryLength p) ↔
    (∀ p : ℂ[X], IsAdmissible p → p.natDegree = n →
      let S := {z : ℂ | ‖p.eval z‖ < 1}
      ¬ (p.roots.Nodup ∧ InjOn (connectedComponentIn S) (p.rootSet ℂ)) →
      (¬ ∃ v : ℂ, ‖v‖ = 1 ∧ ∃ b : ℝ, ∀ z : ℂ, p.IsRoot z → (z/v).im = b) →
      (∀ x ∈ S, ∀ y ∈ connectedComponentIn S x, ‖y-x‖ < 1387/1000) →
      (∀ c : ℂ, ¬ Metric.closedBall c (1/2) ⊆ S) →
      maxBoundaryLength (X^n-1) ≤ maxBoundaryLength p) := by
  constructor
  · exact fun all p hp hd _ _ _ _ => all p hp hd
  intro residual
  apply (Higher1044.fixed_degree_lower_bound_iff n (by omega)).mpr
  intro p hp hd paired
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  by_cases line : ∃ v : ℂ, ‖v‖ = 1 ∧ ∃ b : ℝ, ∀ z : ℂ, p.IsRoot z → (z/v).im = b
  · obtain ⟨v,hv,b,h⟩ := line
    simpa only [hd] using (fixed_degree_of_collinear hp (by omega) hv h).le
  by_cases short : ∀ x ∈ S, ∀ y ∈ connectedComponentIn S x, ‖y-x‖ < 1387/1000
  · by_cases noDisk : ∀ c : ℂ, ¬ Metric.closedBall c (1/2) ⊆ S
    · exact residual p hp hd paired line short noDisk
    push Not at noDisk
    obtain ⟨c,hc⟩ := noDisk
    have h := ConnectedDegree1044.disk_bound (p := p) (by omega) (by norm_num : (0:ℝ) < 1/2) hc
    apply (ConnectedDegree1044.model_lt_1387_div_500 hn).le.trans (le_trans _ h)
    apply ENNReal.ofReal_le_ofReal
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ (1/2)^2+(1/2)^2),
      Real.sqrt_nonneg ((1/2:ℝ)^2+(1/2)^2)]
  · push Not at short
    obtain ⟨x,hx,y,hy,h⟩ := short
    simpa only [hd] using (ConnectedDegree1044.strict_of_chord (p := p) (by omega) hx hy h).le

#print axioms fixed_degree_lower_bound_iff_residual
#print axioms long_real_interval
#print axioms collinear_lower_bound
#print axioms fixed_degree_of_collinear
end RealRoots1044
