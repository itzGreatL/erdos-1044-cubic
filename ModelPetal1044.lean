import Cubic1044Core

/-! Uniform bounds for the model in every positive degree. Author: GreatL. -/
namespace ModelPetal1044
open Polynomial Set MeasureTheory MeasureTheory.Measure Erdos1044

private noncomputable def branch (k : ℕ) (w : ℂ) := w ^ (((k+1:ℕ) : ℂ)⁻¹)
private lemma branch_pow (k : ℕ) (w : ℂ) : branch k w ^ (k+1) = w :=
  Complex.cpow_nat_inv_pow w (n := k+1) (by omega)
private lemma branch_cont (k : ℕ) {w : ℂ} (h : 0 ≤ w.re) : ContinuousAt (branch k) w := by
  apply Complex.continuousAt_cpow_const_of_re_pos (Or.inl h)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]; positivity
private def petalSet (k : ℕ) := {z : ℂ | ‖z^(k+1)-1‖ < 1}

private lemma disk_re {w : ℂ} (h : ‖w-1‖ ≤ 1) : 0 ≤ w.re := by
  have := Complex.abs_re_le_norm (w-1)
  simp only [Complex.sub_re, Complex.one_re] at this
  linarith [(abs_le.mp (this.trans h)).1]

/-- The quotient by the principal root is a continuous root of unity on each
component. The resulting product identity extends to the frontier, including zero. -/
private theorem petal_frontier (k : ℕ) {p : ℂ} (hp : p ∈ petalSet k) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ frontier (connectedComponentIn (petalSet k) p),
      ‖z^(k+1)-1‖ = 1 ∧ z = u * branch k (z^(k+1)) := by
  let U := connectedComponentIn (petalSet k) p
  have sub : U ⊆ petalSet k := connectedComponentIn_subset _ _
  have pc : IsPreconnected U := isPreconnected_connectedComponentIn
  have pU : p ∈ U := mem_connectedComponentIn hp
  have op : IsOpen (petalSet k) := isOpen_lt (by fun_prop) continuous_const
  have cont : Continuous (fun z : ℂ => ‖z^(k+1)-1‖) := by fun_prop
  have cl : closure U ⊆ {z : ℂ | ‖z^(k+1)-1‖ ≤ 1} :=
    closure_minimal (fun z hz => (show ‖z^(k+1)-1‖ < 1 from sub hz).le) (isClosed_le cont continuous_const)
  let F (z : ℂ) := z / branch k (z^(k+1))
  have nz {z : ℂ} (hz : z ∈ U) : branch k (z^(k+1)) ≠ 0 := by
    intro h
    have eq := branch_pow k (z^(k+1))
    rw [h] at eq
    have hz0 : z = 0 := by simpa using eq.symm
    have := sub hz
    simp [hz0,petalSet] at this
  have cf : ContinuousOn F U := fun z hz => (continuousAt_id.div
    ((branch_cont k (disk_re (show ‖z^(k+1)-1‖ < 1 from sub hz).le)).comp (f := fun w : ℂ => w^(k+1)) (by fun_prop : ContinuousAt (fun w : ℂ => w^(k+1)) z))
    (nz hz)).continuousWithinAt
  have cub {z : ℂ} (hz : z ∈ U) : F z ^ (k+1) = 1 := by
    dsimp only [F]
    rw [div_pow, branch_pow k, div_self]
    rw [← branch_pow k (z^(k+1))]
    exact pow_ne_zero (k+1) (nz hz)
  have finite : (F '' U).Finite := by
    apply ((X^(k+1)-1 : ℂ[X]).roots.toFinset.finite_toSet).subset
    rintro _ ⟨z,hz,rfl⟩
    simp [Polynomial.IsRoot, cub hz, show (X^(k+1)-1 : ℂ[X]) ≠ 0 by intro h; have H := congrArg (Polynomial.eval 0) h; simp at H]
  have single := (pc.image F cf).isDiscrete_iff_subsingleton.mp finite.isDiscrete
  have unit := congrArg norm (cub pU)
  rw [norm_pow, norm_one] at unit
  refine ⟨F p, ?_, ?_⟩
  · exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by omega : k+1 ≠ 0)).mp (by simpa using unit)
  intro z hz
  have hcl : z ∈ closure U := frontier_subset_closure hz
  have hle := cl hcl
  constructor
  · apply le_antisymm hle
    by_contra! h
    have hcon := pc.subset_closure (subset_insert z U) (insert_subset hcl subset_closure)
    have hmem := hcon.subset_connectedComponentIn (mem_insert_of_mem z pU) (insert_subset h sub)
      (mem_insert z U)
    exact (disjoint_frontier_iff_isOpen.mpr (op.connectedComponentIn (x := p))).le_bot ⟨hz,hmem⟩
  · have hc : ContinuousAt (fun w : ℂ => w - F p * branch k (w^(k+1))) z :=
      continuousAt_id.sub (continuousAt_const.mul ((branch_cont k (disk_re hle)).comp (f := fun w : ℂ => w^(k+1)) (by fun_prop)))
    apply sub_eq_zero.mp
    apply hc.continuousWithinAt.eq_const_of_mem_closure hcl
    intro w hw
    exact sub_eq_zero.mpr ((div_eq_iff (nz hw)).mp
      (single (mem_image_of_mem _ hw) (mem_image_of_mem _ pU)))

-- In the power plane, the far charts run from 2 to 1 ± I. Reflection about 1
-- gives the near charts starting at 0. Taking both signs covers the whole circle.
private def den (k : ℕ) (s x : ℝ) : ℂ := ⟨1,s*x^(k+1)⟩
private noncomputable def far (k : ℕ) (s x : ℝ) : ℂ := 2 / den k s x
private noncomputable def nearArc (k : ℕ) (s x : ℝ) : ℂ := 2 - far k s x
private lemma den_ne (k : ℕ) (s x : ℝ) : den k s x ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num [den] at this

private lemma far_cover (k : ℕ) {w : ℂ} (hw : ‖w-1‖ = 1) (hr : 1 ≤ w.re) :
    ∃ s ∈ ({1,-1} : Set ℝ), ∃ x ∈ Icc (0:ℝ) 1, w = far k s x := by
  have eq := Complex.sq_norm (w-1)
  rw [hw,Complex.normSq_apply] at eq
  simp at eq
  have re : 0 < w.re := by linarith
  have im : |w.im| ≤ 1 := by
    simpa using (Complex.abs_im_le_norm (w-1)).trans hw.le
  let t := |w.im|/w.re
  have ht : 0 ≤ t := div_nonneg (abs_nonneg _) re.le
  have h1 : t ≤ 1 := (div_le_iff₀ re).mpr (by linarith)
  let x := t ^ (1/((k+1:ℕ):ℝ) : ℝ)
  have hx : x^(k+1) = t := by
    dsimp only [x]; rw [← Real.rpow_mul_natCast ht,one_div_mul_cancel (by positivity), Real.rpow_one]
  have hx1 : x ≤ 1 := by
    apply Real.rpow_le_one ht h1 (by positivity)
  have H (s : ℝ) (hs : s*|w.im| = -w.im) : w = far k s x := by
    apply (eq_div_iff (den_ne k s x)).mpr
    have he : s*x^(k+1) = -w.im/w.re := by rw [hx]; dsimp [t]; rw [mul_div_assoc',hs]
    apply Complex.ext
    · norm_num [Complex.mul_re,den,he]
      field_simp
      nlinarith
    · norm_num [Complex.mul_im,den,he]
      field_simp
      ring
  by_cases h : 0 ≤ w.im
  · exact ⟨-1,by simp,x,⟨Real.rpow_nonneg ht _,hx1⟩,H _ (by simp [abs_of_nonneg h])⟩
  · exact ⟨1,by simp,x,⟨Real.rpow_nonneg ht _,hx1⟩,H _ (by simp [abs_of_neg (lt_of_not_ge h)])⟩

private lemma circle_cover (k : ℕ) {w : ℂ} (hw : ‖w-1‖ = 1) :
    ∃ s ∈ ({1,-1} : Set ℝ), ∃ x ∈ Icc (0:ℝ) 1, w = far k s x ∨ w = nearArc k s x := by
  by_cases h : 1 ≤ w.re
  · obtain ⟨s,hs,x,hx,H⟩ := far_cover k hw h
    exact ⟨s,hs,x,hx,Or.inl H⟩
  · have eq : 2-w-1 = -(w-1) := by ring
    obtain ⟨s,hs,x,hx,H⟩ := far_cover k (w := 2-w) (by rw [eq,norm_neg,hw])
      (by simp; linarith)
    exact ⟨s,hs,x,hx,Or.inr (by unfold nearArc; rw [← H]; ring)⟩

private noncomputable def chart (k : ℕ) (b : Bool) (s : ℝ) : ℝ → ℂ :=
  if b then nearArc k s else far k s

private noncomputable def radius (k : ℕ) := (2:ℝ)^(1/((k+1:ℕ):ℝ))
private noncomputable def majorant (k : ℕ) (b : Bool) (x : ℝ) :=
  (if b then 1 else |x|^k) * radius k

private lemma chart_speed (k : ℕ) (b : Bool) {s : ℝ} (hs : |s| = 1) :
    ContinuousOn (branch k ∘ chart k b s) (Icc 0 1) ∧
    ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ (branch k ∘ chart k b s) x ∧
      ‖deriv (branch k ∘ chart k b s) x‖ ≤ majorant k b x := by
  have den_eq (y : ℝ) : den k s y = 1 + ((s*y^(k+1):ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp only [den,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.mul_I_re, Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,zero_add,neg_zero,add_zero]
  have dd (y : ℝ) : HasDerivAt (den k s) (((s*((k+1:ℕ):ℝ)*y^k:ℝ):ℂ)*Complex.I) y := by
    simp_rw [funext den_eq]
    simpa only [Nat.add_sub_cancel, mul_assoc] using! (((((hasDerivAt_pow (k+1) y).const_mul s).ofReal_comp).mul_const Complex.I).const_add 1)
  have df (y : ℝ) := (hasDerivAt_const y (2:ℂ)).div (dd y) (den_ne k s y)
  have cf (y : ℝ) : DifferentiableAt ℝ (chart k b s) y := by
    cases b
    · exact (df y).differentiableAt
    · exact (df y).differentiableAt.const_sub 2
  have coord (y : ℝ) : (far k s y).re = 2/Complex.normSq (den k s y) := by
    simp [far,Complex.div_re,den]
  have D (y : ℝ) : 1 ≤ ‖den k s y‖ := by
    simpa [den] using Complex.abs_re_le_norm (den k s y)
  have D2 (y : ℝ) : Complex.normSq (den k s y) = 1+(s*y^(k+1))^2 := by
    simp [den,Complex.normSq_apply]; ring
  have realpart (y : ℝ) : 0 ≤ (chart k b s y).re := by
    cases b
    · simp only [chart,Bool.false_eq_true,if_false,coord,D2]; positivity
    · change 0 ≤ (2-far k s y).re
      rw [Complex.sub_re,coord,D2]; norm_num
      apply (div_le_iff₀ (by positivity)).mpr; nlinarith [sq_nonneg (s*y^(k+1))]
  constructor
  · intro y hy
    exact ((branch_cont k (realpart y)).comp (cf y).continuousAt).continuousWithinAt
  intro x hx
  have xp := hx.1
  have sn : s ≠ 0 := by intro e; simp [e] at hs
  have rp : 0 < (chart k b s x).re := by
    cases b
    · simp only [chart,Bool.false_eq_true,if_false,coord,D2]; positivity
    · change 0 < (2-far k s x).re
      rw [Complex.sub_re,coord,D2]; norm_num
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith [sq_pos_of_ne_zero (mul_ne_zero sn (pow_ne_zero (k+1) xp.ne'))]
  let f := branch k ∘ chart k b s
  have diff : DifferentiableAt ℝ f x :=
    ((Complex.hasStrictDerivAt_cpow_const (c := (((k+1:ℕ):ℂ)⁻¹)) (Or.inl rp)).hasDerivAt.differentiableAt.restrictScalars ℝ).comp x (cf x)
  refine ⟨diff,?_⟩
  have power : (fun y => f y ^ (k+1)) = chart k b s := funext fun y => branch_pow k _
  have chain := (diff.hasDerivAt.fun_pow (k+1)).deriv
  rw [power] at chain
  have chainNorm := congrArg norm chain
  simp only [norm_mul,norm_pow,Complex.norm_natCast,Nat.add_sub_cancel] at chainNorm
  let d := ‖den k s x‖
  let r := ‖branch k (far k s x)‖
  have dp : 0 < d := lt_of_lt_of_le zero_lt_one (D x)
  have fr : r^(k+1) = 2/d := by
    change ‖branch k (far k s x)‖^(k+1) = _
    rw [← norm_pow,branch_pow,far,norm_div]; norm_num [d]
  have rpos : 0 < r := by
    have h : 0 < r^(k+1) := fr ▸ div_pos (by norm_num) dp
    exact lt_of_le_of_ne (norm_nonneg _) (by rintro e; simp [← e] at h)
  have rle : r ≤ radius k := by
    apply le_of_pow_le_pow_left₀ (by omega : k+1 ≠ 0) (by unfold radius; positivity)
    rw [fr,radius,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    have hn : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
    rw [one_div_mul_cancel hn,Real.rpow_one]
    exact (div_le_iff₀ dp).mpr (by linarith [D x])
  have farSpeed : ‖deriv (far k s) x‖ = 2*((k+1:ℕ):ℝ)*x^k/d^2 := by
    rw [show deriv (far k s) x = _ from (df x).deriv]
    simp only [zero_mul,zero_sub,norm_div,norm_neg,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,hs,abs_of_pos xp,abs_of_nonneg (Nat.cast_nonneg (k+1) : (0:ℝ) ≤ _),Complex.norm_I,mul_one,one_mul,Complex.norm_ofNat,d]
    ring
  have speed : ‖deriv (chart k b s) x‖ = 2*((k+1:ℕ):ℝ)*x^k/d^2 := by
    cases b
    · exact farSpeed
    · change ‖deriv (fun y => 2-far k s y) x‖ = _
      rw [((show DifferentiableAt ℝ (far k s) x from (df x).differentiableAt).hasDerivAt.const_sub 2).deriv,norm_neg,farSpeed]
  rw [speed] at chainNorm
  have npos : 0 < ((k+1:ℕ):ℝ) := by positivity
  have rpwr : r^k*r*d = 2 := by rw [← pow_succ]; exact (eq_div_iff dp.ne').mp fr
  have aux : ‖f x‖^k * ‖deriv f x‖ * d^2 = 2*x^k := by
    apply mul_left_cancel₀ npos.ne'
    have h := (div_eq_iff (pow_ne_zero 2 dp.ne')).mp chainNorm
    linear_combination -h
  cases b
  · have fn : ‖f x‖ = r := rfl
    rw [fn] at aux
    have val : ‖deriv f x‖ = r*x^k/d := by
      apply (eq_div_iff dp.ne').mpr
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k rpos.ne') dp.ne')
      linear_combination aux - x^k*rpwr
    change ‖deriv f x‖ ≤ |x|^k*radius k
    rw [val,abs_of_pos xp]
    apply (div_le_iff₀ dp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right rle (pow_nonneg xp.le k),
      mul_le_mul_of_nonneg_left (D x) (show 0 ≤ x^k*radius k by unfold radius; positivity)]
  · have neareq : nearArc k s x = (((s*x^(k+1):ℝ):ℂ)*Complex.I)*far k s x := by
      unfold nearArc far; field_simp [den_ne]; rw [den_eq]; ring
    have fn : ‖f x‖ = x*r := by
      apply (pow_left_inj₀ (norm_nonneg _) (mul_nonneg xp.le rpos.le) (by omega : k+1 ≠ 0)).mp
      change ‖branch k (nearArc k s x)‖^(k+1) = _
      rw [← norm_pow,branch_pow,neareq,mul_pow,fr]
      simp [far,Real.norm_eq_abs,hs,abs_of_pos xp,d]
    rw [fn,mul_pow] at aux
    have val : ‖deriv f x‖ = r/d := by
      apply (eq_div_iff dp.ne').mpr
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k xp.ne') (mul_ne_zero (pow_ne_zero k rpos.ne') dp.ne'))
      linear_combination aux - x^k*rpwr
    change ‖deriv f x‖ ≤ 1*radius k
    rw [val,one_mul]
    exact (div_le_self rpos.le (D x)).trans rle


/-- A uniform bound for the largest petal of the degree-n model. -/
theorem model_bound (n : ℕ) (hn : 0 < n) :
    maxBoundaryLength (X^n-1) ≤ ENNReal.ofReal (2*(2:ℝ)^(1/(n:ℝ))*(1+1/(n:ℝ))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have sets : {w : ℂ | ‖(X^(k+1)-1:ℂ[X]).eval w‖ < 1} = (petalSet k) := by
    simp [petalSet]
  unfold maxBoundaryLength
  rw [sets]
  refine iSup_le fun p => iSup_le fun hp => ?_
  obtain ⟨u,hu,cover⟩ := petal_frontier k hp
  let A (s : ℝ) (b : Bool) := (branch k ∘ chart k b s) '' Icc 0 1
  let T (s : ℝ) := A s false ∪ A s true
  let B (b : Bool) (x : ℝ) := majorant k b x
  let L (b : Bool) := ∫ x in (0:ℝ)..1, B b x
  have sub : frontier (connectedComponentIn (petalSet k) p) ⊆ (u * ·) '' (T 1 ∪ T (-1)) := by
    intro z hz
    obtain ⟨hcircle,he⟩ := cover z hz
    obtain ⟨s,hs,x,hx,h⟩ := circle_cover k hcircle
    refine ⟨branch k (z^(k+1)),?_,he.symm⟩
    have mem : branch k (z^(k+1)) ∈ T s := by
      rcases h with h|h
      · exact Or.inl ⟨x,hx,congrArg (branch k) h.symm⟩
      · exact Or.inr ⟨x,hx,congrArg (branch k) h.symm⟩
    rcases hs with rfl|hs
    · exact Or.inl mem
    · exact Or.inr (hs ▸ mem)
  have cb (b : Bool) : Continuous (B b) := by
    cases b
    · exact (continuous_id.abs.pow k).mul continuous_const
    · exact (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)*radius k))
  have pos (b : Bool) (x : ℝ) : 0 ≤ B b x := by
    dsimp [B,majorant,radius]; split <;> positivity
  have posL (b : Bool) : 0 ≤ L b := intervalIntegral.integral_nonneg_of_forall (by norm_num) (pos b)
  let μ := (hausdorffMeasure 1 : Measure ℂ)
  have arc (b : Bool) {s : ℝ} (hs : |s| = 1) : μ (A s b) ≤ ENNReal.ofReal (L b) := by
    obtain ⟨hc,h⟩ := chart_speed k b hs
    exact Cubic1044.length_of_speed hc (fun x hx => (h x hx).1.differentiableWithinAt) (cb b)
      (pos b) (fun x hx => (h x hx).2)
  have half {s : ℝ} (hs : |s| = 1) : μ (T s) ≤ ENNReal.ofReal (L false + L true) := by
    rw [ENNReal.ofReal_add (posL _) (posL _)]
    exact (measure_union_le _ _).trans (add_le_add (arc false hs) (arc true hs))
  have length_eq : 2*(L false + L true) = 2*radius k*(1+1/((k+1:ℕ):ℝ)) := by
    have farInt : L false = (1/((k+1:ℕ):ℝ))*radius k := by
      change (∫ x in (0:ℝ)..1, |x|^k*radius k) = _
      rw [intervalIntegral.integral_mul_const]
      congr 1
      calc
        _ = ∫ x in (0:ℝ)..1, x^k := intervalIntegral.integral_congr fun x hx => by
          rw [abs_of_nonneg ((Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1) ▸ hx).1)]
        _ = _ := by rw [integral_pow]; simp
    have nearInt : L true = radius k := by
      change (∫ _ in (0:ℝ)..1, 1*radius k) = _
      simp
    rw [farInt,nearInt]; ring
  have iso : Isometry (u * ·) := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,hu,one_mul]
  calc
    _ ≤ μ ((u * ·) '' (T 1 ∪ T (-1))) := measure_mono sub
    _ ≤ μ (T 1 ∪ T (-1)) := by simpa [μ] using
        iso.lipschitz.hausdorffMeasure_image_le (d := 1) (by norm_num) (T 1 ∪ T (-1))
    _ ≤ μ (T 1) + μ (T (-1)) := measure_union_le _ _
    _ ≤ _ := add_le_add (half (s := 1) (by norm_num)) (half (s := -1) (by norm_num))
    _ = ENNReal.ofReal (2*radius k*(1+1/((k+1:ℕ):ℝ))) := by rw [← length_eq,two_mul,ENNReal.ofReal_add (add_nonneg (posL _) (posL _)) (add_nonneg (posL _) (posL _))]


/-- From degree five onward a single rational bound suffices for diameter comparisons. -/
theorem model_lt_69_div_25 {n : ℕ} (hn : 5 ≤ n) :
    maxBoundaryLength (X^n-1) < ENNReal.ofReal (69/25) := by
  apply (model_bound n (by omega)).trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
  have hcast : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hfrac : 1/(n:ℝ) ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) hcast
  have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hfrac
  have hc : (2:ℝ)^(1/5:ℝ) < 23/20 := by
    by_contra! H
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 23/20) H 5
    rw [← Real.rpow_mul_natCast (by norm_num)] at h
    norm_num at h
  have hnpos : 0 < (n:ℝ) := by linarith
  nlinarith [mul_lt_mul_of_pos_right (hb.trans_lt hc) (show 0 < 1+1/(n:ℝ) by positivity)]

#print axioms model_lt_69_div_25
#print axioms model_bound
end ModelPetal1044
