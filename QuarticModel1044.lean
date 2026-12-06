import Cubic1044Core

/-! The four charts of a model quartic petal, including the common endpoint at zero. -/
namespace Quartic1044
open Polynomial Set MeasureTheory MeasureTheory.Measure Erdos1044
noncomputable def modelQuartic : ℂ[X] := X ^ 4 - 1
noncomputable def modelIntegral : ℝ := 2*(2:ℝ)^(1/4:ℝ) *
  ∫ x in (0:ℝ)..1, (1+x^3)*(1+x^8)^(-(5/8):ℝ)

private noncomputable def branch (w : ℂ) := w ^ ((4 : ℂ)⁻¹)
private lemma branch_fourth (w : ℂ) : branch w ^ 4 = w :=
  Complex.cpow_nat_inv_pow w (n := 4) (by decide)
private lemma branch_cont {w : ℂ} (h : 0 ≤ w.re) : ContinuousAt branch w :=
  Complex.continuousAt_cpow_const_of_re_pos (Or.inl h) (by norm_num)
private def petalSet := {z : ℂ | ‖z^4-1‖ < 1}

private lemma disk_re {w : ℂ} (h : ‖w-1‖ ≤ 1) : 0 ≤ w.re := by
  have := Complex.abs_re_le_norm (w-1)
  simp only [Complex.sub_re, Complex.one_re] at this
  linarith [(abs_le.mp (this.trans h)).1]

/-- The quotient by the principal fourth root is a continuous fourth root of unity on each
component. The resulting product identity extends to the frontier, including zero. -/
private theorem petal_frontier {p : ℂ} (hp : p ∈ petalSet) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ frontier (connectedComponentIn petalSet p),
      ‖z^4-1‖ = 1 ∧ z = u * branch (z^4) := by
  let U := connectedComponentIn petalSet p
  have sub : U ⊆ petalSet := connectedComponentIn_subset _ _
  have pc : IsPreconnected U := isPreconnected_connectedComponentIn
  have pU : p ∈ U := mem_connectedComponentIn hp
  have op : IsOpen petalSet := isOpen_lt (by fun_prop) continuous_const
  have cont : Continuous (fun z : ℂ => ‖z^4-1‖) := by fun_prop
  have cl : closure U ⊆ {z : ℂ | ‖z^4-1‖ ≤ 1} :=
    closure_minimal (fun z hz => (show ‖z^4-1‖ < 1 from sub hz).le) (isClosed_le cont continuous_const)
  let F (z : ℂ) := z / branch (z^4)
  have nz {z : ℂ} (hz : z ∈ U) : branch (z^4) ≠ 0 := by
    intro h
    have eq := branch_fourth (z^4)
    rw [h] at eq
    have hz0 : z = 0 := by simpa using eq.symm
    have := sub hz
    simp [hz0,petalSet] at this
  have cf : ContinuousOn F U := fun z hz => (continuousAt_id.div
    ((branch_cont (disk_re (show ‖z^4-1‖ < 1 from sub hz).le)).comp (f := fun w : ℂ => w^4) (by fun_prop : ContinuousAt (fun w : ℂ => w^4) z))
    (nz hz)).continuousWithinAt
  have cub {z : ℂ} (hz : z ∈ U) : F z ^ 4 = 1 := by
    dsimp only [F]
    rw [div_pow, branch_fourth, div_self]
    rw [← branch_fourth (z^4)]
    exact pow_ne_zero 4 (nz hz)
  have finite : (F '' U).Finite := by
    apply ((X^4-1 : ℂ[X]).roots.toFinset.finite_toSet).subset
    rintro _ ⟨z,hz,rfl⟩
    simp [Polynomial.IsRoot, cub hz, show (X^4-1 : ℂ[X]) ≠ 0 by intro h; have H := congrArg (Polynomial.eval 0) h; simp at H]
  have single := (pc.image F cf).isDiscrete_iff_subsingleton.mp finite.isDiscrete
  have unit := congrArg norm (cub pU)
  rw [norm_pow, norm_one] at unit
  refine ⟨F p, ?_, ?_⟩
  · exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 4 ≠ 0)).mp (by simpa using unit)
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
  · have hc : ContinuousAt (fun w : ℂ => w - F p * branch (w^4)) z :=
      continuousAt_id.sub (continuousAt_const.mul ((branch_cont (disk_re hle)).comp (f := fun w : ℂ => w^4) (by fun_prop)))
    apply sub_eq_zero.mp
    apply hc.continuousWithinAt.eq_const_of_mem_closure hcl
    intro w hw
    exact sub_eq_zero.mpr ((div_eq_iff (nz hw)).mp
      (single (mem_image_of_mem _ hw) (mem_image_of_mem _ pU)))

-- In the fourth-power plane, the far charts run from 2 to 1 ± I. Reflection about 1
-- gives the near charts starting at 0. Taking both signs covers the whole circle.
private def den (s x : ℝ) : ℂ := ⟨1,s*x^4⟩
private noncomputable def far (s x : ℝ) : ℂ := 2 / den s x
private noncomputable def nearArc (s x : ℝ) : ℂ := 2 - far s x
private lemma den_ne (s x : ℝ) : den s x ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num [den] at this

private lemma far_cover {w : ℂ} (hw : ‖w-1‖ = 1) (hr : 1 ≤ w.re) :
    ∃ s ∈ ({1,-1} : Set ℝ), ∃ x ∈ Icc (0:ℝ) 1, w = far s x := by
  have eq := Complex.sq_norm (w-1)
  rw [hw,Complex.normSq_apply] at eq
  simp at eq
  have re : 0 < w.re := by linarith
  have im : |w.im| ≤ 1 := by
    simpa using (Complex.abs_im_le_norm (w-1)).trans hw.le
  let t := |w.im|/w.re
  have ht : 0 ≤ t := div_nonneg (abs_nonneg _) re.le
  have h1 : t ≤ 1 := (div_le_iff₀ re).mpr (by linarith)
  let x := t ^ (1/4 : ℝ)
  have hx : x^4 = t := by simp [x,← Real.rpow_mul_natCast ht]
  have hx1 : x ≤ 1 := by
    apply Real.rpow_le_one ht h1 (by norm_num)
  have H (s : ℝ) (hs : s*|w.im| = -w.im) : w = far s x := by
    apply (eq_div_iff (den_ne s x)).mpr
    have he : s*x^4 = -w.im/w.re := by rw [hx]; dsimp [t]; rw [mul_div_assoc',hs]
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

private lemma circle_cover {w : ℂ} (hw : ‖w-1‖ = 1) :
    ∃ s ∈ ({1,-1} : Set ℝ), ∃ x ∈ Icc (0:ℝ) 1, w = far s x ∨ w = nearArc s x := by
  by_cases h : 1 ≤ w.re
  · obtain ⟨s,hs,x,hx,H⟩ := far_cover hw h
    exact ⟨s,hs,x,hx,Or.inl H⟩
  · have eq : 2-w-1 = -(w-1) := by ring
    obtain ⟨s,hs,x,hx,H⟩ := far_cover (w := 2-w) (by rw [eq,norm_neg,hw])
      (by simp; linarith)
    exact ⟨s,hs,x,hx,Or.inr (by unfold nearArc; rw [← H]; ring)⟩

private noncomputable def chart (b : Bool) (s : ℝ) : ℝ → ℂ :=
  if b then nearArc s else far s
private noncomputable def rate (x : ℝ) := (2:ℝ)^(1/4:ℝ) * (1+x^8)^(-(5/8):ℝ)
private noncomputable def weight (b : Bool) (x : ℝ) := if b then 1 else |x|^3
private lemma rate_eighth (x : ℝ) : rate x ^ 8 = 4/(1+x^8)^5 := by
  have hp : 0 ≤ 1+x^8 := by positivity
  rw [rate,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast hp]
  norm_num [Real.rpow_neg hp,div_eq_mul_inv]

private lemma chart_data (b : Bool) {s : ℝ} (hs : |s| = 1) (x : ℝ) (hx : 0 ≤ x) :
    DifferentiableAt ℝ (chart b s) x ∧
    ‖deriv (chart b s) x‖ = 8*x^3/(1+x^8) ∧
    ‖chart b s x‖^2 = (if b then 4*x^8 else 4)/(1+x^8) ∧
    (chart b s x).re = (if b then 2*x^8 else 2)/(1+x^8) := by
  have hs2 : s^2 = 1 := by rw [← sq_abs,hs]; norm_num
  have hn : Complex.normSq (den s x) = 1+x^8 := by
    simp only [den,Complex.normSq_apply]
    linear_combination x^8 * hs2
  have hn' : ‖den s x‖^2 = 1+x^8 := (Complex.sq_norm _).trans hn
  have hd (y : ℝ) : den s y = 1 + ((s*y^4 : ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp only [den,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
      Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,zero_add,neg_zero,add_zero]
  have hden : HasDerivAt (den s) (((s*(4*x^3) : ℝ):ℂ)*Complex.I) x := by
    rw [funext hd]
    simpa using (((((hasDerivAt_pow 4 x).const_mul s).ofReal_comp).mul_const Complex.I).const_add 1)
  have hf := (hasDerivAt_const x (2:ℂ)).div hden (den_ne s x)
  have hfn : ‖deriv (far s) x‖ = 8*x^3/(1+x^8) := by
    rw [show deriv (far s) x = _ from hf.deriv]
    simp [norm_pow,hn',hs,Real.norm_eq_abs,abs_of_nonneg hx]
    ring
  have hf2 : ‖far s x‖^2 = 4/(1+x^8) := by
    rw [far,norm_div,div_pow,hn']; norm_num
  have hfr : (far s x).re = 2/(1+x^8) := by rw [far,Complex.div_re,hn]; norm_num [den]
  cases b
  · exact ⟨hf.differentiableAt,hfn,hf2,hfr⟩
  · have hdif : HasDerivAt (nearArc s) (-deriv (far s) x) x :=
      hf.differentiableAt.hasDerivAt.const_sub 2
    have eq : nearArc s x = (((s*x^4:ℝ):ℂ)*Complex.I) * far s x := by
      unfold nearArc far
      field_simp [den_ne]
      rw [hd]
      ring
    refine ⟨hdif.differentiableAt,?_,?_,?_⟩
    · change ‖deriv (nearArc s) x‖ = _
      rw [hdif.deriv,norm_neg,hfn]
    · change ‖nearArc s x‖^2 = 4*x^8/(1+x^8)
      rw [eq,norm_mul,mul_pow,hf2,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
        Real.norm_eq_abs,sq_abs,mul_pow,hs2]
      ring
    · change (2-far s x).re = 2*x^8/(1+x^8)
      simp [hfr]
      field_simp
      ring

private lemma chart_arc (b : Bool) {s : ℝ} (hs : |s| = 1) :
    ContinuousOn (branch ∘ chart b s) (Icc 0 1) ∧
    ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ (branch ∘ chart b s) x ∧
      ‖deriv (branch ∘ chart b s) x‖ = weight b x * rate x := by
  constructor
  · intro x hx
    obtain ⟨hd,_,_,hr⟩ := chart_data b hs x hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.comp _ hd.continuousAt
    apply branch_cont
    rw [hr]; split <;> positivity
  intro x hx
  obtain ⟨hd,hdn,hn,hr⟩ := chart_data b hs x hx.1.le
  have xpos := hx.1
  have hrp : 0 < (chart b s x).re := by rw [hr]; split <;> positivity
  have hroot : DifferentiableAt ℝ branch (chart b s x) :=
    (Complex.hasStrictDerivAt_cpow_const (c := (4:ℂ)⁻¹) (Or.inl hrp)).hasDerivAt.differentiableAt.restrictScalars ℝ
  have diff := hroot.comp x hd
  refine ⟨diff,?_⟩
  -- Differentiate the fourth identity on the open interval, where the fourth is nonzero.
  let f := branch ∘ chart b s
  have hc : (fun y => f y ^ 4) = chart b s := funext fun y => branch_fourth _
  have he := (diff.hasDerivAt.fun_pow 4).deriv
  change deriv (fun y => f y^4) x = 4 * f x ^ (4-1) * deriv f x at he
  rw [hc] at he
  have he' := congrArg norm he
  simp only [norm_mul,norm_pow] at he'
  norm_num at he'
  have hc' := congrArg norm (branch_fourth (chart b s x))
  rw [norm_pow] at hc'
  change ‖f x‖^4 = _ at hc'
  have e : (8*x^3/(1+x^8))^8 = 4^8 * (‖chart b s x‖^2)^3 * ‖deriv f x‖^8 := by
    rw [← hdn,he',← hc']; ring
  change ‖deriv f x‖ = _
  apply (pow_left_inj₀ (norm_nonneg _) (by dsimp [rate,weight]; split <;> positivity) (by decide : 8 ≠ 0)).mp
  rw [mul_pow,rate_eighth]
  have hnpos : 0 < ‖chart b s x‖ := norm_pos_iff.mpr (by intro h; simp [h] at hrp)
  rw [show ‖deriv f x‖^8 = (8*x^3/(1+x^8))^8 / (4^8*(‖chart b s x‖^2)^3) by
    apply (eq_div_iff (by positivity)).mpr
    linarith only [e],hn]
  cases b <;> simp only [weight,Bool.false_eq_true, if_false,if_true,abs_of_pos xpos] <;> field_simp <;> ring
/-- Each component frontier is covered by four compact arcs from a single rotated petal. -/
theorem model_boundary_le_integral :
    maxBoundaryLength modelQuartic ≤ ENNReal.ofReal modelIntegral := by
  have sets : {w : ℂ | ‖modelQuartic.eval w‖ < 1} = petalSet := by
    simp [modelQuartic,petalSet]
  unfold maxBoundaryLength
  rw [sets]
  refine iSup_le fun p => iSup_le fun hp => ?_
  obtain ⟨u,hu,cover⟩ := petal_frontier hp
  let A (s : ℝ) (b : Bool) := (branch ∘ chart b s) '' Icc 0 1
  let T (s : ℝ) := A s false ∪ A s true
  let B (b : Bool) (x : ℝ) := weight b x * rate x
  let L (b : Bool) := ∫ x in (0:ℝ)..1, B b x
  have sub : frontier (connectedComponentIn petalSet p) ⊆ (u * ·) '' (T 1 ∪ T (-1)) := by
    intro z hz
    obtain ⟨hcircle,he⟩ := cover z hz
    obtain ⟨s,hs,x,hx,h⟩ := circle_cover hcircle
    refine ⟨branch (z^4),?_,he.symm⟩
    have mem : branch (z^4) ∈ T s := by
      rcases h with h|h
      · exact Or.inl ⟨x,hx,congrArg branch h.symm⟩
      · exact Or.inr ⟨x,hx,congrArg branch h.symm⟩
    rcases hs with rfl|hs
    · exact Or.inl mem
    · exact Or.inr (hs ▸ mem)
  have cb (b : Bool) : Continuous (B b) := by
    have cr : Continuous rate := continuous_const.mul
      (Continuous.rpow_const (by fun_prop : Continuous (fun x : ℝ => 1+x^8))
        (fun x => Or.inl (by positivity)))
    change Continuous (fun x => weight b x * rate x)
    apply Continuous.mul _ cr
    cases b
    · exact continuous_id.abs.pow 3
    · exact continuous_const
  have pos (b : Bool) (x : ℝ) : 0 ≤ B b x := by
    dsimp [B,rate,weight]; split <;> positivity
  have posL (b : Bool) : 0 ≤ L b := intervalIntegral.integral_nonneg_of_forall (by norm_num) (pos b)
  let μ := (hausdorffMeasure 1 : Measure ℂ)
  have arc (b : Bool) {s : ℝ} (hs : |s| = 1) : μ (A s b) ≤ ENNReal.ofReal (L b) := by
    obtain ⟨hc,h⟩ := chart_arc b hs
    exact Cubic1044.length_of_speed hc (fun x hx => (h x hx).1.differentiableWithinAt) (cb b)
      (pos b) (fun x hx => (h x hx).2.le)
  have half {s : ℝ} (hs : |s| = 1) : μ (T s) ≤ ENNReal.ofReal (L false + L true) := by
    rw [ENNReal.ofReal_add (posL _) (posL _)]
    exact (measure_union_le _ _).trans (add_le_add (arc false hs) (arc true hs))
  have length_eq : 2*(L false + L true) = modelIntegral := by
    dsimp only [L]
    rw [← intervalIntegral.integral_add ((cb false).intervalIntegrable _ _)
      ((cb true).intervalIntegrable _ _)]
    unfold modelIntegral
    rw [mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [B,weight,rate]
    rw [abs_of_nonneg (show 0 ≤ x from (Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1) ▸ hx).1)]
    ring
  have iso : Isometry (u * ·) := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,hu,one_mul]
  calc
    _ ≤ μ ((u * ·) '' (T 1 ∪ T (-1))) := measure_mono sub
    _ ≤ μ (T 1 ∪ T (-1)) := by simpa [μ] using
        iso.lipschitz.hausdorffMeasure_image_le (d := 1) (by norm_num) (T 1 ∪ T (-1))
    _ ≤ μ (T 1) + μ (T (-1)) := measure_union_le _ _
    _ ≤ _ := add_le_add (half (s := 1) (by norm_num)) (half (s := -1) (by norm_num))
    _ = _ := by rw [← length_eq,two_mul,ENNReal.ofReal_add (add_nonneg (posL _) (posL _)) (add_nonneg (posL _) (posL _))]

theorem model_bound : maxBoundaryLength modelQuartic ≤ ENNReal.ofReal (119/40) := by
  apply model_boundary_le_integral.trans
  apply ENNReal.ofReal_le_ofReal
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      (1+x^3)*(1+x^8)^(-(5/8):ℝ) ≤ 1+x^3 := by
    have h1 : 1 ≤ 1+x^8 := by linarith [show 0 ≤ x^8 by positivity]
    simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : -(5/8:ℝ) ≤ 0))
      (show 0 ≤ 1+x^3 by have := hx.1; positivity)
  have hf : Continuous (fun x : ℝ => (1+x^3)*(1+x^8)^(-(5/8):ℝ)) :=
    (by fun_prop : Continuous (fun x : ℝ => 1+x^3)).mul
      (Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity)))
  have hg : Continuous (fun x : ℝ => 1+x^3) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (hf.intervalIntegrable (μ := volume) 0 1) (hg.intervalIntegrable 0 1) h
  have g : (∫ x in (0:ℝ)..1, 1+x^3) = 5/4 := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) ((by fun_prop : Continuous (fun x : ℝ => x^3)).intervalIntegrable _ _), integral_pow]; norm_num
  rw [g] at hi
  have hr : (2:ℝ)^(1/4:ℝ) ≤ 119/100 := by
    by_contra! hh
    have e := pow_le_pow_left₀ (by norm_num : 0 ≤ (119/100:ℝ)) hh.le 4
    rw [← Real.rpow_mul_natCast (by norm_num)] at e
    norm_num at e
  unfold modelIntegral
  calc
    _ ≤ 2*(2:ℝ)^(1/4:ℝ)*(5/4) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ _ := by linarith

#print axioms model_bound
end Quartic1044
