import OMAReductions.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R1
import Mathlib

/-! Credit: @itzGreatL. The proofs in degrees one and two are adapted from the accepted submission by @koolkao. -/
namespace OMA_E1044

open Polynomial Set MeasureTheory Complex

/-- The rigid motion `w ↦ c + u * w` for `‖u‖ = 1`. -/
noncomputable def rig (u c : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ᵢ ℂ where
  toFun w := c + u * w
  invFun w := (w - c) / u
  left_inv w := by
    have : u ≠ 0 := by rintro rfl; simp at hu
    simp only; field_simp; ring
  right_inv w := by
    have : u ≠ 0 := by rintro rfl; simp at hu
    simp only; field_simp; ring
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y => ?_
    simp only [dist_eq_norm]
    rw [show c + u * x - (c + u * y) = u * (x - y) by ring, norm_mul, hu, one_mul]

@[simp] lemma rig_apply (u c : ℂ) (hu : ‖u‖ = 1) (w : ℂ) : rig u c hu w = c + u * w := rfl

/-- `Λ` is invariant under rigid motions. -/
lemma maxBoundaryLength_congr (e : ℂ ≃ᵢ ℂ) (f g : ℂ[X])
    (h : ∀ v, ‖f.eval (e v)‖ = ‖g.eval v‖) :
    Erdos1044.maxBoundaryLength f = Erdos1044.maxBoundaryLength g := by
  set Uf := {w : ℂ | ‖f.eval w‖ < 1}
  set Ug := {w : ℂ | ‖g.eval w‖ < 1}
  have hpre : e ⁻¹' Uf = Ug := by ext v; simp [Uf, Ug, h]
  have himg : e '' Ug = Uf := by rw [← hpre]; exact Set.image_preimage_eq Uf e.surjective
  have key : ∀ v ∈ Ug, Erdos1041.length (frontier (connectedComponentIn Uf (e v))) =
      Erdos1041.length (frontier (connectedComponentIn Ug v)) := by
    intro v hv
    have h1 := e.toHomeomorph.image_connectedComponentIn hv
    simp only [IsometryEquiv.coe_toHomeomorph] at h1
    rw [himg] at h1
    rw [← h1]
    have h2 := e.toHomeomorph.image_frontier (connectedComponentIn Ug v)
    simp only [IsometryEquiv.coe_toHomeomorph] at h2
    rw [← h2]
    exact e.hausdorffMeasure_image 1 _
  unfold Erdos1044.maxBoundaryLength
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    have hz' : e.symm z ∈ Ug := by
      rw [← hpre]; change e (e.symm z) ∈ Uf
      rw [e.apply_symm_apply]; exact hz
    have := key _ hz'
    rw [e.apply_symm_apply] at this
    rw [this]
    exact le_iSup₂ (f := fun w (_ : w ∈ Ug) =>
      Erdos1041.length (frontier (connectedComponentIn Ug w))) _ hz'
  · refine iSup₂_le fun v hv => ?_
    rw [← key v hv]
    have hv' : e v ∈ Uf := by change v ∈ Ug at hv; rw [← hpre] at hv; exact hv
    exact le_iSup₂ (f := fun w (_ : w ∈ Uf) =>
      Erdos1041.length (frontier (connectedComponentIn Uf w))) _ hv'

end OMA_E1044

namespace OMA_E1044

open Polynomial Set MeasureTheory Complex

/-- On the vertical line through a real point `t` of a bounded open set `C`, going up (`σ = 1`)
or down (`σ = -1`) from `t`, one meets the frontier of `C` at a point off the real axis. -/
lemma exists_frontier_vertical {C : Set ℂ} (hC : IsOpen C) {R : ℝ} (hR : ∀ w ∈ C, ‖w‖ ≤ R)
    {t : ℝ} (ht : (t : ℂ) ∈ C) {σ : ℝ} (hσ : |σ| = 1) :
    ∃ s : ℝ, 0 < s ∧ (t : ℂ) + (σ * s : ℝ) * I ∈ frontier C := by
  set g : ℝ → ℂ := fun s => (t : ℂ) + (σ * s : ℝ) * I with hg
  have gc : Continuous g := by fun_prop
  set T := g ⁻¹' C with hT
  have hTo : IsOpen T := hC.preimage gc
  have h0 : (0 : ℝ) ∈ T := by simpa [hT, hg] using ht
  have hbdd : BddAbove T := by
    refine ⟨R, fun s hs => ?_⟩
    have h1 := hR _ hs
    have h2 : |(g s).im| ≤ ‖g s‖ := abs_im_le_norm _
    have h3 : (g s).im = σ * s := by simp [hg]
    rw [h3, abs_mul, hσ, one_mul] at h2
    exact (le_abs_self s).trans (h2.trans h1)
  set s₀ := sSup T
  have hs₀cl : s₀ ∈ closure T := csSup_mem_closure ⟨0, h0⟩ hbdd
  have hgcl : g s₀ ∈ closure C := by
    have : g '' closure T ⊆ closure (g '' T) := image_closure_subset_closure_image gc
    exact closure_mono (image_preimage_subset g C) (this ⟨s₀, hs₀cl, rfl⟩)
  have hnot : s₀ ∉ T := by
    intro hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hTo s₀ hs
    have hmem : s₀ + ε / 2 ∈ T := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show s₀ + ε / 2 - s₀ = ε / 2 by ring, abs_of_pos (by linarith)]
      linarith)
    have := le_csSup hbdd hmem
    linarith
  have hpos : 0 < s₀ := by
    have h1 : 0 ≤ s₀ := le_csSup hbdd h0
    rcases h1.lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ h0) hnot
  refine ⟨s₀, hpos, ?_⟩
  rw [hC.frontier_eq]
  exact ⟨hgcl, hnot⟩

/-- A bounded open set containing the real segment `(-1, 1)` has frontier of length at least `4`:
above and below each point of the segment there is a frontier point, and the real-part
projection is `1`-Lipschitz. -/
lemma four_le_frontier_of_segment {C : Set ℂ} (hC : IsOpen C) {R : ℝ}
    (hR : ∀ w ∈ C, ‖w‖ ≤ R) (hseg : ∀ t ∈ Ioo (-1 : ℝ) 1, (t : ℂ) ∈ C) :
    4 ≤ μH[1] (frontier C) := by
  have hre : LipschitzWith 1 Complex.re := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, ← Complex.sub_re]
    exact abs_re_le_norm _
  have side : ∀ σ : ℝ, |σ| = 1 →
      2 ≤ μH[1] (frontier C ∩ {w : ℂ | 0 < σ * w.im}) := by
    intro σ hσ
    have hsub : Ioo (-1 : ℝ) 1 ⊆ Complex.re '' (frontier C ∩ {w : ℂ | 0 < σ * w.im}) := by
      intro t ht
      obtain ⟨s, hs, hfr⟩ := exists_frontier_vertical hC hR (hseg t ht) hσ
      refine ⟨_, ⟨hfr, ?_⟩, by simp⟩
      have hσσ : σ * σ = 1 := by
        have := sq_abs σ; rw [hσ] at this; nlinarith
      simp only [mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im,
        mul_one, zero_add]
      rw [add_zero, ← mul_assoc, hσσ, one_mul]; exact hs
    have h1 := hre.hausdorffMeasure_image_le (d := 1) zero_le_one
      (frontier C ∩ {w : ℂ | 0 < σ * w.im})
    rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h1
    have h2 := measure_mono (μ := (μH[1] : Measure ℝ)) hsub
    rw [hausdorffMeasure_real, Real.volume_Ioo] at h2
    have h3 : ENNReal.ofReal (1 - -1) = 2 := by norm_num
    rw [h3] at h2
    rw [hausdorffMeasure_real] at h1
    calc (2 : ENNReal) ≤ _ := h2
      _ ≤ _ := h1
  have hA := side 1 (by norm_num)
  have hB := side (-1) (by norm_num)
  have hmeas : MeasurableSet (frontier C ∩ {w : ℂ | 0 < (-1) * w.im}) :=
    isClosed_frontier.measurableSet.inter
      (measurableSet_lt measurable_const (measurable_const.mul Complex.measurable_im))
  have hdisj : Disjoint (frontier C ∩ {w : ℂ | 0 < 1 * w.im})
      (frontier C ∩ {w : ℂ | 0 < (-1) * w.im}) := by
    rw [Set.disjoint_left]
    rintro w ⟨_, h1⟩ ⟨_, h2⟩
    simp only [mem_ofPred_eq] at h1 h2
    linarith
  calc (4 : ENNReal) = 2 + 2 := by norm_num
    _ ≤ _ := add_le_add hA hB
    _ = μH[1] ((frontier C ∩ {w : ℂ | 0 < 1 * w.im}) ∪
          (frontier C ∩ {w : ℂ | 0 < (-1) * w.im})) := (measure_union hdisj hmeas).symm
    _ ≤ _ := measure_mono (union_subset inter_subset_left inter_subset_left)

end OMA_E1044

namespace OMA_E1044

open Polynomial Set MeasureTheory Complex ComplexConjugate

/-- A rational parametrisation of the right lobe of the lemniscate `|w² - 1| = 1`:
`gam t = √2 (1 - i) t / (t² - i)`; `t ∈ [0, 1]` traces the upper half of the lobe. -/
noncomputable def gam (t : ℝ) : ℂ := ((Real.sqrt 2 : ℂ) * (1 - I) * t) / ((t : ℂ) ^ 2 - I)

lemma sq_sub_I_ne_zero (t : ℝ) : (t : ℂ) ^ 2 - I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [sq] at this

lemma norm_sq_sub_I_sq (t : ℝ) : ‖(t : ℂ) ^ 2 - I‖ ^ 2 = t ^ 4 + 1 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]; ring

lemma gam_lipschitz : LipschitzWith 2 gam := by
  refine LipschitzWith.of_dist_le_mul fun t s => ?_
  rw [dist_eq_norm, Real.dist_eq]
  have hA := sq_sub_I_ne_zero t
  have hB := sq_sub_I_ne_zero s
  have key : gam t - gam s = ((Real.sqrt 2 : ℂ) * (1 - I)) *
      (((s : ℂ) - t) * ((t : ℂ) * s + I)) / (((t : ℂ) ^ 2 - I) * ((s : ℂ) ^ 2 - I)) := by
    unfold gam
    field_simp
    ring_nf
  have hc : ‖(Real.sqrt 2 : ℂ) * (1 - I)‖ = 2 := by
    have h2 : ‖(Real.sqrt 2 : ℂ) * (1 - I)‖ ^ 2 = 2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      norm_num
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h2
  have hst : ‖((s : ℂ) - t)‖ = |t - s| := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hts : ‖(t : ℂ) * s + I‖ ≤ ‖(t : ℂ) ^ 2 - I‖ * ‖(s : ℂ) ^ 2 - I‖ := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
      norm_sq_sub_I_sq, norm_sq_sub_I_sq, Complex.sq_norm, Complex.normSq_apply]
    simp
    nlinarith [sq_nonneg (t ^ 2 - s ^ 2), sq_nonneg (t * s), sq_nonneg t, sq_nonneg s,
      mul_nonneg (sq_nonneg t) (sq_nonneg s)]
  have hApos : 0 < ‖(t : ℂ) ^ 2 - I‖ := norm_pos_iff.2 hA
  have hBpos : 0 < ‖(s : ℂ) ^ 2 - I‖ := norm_pos_iff.2 hB
  rw [key, norm_div, norm_mul, hc, norm_mul, hst, norm_mul, div_le_iff₀ (by positivity)]
  simp only [NNReal.coe_ofNat]
  calc 2 * (|t - s| * ‖(t : ℂ) * s + I‖)
      ≤ 2 * (|t - s| * (‖(t : ℂ) ^ 2 - I‖ * ‖(s : ℂ) ^ 2 - I‖)) := by gcongr
    _ = _ := by ring

/-- Every point of the closed first quadrant on the lemniscate is `gam t` with `t ∈ [0, 1]`. -/
lemma gam_cover (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : (x ^ 2 + y ^ 2) ^ 2 = 2 * (x ^ 2 - y ^ 2)) :
    ∃ t ∈ Icc (0 : ℝ) 1, gam t = ⟨x, y⟩ := by
  rcases (add_nonneg hx hy).lt_or_eq with hp | hp
  · have hxy : y ≤ x := by nlinarith [sq_nonneg (x ^ 2 + y ^ 2)]
    set t := Real.sqrt ((x - y) / (x + y)) with ht
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 = (x - y) / (x + y) := Real.sq_sqrt (div_nonneg (by linarith) hp.le)
    have ht1 : t ≤ 1 := by
      rw [ht, Real.sqrt_le_one]
      rw [div_le_one hp]; linarith
    have hkey : Real.sqrt 2 * t = (x ^ 2 + y ^ 2) / (x + y) := by
      rw [← pow_left_inj₀ (by positivity) (by positivity) two_ne_zero, mul_pow,
        Real.sq_sqrt (by norm_num), ht2, div_pow, h]
      field_simp
      ring
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    unfold gam
    rw [div_eq_iff (sq_sub_I_ne_zero t)]
    apply Complex.ext
    · simp [sq]
      have : x * (t * t) + y = (x ^ 2 + y ^ 2) / (x + y) := by
        rw [← sq, ht2]; field_simp; ring
      linarith
    · simp [sq]
      have : y * (t * t) - x = -((x ^ 2 + y ^ 2) / (x + y)) := by
        rw [← sq, ht2]; field_simp; ring
      linarith
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    subst hx0 hy0
    simp [gam]
    rfl

lemma lemniscate_eq {w : ℂ} (h : ‖w ^ 2 - 1‖ = 1) :
    (w.re ^ 2 + w.im ^ 2) ^ 2 = 2 * (w.re ^ 2 - w.im ^ 2) := by
  have h2 : ‖w ^ 2 - 1‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  simp [sq] at h2
  nlinarith [h2]

/-- Each component of `{|w² - 1| < 1}` has frontier of length at most `4`. -/
lemma lobe_le_four (z : ℂ) (hz : z ∈ {w : ℂ | ‖w ^ 2 - 1‖ < 1}) :
    μH[1] (frontier (connectedComponentIn {w : ℂ | ‖w ^ 2 - 1‖ < 1} z)) ≤ 4 := by
  set U := {w : ℂ | ‖w ^ 2 - 1‖ < 1} with hUdef
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hre0 : ∀ w ∈ U, w.re ≠ 0 := by
    intro w hw h0
    have h1 : (w ^ 2 - 1).re = -(w.im ^ 2) - 1 := by simp [sq, h0]
    have h2 := abs_re_le_norm (w ^ 2 - 1)
    rw [h1] at h2
    have : (1 : ℝ) ≤ |-(w.im ^ 2) - 1| := by
      rw [abs_of_neg (by nlinarith [sq_nonneg w.im])]; nlinarith [sq_nonneg w.im]
    exact absurd hw (not_lt.2 (this.trans h2))
  set ε : ℝ := if 0 < z.re then 1 else -1 with hεdef
  have hεε : ε * ε = 1 := by rw [hεdef]; split_ifs <;> norm_num
  have hεz : 0 < ε * z.re := by
    rw [hεdef]; split_ifs with h
    · simpa using h
    · have := hre0 z hz
      have : z.re < 0 := lt_of_le_of_ne (not_lt.1 h) this
      linarith
  set C := connectedComponentIn U z with hC
  have hCU : C ⊆ U := connectedComponentIn_subset U z
  have hCo : IsOpen C := hU.connectedComponentIn
  have hChalf : C ⊆ {w : ℂ | 0 < ε * w.re} := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (u := {w : ℂ | 0 < ε * w.re}) (v := {w : ℂ | ε * w.re < 0})
      (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))
      (isOpen_lt (continuous_const.mul Complex.continuous_re) continuous_const)
      ?_ ?_ ⟨z, mem_connectedComponentIn hz, hεz⟩
    · rw [Set.disjoint_left]; intro w h1 h2
      simp only [mem_ofPred_eq] at h1 h2; linarith
    · intro w hw
      have h1 := hre0 w (hCU hw)
      have hε0 : ε ≠ 0 := by intro h; rw [h] at hεε; norm_num at hεε
      rcases lt_or_gt_of_ne (mul_ne_zero hε0 h1) with h | h
      · exact Or.inr h
      · exact Or.inl h
  have hfr : ∀ w ∈ frontier C, ‖w ^ 2 - 1‖ = 1 ∧ 0 ≤ ε * w.re := by
    intro w hw
    rw [hCo.frontier_eq] at hw
    obtain ⟨hcl, hnot⟩ := hw
    have hcl' : closure C ⊆ {w : ℂ | ‖w ^ 2 - 1‖ ≤ 1 ∧ 0 ≤ ε * w.re} := by
      refine closure_minimal (fun v hv => ⟨(hCU hv).le, (hChalf hv).le⟩) ?_
      exact (isClosed_le (f := fun w : ℂ => ‖w ^ 2 - 1‖) (by fun_prop) continuous_const).inter
        (isClosed_le (g := fun w : ℂ => ε * w.re) continuous_const
          (continuous_const.mul Complex.continuous_re))
    obtain ⟨h1, h2⟩ := hcl' hcl
    refine ⟨le_antisymm h1 (not_lt.1 fun hlt => hnot ?_), h2⟩
    have hwU : w ∈ U := hlt
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hcl _ (hU.connectedComponentIn (x := w))
      (mem_connectedComponentIn hwU)
    rw [hC, connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
    exact mem_connectedComponentIn hwU
  have hcover : frontier C ⊆ (fun t => (ε : ℂ) * gam t) '' Icc 0 1 ∪
      (fun t => (ε : ℂ) * conj (gam t)) '' Icc 0 1 := by
    intro w hw
    obtain ⟨h1, h2⟩ := hfr w hw
    set v := (ε : ℂ) * w with hv
    have hεc : (ε : ℂ) * ε = 1 := by rw [← ofReal_mul, hεε, ofReal_one]
    have hwv : w = (ε : ℂ) * v := by rw [hv, ← mul_assoc, hεc, one_mul]
    have hvre : v.re = ε * w.re := by simp [hv]
    have hvim : v.im = ε * w.im := by simp [hv]
    have hv2 : ‖v ^ 2 - 1‖ = 1 := by
      rw [hv, mul_pow, sq (ε : ℂ), hεc, one_mul]; exact h1
    have hle := lemniscate_eq hv2
    rcases le_or_gt 0 v.im with him | him
    · obtain ⟨t, ht, hgt⟩ := gam_cover v.re v.im (hvre ▸ h2) him hle
      refine Or.inl ⟨t, ht, ?_⟩
      simp only
      rw [hgt, hwv]
    · obtain ⟨t, ht, hgt⟩ := gam_cover v.re (-v.im) (hvre ▸ h2) (by linarith)
        (by rw [neg_sq]; exact hle)
      refine Or.inr ⟨t, ht, ?_⟩
      simp only
      rw [hgt, hwv]
      congr 1
      apply Complex.ext <;> simp
  have hεn : ‖(ε : ℂ)‖ = 1 := by
    rw [norm_real, Real.norm_eq_abs]
    rw [hεdef]; split_ifs <;> norm_num
  have hmulε : LipschitzWith 1 (fun v : ℂ => (ε : ℂ) * v) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hεn]; simp
  have hL1 : LipschitzWith 2 (fun t => (ε : ℂ) * gam t) := by
    have h := hmulε.comp gam_lipschitz
    rw [one_mul] at h; exact h
  have hL2 : LipschitzWith 2 (fun t => (ε : ℂ) * conj (gam t)) := by
    have h := (hmulε.comp Complex.isometry_conj.lipschitz).comp gam_lipschitz
    rw [one_mul, one_mul] at h; exact h
  have hpiece : ∀ g : ℝ → ℂ, LipschitzWith 2 g → μH[1] (g '' Icc 0 1) ≤ 2 := by
    intro g hg
    have := hg.hausdorffMeasure_image_le (d := 1) zero_le_one (Icc 0 1)
    rw [hausdorffMeasure_real, Real.volume_Icc, ENNReal.rpow_one] at this
    simpa using this
  calc μH[1] (frontier C) ≤ μH[1] ((fun t => (ε : ℂ) * gam t) '' Icc 0 1 ∪
        (fun t => (ε : ℂ) * conj (gam t)) '' Icc 0 1) := measure_mono hcover
    _ ≤ μH[1] ((fun t => (ε : ℂ) * gam t) '' Icc 0 1) +
        μH[1] ((fun t => (ε : ℂ) * conj (gam t)) '' Icc 0 1) := measure_union_le _ _
    _ ≤ 2 + 2 := add_le_add (hpiece _ hL1) (hpiece _ hL2)
    _ = 4 := by norm_num

end OMA_E1044

namespace OMA_E1044

open Polynomial Set MeasureTheory Complex

/-- The segment lemma for a segment `c + s u`, `s ∈ (-1, 1)`, `‖u‖ = 1`, in any direction. -/
lemma four_le_frontier_of_segment' {C : Set ℂ} (hC : IsOpen C) {R : ℝ}
    (hR : ∀ w ∈ C, ‖w‖ ≤ R) (u c : ℂ) (hu : ‖u‖ = 1)
    (hseg : ∀ s ∈ Ioo (-1 : ℝ) 1, c + (s : ℂ) * u ∈ C) :
    4 ≤ μH[1] (frontier C) := by
  set e := rig u c hu
  have h := four_le_frontier_of_segment (C := e ⁻¹' C) (hC.preimage e.continuous)
    (R := R + ‖c‖) ?_ ?_
  · have hpf := e.toHomeomorph.preimage_frontier C
    simp only [IsometryEquiv.coe_toHomeomorph] at hpf
    rw [← hpf] at h
    rwa [e.hausdorffMeasure_preimage] at h
  · intro w hw
    have h1 := hR _ hw
    simp only [e, rig_apply] at h1
    have h2 : ‖w‖ = ‖(c + u * w) - c‖ := by
      rw [add_sub_cancel_left, norm_mul, hu, one_mul]
    rw [h2]
    exact (norm_sub_le _ _).trans (by linarith)
  · intro t ht
    show e t ∈ C
    simp only [e, rig_apply]
    rw [mul_comm]; exact hseg t ht

lemma eq_prod_of_admissible {f : ℂ[X]} {n : ℕ} (hf : Erdos1044.IsAdmissible f)
    (hdeg : f.natDegree = n) :
    ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧ f = ∏ i, (X - C (z i)) := by
  obtain ⟨m, -, z, hz, rfl⟩ := hf
  have : m = n := by rw [← hdeg, natDegree_finsetProd_X_sub_C_eq_card]; simp
  subst this
  exact ⟨z, hz, rfl⟩

lemma lam_sq_le_four : Erdos1044.maxBoundaryLength (X ^ 2 - 1) ≤ 4 := by
  unfold Erdos1044.maxBoundaryLength
  have hset : {w : ℂ | ‖(X ^ 2 - 1 : ℂ[X]).eval w‖ < 1} = {w : ℂ | ‖w ^ 2 - 1‖ < 1} := by
    ext w; simp
  rw [hset]
  exact iSup₂_le fun z hz => lobe_le_four z hz

lemma degree_one {f : ℂ[X]} (hf : Erdos1044.IsAdmissible f) (hdeg : f.natDegree = 1) :
    Erdos1044.maxBoundaryLength f = Erdos1044.maxBoundaryLength (X ^ 1 - 1) := by
  obtain ⟨z, -, rfl⟩ := eq_prod_of_admissible hf hdeg
  refine maxBoundaryLength_congr (rig 1 (z 0 - 1) norm_one) _ _ fun v => ?_
  simp only [rig_apply, Fin.prod_univ_one, eval_sub, eval_X, eval_C, one_mul, pow_one, eval_one]
  congr 1; ring

lemma degree_two {f : ℂ[X]} (hf : Erdos1044.IsAdmissible f) (hdeg : f.natDegree = 2) :
    Erdos1044.maxBoundaryLength (X ^ 2 - 1) ≤ Erdos1044.maxBoundaryLength f := by
  obtain ⟨z, hz, rfl⟩ := eq_prod_of_admissible hf hdeg
  set a := z 0
  set b := z 1
  set c := (a + b) / 2 with hc
  set d := (a - b) / 2 with hd
  have hev : ∀ w, (∏ i, (X - C (z i))).eval w = (w - c) ^ 2 - d ^ 2 := by
    intro w; simp [Fin.prod_univ_two, a, b, hc, hd]; ring
  have hev' : ∀ w, (∏ i, (X - C (z i))).eval w = (w - a) * (w - b) := by
    intro w; simp [Fin.prod_univ_two, a, b]
  have hdle : ‖d‖ ≤ 1 := by
    rw [hd, norm_div, Complex.norm_two, div_le_one two_pos]
    exact (norm_sub_le a b).trans (by linarith [hz 0, hz 1])
  rcases hdle.lt_or_eq with hlt | heq
  · -- the component of the midpoint contains a segment of length 2
    refine lam_sq_le_four.trans ?_
    set U := {w : ℂ | ‖(∏ i, (X - C (z i))).eval w‖ < 1} with hU
    have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    set u : ℂ := if d = 0 then 1 else d / (‖d‖ : ℂ) with hudef
    have hun : ‖u‖ = 1 := by
      rw [hudef]; split_ifs with h
      · simp
      · rw [norm_div, norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 h)]
    have hdu : d = (‖d‖ : ℂ) * u := by
      rw [hudef]; split_ifs with h
      · simp [h]
      · rw [mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 h)]
    have hseg : ∀ s ∈ Ioo (-1 : ℝ) 1, c + (s : ℂ) * u ∈ U := by
      intro s hs
      show ‖(∏ i, (X - C (z i))).eval (c + (s : ℂ) * u)‖ < 1
      have h1 : (∏ i, (X - C (z i))).eval (c + (s : ℂ) * u) =
          u ^ 2 * (((s ^ 2 - ‖d‖ ^ 2 : ℝ)) : ℂ) := by
        rw [hev, show d ^ 2 = ((‖d‖ : ℂ) * u) ^ 2 by rw [← hdu]]; push_cast; ring
      rw [h1, norm_mul, norm_pow, hun, one_pow, one_mul, norm_real, Real.norm_eq_abs,
        abs_sub_lt_iff]
      have hs2 : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
      constructor <;> nlinarith [norm_nonneg d, sq_nonneg s]
    have hcU : c ∈ U := by simpa using hseg 0 (by norm_num)
    have hsub : (fun s : ℝ => c + (s : ℂ) * u) '' Ioo (-1 : ℝ) 1 ⊆ connectedComponentIn U c := by
      refine IsPreconnected.subset_connectedComponentIn
        (isPreconnected_Ioo.image _ (by fun_prop : Continuous fun s : ℝ => c + (s : ℂ) * u).continuousOn)
        ⟨0, by norm_num, by simp⟩ ?_
      rintro _ ⟨s, hs, rfl⟩; exact hseg s hs
    have hbound : ∀ w ∈ connectedComponentIn U c, ‖w‖ ≤ 2 := by
      intro w hw
      have hwU : ‖(w - a) * (w - b)‖ < 1 := by
        have := connectedComponentIn_subset U c hw
        rw [hU, mem_ofPred_eq, hev'] at this; exact this
      rw [norm_mul] at hwU
      by_cases ha : ‖w - a‖ < 1
      · have : ‖w‖ ≤ ‖w - a‖ + ‖a‖ := by
          calc ‖w‖ = ‖(w - a) + a‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        linarith [hz 0]
      · have hb : ‖w - b‖ < 1 := by
          by_contra hb
          have := mul_le_mul (not_lt.1 ha) (not_lt.1 hb) zero_le_one (norm_nonneg _)
          linarith
        have : ‖w‖ ≤ ‖w - b‖ + ‖b‖ := by
          calc ‖w‖ = ‖(w - b) + b‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        linarith [hz 1]
    have h4 := four_le_frontier_of_segment' (hUo.connectedComponentIn) hbound u c hun
      (fun s hs => hsub ⟨s, hs, rfl⟩)
    unfold Erdos1044.maxBoundaryLength
    exact h4.trans (le_iSup₂ (f := fun w (_ : w ∈ U) =>
      Erdos1041.length (frontier (connectedComponentIn U w))) c hcU)
  · -- the roots are antipodal: a rigid image of `X ^ 2 - 1`
    refine le_of_eq (maxBoundaryLength_congr (rig d c heq) _ _ fun v => ?_).symm
    rw [rig_apply, hev]
    have : (c + d * v - c) ^ 2 - d ^ 2 = d ^ 2 * (v ^ 2 - 1) := by ring
    rw [this, norm_mul, norm_pow, heq, one_pow, one_mul]
    simp

end OMA_E1044

/- Elementary certificates for the cubic fixed-degree variant of Erdős 1044. -/

namespace Cubic1044

private theorem third_factor {z r c : ℂ} (hr : ‖r‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hz : ‖z - r‖ < 1) : ‖z - c‖ < 3 := by
  calc
    ‖z - c‖ ≤ ‖z - r‖ + ‖r - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖z - r‖ + (‖r‖ + ‖c‖) := by gcongr; exact norm_sub_le _ _
    _ < 3 := by linarith

theorem cassini_inside {z a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (hq : ‖(z-a)*(z-b)‖ ≤ 1/3) :
    ‖(z-a)*(z-b)*(z-c)‖ < 1 := by
  have hnear : ‖z-a‖ < 1 ∨ ‖z-b‖ < 1 := by
    by_contra! h
    have hprod := mul_le_mul h.1 h.2 (by norm_num : (0:ℝ) ≤ 1) (norm_nonneg _)
    rw [norm_mul] at hq
    linarith
  have hthird : ‖z-c‖ < 3 := hnear.elim (third_factor ha hc) (third_factor hb hc)
  calc
    ‖(z-a)*(z-b)*(z-c)‖ = ‖(z-a)*(z-b)‖ * ‖z-c‖ := norm_mul _ _
    _ ≤ (1/3 : ℝ) * ‖z-c‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
    _ < 1 := by linarith

theorem rhombus_side {h t : ℝ} (hs : h^2 ≤ t) :
    (Real.sqrt (t+h^2))^2 + (Real.sqrt (t-h^2))^2 = 2*t := by
  rw [Real.sq_sqrt (by nlinarith [sq_nonneg h]), Real.sq_sqrt (by linarith)]
  ring

theorem rational_comparisons :
    (2:ℝ) < (63/50 : ℝ)^3 ∧ 2*(89/100 : ℝ)^6 < 1 ∧
    (22/7 : ℝ)/4*(2*63/50)*(63/50 + 1/(1+89/100+(89/100)^2)) < 13/4 ∧
    (13/4 : ℝ) < 4 * Real.sqrt (2/3) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3), Real.sqrt_nonneg (2/3),
    sq_nonneg (Real.sqrt (2/3) - 13/16)]

open Set

/-- The cubic's open unit sublevel set, expressed using its three roots. -/
def rootSublevel (a b c : ℂ) : Set ℂ :=
  {z | ‖(z - a) * (z - b) * (z - c)‖ < 1}

private theorem affine_mem {a b c m u w : ℂ} {h : ℝ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hu : ‖u‖ = 1)
    (ea : a = m - u * h) (eb : b = m + u * h)
    (hw : ‖w ^ 2 - (h : ℂ) ^ 2‖ ≤ 1 / 3) :
    m + u * w ∈ rootSublevel a b c := by
  apply cassini_inside ha hb hc
  have hid : (m + u * w - a) * (m + u * w - b) =
      (u * u) * (w ^ 2 - (h : ℂ) ^ 2) := by rw [ea, eb]; ring
  simpa [hid, norm_mul, hu] using hw

private theorem scale_cassini {w : ℂ} {h t s : ℝ} (hh : h ^ 2 ≤ t)
    (hw : ‖w ^ 2 - (h : ℂ) ^ 2‖ ≤ t) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖((s : ℂ) * w) ^ 2 - (h : ℂ) ^ 2‖ ≤ t := by
  have hs2 : s ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2), hs.1, hs.2]
  have heq : ((s : ℂ) * w) ^ 2 - (h : ℂ) ^ 2 =
      ((s ^ 2 : ℝ) : ℂ) * (w ^ 2 - (h : ℂ) ^ 2) +
      ((1 - s ^ 2 : ℝ) : ℂ) * (-(h : ℂ) ^ 2) := by push_cast; ring
  rw [heq]
  calc
    _ ≤ ‖((s ^ 2 : ℝ) : ℂ) * (w ^ 2 - (h : ℂ) ^ 2)‖ +
        ‖((1 - s ^ 2 : ℝ) : ℂ) * (-(h : ℂ) ^ 2)‖ := norm_add_le _ _
    _ = s ^ 2 * ‖w ^ 2 - (h : ℂ) ^ 2‖ + (1 - s ^ 2) * h ^ 2 := by
      simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hs2), sq_abs]
    _ ≤ s ^ 2 * t + (1 - s ^ 2) * t :=
      add_le_add (mul_le_mul_of_nonneg_left hw (sq_nonneg s))
        (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hs2))
    _ = t := by ring

private theorem affine_path_mem {a b c m u w : ℂ} {h : ℝ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hu : ‖u‖ = 1)
    (ea : a = m - u * h) (eb : b = m + u * h)
    (hh : h ^ 2 ≤ 1 / 3) (hw : ‖w ^ 2 - (h : ℂ) ^ 2‖ ≤ 1 / 3) :
    m + u * w ∈ connectedComponentIn (rootSublevel a b c) m := by
  let f (s : ℝ) := m + u * ((s : ℂ) * w)
  have hf : Continuous f := by fun_prop
  have hm : m ∈ f '' Icc (0 : ℝ) 1 := ⟨0, by norm_num, by simp [f]⟩
  have hsub : f '' Icc (0 : ℝ) 1 ⊆ rootSublevel a b c := by
    rintro z ⟨s, hs, rfl⟩
    exact affine_mem ha hb hc hu ea eb (scale_cassini hh hw hs)
  exact (isPreconnected_Icc.image f hf.continuousOn).subset_connectedComponentIn
    hm hsub ⟨1, by norm_num, by simp [f]⟩

private theorem axisCoordinates (a b : ℂ) :
    ∃ (m u : ℂ) (h : ℝ), 0 ≤ h ∧ ‖u‖ = 1 ∧ a = m - u * h ∧ b = m + u * h := by
  let d := (b - a) / 2
  let m := (a + b) / 2
  let h := ‖d‖
  have ea : a = m - d := by dsimp [m, d]; ring
  have eb : b = m + d := by dsimp [m, d]; ring
  by_cases hd : d = 0
  · refine ⟨m, 1, 0, le_rfl, norm_one, ?_, ?_⟩
    · simpa [hd] using ea
    · simpa [hd] using eb
  · have hp : 0 < h := norm_pos_iff.mpr hd
    have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    let u := d / (h : ℂ)
    have he : u * (h : ℂ) = d := div_mul_cancel₀ d hn
    refine ⟨m, u, h, hp.le, ?_, ?_, ?_⟩
    · rw [show u = d / (h : ℂ) from rfl, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hp.le, div_self hp.ne']
    · rwa [he]
    · rwa [he]

private theorem realAxis_cassini {h A x : ℝ} (hh : 0 ≤ h)
    (hA : A ^ 2 = h ^ 2 + 1 / 3) (hx : x ∈ Icc h A) :
    ‖(x : ℂ) ^ 2 - (h : ℂ) ^ 2‖ ≤ 1 / 3 := by
  have hp : h ^ 2 ≤ x ^ 2 := by nlinarith [hx.1, mul_nonneg (sub_nonneg.mpr hx.1) hh]
  have hq : x ^ 2 ≤ A ^ 2 := by
    have hx0 : 0 ≤ x := hh.trans hx.1
    nlinarith [hx.2, mul_nonneg (sub_nonneg.mpr hx.2) hx0]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp)]
  linarith

private theorem axis_tip_mem {a b c m u : ℂ} {h A : ℝ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hu : ‖u‖ = 1)
    (ea : a = m - u * h) (eb : b = m + u * h)
    (hh : 0 ≤ h) (hA : A ^ 2 = h ^ 2 + 1 / 3) (hle : h ≤ A)
    {v : ℂ} (hv2 : v ^ 2 = 1) :
    m + u * (v * (A : ℂ)) ∈
      connectedComponentIn (rootSublevel a b c) (m + u * (v * (h : ℂ))) := by
  let f (x : ℝ) := m + u * (v * (x : ℂ))
  have hf : Continuous f := by fun_prop
  have hsub : f '' Icc h A ⊆ rootSublevel a b c := by
    rintro z ⟨x, hx, rfl⟩
    apply affine_mem ha hb hc hu ea eb
    rw [mul_pow, hv2, one_mul]
    exact realAxis_cassini hh hA hx
  exact (isPreconnected_Icc.image f hf.continuousOn).subset_connectedComponentIn
    ⟨h, ⟨le_rfl, hle⟩, rfl⟩ hsub ⟨A, ⟨hle, le_rfl⟩, rfl⟩

private theorem real_tip_norm (h : ℝ) :
    ‖((Real.sqrt (1 / 3 + h ^ 2) : ℝ) : ℂ) ^ 2 - (h : ℂ) ^ 2‖ = 1 / 3 := by
  have hpos : 0 ≤ 1 / 3 + h ^ 2 := by positivity
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    Real.sq_sqrt hpos, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
  norm_num

private theorem imaginary_tip_norm {h : ℝ} (hh : h ^ 2 ≤ 1 / 3) :
    ‖(Complex.I * (Real.sqrt (1 / 3 - h ^ 2) : ℝ)) ^ 2 - (h : ℂ) ^ 2‖ = 1 / 3 := by
  rw [mul_pow, Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_pow, ← Complex.ofReal_sub, Real.sq_sqrt (sub_nonneg.mpr hh)]
  have heq : -(1 / 3 - h ^ 2) - h ^ 2 = -(1 / 3 : ℝ) := by ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- The same-root-component case gives two opposite points, and in the short-axis
case it also gives the two perpendicular vertices of the inscribed rhombus. -/
theorem component_vertices {a b c : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hab : b ∈ connectedComponentIn (rootSublevel a b c) a) :
    ∃ (m u : ℂ) (h : ℝ), ‖u‖ = 1 ∧ a = m - u*h ∧ b = m + u*h ∧
      (let U := connectedComponentIn (rootSublevel a b c) a
       let A := Real.sqrt (1 / 3 + h ^ 2)
       let B := Real.sqrt (1 / 3 - h ^ 2)
       m + u * A ∈ U ∧ m - u * A ∈ U ∧
       (h ^ 2 < 1 / 3 → m + u * (Complex.I * B) ∈ U ∧ m - u * (Complex.I * B) ∈ U)) := by
  obtain ⟨m, u, h, hh, hu, ea, eb⟩ := axisCoordinates a b
  refine ⟨m, u, h, hu, ea, eb, ?_⟩
  dsimp only
  by_cases hs : h ^ 2 < 1 / 3
  · have hm : a ∈ connectedComponentIn (rootSublevel a b c) m := by
      have hzero : ‖(-(h : ℂ)) ^ 2 - (h : ℂ) ^ 2‖ ≤ 1 / 3 := by norm_num
      have hp := affine_path_mem ha hb hc hu ea eb hs.le hzero
      rwa [mul_neg, ← sub_eq_add_neg, ← ea] at hp
    rw [← connectedComponentIn_eq hm]
    have hr := real_tip_norm h
    have hi := imaginary_tip_norm hs.le
    refine ⟨affine_path_mem ha hb hc hu ea eb hs.le hr.le, ?_, fun _ => ⟨?_, ?_⟩⟩
    · rw [sub_eq_add_neg, ← mul_neg]
      exact affine_path_mem ha hb hc hu ea eb hs.le (by rw [neg_sq]; exact hr.le)
    · exact affine_path_mem ha hb hc hu ea eb hs.le hi.le
    · rw [sub_eq_add_neg, ← mul_neg]
      exact affine_path_mem ha hb hc hu ea eb hs.le (by rw [neg_sq]; exact hi.le)
  · let A := Real.sqrt (1 / 3 + h ^ 2)
    have hA : A ^ 2 = h ^ 2 + 1 / 3 := by rw [Real.sq_sqrt (by positivity)]; ring
    have hle : h ≤ A := by nlinarith [Real.sqrt_nonneg (1 / 3 + h ^ 2)]
    refine ⟨?_, ?_, fun hs' => (hs hs').elim⟩
    · rw [connectedComponentIn_eq hab]
      simpa [eb, A] using axis_tip_mem ha hb hc hu ea eb hh hA hle
        (v := 1) (by norm_num)
    · simpa [ea, A, sub_eq_add_neg] using axis_tip_mem ha hb hc hu ea eb hh hA hle
        (v := -1) (by norm_num)

open Polynomial Erdos1044
open scoped ENNReal

/-- A monic cubic expressed by its three roots. -/
noncomputable def cubic (a b c : ℂ) : ℂ[X] := (X - C a) * (X - C b) * (X - C c)

theorem cubic_sublevel (a b c : ℂ) :
    {z : ℂ | ‖(cubic a b c).eval z‖ < 1} = rootSublevel a b c := by
  ext z
  simp [cubic, rootSublevel]

theorem admissible_cubic_roots {p : ℂ[X]} (hp : IsAdmissible p) (hd : p.natDegree = 3) :
    ∃ a b c : ℂ, ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1 ∧ p = cubic a b c := by
  obtain ⟨n, _, z, hz, rfl⟩ := hp
  rw [natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero (z i))] at hd
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hd
  subst n
  exact ⟨z 0, z 1, z 2, hz 0, hz 1, hz 2, Fin.prod_univ_three _⟩

private theorem rootSublevel_rotate (a b c : ℂ) :
    rootSublevel b c a = rootSublevel a b c := by
  ext z
  change ‖(z - b) * (z - c) * (z - a)‖ < 1 ↔ ‖(z - a) * (z - b) * (z - c)‖ < 1
  rw [show (z - b) * (z - c) * (z - a) = (z - a) * (z - b) * (z - c) by ring]

private theorem root_mem (a b c : ℂ) : a ∈ rootSublevel a b c := by
  simp [rootSublevel]

private theorem frontier_length_le_max (a b c : ℂ) :
    Erdos1041.length (frontier (connectedComponentIn (rootSublevel a b c) a)) ≤
      maxBoundaryLength (cubic a b c) := by
  unfold maxBoundaryLength
  simp_rw [cubic_sublevel]
  exact le_iSup_of_le a (le_iSup_of_le (root_mem a b c) le_rfl)

noncomputable def modelCubic : ℂ[X] := X ^ 3 - 1

private theorem model_admissible : IsAdmissible modelCubic ∧ modelCubic.natDegree = 3 := by
  let r : ℂ := ⟨-(1 / 2), Real.sqrt 3 / 2⟩
  let s : ℂ := ⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hrs : r * s = 1 := by
    apply Complex.ext
    · change -(1 / 2 : ℝ) * -(1 / 2) - (Real.sqrt 3 / 2) * -(Real.sqrt 3 / 2) = 1
      nlinarith [hsqrt]
    · change -(1 / 2 : ℝ) * -(Real.sqrt 3 / 2) + (Real.sqrt 3 / 2) * -(1 / 2) = 0
      ring
  have hsum : r + s = -1 := by
    apply Complex.ext
    · change -(1 / 2 : ℝ) + -(1 / 2) = -1
      norm_num
    · rw [Complex.add_im, Complex.neg_im, Complex.one_im, neg_zero]
      change Real.sqrt 3 / 2 + -(Real.sqrt 3 / 2) = 0
      ring
  have hnr : ‖r‖ ≤ 1 := by
    have hn := Complex.sq_norm r
    rw [Complex.normSq_apply] at hn
    change ‖r‖ ^ 2 = -(1 / 2 : ℝ) * -(1 / 2) + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) at hn
    nlinarith [norm_nonneg r, hsqrt]
  have hns : ‖s‖ ≤ 1 := by
    have hn := Complex.sq_norm s
    rw [Complex.normSq_apply] at hn
    change ‖s‖ ^ 2 = -(1 / 2 : ℝ) * -(1 / 2) + -(Real.sqrt 3 / 2) * -(Real.sqrt 3 / 2) at hn
    nlinarith [norm_nonneg s, hsqrt]
  have heq : cubic 1 r s = modelCubic := by
    have hcSum : C r + C s = (-1 : ℂ[X]) := by
      rw [← map_add, hsum, map_neg, map_one]
    have hcProd : C r * C s = (1 : ℂ[X]) := by rw [← map_mul, hrs, map_one]
    have hf : (X - C r) * (X - C s) = X ^ 2 - X * (C r + C s) + C r * C s := by ring
    simp only [cubic, modelCubic, map_one, mul_assoc, hf, hcSum, hcProd]
    ring
  refine ⟨⟨3, by decide, ![1, r, s], ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · change ‖(1 : ℂ)‖ ≤ 1
      simp
    · exact hnr
    · exact hns
  · rw [Fin.prod_univ_three, ← heq]
    rfl
  · rw [← heq]
    simp only [cubic]
    rw [natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _),
      natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)]
    simp only [natDegree_X_sub_C]

private theorem rootSublevel_open (a b c : ℂ) : IsOpen (rootSublevel a b c) := by
  apply isOpen_lt (f := fun z : ℂ => ‖(z - a) * (z - b) * (z - c)‖) (g := fun _ => (1 : ℝ))
  all_goals fun_prop

private theorem rootSublevel_bounded {a b c : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    Bornology.IsBounded (rootSublevel a b c) := by
  apply Metric.isBounded_ball.subset (show rootSublevel a b c ⊆ Metric.ball 0 2 from ?_)
  intro z hz
  change ‖(z - a) * (z - b) * (z - c)‖ < 1 at hz
  rw [Metric.mem_ball, dist_zero_right]
  by_contra! h
  have hd (r : ℂ) (hr : ‖r‖ ≤ 1) : 1 ≤ ‖z - r‖ := by
    have ht := norm_sub_le_norm_sub_add_norm_sub z r 0
    simp only [sub_zero] at ht
    linarith
  rw [norm_mul, norm_mul] at hz
  have hab : (1 : ℝ) ≤ ‖z - a‖ * ‖z - b‖ := one_le_mul_of_one_le_of_one_le (hd a ha) (hd b hb)
  exact (not_lt_of_ge (one_le_mul_of_one_le_of_one_le hab (hd c hc))) hz

private theorem componentLength_image (e : ℂ ≃ᵢ ℂ) {S : Set ℂ} {x : ℂ} (hx : x ∈ S) :
    Erdos1041.length (frontier (connectedComponentIn (e '' S) (e x))) =
      Erdos1041.length (frontier (connectedComponentIn S x)) := by
  have he := e.toHomeomorph.image_connectedComponentIn hx
  rw [IsometryEquiv.coe_toHomeomorph] at he
  have hfront := e.toHomeomorph.image_frontier (connectedComponentIn S x)
  rw [IsometryEquiv.coe_toHomeomorph] at hfront
  rw [← he, ← hfront]
  exact e.hausdorffMeasure_image 1 _

private theorem componentLengthSup_image (e : ℂ ≃ᵢ ℂ) (S : Set ℂ) :
    (⨆ y ∈ e '' S, Erdos1041.length (frontier (connectedComponentIn (e '' S) y))) =
      ⨆ x ∈ S, Erdos1041.length (frontier (connectedComponentIn S x)) := by
  apply le_antisymm
  · refine iSup₂_le ?_
    rintro y ⟨x, hx, rfl⟩
    rw [componentLength_image e hx]
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  · refine iSup₂_le fun x hx => ?_
    rw [← componentLength_image e hx]
    exact le_iSup_of_le (e x) (le_iSup_of_le (mem_image_of_mem e hx) le_rfl)

/-- Rotating all three roots of the model leaves the official objective unchanged. -/
theorem rotated_model_length {u : ℂ} (hu : ‖u‖ = 1) :
    maxBoundaryLength (X ^ 3 - C (u ^ 3)) = maxBoundaryLength modelCubic := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  let e : ℂ ≃ᵢ ℂ :=
    { toEquiv := Equiv.mulLeft₀ u hu0
      isometry_toFun := Isometry.of_dist_eq (fun x y => by
        change dist (u * x) (u * y) = dist x y
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hu, one_mul]) }
  let S : Set ℂ := {z : ℂ | ‖modelCubic.eval z‖ < 1}
  have hmem (z : ℂ) :
      ‖(X ^ 3 - C (u ^ 3)).eval (e z)‖ < 1 ↔ z ∈ S := by
    change ‖(X ^ 3 - C (u ^ 3)).eval (u * z)‖ < 1 ↔ ‖modelCubic.eval z‖ < 1
    simp only [modelCubic, eval_sub, eval_pow, eval_X, eval_C, eval_one]
    rw [mul_pow, show u ^ 3 * z ^ 3 - u ^ 3 = u ^ 3 * (z ^ 3 - 1) by ring,
      norm_mul, norm_pow, hu]
    simp
  have hset : {z : ℂ | ‖(X ^ 3 - C (u ^ 3)).eval z‖ < 1} = e '' S := by
    ext y
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [mem_ofPred_eq, hmem, e.injective.mem_set_image]
  unfold maxBoundaryLength
  simp_rw [hset]
  exact componentLengthSup_image e S

private theorem amgm_cubed {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ ((x + y + z) / 3) ^ 3 := by
  let p := x * y * z
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hm := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := 1 / 3) (w₂ := 1 / 3) (w₃ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) hx hy hz (by norm_num)
  rw [← Real.mul_rpow hx hy, ← Real.mul_rpow (mul_nonneg hx hy) hz] at hm
  have hb : p ^ (1 / 3 : ℝ) ≤ (x + y + z) / 3 := by dsimp [p]; linarith
  have heq : (p ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp]
    norm_num
  change p ≤ _
  rw [← heq]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hp _) hb 3

private theorem critical_pair (a b c : ℂ) :
    ∃ x y : ℂ, (cubic a b c).derivative.eval x = 0 ∧
      (cubic a b c).derivative.eval y = 0 ∧
      27 * (cubic a b c).eval x * (cubic a b c).eval y =
        -((a - b) * (a - c) * (b - c)) ^ 2 := by
  let S := a + b + c
  let P := a * b + a * c + b * c
  let Q := a * b * c
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (S ^ 2 - 3 * P) (by decide : 0 < 2)
  let x := (S + d) / 3
  let y := (S - d) / 3
  have hderiv (z : ℂ) : (cubic a b c).derivative.eval z = 3 * z ^ 2 - 2 * S * z + P := by
    simp [cubic, derivative_mul, S, P]
    ring
  have hval (z : ℂ) : (cubic a b c).eval z = z ^ 3 - S * z ^ 2 + P * z - Q := by
    simp [cubic, S, P, Q]
    ring
  let T := -2 * S ^ 3 + 9 * S * P - 27 * Q
  have hx : (cubic a b c).eval x = (T - 2 * d ^ 3) / 27 := by
    rw [hval]
    dsimp only [x, T]
    linear_combination (d / 9) * hd
  have hy : (cubic a b c).eval y = (T + 2 * d ^ 3) / 27 := by
    rw [hval]
    dsimp only [y, T]
    linear_combination (-d / 9) * hd
  refine ⟨x, y, ?_, ?_, ?_⟩
  · rw [hderiv]
    dsimp only [x]
    linear_combination (1 / 3 : ℂ) * hd
  · rw [hderiv]
    dsimp only [y]
    linear_combination (1 / 3 : ℂ) * hd
  · rw [hx, hy]
    calc
      _ = (T ^ 2 - 4 * (d ^ 2) ^ 3) / 27 := by ring
      _ = -((a - b) * (a - c) * (b - c)) ^ 2 := by rw [hd]; dsimp [T, S, P, Q]; ring

private theorem distance_square_sum (a b c : ℂ) :
    ‖a - b‖ ^ 2 + ‖a - c‖ ^ 2 + ‖b - c‖ ^ 2 =
      3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) - ‖a + b + c‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- The algebraic rigidity argument once all critical values are outside the open disk. -/
theorem rigid_of_critical_values {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hcrit : ∀ z : ℂ, (cubic a b c).derivative.eval z = 0 → 1 ≤ ‖(cubic a b c).eval z‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ cubic a b c = X ^ 3 - C (u ^ 3) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := critical_pair a b c
  have hdist := congrArg norm hxy
  simp only [norm_mul, norm_neg, norm_pow] at hdist
  have h27 : ‖(27 : ℂ)‖ = (27 : ℝ) := by
    rw [← Complex.ofReal_ofNat, Complex.norm_real]
    norm_num
  rw [h27] at hdist
  have hp : 27 ≤ ‖a - b‖ ^ 2 * ‖a - c‖ ^ 2 * ‖b - c‖ ^ 2 := by
    rw [← mul_pow, ← mul_pow, ← hdist]
    have h := one_le_mul_of_one_le_of_one_le (hcrit x hx) (hcrit y hy)
    nlinarith
  have hmean := amgm_cubed (sq_nonneg ‖a - b‖) (sq_nonneg ‖a - c‖) (sq_nonneg ‖b - c‖)
  have hsum : 9 ≤ ‖a - b‖ ^ 2 + ‖a - c‖ ^ 2 + ‖b - c‖ ^ 2 := by
    by_contra! hlt
    have hpow := pow_lt_pow_left₀ (show (‖a - b‖ ^ 2 + ‖a - c‖ ^ 2 + ‖b - c‖ ^ 2) / 3 < 3
      by linarith) (by positivity) (by decide : (3 : ℕ) ≠ 0)
    norm_num at hpow
    linarith
  rw [distance_square_sum] at hsum
  have hsq (r : ℂ) (hr : ‖r‖ ≤ 1) : ‖r‖ ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (norm_nonneg r) (sub_nonneg.mpr hr)]
  have hz : a + b + c = 0 := by
    apply norm_eq_zero.mp
    nlinarith [hsq a ha, hsq b hb, hsq c hc, norm_nonneg (a + b + c),
      sq_nonneg ‖a + b + c‖]
  have hunit (r : ℂ) (hr : ‖r‖ ^ 2 = 1) : r * starRingEnd ℂ r = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hr, Complex.ofReal_one]
  have ha1 : ‖a‖ ^ 2 = 1 := by linarith [hsq a ha, hsq b hb, hsq c hc, sq_nonneg ‖a + b + c‖]
  have hb1 : ‖b‖ ^ 2 = 1 := by linarith [hsq a ha, hsq b hb, hsq c hc, sq_nonneg ‖a + b + c‖]
  have hc1 : ‖c‖ ^ 2 = 1 := by linarith [hsq a ha, hsq b hb, hsq c hc, sq_nonneg ‖a + b + c‖]
  have hpair : a * b + a * c + b * c = 0 := by
    calc
      _ = (a * b) * (c * starRingEnd ℂ c) + (a * c) * (b * starRingEnd ℂ b) +
          (b * c) * (a * starRingEnd ℂ a) := by rw [hunit a ha1, hunit b hb1, hunit c hc1]; simp
      _ = (a * b * c) * (starRingEnd ℂ a + starRingEnd ℂ b + starRingEnd ℂ c) := by ring
      _ = 0 := by rw [← map_add, ← map_add, hz, map_zero, mul_zero]
  have heq : cubic a b c = X ^ 3 - C (a * b * c) := by
    calc
      _ = X ^ 3 - C (a + b + c) * X ^ 2 + C (a * b + a * c + b * c) * X -
          C (a * b * c) := by simp only [cubic, map_add, map_mul]; ring
      _ = _ := by simp [hz, hpair]
  have hroot := congrArg (eval a) heq
  have haCube : a ^ 3 = a * b * c := by
    apply sub_eq_zero.mp
    simpa [cubic] using hroot.symm
  exact ⟨a, by nlinarith [norm_nonneg a], by rw [heq, haCube]⟩

/-- Every component of the preimage of the open unit disk maps onto that disk. -/
theorem value_in_component (p : ℂ[X]) (hp : 0 < p.natDegree) {x w : ℂ}
    (hx : ‖p.eval x‖ < 1) (hw : ‖w‖ < 1) :
    ∃ y ∈ connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1} x, p.eval y = w := by
  let D := Metric.ball (0 : ℂ) 1
  let S := p.eval ⁻¹' D
  have hS : S = {z : ℂ | ‖p.eval z‖ < 1} := by ext z; simp [S, D, dist_zero_right]
  have hxS : x ∈ S := by rw [hS]; exact hx
  have hwD : w ∈ D := by simpa [D, dist_zero_right] using hw
  have hopen := (p.isOpenQuotientMap_eval hp.ne').isOpenMap
  have hclosed := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hp)).isClosedMap
  let f : S → D := D.restrictPreimage p.eval
  let : LocallyConnectedSpace S :=
    (Metric.isOpen_ball.preimage p.continuous).locallyConnectedSpace
  let : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp
    (convex_ball (0 : ℂ) 1).isPreconnected
  let U := connectedComponent (⟨x, hxS⟩ : S)
  have himg : IsClopen (f '' U) := ⟨hclosed.restrictPreimage D U isClosed_connectedComponent,
    hopen.restrictPreimage D U isOpen_connectedComponent⟩
  have hall := himg.eq_univ ⟨_, ⟨⟨x, hxS⟩, mem_connectedComponent, rfl⟩⟩
  obtain ⟨y, hy, hfy⟩ : (⟨w, hwD⟩ : D) ∈ f '' U := hall.symm ▸ mem_univ _
  refine ⟨y, ?_, congrArg Subtype.val hfy⟩
  rw [← hS, connectedComponentIn_eq_image hxS]
  exact ⟨y, hy, rfl⟩

/-- At a critical value a cubic has at most two distinct preimages. -/
private theorem critical_fiber {a b c z v : ℂ}
    (hz : (cubic a b c).derivative.eval z = 0)
    (hv : (cubic a b c).eval v = (cubic a b c).eval z) :
    v = z ∨ v = a + b + c - 2*z := by
  have hid : (v-z)^2 * (v + 2*z - (a+b+c)) = 0 := by
    calc
      _ = (cubic a b c).eval v - (cubic a b c).eval z -
            (v-z) * (cubic a b c).derivative.eval z := by
              simp [cubic, derivative_mul]
              ring
      _ = 0 := by rw [hv, hz]; ring
  rcases mul_eq_zero.mp hid with h | h
  · exact Or.inl (sub_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp h))
  · right
    linear_combination h

theorem critical_values_of_separate_roots (a b c : ℂ)
    (hab : b ∉ connectedComponentIn (rootSublevel a b c) a)
    (hbc : c ∉ connectedComponentIn (rootSublevel a b c) b)
    (hca : a ∉ connectedComponentIn (rootSublevel a b c) c)
    (z : ℂ) (hz : (cubic a b c).derivative.eval z = 0) : 1 ≤ ‖(cubic a b c).eval z‖ := by
  by_contra! hw
  have hp : 0 < (cubic a b c).natDegree := by
    rw [cubic, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
      (X_sub_C_ne_zero _), natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)]
    simp
  let S := rootSublevel a b c
  have lift (x : ℂ) (hx : x ∈ S) :
      ∃ v ∈ connectedComponentIn S x, v = z ∨ v = a + b + c - 2*z := by
    have hset := cubic_sublevel a b c
    obtain ⟨v, hv, he⟩ := value_in_component (cubic a b c) hp (x := x)
      (by change x ∈ {t : ℂ | ‖(cubic a b c).eval t‖ < 1}; rwa [hset]) hw
    rw [hset] at hv
    exact ⟨v, hv, critical_fiber hz he⟩
  have ra : a ∈ S := root_mem _ _ _
  have rb : b ∈ S := by simp [S, rootSublevel]
  have rc : c ∈ S := by simp [S, rootSublevel]
  obtain ⟨i, hi, hi'⟩ := lift a ra
  obtain ⟨j, hj, hj'⟩ := lift b rb
  obtain ⟨k, hk, hk'⟩ := lift c rc
  have distinct {x y v w : ℂ} (hy : y ∈ S) (hxy : y ∉ connectedComponentIn S x)
      (hv : v ∈ connectedComponentIn S x) (hw' : w ∈ connectedComponentIn S y) : v ≠ w := by
    rintro rfl
    exact hxy (by rw [connectedComponentIn_eq hv, ← connectedComponentIn_eq hw']; exact mem_connectedComponentIn hy)
  have hij := distinct rb hab hi hj
  have hjk := distinct rc hbc hj hk
  have hki := distinct ra hca hk hi
  grind

open MeasureTheory

private lemma interior_vertical_neighbors {U : Set ℂ} (ho : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ e : ℝ, 0 < e ∧ z + e * Complex.I ∈ U ∧ z - e * Complex.I ∈ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho z hz
  let e := r / 2
  have he : 0 < e := half_pos hr
  have he' : e < r := half_lt_self hr
  refine ⟨e, he, hball ?_, hball ?_⟩ <;>
    simp [Metric.mem_ball, dist_eq_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos he, he', sub_eq_add_neg, add_comm, add_left_comm]

private def belowDomain (U : Set ℂ) := ⋃ t : {s : ℝ // 0 < s}, (fun z : ℂ => z + (t.1 : ℂ) * Complex.I) ⁻¹' U

private lemma two_frontier_lifts {U : Set ℂ} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {r : ℝ} (hr : r ∈ Complex.re '' U) :
    r ∈ Complex.re '' (frontier U ∩ belowDomain U) ∧
    r ∈ Complex.re '' (frontier U \ belowDomain U) := by
  obtain ⟨v, hv, rfl⟩ := hr
  let K := closure U ∩ {w : ℂ | w.re = v.re}
  have hK : IsCompact K := hb.isCompact_closure.inter_right (isClosed_eq Complex.continuous_re continuous_const)
  have hvK : v ∈ K := ⟨subset_closure hv, rfl⟩
  obtain ⟨lo, hlo, hmin⟩ := hK.exists_isMinOn ⟨v, hvK⟩ Complex.continuous_im.continuousOn
  obtain ⟨hi, hhi, hmax⟩ := hK.exists_isMaxOn ⟨v, hvK⟩ Complex.continuous_im.continuousOn
  have habove {z : ℂ} {t : ℝ} (hz : z.re = v.re) (ht : z + (t : ℂ) * Complex.I ∈ U) :
      z + (t : ℂ) * Complex.I ∈ K := ⟨subset_closure ht, by simpa using hz⟩
  have hbelow {z : ℂ} {t : ℝ} (hz : z.re = v.re) (ht : z - (t : ℂ) * Complex.I ∈ U) :
      z - (t : ℂ) * Complex.I ∈ K := ⟨subset_closure ht, by simpa using hz⟩
  have hloF : lo ∈ frontier U := by
    rw [frontier, ho.interior_eq]
    refine ⟨hlo.1, fun h => ?_⟩
    obtain ⟨e, he, _, hneg⟩ := interior_vertical_neighbors ho h
    have hle := hmin (hbelow hlo.2 hneg)
    simp at hle
    linarith
  have hhiF : hi ∈ frontier U := by
    rw [frontier, ho.interior_eq]
    refine ⟨hhi.1, fun h => ?_⟩
    obtain ⟨e, he, hpos, _⟩ := interior_vertical_neighbors ho h
    have hle := hmax (habove hhi.2 hpos)
    simp at hle
    linarith
  refine ⟨⟨lo, ⟨hloF, ?_⟩, hlo.2⟩, ⟨hi, ⟨hhiF, ?_⟩, hhi.2⟩⟩
  · obtain ⟨e, he, _, hneg⟩ := interior_vertical_neighbors ho hv
    have hle := hmin (hbelow rfl hneg)
    simp at hle
    have hlt : lo.im < v.im := by linarith
    apply mem_iUnion.mpr
    refine ⟨⟨v.im - lo.im, sub_pos.mpr hlt⟩, ?_⟩
    change lo + ((v.im - lo.im : ℝ) : ℂ) * Complex.I ∈ U
    have heq : lo + ((v.im - lo.im : ℝ) : ℂ) * Complex.I = v := by
      apply Complex.ext
      · simpa using hlo.2
      · simp
    rwa [heq]
  · intro hm
    obtain ⟨t, ht⟩ := mem_iUnion.mp hm
    have hle := hmax (habove (t := t.1) hhi.2 ht)
    simp at hle
    linarith [t.2]

/-- Two disjoint portions of the boundary both project over the real interval. -/
theorem twice_horizontal_span {U : Set ℂ} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hconn : IsPreconnected U) {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) (hxy : x.re ≤ y.re) :
    ENNReal.ofReal (2 * (y.re - x.re)) ≤ Erdos1041.length (frontier U) := by
  let W := belowDomain U
  have hW : IsOpen W := isOpen_iUnion fun t => ho.preimage (continuous_id.add continuous_const)
  let L := frontier U ∩ W
  let H := frontier U \ W
  have hsub := (hconn.image Complex.re Complex.continuous_re.continuousOn).Icc_subset
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  have hlen (T : Set ℂ) (ht : Icc x.re y.re ⊆ Complex.re '' T) :
      ENNReal.ofReal (y.re - x.re) ≤ Erdos1041.length T := by
    have hl : LipschitzWith 1 Complex.re := LipschitzWith.of_dist_le_mul fun z w => by
      simpa [Real.dist_eq, dist_eq_norm] using Complex.abs_re_le_norm (z - w)
    calc
      _ = (Measure.hausdorffMeasure 1 : Measure ℝ) (Icc x.re y.re) := by simp
      _ ≤ _ := measure_mono ht
      _ ≤ Erdos1041.length T := by simpa [Erdos1041.length] using hl.hausdorffMeasure_image_le (d := 1) (by norm_num) T
  have hL := hlen L (fun _ ht => (two_frontier_lifts ho hb (hsub ht)).1)
  have hH := hlen H (fun _ ht => (two_frontier_lifts ho hb (hsub ht)).2)
  rw [two_mul, ENNReal.ofReal_add (sub_nonneg.mpr hxy) (sub_nonneg.mpr hxy)]
  apply (add_le_add hL hH).trans
  unfold Erdos1041.length
  rw [← measure_union (show Disjoint L H from Set.disjoint_left.mpr fun _ hl hh => hh.2 hl.2)
    (isClosed_frontier.measurableSet.diff hW.measurableSet)]
  exact measure_mono (union_subset inter_subset_left sdiff_subset)

noncomputable def axisIsometry (m u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ᵢ ℂ :=
  { toEquiv := (Equiv.mulLeft₀ u (by intro h; simp [h] at hu)).trans (Equiv.addLeft m)
    isometry_toFun := Isometry.of_dist_eq (fun x y => by
      change dist (m + u * x) (m + u * y) = dist x y
      rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hu, one_mul]) }

theorem length_frontier_preimage (e : ℂ ≃ᵢ ℂ) (U : Set ℂ) :
    Erdos1041.length (frontier (e ⁻¹' U)) = Erdos1041.length (frontier U) := by
  have hf := e.toHomeomorph.preimage_frontier U
  rw [IsometryEquiv.coe_toHomeomorph] at hf
  rw [← hf]
  exact e.hausdorffMeasure_preimage 1 _

theorem long_axis_bound {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hb : Bornology.IsBounded U) {m u : ℂ} (hu : ‖u‖ = 1) {A : ℝ} (hA : 0 ≤ A)
    (hp : m + u * A ∈ U) (hm : m - u * A ∈ U) :
    ENNReal.ofReal (4 * A) ≤ Erdos1041.length (frontier U) := by
  let e := axisIsometry m u hu
  have hpm : (-(A : ℂ)) ∈ e ⁻¹' U := by change m + u * (-(A : ℂ)) ∈ U; simpa [sub_eq_add_neg] using hm
  have hpp : (A : ℂ) ∈ e ⁻¹' U := hp
  have h := twice_horizontal_span (ho.preimage e.continuous) (e.isometry.antilipschitz.isBounded_preimage hb)
    ((e.toHomeomorph.isPreconnected_preimage).mpr hc) hpm hpp (by simp; linarith)
  rw [length_frontier_preimage] at h
  convert h using 2
  simp
  ring

/-- An outward unit-speed ray from an interior point meets the frontier at positive time. -/
private theorem ray_frontier {U : Set ℂ} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {v d : ℂ} (hv : v ∈ U) (hd : ‖d‖ = 1) :
    ∃ t : ℝ, 0 < t ∧ v + d * (t : ℂ) ∈ frontier U := by
  let f (t : ℝ) := axisIsometry v d hd (t : ℂ)
  have hf : Isometry f := (axisIsometry v d hd).isometry.comp Complex.isometry_ofReal
  let K := f ⁻¹' closure U
  have hK : IsCompact K := (Metric.isCompact_iff_isClosed_bounded).mpr
    ⟨isClosed_closure.preimage hf.continuous, hf.antilipschitz.isBounded_preimage hb.closure⟩
  have h0 : f 0 ∈ U := by change v + d * ((0 : ℝ) : ℂ) ∈ U; simpa using hv
  have hstep {t : ℝ} (ht : f t ∈ U) : ∃ s, t < s ∧ s ∈ K := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (ho.preimage hf.continuous) t ht
    refine ⟨t + r/2, by linarith, subset_closure (hball ?_)⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  obtain ⟨t, ht, hmax⟩ := hK.exists_isMaxOn ⟨0, subset_closure h0⟩ continuous_id.continuousOn
  obtain ⟨s, hs, hsK⟩ := hstep h0
  refine ⟨t, lt_of_lt_of_le hs (hmax hsK), ?_⟩
  rw [frontier, ho.interior_eq]
  refine ⟨ht, fun h => ?_⟩
  obtain ⟨s, hs, hsK⟩ := hstep (t := t) h
  exact (not_lt_of_ge (hmax hsK)) hs

private def quadrant (s t : ℝ) : Set ℂ := {z | 0 < s * z.re ∧ 0 < t * z.im}

private lemma quadrant_open (s t : ℝ) : IsOpen (quadrant s t) :=
  (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)).inter
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))

private lemma cross_quadrant_bound {U : Set ℂ} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {A B L s t : ℝ} (ha : 0 < A) (hb' : 0 < B) (hl : 0 < L)
    (hlen : A^2 + B^2 = L^2) (hs : s^2 = 1) (ht : t^2 = 1)
    (hx : ∀ x ∈ Icc 0 A, ((s*x : ℝ) : ℂ) ∈ U)
    (hy : ∀ y ∈ Icc 0 B, ((t*y : ℝ) : ℂ) * Complex.I ∈ U) :
    ENNReal.ofReal L ≤ Erdos1041.length (frontier U ∩ quadrant s t) := by
  let k : ℂ := ⟨s*A/L, t*B/L⟩
  let d : ℂ := ⟨s*B/L, t*A/L⟩
  have unit (X Y : ℝ) (hXY : X^2 + Y^2 = L^2) :
      ‖(⟨s*X/L, t*Y/L⟩ : ℂ)‖ = 1 := by
    have hn := Complex.sq_norm (⟨s*X/L, t*Y/L⟩ : ℂ)
    rw [Complex.normSq_apply] at hn
    have hg : (s*X/L)*(s*X/L) + (t*Y/L)*(t*Y/L) = 1 := by
      field_simp
      linear_combination X^2 * hs + Y^2 * ht + hXY
    change ‖(⟨s*X/L,t*Y/L⟩ : ℂ)‖ ^ 2 = _ at hn
    rw [show (⟨s*X/L,t*Y/L⟩ : ℂ).re = s*X/L by rfl,
      show (⟨s*X/L,t*Y/L⟩ : ℂ).im = t*Y/L by rfl, hg] at hn
    nlinarith [norm_nonneg (⟨s*X/L,t*Y/L⟩ : ℂ)]
  have hk : ‖k‖ = 1 := unit A B hlen
  have hd : ‖d‖ = 1 := unit B A (by linarith)
  let F (z : ℂ) := (k*z).re
  have hf : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul fun z w => by
    simp only [F, Real.dist_eq, one_mul, NNReal.coe_one]
    calc
      _ ≤ ‖k*z - k*w‖ := Complex.abs_re_le_norm _
      _ = dist z w := by rw [← mul_sub, norm_mul, hk, one_mul, dist_eq_norm]
  let T := frontier U ∩ quadrant s t
  have him : Ioo (-B^2/L) (A^2/L) ⊆ F '' T := by
    intro r hr
    have hstart : ∃ v ∈ U, 0 ≤ s*v.re ∧ 0 ≤ t*v.im ∧ F v = r := by
      obtain hr0 | hr0 := le_total 0 r
      · let x := r*L/A
        have hx0 : 0 ≤ x := by dsimp [x]; positivity
        have hxA : x ≤ A := by apply (div_le_iff₀ ha).mpr; nlinarith [(lt_div_iff₀ hl).mp hr.2]
        refine ⟨((s*x : ℝ) : ℂ), hx x ⟨hx0,hxA⟩, ?_, by simp, ?_⟩
        · simp only [Complex.ofReal_re]; nlinarith [show s*(s*x) = x by linear_combination x*hs]
        · change (⟨s*A/L,t*B/L⟩ * ((s*x : ℝ) : ℂ) : ℂ).re = r
          simp [Complex.mul_re, x]
          field_simp
          linear_combination r*hs
      · let y := -r*L/B
        have hy0 : 0 ≤ y := div_nonneg (mul_nonneg (neg_nonneg.mpr hr0) hl.le) hb'.le
        have hyB : y ≤ B := by apply (div_le_iff₀ hb').mpr; nlinarith [(div_lt_iff₀ hl).mp hr.1]
        refine ⟨((t*y : ℝ) : ℂ)*Complex.I, hy y ⟨hy0,hyB⟩, by simp, ?_, ?_⟩
        · simp only [Complex.mul_I_im, Complex.ofReal_re]; nlinarith [show t*(t*y) = y by linear_combination y*ht]
        · change (⟨s*A/L,t*B/L⟩ * (((t*y : ℝ) : ℂ)*Complex.I) : ℂ).re = r
          simp [Complex.mul_re, y]
          field_simp
          linear_combination r*ht
    obtain ⟨v, hv, hx0, hy0, hvF⟩ := hstart
    obtain ⟨q, hq, hqF⟩ := ray_frontier ho hb hv hd
    refine ⟨v + d*(q : ℂ), ⟨hqF, ?_⟩, ?_⟩
    · change 0 < s*(v + d*(q : ℂ)).re ∧ 0 < t*(v + d*(q : ℂ)).im
      simp [d, Complex.mul_re, Complex.mul_im]
      have H (j X : ℝ) (hj : j^2 = 1) (hX : 0 < X) : 0 < j*(j*X/L*q) := by
        have he : j*(j*X/L*q) = X/L*q := by linear_combination (X/L*q)*hj
        rw [he]; positivity
      constructor <;> nlinarith [H s B hs hb', H t A ht ha]
    · change (k*(v + d*(q : ℂ))).re = r
      have hkd : (k*d).re = 0 := by
        change (s*A/L)*(s*B/L) - (t*B/L)*(t*A/L) = 0
        field_simp
        linear_combination A*B*(hs-ht)
      rw [mul_add, ← mul_assoc, Complex.add_re, Complex.mul_re (k*d), hkd]
      simpa [F, Complex.mul_re] using hvF
  calc
    _ = (Measure.hausdorffMeasure 1 : Measure ℝ) (Ioo (-B^2/L) (A^2/L)) := by
      simp only [hausdorffMeasure_real, Real.volume_Ioo]
      congr 1
      field_simp
      linarith
    _ ≤ _ := measure_mono him
    _ ≤ Erdos1041.length T := by simpa [Erdos1041.length] using hf.hausdorffMeasure_image_le (d := 1) (by norm_num) T

theorem cross_length {U : Set ℂ} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {A B L : ℝ} (hA : 0 < A) (hB : 0 < B) (hL : 0 < L) (hlen : A^2 + B^2 = L^2)
    (hx : ∀ x : ℝ, |x| ≤ A → (x : ℂ) ∈ U)
    (hy : ∀ y : ℝ, |y| ≤ B → (y : ℂ) * Complex.I ∈ U) :
    ENNReal.ofReal (4*L) ≤ Erdos1041.length (frontier U) := by
  let T (s t : ℝ) := frontier U ∩ quadrant s t
  have hT (s t : ℝ) (hs : |s| = 1) (ht : |t| = 1) :
      ENNReal.ofReal L ≤ Erdos1041.length (T s t) := by
    apply cross_quadrant_bound ho hb hA hB hL hlen
    · rw [← sq_abs, hs]; norm_num
    · rw [← sq_abs, ht]; norm_num
    · intro x h; apply hx; simpa [abs_mul, hs, abs_of_nonneg h.1] using h.2
    · intro y h; apply hy; simpa [abs_mul, ht, abs_of_nonneg h.1] using h.2
  have hm (s t : ℝ) : MeasurableSet (T s t) :=
    isClosed_frontier.measurableSet.inter (quadrant_open s t).measurableSet
  have dis (s t v w : ℝ) (h : s = -v ∨ t = -w) : Disjoint (T s t) (T v w) := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    obtain ⟨h1,h2⟩ := hz.2
    obtain ⟨h3,h4⟩ := hw.2
    rcases h with rfl | rfl <;> simp_all <;> linarith
  have hp := add_le_add (add_le_add (hT 1 1 (by norm_num) (by norm_num))
    (hT 1 (-1) (by norm_num) (by norm_num))) (add_le_add (hT (-1) 1 (by norm_num) (by norm_num))
    (hT (-1) (-1) (by norm_num) (by norm_num)))
  unfold Erdos1041.length at hp ⊢
  rw [← measure_union (dis 1 1 1 (-1) (Or.inr (by norm_num))) (hm _ _),
    ← measure_union (dis (-1) 1 (-1) (-1) (Or.inr (by norm_num))) (hm _ _)] at hp
  have hdis : Disjoint (T 1 1 ∪ T 1 (-1)) (T (-1) 1 ∪ T (-1) (-1)) := by
    simp only [Set.disjoint_union_left, Set.disjoint_union_right]
    exact ⟨⟨dis _ _ _ _ (Or.inl (by norm_num)), dis _ _ _ _ (Or.inl (by norm_num))⟩,
      ⟨dis _ _ _ _ (Or.inl (by norm_num)), dis _ _ _ _ (Or.inl (by norm_num))⟩⟩
  rw [← measure_union hdis ((hm _ _).union (hm _ _))] at hp
  have he : ENNReal.ofReal (4*L) = (ENNReal.ofReal L + ENNReal.ofReal L) +
      (ENNReal.ofReal L + ENNReal.ofReal L) := by
    rw [← ENNReal.ofReal_add hL.le hL.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [he]
  exact hp.trans (measure_mono (union_subset (union_subset inter_subset_left inter_subset_left)
    (union_subset inter_subset_left inter_subset_left)))

/-- The four arms need not have the same horizontal or vertical half-length. -/
theorem asymmetric_cross_length {U : Set ℂ} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {l r b t : ℝ} (hl : 0 < l) (hr : 0 < r) (hb' : 0 < b) (ht : 0 < t)
    (hx : ∀ x ∈ Icc (-l) r, (x:ℂ) ∈ U)
    (hy : ∀ y ∈ Icc (-b) t, (y:ℂ)*Complex.I ∈ U) :
    ENNReal.ofReal ((Real.sqrt (r^2+t^2)+Real.sqrt (r^2+b^2))+
      (Real.sqrt (l^2+t^2)+Real.sqrt (l^2+b^2))) ≤ Erdos1041.length (frontier U) := by
  let T (s t : ℝ) := frontier U ∩ quadrant s t
  have bound (A B s k : ℝ) (hA : 0 < A) (hB : 0 < B) (hs : s^2 = 1) (hk : k^2 = 1)
      (ha : ∀ x ∈ Icc 0 A, s*x ∈ Icc (-l) r)
      (hb₁ : ∀ y ∈ Icc 0 B, k*y ∈ Icc (-b) t) :
      ENNReal.ofReal (Real.sqrt (A^2+B^2)) ≤ Erdos1041.length (T s k) :=
    cross_quadrant_bound ho hb hA hB (Real.sqrt_pos.mpr (by positivity))
      (Real.sq_sqrt (by positivity)).symm hs hk (fun x h => hx _ (ha x h)) (fun y h => hy _ (hb₁ y h))
  have right (x : ℝ) (h : x ∈ Icc 0 r) : 1*x ∈ Icc (-l) r := by
    obtain ⟨a,b⟩ := h; constructor <;> linarith
  have left (x : ℝ) (h : x ∈ Icc 0 l) : (-1)*x ∈ Icc (-l) r := by
    obtain ⟨a,b⟩ := h; constructor <;> linarith
  have up (y : ℝ) (h : y ∈ Icc 0 t) : 1*y ∈ Icc (-b) t := by
    obtain ⟨a,b⟩ := h; constructor <;> linarith
  have down (y : ℝ) (h : y ∈ Icc 0 b) : (-1)*y ∈ Icc (-b) t := by
    obtain ⟨a,b⟩ := h; constructor <;> linarith
  have hm (s t : ℝ) : MeasurableSet (T s t) :=
    isClosed_frontier.measurableSet.inter (quadrant_open s t).measurableSet
  have dis (s t v w : ℝ) (h : s = -v ∨ t = -w) : Disjoint (T s t) (T v w) := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    obtain ⟨h1,h2⟩ := hz.2
    obtain ⟨h3,h4⟩ := hw.2
    rcases h with rfl | rfl <;> simp_all <;> linarith
  have hp := add_le_add (add_le_add (bound r t 1 1 hr ht (by norm_num) (by norm_num) right up)
    (bound r b 1 (-1) hr hb' (by norm_num) (by norm_num) right down))
    (add_le_add (bound l t (-1) 1 hl ht (by norm_num) (by norm_num) left up)
      (bound l b (-1) (-1) hl hb' (by norm_num) (by norm_num) left down))
  unfold Erdos1041.length at hp ⊢
  rw [← measure_union (dis 1 1 1 (-1) (Or.inr (by norm_num))) (hm _ _),
    ← measure_union (dis (-1) 1 (-1) (-1) (Or.inr (by norm_num))) (hm _ _)] at hp
  have hdis : Disjoint (T 1 1 ∪ T 1 (-1)) (T (-1) 1 ∪ T (-1) (-1)) := by
    simp only [Set.disjoint_union_left, Set.disjoint_union_right]
    exact ⟨⟨dis _ _ _ _ (Or.inl (by norm_num)), dis _ _ _ _ (Or.inl (by norm_num))⟩,
      ⟨dis _ _ _ _ (Or.inl (by norm_num)), dis _ _ _ _ (Or.inl (by norm_num))⟩⟩
  rw [← measure_union hdis ((hm _ _).union (hm _ _))] at hp
  rw [ENNReal.ofReal_add (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact hp.trans (measure_mono (union_subset (union_subset inter_subset_left inter_subset_left)
    (union_subset inter_subset_left inter_subset_left)))

theorem paired_component_length {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hab : b ∈ connectedComponentIn (rootSublevel a b c) a) :
    ENNReal.ofReal (4 * Real.sqrt (2 / 3)) ≤
      Erdos1041.length (frontier (connectedComponentIn (rootSublevel a b c) a)) := by
  obtain ⟨m,u,h,hu,ea,eb,hp,hm,_⟩ := component_vertices ha hb hc hab
  let U := connectedComponentIn (rootSublevel a b c) a
  have ho : IsOpen U := (rootSublevel_open a b c).connectedComponentIn
  have hbU : Bornology.IsBounded U := (rootSublevel_bounded ha hb hc).subset (connectedComponentIn_subset _ _)
  by_cases hs : h^2 < 1/3
  · let e := axisIsometry m u hu
    let A := Real.sqrt (1/3 + h^2)
    let B := Real.sqrt (1/3 - h^2)
    let L := Real.sqrt (2/3)
    have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
    have hB : 0 < B := Real.sqrt_pos.mpr (by linarith)
    have hL : 0 < L := Real.sqrt_pos.mpr (by norm_num)
    have hA2 : A^2 = 1/3 + h^2 := Real.sq_sqrt (by positivity)
    have hB2 : B^2 = 1/3 - h^2 := Real.sq_sqrt (by linarith)
    have hlen : A^2+B^2 = L^2 := by rw [hA2, hB2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3)]; ring
    have hroot : a ∈ connectedComponentIn (rootSublevel a b c) m := by
      have hz : ‖(-(h : ℂ)) ^ 2 - (h : ℂ) ^ 2‖ ≤ 1 / 3 := by norm_num
      have hp' := affine_path_mem ha hb hc hu ea eb hs.le hz
      rwa [mul_neg, ← sub_eq_add_neg, ← ea] at hp'
    have mem {w : ℂ} (hw : ‖w^2 - (h:ℂ)^2‖ ≤ 1/3) : w ∈ e ⁻¹' U := by
      change m+u*w ∈ connectedComponentIn (rootSublevel a b c) a
      rw [← connectedComponentIn_eq hroot]
      exact affine_path_mem ha hb hc hu ea eb hs.le hw
    have hcross := cross_length (ho.preimage e.continuous) (e.isometry.antilipschitz.isBounded_preimage hbU)
      hA hB hL hlen (fun x hx => mem (by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_le]
        have hh := sq_le_sq₀ (abs_nonneg x) hA.le |>.mpr hx
        rw [sq_abs] at hh
        constructor <;> nlinarith [sq_nonneg x])) (fun y hy => mem (by
        rw [mul_pow, Complex.I_sq, mul_neg_one, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
          ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        have hh := sq_le_sq₀ (abs_nonneg y) hB.le |>.mpr hy
        rw [sq_abs] at hh
        constructor <;> nlinarith [sq_nonneg y,sq_nonneg h]))
    rwa [length_frontier_preimage] at hcross
  · have hA : Real.sqrt (2 / 3) ≤ Real.sqrt (1 / 3 + h ^ 2) := Real.sqrt_le_sqrt (by linarith)
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hA (by norm_num : 0 ≤ (4 : ℝ)))).trans
      (long_axis_bound ho isPreconnected_connectedComponentIn hbU hu (Real.sqrt_nonneg _) hp hm)


private theorem paired_roots_bound {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hab : b ∈ connectedComponentIn (rootSublevel a b c) a) :
    ENNReal.ofReal (4 * Real.sqrt (2 / 3)) ≤ maxBoundaryLength (cubic a b c) :=
  (paired_component_length ha hb hc hab).trans (frontier_length_le_max a b c)

/-- Length integral after using a real parameter on each half of the model petal. -/
noncomputable def modelIntegral : ℝ := 2 * (2 : ℝ) ^ (1 / 3 : ℝ) *
  ∫ x in (0 : ℝ)..1, (1+x^2) * (1+x^6) ^ (-(2 / 3) : ℝ)

private theorem speed_majorant {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (1+x^2) * (1+x^6) ^ (-(2 / 3) : ℝ) ≤ (1+x^2)*(1-x^6/4) := by
  let y := x^6
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hy1 : y ≤ 1 := by simpa [y] using pow_le_pow_left₀ hx.1 hx.2 6
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (1+y) ^ (-(2/3) : ℝ) ≤ 1-y/4
  calc
    _ ≤ (1+y) ^ (-(1/2) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = (Real.sqrt (1+y))⁻¹ := by rw [Real.rpow_neg (by linarith), Real.sqrt_eq_rpow]
    _ ≤ _ := by
      have hroot := Real.sqrt_pos.mpr (show 0 < 1+y by linarith)
      have hsq := Real.sq_sqrt (show 0 ≤ 1+y by linarith)
      have H : 1 ≤ (1+y)*(1-y/4)^2 := by
        nlinarith [mul_nonneg hy (show 0 ≤ 8-7*y+y^2 by nlinarith [sq_nonneg y])]
      have hpos : 0 ≤ 1-y/4 := by linarith
      rw [← hsq, ← mul_pow] at H
      rw [inv_le_comm₀ hroot (by linarith : 0 < 1-y/4)]
      apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-y/4)).mpr
      nlinarith [mul_nonneg hroot.le hpos]

theorem modelIntegral_bound : modelIntegral < 13/4 := by
  let f (x : ℝ) := (1+x^2) * (1+x^6) ^ (-(2 / 3) : ℝ)
  let g (x : ℝ) := (1+x^2)*(1-x^6/4)
  have hf : Continuous f := by
    apply Continuous.mul (by fun_prop)
    apply Continuous.rpow_const (by fun_prop)
    intro x
    left
    positivity
  have hg : Continuous g := by dsimp [g]; fun_prop
  have H := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (hf.intervalIntegrable (μ := volume) 0 1) (hg.intervalIntegrable (μ := volume) 0 1) (fun x hx => speed_majorant hx)
  have hG : (∫ x in (0 : ℝ)..1, g x) = 80/63 := by
    let P (x : ℝ) := x + x^3/3 - x^7/28 - x^9/36
    have hP (x : ℝ) : HasDerivAt P (g x) x := by
      dsimp [P, g]
      convert! (((hasDerivAt_id x).add (((hasDerivAt_pow 3 x).div_const 3))).sub
        ((hasDerivAt_pow 7 x).div_const 28)).sub ((hasDerivAt_pow 9 x).div_const 36) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hP x) (hg.intervalIntegrable _ _)]
    norm_num [P]
  have hr : (2 : ℝ) ^ (1 / 3 : ℝ) < 63/50 := by
    have h := Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (1/3) 3
    norm_num at h
    by_contra! hn
    have hh := pow_le_pow_left₀ (by norm_num : 0 ≤ (63/50 : ℝ)) hn 3
    linarith
  rw [hG] at H
  change 2 * (2 : ℝ) ^ (1/3 : ℝ) * (∫ x in (0 : ℝ)..1, f x) < _
  calc
    _ ≤ 2 * (2 : ℝ) ^ (1/3 : ℝ) * (80/63) := mul_le_mul_of_nonneg_left H (by positivity)
    _ < _ := by linarith

/-- The cubic statement in the official definitions, reduced to the boundary
 estimates, the model upper bound, and the separate-roots case. -/
theorem fixed_degree_three_of_estimates
    (model_bound : maxBoundaryLength modelCubic ≤ ENNReal.ofReal (13 / 4)) :
    IsLeast {L : ℝ≥0∞ | ∃ f : ℂ[X], IsAdmissible f ∧ f.natDegree = 3 ∧ maxBoundaryLength f = L}
      (maxBoundaryLength (X ^ 3 - 1)) := by
  refine ⟨⟨modelCubic, model_admissible.1, model_admissible.2, rfl⟩, ?_⟩
  rintro L ⟨p, hp, hd, rfl⟩
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := admissible_cubic_roots hp hd
  have hmodel : maxBoundaryLength modelCubic ≤ ENNReal.ofReal (4 * Real.sqrt (2 / 3)) :=
    model_bound.trans (ENNReal.ofReal_le_ofReal rational_comparisons.2.2.2.le)
  change maxBoundaryLength modelCubic ≤ _
  by_cases hab : b ∈ connectedComponentIn (rootSublevel a b c) a
  · exact hmodel.trans (paired_roots_bound ha hb hc hab)
  by_cases hbc : c ∈ connectedComponentIn (rootSublevel a b c) b
  · rw [show cubic a b c = cubic b c a by unfold cubic; ring]
    exact hmodel.trans (paired_roots_bound hb hc ha (by rwa [rootSublevel_rotate]))
  by_cases hca : a ∈ connectedComponentIn (rootSublevel a b c) c
  · rw [show cubic a b c = cubic c a b by unfold cubic; ring]
    exact hmodel.trans (paired_roots_bound hc ha hb (by
      rwa [rootSublevel_rotate b c a, rootSublevel_rotate a b c]))
  obtain ⟨u, hu, heq⟩ := rigid_of_critical_values ha hb hc (critical_values_of_separate_roots a b c hab hbc hca)
  rw [heq, rotated_model_length hu]


/- Upper bound for the model petal. -/

open MeasureTheory.Measure

private noncomputable def branch (w : ℂ) := w ^ ((3 : ℂ)⁻¹)
private lemma branch_cube (w : ℂ) : branch w ^ 3 = w :=
  Complex.cpow_nat_inv_pow w (n := 3) (by decide)
private lemma branch_cont {w : ℂ} (h : 0 ≤ w.re) : ContinuousAt branch w :=
  Complex.continuousAt_cpow_const_of_re_pos (Or.inl h) (by norm_num)
private def petalSet := {z : ℂ | ‖z^3-1‖ < 1}

private lemma disk_re {w : ℂ} (h : ‖w-1‖ ≤ 1) : 0 ≤ w.re := by
  have := Complex.abs_re_le_norm (w-1)
  simp only [Complex.sub_re, Complex.one_re] at this
  linarith [(abs_le.mp (this.trans h)).1]

/-- The quotient by the principal cube root is a continuous cube root of unity on each
component. The resulting product identity extends to the frontier, including zero. -/
private theorem petal_frontier {p : ℂ} (hp : p ∈ petalSet) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ frontier (connectedComponentIn petalSet p),
      ‖z^3-1‖ = 1 ∧ z = u * branch (z^3) := by
  let U := connectedComponentIn petalSet p
  have sub : U ⊆ petalSet := connectedComponentIn_subset _ _
  have pc : IsPreconnected U := isPreconnected_connectedComponentIn
  have pU : p ∈ U := mem_connectedComponentIn hp
  have op : IsOpen petalSet := isOpen_lt (by fun_prop) continuous_const
  have cont : Continuous (fun z : ℂ => ‖z^3-1‖) := by fun_prop
  have cl : closure U ⊆ {z : ℂ | ‖z^3-1‖ ≤ 1} :=
    closure_minimal (fun z hz => (show ‖z^3-1‖ < 1 from sub hz).le) (isClosed_le cont continuous_const)
  let F (z : ℂ) := z / branch (z^3)
  have nz {z : ℂ} (hz : z ∈ U) : branch (z^3) ≠ 0 := by
    intro h
    have eq := branch_cube (z^3)
    rw [h] at eq
    have hz0 : z = 0 := by simpa using eq.symm
    have := sub hz
    simp [hz0,petalSet] at this
  have cf : ContinuousOn F U := fun z hz => (continuousAt_id.div
    ((branch_cont (disk_re (show ‖z^3-1‖ < 1 from sub hz).le)).comp (f := fun w : ℂ => w^3) (by fun_prop : ContinuousAt (fun w : ℂ => w^3) z))
    (nz hz)).continuousWithinAt
  have cub {z : ℂ} (hz : z ∈ U) : F z ^ 3 = 1 := by
    dsimp only [F]
    rw [div_pow, branch_cube, div_self]
    rw [← branch_cube (z^3)]
    exact pow_ne_zero 3 (nz hz)
  have finite : (F '' U).Finite := by
    apply ((X^3-1 : ℂ[X]).roots.toFinset.finite_toSet).subset
    rintro _ ⟨z,hz,rfl⟩
    simp [Polynomial.IsRoot, cub hz, show (X^3-1 : ℂ[X]) ≠ 0 by intro h; have H := congrArg (Polynomial.eval 0) h; simp at H]
  have single := (pc.image F cf).isDiscrete_iff_subsingleton.mp finite.isDiscrete
  have unit := congrArg norm (cub pU)
  rw [norm_pow, norm_one] at unit
  refine ⟨F p, ?_, ?_⟩
  · exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp (by simpa using unit)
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
  · have hc : ContinuousAt (fun w : ℂ => w - F p * branch (w^3)) z :=
      continuousAt_id.sub (continuousAt_const.mul ((branch_cont (disk_re hle)).comp (f := fun w : ℂ => w^3) (by fun_prop)))
    apply sub_eq_zero.mp
    apply hc.continuousWithinAt.eq_const_of_mem_closure hcl
    intro w hw
    exact sub_eq_zero.mpr ((div_eq_iff (nz hw)).mp
      (single (mem_image_of_mem _ hw) (mem_image_of_mem _ pU)))

-- In the cubed plane, the far charts run from 2 to 1 ± I. Reflection about 1
-- gives the near charts starting at 0. Taking both signs covers the whole circle.
private def den (s x : ℝ) : ℂ := ⟨1,s*x^3⟩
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
  let x := t ^ (1/3 : ℝ)
  have hx : x^3 = t := by simp [x,← Real.rpow_mul_natCast ht]
  have hx1 : x ≤ 1 := by
    apply Real.rpow_le_one ht h1 (by norm_num)
  have H (s : ℝ) (hs : s*|w.im| = -w.im) : w = far s x := by
    apply (eq_div_iff (den_ne s x)).mpr
    have he : s*x^3 = -w.im/w.re := by rw [hx]; dsimp [t]; rw [mul_div_assoc',hs]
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
private noncomputable def rate (x : ℝ) := (2:ℝ)^(1/3:ℝ) * (1+x^6)^(-(2/3):ℝ)
private def weight (b : Bool) (x : ℝ) : ℝ := if b then 1 else x^2
private lemma rate_cube (x : ℝ) : rate x ^ 3 = 2/(1+x^6)^2 := by
  have hp : 0 ≤ 1+x^6 := by positivity
  rw [rate,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast hp]
  norm_num [Real.rpow_neg hp,div_eq_mul_inv]

private lemma chart_data (b : Bool) {s : ℝ} (hs : |s| = 1) (x : ℝ) :
    DifferentiableAt ℝ (chart b s) x ∧
    ‖deriv (chart b s) x‖ = 6*x^2/(1+x^6) ∧
    ‖chart b s x‖^2 = (if b then 4*x^6 else 4)/(1+x^6) ∧
    (chart b s x).re = (if b then 2*x^6 else 2)/(1+x^6) := by
  have hs2 : s^2 = 1 := by rw [← sq_abs,hs]; norm_num
  have hn : Complex.normSq (den s x) = 1+x^6 := by
    simp only [den,Complex.normSq_apply]
    linear_combination x^6 * hs2
  have hn' : ‖den s x‖^2 = 1+x^6 := (Complex.sq_norm _).trans hn
  have hd (y : ℝ) : den s y = 1 + ((s*y^3 : ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp only [den,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
      Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,zero_add,neg_zero,add_zero]
  have hden : HasDerivAt (den s) (((s*(3*x^2) : ℝ):ℂ)*Complex.I) x := by
    rw [funext hd]
    simpa using (((((hasDerivAt_pow 3 x).const_mul s).ofReal_comp).mul_const Complex.I).const_add 1)
  have hf := (hasDerivAt_const x (2:ℂ)).div hden (den_ne s x)
  have hfn : ‖deriv (far s) x‖ = 6*x^2/(1+x^6) := by
    rw [show deriv (far s) x = _ from hf.deriv]
    simp [norm_pow,hn',hs,Real.norm_eq_abs,sq_abs]
    ring
  have hf2 : ‖far s x‖^2 = 4/(1+x^6) := by
    rw [far,norm_div,div_pow,hn']; norm_num
  have hfr : (far s x).re = 2/(1+x^6) := by rw [far,Complex.div_re,hn]; norm_num [den]
  cases b
  · exact ⟨hf.differentiableAt,hfn,hf2,hfr⟩
  · have hdif : HasDerivAt (nearArc s) (-deriv (far s) x) x :=
      hf.differentiableAt.hasDerivAt.const_sub 2
    have eq : nearArc s x = (((s*x^3:ℝ):ℂ)*Complex.I) * far s x := by
      unfold nearArc far
      field_simp [den_ne]
      rw [hd]
      ring
    refine ⟨hdif.differentiableAt,?_,?_,?_⟩
    · change ‖deriv (nearArc s) x‖ = _
      rw [hdif.deriv,norm_neg,hfn]
    · change ‖nearArc s x‖^2 = 4*x^6/(1+x^6)
      rw [eq,norm_mul,mul_pow,hf2,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
        Real.norm_eq_abs,sq_abs,mul_pow,hs2]
      ring
    · change (2-far s x).re = 2*x^6/(1+x^6)
      simp [hfr]
      field_simp
      ring

private lemma chart_arc (b : Bool) {s : ℝ} (hs : |s| = 1) :
    ContinuousOn (branch ∘ chart b s) (Icc 0 1) ∧
    ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ (branch ∘ chart b s) x ∧
      ‖deriv (branch ∘ chart b s) x‖ = weight b x * rate x := by
  constructor
  · intro x hx
    obtain ⟨hd,_,_,hr⟩ := chart_data b hs x
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.comp _ hd.continuousAt
    apply branch_cont
    rw [hr]; split <;> positivity
  intro x hx
  obtain ⟨hd,hdn,hn,hr⟩ := chart_data b hs x
  have xpos := hx.1
  have hrp : 0 < (chart b s x).re := by rw [hr]; split <;> positivity
  have hroot : DifferentiableAt ℝ branch (chart b s x) :=
    (Complex.hasStrictDerivAt_cpow_const (c := (3:ℂ)⁻¹) (Or.inl hrp)).hasDerivAt.differentiableAt.restrictScalars ℝ
  have diff := hroot.comp x hd
  refine ⟨diff,?_⟩
  -- Differentiate the cube identity on the open interval, where the cube is nonzero.
  let f := branch ∘ chart b s
  have hc : (fun y => f y ^ 3) = chart b s := funext fun y => branch_cube _
  have he := (diff.hasDerivAt.fun_pow 3).deriv
  change deriv (fun y => f y^3) x = 3 * f x ^ (3-1) * deriv f x at he
  rw [hc] at he
  have he' := congrArg norm he
  simp only [norm_mul,norm_pow] at he'
  norm_num at he'
  have hc' := congrArg norm (branch_cube (chart b s x))
  rw [norm_pow] at hc'
  change ‖f x‖^3 = _ at hc'
  have e : (6*x^2/(1+x^6))^3 = 27 * (‖chart b s x‖^2) * ‖deriv f x‖^3 := by
    rw [← hdn,he',← hc']; ring
  change ‖deriv f x‖ = _
  apply (pow_left_inj₀ (norm_nonneg _) (by dsimp [rate,weight]; split <;> positivity) (by decide : 3 ≠ 0)).mp
  rw [mul_pow,rate_cube]
  have hnpos : 0 < ‖chart b s x‖ := norm_pos_iff.mpr (by intro h; simp [h] at hrp)
  rw [show ‖deriv f x‖^3 = (6*x^2/(1+x^6))^3 / (27*‖chart b s x‖^2) by
    apply (eq_div_iff (by positivity)).mpr
    linarith only [e],hn]
  cases b <;> simp only [weight,Bool.false_eq_true, if_false,if_true] <;> field_simp <;> ring

/-- The primitive of a speed bound controls all chord distances. Choosing a preimage
for each value of the primitive factors the curve through a 1-Lipschitz map. -/
theorem length_of_speed {f : ℝ → ℂ} {B : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 1)) (hd : DifferentiableOn ℝ f (Ioo 0 1))
    (hB : Continuous B) (hp : ∀ t, 0 ≤ B t)
    (hb : ∀ t ∈ Ioo 0 1, ‖deriv f t‖ ≤ B t) :
    Erdos1041.length (f '' Icc 0 1) ≤ ENNReal.ofReal (∫ t in (0:ℝ)..1, B t) := by
  let P (x : ℝ) := ∫ t in (0:ℝ)..x, B t
  let S := Icc (0:ℝ) 1
  have inc {x y : ℝ} (h : x ≤ y) : P x ≤ P y := by
    have e := intervalIntegral.integral_add_adjacent_intervals (hB.intervalIntegrable (μ := volume) 0 x)
      (hB.intervalIntegrable x y)
    linarith [intervalIntegral.integral_nonneg_of_forall (μ := volume) h hp]
  have bound {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (h : x ≤ y) :
      dist (f y) (f x) ≤ dist (P y) (P x) := by
    rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (inc h))]
    have sub := Ioo_subset_Ioo hx.1 hy.2
    have H := norm_sub_le_integral_of_norm_deriv_le_of_le h (hc.mono (Icc_subset_Icc hx.1 hy.2))
      (hd.mono sub) (Filter.Eventually.of_forall fun t ht => hb t (sub ht)) (hB.intervalIntegrable x y)
    dsimp [P]
    linarith [intervalIntegral.integral_add_adjacent_intervals (hB.intervalIntegrable (μ := volume) 0 x)
      (hB.intervalIntegrable x y)]
  have allDist {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : dist (f x) (f y) ≤ dist (P x) (P y) := by
    rcases le_total y x with h|h
    · exact bound hy hx h
    · simpa only [dist_comm (f y), dist_comm (P y)] using bound hx hy h
  let G := f ∘ Function.invFunOn P S
  have lip : LipschitzOnWith 1 G (P '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa [G,Function.invFunOn_eq hx,Function.invFunOn_eq hy] using
      allDist (Function.invFunOn_mem hx) (Function.invFunOn_mem hy)
  have sub : f '' S ⊆ G '' (P '' S) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨P x,mem_image_of_mem _ hx,dist_le_zero.mp ?_⟩
    simpa [G, Function.invFunOn_apply_eq hx] using allDist (Function.invFunOn_apply_mem (f := P) hx) hx
  have hI : P '' S ⊆ Icc 0 (P 1) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨by simpa [P] using inc hx.1, inc hx.2⟩
  calc
    _ ≤ (hausdorffMeasure 1 : Measure ℂ) (G '' (P '' S)) := measure_mono sub
    _ ≤ (hausdorffMeasure 1 : Measure ℝ) (P '' S) := by
      simpa using lip.hausdorffMeasure_image_le (d := 1) (by norm_num)
    _ ≤ _ := measure_mono hI
    _ = _ := by simp [P]

/-- Each component frontier is covered by four compact arcs from a single rotated petal. -/
theorem model_boundary_le_integral :
    maxBoundaryLength modelCubic ≤ ENNReal.ofReal modelIntegral := by
  have sets : {w : ℂ | ‖modelCubic.eval w‖ < 1} = petalSet := by
    simp [modelCubic,petalSet]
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
    refine ⟨branch (z^3),?_,he.symm⟩
    have mem : branch (z^3) ∈ T s := by
      rcases h with h|h
      · exact Or.inl ⟨x,hx,congrArg branch h.symm⟩
      · exact Or.inr ⟨x,hx,congrArg branch h.symm⟩
    rcases hs with rfl|hs
    · exact Or.inl mem
    · exact Or.inr (hs ▸ mem)
  have cb (b : Bool) : Continuous (B b) := by
    have cr : Continuous rate := continuous_const.mul
      (Continuous.rpow_const (by fun_prop : Continuous (fun x : ℝ => 1+x^6))
        (fun x => Or.inl (by positivity)))
    change Continuous (fun x => weight b x * rate x)
    apply Continuous.mul _ cr
    cases b
    · exact continuous_id.pow 2
    · exact continuous_const
  have pos (b : Bool) (x : ℝ) : 0 ≤ B b x := by
    dsimp [B,rate,weight]; split <;> positivity
  have posL (b : Bool) : 0 ≤ L b := intervalIntegral.integral_nonneg_of_forall (by norm_num) (pos b)
  let μ := (hausdorffMeasure 1 : Measure ℂ)
  have arc (b : Bool) {s : ℝ} (hs : |s| = 1) : μ (A s b) ≤ ENNReal.ofReal (L b) := by
    obtain ⟨hc,h⟩ := chart_arc b hs
    exact length_of_speed hc (fun x hx => (h x hx).1.differentiableWithinAt) (cb b)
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

theorem model_boundary_bound : maxBoundaryLength modelCubic ≤ ENNReal.ofReal (13 / 4) :=
  model_boundary_le_integral.trans (ENNReal.ofReal_le_ofReal modelIntegral_bound.le)

/-- The fixed-degree-three minimum in the official Erdős 1044 formulation. -/
theorem fixed_degree_three :
    IsLeast {L : ℝ≥0∞ | ∃ f : ℂ[X], IsAdmissible f ∧ f.natDegree = 3 ∧ maxBoundaryLength f = L}
      (maxBoundaryLength (X ^ 3 - 1)) :=
  fixed_degree_three_of_estimates model_boundary_bound


end Cubic1044

/- # The separated-root case of the fixed-degree variant of Erdős 1044

Authors: GreatL

For an admissible polynomial of degree at least two, simple roots in distinct
components force the polynomial to be a rotation of the model. -/

open Polynomial Set

namespace Higher1044

/-- For every target point in the open unit disk, each original root component
supplies a distinct point of the fiber. Counting points with multiplicity then
shows that the shifted polynomial is separable. -/
theorem separable_fiber_of_separate_roots {p : ℂ[X]} (hd : 0 < p.natDegree)
    (hn : p.roots.Nodup)
    (hs : InjOn (connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1}) (p.rootSet ℂ))
    {w : ℂ} (hw : ‖w‖ < 1) : (p - C w).Separable := by
  classical
  let q := p - C w
  have hq : q.natDegree = p.natDegree := natDegree_sub_C
  have hq0 : q ≠ 0 := ne_zero_of_natDegree_gt (hq ▸ hd)
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  have lift (x : ↥p.roots.toFinset) :
      ∃ y ∈ connectedComponentIn S x.val, p.eval y = w := by
    have hr : x.val ∈ p.roots := Multiset.mem_toFinset.mp x.property
    exact Cubic1044.value_in_component p hd (by simp [(isRoot_of_mem_roots hr).eq_zero]) hw
  choose f hf he using lift
  let g : ↥p.roots.toFinset → ↥q.roots.toFinset := fun x =>
    ⟨f x, Multiset.mem_toFinset.mpr ((mem_roots hq0).mpr (by simp [IsRoot, q, he]))⟩
  have hinj : Function.Injective g := by
    intro x y h
    have e : f x = f y := congrArg Subtype.val h
    have mem (v : ↥p.roots.toFinset) : v.val ∈ p.rootSet ℂ := by
      exact mem_rootSet.mpr ⟨ne_zero_of_natDegree_gt hd, by
        simpa using (isRoot_of_mem_roots (Multiset.mem_toFinset.mp v.property)).eq_zero⟩
    apply Subtype.ext
    apply hs (mem x) (mem y)
    exact (connectedComponentIn_eq (hf x)).trans
      (e ▸ (connectedComponentIn_eq (hf y)).symm)
  have hcard := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_coe, Fintype.card_coe, Multiset.toFinset_card_of_nodup hn,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots, ← hq,
    (IsAlgClosed.splits q).natDegree_eq_card_roots] at hcard
  exact (nodup_roots_iff_of_splits hq0 (IsAlgClosed.splits q)).mp
    (Multiset.toFinset_card_eq_card_iff_nodup.mp
      (le_antisymm (Multiset.toFinset_card_le _) hcard))

/-- With one simple root per component, every critical value has modulus at
least one, in every positive degree. -/
theorem critical_values_of_separate_roots {p : ℂ[X]} (hd : 0 < p.natDegree)
    (hn : p.roots.Nodup)
    (hs : InjOn (connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1}) (p.rootSet ℂ))
    {z : ℂ} (hz : p.derivative.eval z = 0) : 1 ≤ ‖p.eval z‖ := by
  by_contra! hw
  have hsep := separable_fiber_of_separate_roots hd hn hs hw
  have h := hsep.aeval_derivative_ne_zero (x := z) (by simp)
  exact h (by simpa using hz)

/-- The sharp discriminant lower bound forced by separation.  The resultant
is taken at the actual degrees of the polynomial and its derivative. -/
theorem resultant_lower_bound_of_separate_roots {p : ℂ[X]} (hm : p.Monic)
    (hd : 0 < p.natDegree) (hn : p.roots.Nodup)
    (hs : InjOn (connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1}) (p.rootSet ℂ)) :
    (p.natDegree : ℝ) ^ p.natDegree ≤ ‖resultant p.derivative p‖ := by
  have hcrit (z : ℂ) (hz : z ∈ p.derivative.roots) : 1 ≤ ‖p.eval z‖ :=
    critical_values_of_separate_roots hd hn hs (isRoot_of_mem_roots hz).eq_zero
  have hprod (s : Multiset ℂ) (h : ∀ z ∈ s, 1 ≤ ‖p.eval z‖) :
      1 ≤ ‖(s.map p.eval).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact one_le_mul_of_one_le_of_one_le (h x (by simp))
        (ih (fun z hz => h z (Multiset.mem_cons_of_mem hz)))
  rw [resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _), norm_mul,
    leadingCoeff_derivative, hm.leadingCoeff, one_mul, norm_pow, Complex.norm_natCast]
  exact le_mul_of_one_le_right (by positivity) (hprod _ hcrit)

open Matrix
open scoped MatrixOrder ComplexConjugate ComplexOrder

/-- If positive numbers have product at least one and arithmetic mean at most
one, equality holds term by term. -/
private theorem all_one {n : ℕ} (v : Fin n → ℝ) (hpos : ∀ i, 0 < v i)
    (hsum : ∑ i, v i ≤ n) (hprod : 1 ≤ ∏ i, v i) (i : Fin n) : v i = 1 := by
  by_contra h
  have hlt := Finset.sum_lt_sum (s := Finset.univ)
    (fun j _ => Real.log_le_sub_one_of_pos (hpos j))
    ⟨i, Finset.mem_univ _, Real.log_lt_sub_one_of_pos (hpos i) h⟩
  rw [← Real.log_prod (fun j _ => (hpos j).ne'), Finset.sum_sub_distrib] at hlt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hlt
  linarith [Real.log_nonneg hprod]

/-- Rigidity in the determinant estimate, using the Gram matrix of the rows. -/
private theorem gram_scalar {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ)
    (htrace : (M * Mᴴ).trace.re ≤ (n : ℝ)^2)
    (hdet : (n : ℝ)^n ≤ ‖M.det‖^2) :
    M * Mᴴ = Matrix.diagonal (fun _ => (n : ℂ)) := by
  classical
  let A := M * Mᴴ
  have ha : A.PosSemidef := posSemidef_self_mul_conjTranspose _
  let v := ha.isHermitian.eigenvalues
  have hv (i) : 0 ≤ v i := ha.eigenvalues_nonneg i
  have hs : ∑ i, v i ≤ (n : ℝ)^2 := by
    convert htrace using 1
    change _ = A.trace.re
    rw [ha.isHermitian.trace_eq_sum_eigenvalues]
    simp [v]
  have hp : (n : ℝ)^n ≤ ∏ i, v i := by
    have h : ‖A.det‖ = ∏ i, v i := by
      rw [ha.isHermitian.det_eq_prod_eigenvalues, norm_prod]
      exact Finset.prod_congr rfl (fun i _ => by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv i), v])
    rw [← h]
    simpa [A, norm_mul, pow_two] using hdet
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnonzero : (∏ i, v i) ≠ 0 := ne_of_gt (lt_of_lt_of_le (pow_pos hn' n) hp)
  have hvpos (i) := lt_of_le_of_ne (hv i)
    (Ne.symm (Finset.prod_ne_zero_iff.mp hnonzero i (Finset.mem_univ _)))
  have he (i) : v i = n := by
    have h := all_one (fun j => v j / n) (fun j => div_pos (hvpos j) hn')
      (by rw [← Finset.sum_div, div_le_iff₀ hn']; simpa [pow_two] using hs)
      (by rw [Finset.prod_div_distrib]; simp only [Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]; exact (one_le_div (pow_pos hn' n)).mpr hp) i
    exact (div_eq_one_iff_eq hn'.ne').mp h
  change A = _
  rw [ha.isHermitian.spectral_theorem]
  have e : (RCLike.ofReal ∘ ha.isHermitian.eigenvalues : Fin n → ℂ) = fun _ => (n : ℂ) := by
    funext i
    change (v i : ℂ) = _
    simp [he i]
  rw [e]
  rw [diagonal_natCast, map_natCast]


private theorem regular_of_vandermonde {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hd : (n : ℝ)^n ≤ ‖(vandermonde a).det‖^2) :
    (∀ i, ‖a i‖ = 1) ∧ ∀ i j, a i ^ n = a j ^ n := by
  let M := vandermonde a
  have diag (i : Fin n) : ((M * Mᴴ) i i).re = ∑ k : Fin n, ‖a i ^ (k : ℕ)‖^2 := by
    simp only [M, Matrix.mul_apply, conjTranspose_apply, vandermonde_apply, Complex.star_def,
      Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.sq_norm]
  have entry (i k : Fin n) : ‖a i ^ (k : ℕ)‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i))
  have row (i : Fin n) : ((M * Mᴴ) i i).re ≤ n := by
    rw [diag]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => entry i k)
  have tr : (M * Mᴴ).trace.re ≤ (n : ℝ)^2 := by
    rw [Matrix.trace, Complex.re_sum]
    simpa [pow_two] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  have h := gram_scalar (by omega) M tr hd
  have unit (i : Fin n) : ‖a i‖ = 1 := by
    by_contra e
    have lt : ‖a i‖ < 1 := lt_of_le_of_ne (ha i) e
    let k : Fin n := ⟨1, by omega⟩
    have hk : ‖a i ^ (k : ℕ)‖^2 < 1 := by
      simpa [k] using (pow_lt_one₀ (norm_nonneg _) lt (by decide : 2 ≠ 0))
    have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => entry i j)
      ⟨k, Finset.mem_univ _, hk⟩
    rw [← diag, h, diagonal_apply_eq] at hh
    simp at hh
  refine ⟨unit, fun i j => ?_⟩
  by_cases e : i = j
  · rw [e]
  have off := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B i j) h
  have hs : (∑ k : Fin n, (a i * (starRingEnd ℂ) (a j)) ^ (k : ℕ)) = 0 := by
    simpa [M, mul_pow, Matrix.mul_apply, conjTranspose_apply, vandermonde_apply,
      Complex.star_def, Matrix.diagonal_apply, e] using off
  rw [Fin.sum_univ_eq_sum_range] at hs
  have hp := geom_sum_mul (a i * (starRingEnd ℂ) (a j)) n
  rw [hs, zero_mul] at hp
  have hu : (starRingEnd ℂ) (a j) * a j = 1 := by
    rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, unit]; norm_num
  calc
    a i ^ n = (a i ^ n * ((starRingEnd ℂ) (a j)) ^ n) * a j ^ n := by
      rw [mul_assoc, ← mul_pow, hu, one_pow, mul_one]
    _ = a j ^ n := by rw [← mul_pow, (sub_eq_zero.mp hp.symm), one_mul]

open Finset

private theorem resultant_vandermonde {n : ℕ} (a : Fin n → ℂ)
    (p : ℂ[X]) (hp : p = ∏ i, (X - C (a i))) :
    ‖resultant p.derivative p‖ = ‖(vandermonde a).det‖ ^ 2 := by
  classical
  have hm : p.Monic := hp ▸ monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hr : p.roots = univ.val.map a := by
    rw [hp, roots_prod _ _ (hp ▸ hm.ne_zero)]
    simp only [roots_X_sub_C, Multiset.bind_singleton]
  have hd (i : Fin n) : p.derivative.eval (a i) = ∏ j ∈ univ.erase i, (a i - a j) := by
    rw [hp, ← mul_prod_erase _ _ (Finset.mem_univ i), derivative_mul]
    simp [eval_prod]
  have hrow (i : Fin n) : ‖p.derivative.eval (a i)‖ =
      (∏ j ∈ Finset.Iio i, ‖a i - a j‖) * ∏ j ∈ Finset.Ioi i, ‖a j - a i‖ := by
    have e : univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by ext j; simp only [mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
    have dis : Disjoint (Finset.Iio i) (Finset.Ioi i) := Finset.disjoint_left.mpr (by simp; omega)
    rw [hd, norm_prod, e, prod_union dis]
    congr 1
    exact prod_congr rfl (fun j _ => norm_sub_rev _ _)
  have hswap : (∏ i, ∏ j ∈ Finset.Iio i, ‖a i - a j‖) =
      ∏ j, ∏ i ∈ Finset.Ioi j, ‖a i - a j‖ :=
    prod_comm' (fun i j => by simp)
  rw [resultant_comm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _), hm.leadingCoeff,
    one_pow, one_mul, hr, Multiset.map_map, prod_map_val, norm_prod, det_vandermonde, norm_prod]
  simp only [Function.comp_apply, hrow, prod_mul_distrib, norm_prod, hswap, pow_two]

open Erdos1044

/-- If all roots are simple and belong to distinct components of the open
unit lemniscate, an admissible polynomial is a rotation of the model. -/
theorem rigid_of_separate_roots {p : ℂ[X]} (hp : IsAdmissible p) (hd : 2 ≤ p.natDegree)
    (hn : p.roots.Nodup)
    (hs : InjOn (connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1}) (p.rootSet ℂ)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ p = X ^ p.natDegree - C (u ^ p.natDegree) := by
  classical
  obtain ⟨n, hn0, a, ha, he⟩ := hp
  have deg : p.natDegree = n := by
    rw [he, natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero (a i))]
    simp
  have hm : p.Monic := he ▸ monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hdet := resultant_lower_bound_of_separate_roots hm (by omega) hn hs
  rw [resultant_vandermonde a p he, deg] at hdet
  obtain ⟨unit, same⟩ := regular_of_vandermonde (by omega) a ha hdet
  let i : Fin n := ⟨0, hn0⟩
  let q : ℂ[X] := X ^ n - C (a i ^ n)
  have hq : q.Monic := monic_X_pow_sub_C _ hn0.ne'
  have hr : p.roots = Finset.univ.val.map a := by
    rw [he, roots_prod _ _ (he ▸ hm.ne_zero)]
    simp only [roots_X_sub_C, Multiset.bind_singleton]
  have hle : p.roots ≤ q.roots := by
    apply (Multiset.le_iff_subset hn).mpr
    intro z hz
    rw [hr, Multiset.mem_map] at hz
    obtain ⟨j, _, rfl⟩ := hz
    exact (mem_roots hq.ne_zero).mpr (by simp [IsRoot, q, same j i])
  refine ⟨a i, unit i, ?_⟩
  rw [deg]
  exact (eq_of_monic_of_dvd_of_natDegree_le hm hq
    ((IsAlgClosed.splits p).dvd_of_roots_le_roots hm.ne_zero hle)
    (by rw [deg]; exact (natDegree_X_pow_sub_C ..).le)).symm

private theorem componentLength_image (e : ℂ ≃ᵢ ℂ) {S : Set ℂ} {x : ℂ} (hx : x ∈ S) :
    Erdos1041.length (frontier (connectedComponentIn (e '' S) (e x))) =
      Erdos1041.length (frontier (connectedComponentIn S x)) := by
  have he := e.toHomeomorph.image_connectedComponentIn hx
  rw [IsometryEquiv.coe_toHomeomorph] at he
  have hfront := e.toHomeomorph.image_frontier (connectedComponentIn S x)
  rw [IsometryEquiv.coe_toHomeomorph] at hfront
  rw [← he, ← hfront]
  exact e.hausdorffMeasure_image 1 _

private theorem componentLengthSup_image (e : ℂ ≃ᵢ ℂ) (S : Set ℂ) :
    (⨆ y ∈ e '' S, Erdos1041.length (frontier (connectedComponentIn (e '' S) y))) =
      ⨆ x ∈ S, Erdos1041.length (frontier (connectedComponentIn S x)) := by
  apply le_antisymm
  · refine iSup₂_le ?_
    rintro y ⟨x, hx, rfl⟩
    rw [componentLength_image e hx]
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  · refine iSup₂_le fun x hx => ?_
    rw [← componentLength_image e hx]
    exact le_iSup_of_le (e x) (le_iSup_of_le (mem_image_of_mem e hx) le_rfl)

/-- Rotation preserves the maximum component boundary length of the model. -/
theorem rotated_model_length (n : ℕ) {u : ℂ} (hu : ‖u‖ = 1) :
    maxBoundaryLength (X ^ n - C (u ^ n)) = maxBoundaryLength (X ^ n - 1) := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  let e : ℂ ≃ᵢ ℂ :=
    { toEquiv := Equiv.mulLeft₀ u hu0
      isometry_toFun := Isometry.of_dist_eq (fun x y => by
        change dist (u * x) (u * y) = dist x y
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hu, one_mul]) }
  let S : Set ℂ := {z : ℂ | ‖(X ^ n - 1 : ℂ[X]).eval z‖ < 1}
  have hmem (z : ℂ) :
      ‖(X ^ n - C (u ^ n)).eval (e z)‖ < 1 ↔ z ∈ S := by
    change ‖(X ^ n - C (u ^ n)).eval (u * z)‖ < 1 ↔ ‖(X ^ n - 1 : ℂ[X]).eval z‖ < 1
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_one]
    rw [mul_pow, show u ^ n * z ^ n - u ^ n = u ^ n * (z ^ n - 1) by ring,
      norm_mul, norm_pow, hu]
    simp
  have hset : {z : ℂ | ‖(X ^ n - C (u ^ n)).eval z‖ < 1} = e '' S := by
    ext y
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [mem_ofPred_eq, hmem, e.injective.mem_set_image]
  unfold maxBoundaryLength
  simp_rw [hset]
  exact componentLengthSup_image e S

/-- The separated-root case of the fixed-degree boundary comparison, with equality. -/
theorem boundary_eq_of_separate_roots {p : ℂ[X]} (hp : IsAdmissible p) (hd : 2 ≤ p.natDegree)
    (hn : p.roots.Nodup)
    (hs : InjOn (connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1}) (p.rootSet ℂ)) :
    maxBoundaryLength p = maxBoundaryLength (X ^ p.natDegree - 1) := by
  obtain ⟨u, hu, he⟩ := rigid_of_separate_roots hp hd hn hs
  calc
    maxBoundaryLength p = maxBoundaryLength (X ^ p.natDegree - C (u ^ p.natDegree)) :=
      congrArg maxBoundaryLength he
    _ = _ := rotated_model_length _ hu

/-- In every degree at least two it suffices to treat the repeated-root and
shared-component cases. -/
theorem fixed_degree_lower_bound_iff (n : ℕ) (hd : 2 ≤ n) :
    (∀ p : ℂ[X], IsAdmissible p → p.natDegree = n →
      maxBoundaryLength (X ^ n - 1) ≤ maxBoundaryLength p) ↔
    (∀ p : ℂ[X], IsAdmissible p → p.natDegree = n →
      ¬ (p.roots.Nodup ∧ InjOn (connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1}) (p.rootSet ℂ)) →
      maxBoundaryLength (X ^ n - 1) ≤ maxBoundaryLength p) := by
  constructor
  · intro all p hp deg _
    exact all p hp deg
  · intro paired p hp deg
    by_cases h : p.roots.Nodup ∧ InjOn (connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1}) (p.rootSet ℂ)
    · simpa only [deg] using (boundary_eq_of_separate_roots hp (by omega) h.1 h.2).symm.le
    · exact paired p hp deg h


end Higher1044

/- The four charts of a model quartic petal, including the common endpoint at zero. -/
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

end Quartic1044

/- Uniform bounds for the model in every positive degree. Author: GreatL. -/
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

end ModelPetal1044

/- A refined rational upper bound on a quartic petal. Author: GreatL. -/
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

end Quartic1044

/- A diameter criterion and the connected case in arbitrary higher degree. Author: GreatL. -/
namespace ConnectedDegree1044
open Polynomial Set Erdos1044

/-- A monic polynomial's open unit sublevel set escapes every disk of radius less than one. -/
theorem escapes_disk {p : ℂ[X]} (hm : p.Monic) (hd : 0 < p.natDegree)
    (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ z : ℂ, ‖p.eval z‖ < 1 ∧ r < ‖c-z‖ := by
  let t := (1+r^p.natDegree)/2
  have hpow := pow_lt_one₀ hr hr' hd.ne'
  have hsmall : t < 1 := by dsimp [t]; linarith
  have hlarge : r^p.natDegree < t := by dsimp [t]; linarith
  have tpos : 0 ≤ t := by dsimp [t]; positivity
  obtain ⟨w,hw,hwc⟩ : ∃ w : ℂ, ‖w‖ < 1 ∧ t ≤ ‖p.eval c-w‖ := by
    by_cases h : 0 ≤ (p.eval c).re
    · refine ⟨-(t:ℂ), by simpa [abs_of_nonneg tpos] using hsmall, ?_⟩
      have H := (le_abs_self _).trans (Complex.abs_re_le_norm (p.eval c-(-(t:ℂ))))
      simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re] at H
      linarith
    · refine ⟨(t:ℂ), by simpa [abs_of_nonneg tpos] using hsmall, ?_⟩
      have H := (neg_le_abs _).trans (Complex.abs_re_le_norm (p.eval c-(t:ℂ)))
      simp only [Complex.sub_re,Complex.ofReal_re] at H
      linarith
  let q := p-C w
  have mon : q.Monic := hm.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))
  by_contra! H
  have hroot (z : ℂ) (hz : z ∈ q.roots) : ‖c-z‖ ≤ r := by
    have eq := (isRoot_of_mem_roots hz).eq_zero
    have eq' : p.eval z = w := by simpa [q,sub_eq_zero] using eq
    exact H z (eq' ▸ hw)
  have hb := Multiset.prod_map_le_prod_map₀ (s := q.roots) (fun z => ‖c-z‖) (fun _ => r)
    (fun _ _ => norm_nonneg _) hroot
  have prod : ‖q.eval c‖ = (q.roots.map (fun z => ‖c-z‖)).prod := by
    rw [(IsAlgClosed.splits q).eval_eq_prod_roots_of_monic mon]
    exact (map_multiset_prod (normHom.toMonoidHom : ℂ →* ℝ) _).trans (by simp [Multiset.map_map])
  have card : q.roots.card = p.natDegree :=
    (IsAlgClosed.splits q).natDegree_eq_card_roots.symm.trans natDegree_sub_C
  have bound : ‖p.eval c-w‖ ≤ r^p.natDegree := by
    rw [show p.eval c-w = q.eval c by simp [q],prod]
    simpa [Multiset.map_const',card] using hb
  linarith

/-- A uniform bound on the oscillation of a real coordinate gives a midpoint enclosure. -/
private lemma coord_interval {S : Set ℂ} {o : ℂ} (ho : o ∈ S) (f : ℂ → ℝ) {d : ℝ}
    (osc : ∀ x ∈ S, ∀ y ∈ S, f x - f y ≤ d) :
    ∃ t : ℝ, ∀ z ∈ S, |f z-t| ≤ d/2 := by
  let T := f '' S
  have non : T.Nonempty := ⟨f o,o,ho,rfl⟩
  have bdd : BddAbove T := ⟨f o+d,by rintro _ ⟨z,hz,rfl⟩; linarith [osc z hz o ho]⟩
  refine ⟨sSup T-d/2,fun z hz => abs_le.mpr ⟨?_,?_⟩⟩
  · have h : sSup T ≤ f z+d := csSup_le non (by rintro _ ⟨v,hv,rfl⟩; linarith [osc v hv z hz])
    linarith
  · linarith [le_csSup bdd (show f z ∈ T from ⟨z,hz,rfl⟩)]

/-- Two points of the full open sublevel set are farther apart than any d below sqrt(2). -/
theorem wide_sublevel {p : ℂ[X]} (hm : p.Monic) (hd : 0 < p.natDegree)
    {d : ℝ} (hd₂ : d^2 < 2) :
    ∃ x y : ℂ, ‖p.eval x‖ < 1 ∧ ‖p.eval y‖ < 1 ∧ d < ‖y-x‖ := by
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  obtain ⟨o,ho,_⟩ := escapes_disk hm hd 0 (le_refl 0) zero_lt_one
  by_contra! H
  have bound (f : ℂ → ℝ) (h : ∀ z : ℂ, |f z| ≤ ‖z‖) (hf : ∀ x y, f (x-y) = f x - f y)
      (x : ℂ) (hx : x ∈ S) (y : ℂ) (hy : y ∈ S) : f x - f y ≤ d := by
    rw [← hf]
    exact ((le_abs_self _).trans (h _)).trans (H y x hy hx)
  obtain ⟨a,ha⟩ := coord_interval (S := S) ho Complex.re
    (bound _ Complex.abs_re_le_norm (fun _ _ => Complex.sub_re ..))
  obtain ⟨b,hb⟩ := coord_interval (S := S) ho Complex.im
    (bound _ Complex.abs_im_le_norm (fun _ _ => Complex.sub_im ..))
  let r := Real.sqrt (d^2/2)
  have rlt : r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith)
  obtain ⟨z,hz,hfar⟩ := escapes_disk hm hd (⟨a,b⟩:ℂ) (Real.sqrt_nonneg _) rlt
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (ha z hz) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hb z hz) 2
  rw [sq_abs] at h₁ h₂
  have e := Complex.sq_norm ((⟨a,b⟩:ℂ)-z)
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at e
  have rsq : r^2 = d^2/2 := Real.sq_sqrt (by positivity)
  nlinarith [pow_lt_pow_left₀ hfar (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)]

/-- Two points in one component give a lower bound twice their separation. -/
theorem component_chord {p : ℂ[X]} (hd : 0 < p.natDegree) {x y : ℂ}
    (hx : ‖p.eval x‖ < 1) (hy : y ∈ connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1} x)
    (hne : y ≠ x) :
    ENNReal.ofReal (2*‖y-x‖) ≤ maxBoundaryLength p := by
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  let U := connectedComponentIn S x
  have op : IsOpen S := isOpen_lt p.continuous.norm continuous_const
  have bounded : Bornology.IsBounded S := by
    apply ((p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hd)).isCompact_preimage
      (isCompact_closedBall (0:ℂ) 1)).isBounded.subset
    intro z hz
    exact Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using (show ‖p.eval z‖ < 1 from hz).le)
  have xp : x ∈ U := mem_connectedComponentIn hx
  let D := ‖y-x‖
  have dp : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let u := (y-x)/(D:ℂ)
  have hu : ‖u‖ = 1 := by simp [u,D,sub_ne_zero.mpr hne]
  have e : u*(D:ℂ) = y-x := div_mul_cancel₀ _ (by exact_mod_cast dp.ne')
  have len := Cubic1044.long_axis_bound (U := U) op.connectedComponentIn isPreconnected_connectedComponentIn
    (bounded.subset (connectedComponentIn_subset _ _)) (m := (x+y)/2) hu (A := D/2) (by positivity)
    (by convert hy using 1; push_cast; linear_combination e/2)
    (by convert xp using 1; push_cast; linear_combination -e/2)
  rw [show 4*(D/2) = 2*D by ring] at len
  exact len.trans (le_iSup_of_le x (le_iSup_of_le hx le_rfl))

/-- Uniform strict comparison threshold, including the tighter quartic estimate. -/
theorem model_lt_1387_div_500 {n : ℕ} (hn : 4 ≤ n) :
    maxBoundaryLength (X^n-1) < ENNReal.ofReal (1387/500) := by
  by_cases h : n = 4
  · subst n; exact Quartic1044.model_lt_1387_div_500
  · exact (ModelPetal1044.model_lt_69_div_25 (by omega)).trans
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))

/-- For degree at least four, any component containing a chord of length 1387/1000
already strictly exceeds the model. The chord may join arbitrary interior points. -/
theorem strict_of_chord {p : ℂ[X]} (hd : 4 ≤ p.natDegree) {x y : ℂ}
    (hx : ‖p.eval x‖ < 1) (hy : y ∈ connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1} x)
    (h : 1387/1000 ≤ ‖y-x‖) : maxBoundaryLength (X^p.natDegree-1) < maxBoundaryLength p := by
  have hne : y ≠ x := by rintro rfl; simp at h; linarith
  exact (model_lt_1387_div_500 hd).trans_le
    ((ENNReal.ofReal_le_ofReal (by linarith : 1387/500 ≤ 2*‖y-x‖)).trans
      (component_chord (by omega) hx hy hne))

/-- If all roots are in one component, that component strictly beats the model
throughout degrees four and above. No root-location hypothesis is needed. -/
theorem strict_of_roots_together {p : ℂ[X]} (hm : p.Monic) (hd : 4 ≤ p.natDegree)
    {o : ℂ} (joined : ∀ r ∈ p.roots, r ∈ connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1} o) :
    maxBoundaryLength (X^p.natDegree-1) < maxBoundaryLength p := by
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  have memU {z : ℂ} (hz : z ∈ S) : z ∈ connectedComponentIn S o := by
    obtain ⟨r,hr,he⟩ := Cubic1044.value_in_component p (by omega) hz (by simp : ‖(0:ℂ)‖ < 1)
    rw [connectedComponentIn_eq (joined r ((mem_roots hm.ne_zero).mpr he)),← connectedComponentIn_eq hr]
    exact mem_connectedComponentIn hz
  obtain ⟨x,y,hx,hy,h⟩ := wide_sublevel hm (by omega) (d := 7/5) (by norm_num)
  exact strict_of_chord hd hx ((connectedComponentIn_eq (memU hx)) ▸ memU hy) (by linarith)

/-- A disk enclosed in a component gives an inscribed-square lower bound on its perimeter. -/
theorem disk_bound {p : ℂ[X]} (hd : 0 < p.natDegree) {c : ℂ} {R : ℝ} (hr : 0 < R)
    (sub : Metric.closedBall c R ⊆ {z : ℂ | ‖p.eval z‖ < 1}) :
    ENNReal.ofReal (4*Real.sqrt (R^2+R^2)) ≤ maxBoundaryLength p := by
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  let U := connectedComponentIn S c
  have disk : Metric.closedBall c R ⊆ U := (convex_closedBall c R).isPreconnected.subset_connectedComponentIn
    (Metric.mem_closedBall_self hr.le) sub
  let e := Cubic1044.axisIsometry c 1 norm_one
  have translated {w : ℂ} (hw : ‖w‖ ≤ R) : w ∈ e ⁻¹' U := by
    apply disk
    change dist (c+1*w) c ≤ R
    simpa [dist_eq_norm] using hw
  have op : IsOpen S := isOpen_lt p.continuous.norm continuous_const
  have bounded : Bornology.IsBounded S := by
    apply ((p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hd)).isCompact_preimage
      (isCompact_closedBall (0:ℂ) 1)).isBounded.subset
    intro z hz
    exact Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using (show ‖p.eval z‖ < 1 from hz).le)
  have H := Cubic1044.cross_length (U := e ⁻¹' U) (op.connectedComponentIn.preimage e.continuous)
    (e.isometry.antilipschitz.isBounded_preimage (bounded.subset (connectedComponentIn_subset _ _)))
    hr hr (Real.sqrt_pos.mpr (by positivity : 0 < R^2+R^2)) (Real.sq_sqrt (by positivity)).symm
    (fun x hx => translated (by simpa using hx))
    (fun y hy => translated (by simpa [norm_mul] using hy))
  rw [Cubic1044.length_frontier_preimage] at H
  exact H.trans (le_iSup_of_le c (le_iSup_of_le (sub (Metric.mem_closedBall_self hr.le)) le_rfl))

/-- The product uses every root with its multiplicity and applies even to disconnected sublevels. -/
theorem strict_of_cluster_product {n : ℕ} (hn : 4 ≤ n) (a : Fin n → ℂ) (c : ℂ)
    (h : ∏ i, (1/2+‖c-a i‖) < 1) :
    maxBoundaryLength (X^n-1) < maxBoundaryLength (∏ i, (X-C (a i))) := by
  let p : ℂ[X] := ∏ i, (X-C (a i))
  have deg : p.natDegree = n := by
    simp [p,natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero (a i))]
  have sub : Metric.closedBall c (1/2) ⊆ {z : ℂ | ‖p.eval z‖ < 1} := by
    intro z hz
    have hh : ‖z-c‖ ≤ 1/2 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hz
    change ‖p.eval z‖ < 1
    simp only [p,eval_prod,eval_sub,eval_X,eval_C,norm_prod]
    apply lt_of_le_of_lt _ h
    exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => by
      linarith [norm_sub_le_norm_sub_add_norm_sub z c (a i)])
  have H := disk_bound (p := p) (by omega) (by norm_num : (0:ℝ)<1/2) sub
  apply (model_lt_1387_div_500 hn).trans_le
  apply le_trans _ H
  apply ENNReal.ofReal_le_ofReal
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ (1/2)^2+(1/2)^2),
    Real.sqrt_nonneg ((1/2:ℝ)^2+(1/2)^2)]

/-- A two-thirds cluster of radius 1/10 suffices in every degree at least four.
The other roots may be anywhere in the closed unit disk. -/
theorem strict_of_two_thirds_cluster {n : ℕ} (hn : 4 ≤ n) (a : Fin n → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) {c : ℂ} (hc : ‖c‖ ≤ 1)
    (s : Finset (Fin n)) (hcard : 2*n ≤ 3*s.card) (hnear : ∀ i ∈ s, ‖c-a i‖ ≤ 1/10) :
    maxBoundaryLength (X^n-1) < maxBoundaryLength (∏ i, (X-C (a i))) := by
  classical
  apply strict_of_cluster_product hn a c
  let t := Finset.univ \ s
  have hsize : t.card+s.card = n := by
    have hle : s.card ≤ n := by simpa using s.card_le_univ
    simp [t,Finset.card_sdiff_of_subset,Nat.sub_add_cancel hle]
  have hs : 2*t.card ≤ s.card := by omega
  let f (i : Fin n) := 1/2+‖c-a i‖
  have h₁ : ∏ i ∈ s, f i ≤ (3/5:ℝ)^s.card := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod (s := s) (f := f) (g := fun _ => (3/5:ℝ))
      (fun i _ => by dsimp [f]; positivity) (fun i hi => by dsimp [f]; linarith [hnear i hi])
  have h₂ : ∏ i ∈ t, f i ≤ (5/2:ℝ)^t.card := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod (s := t) (f := f) (g := fun _ => (5/2:ℝ))
      (fun i _ => by dsimp [f]; positivity) (fun i _ => by dsimp [f]; linarith [norm_sub_le c (a i),ha i])
  change ∏ i, f i < 1
  rw [← Finset.prod_sdiff (f := f) (Finset.subset_univ s)]
  refine (mul_le_mul h₂ h₁ (Finset.prod_nonneg (fun i _ => by dsimp [f]; positivity)) (by positivity)).trans_lt ?_
  by_cases ht : t.card = 0
  · simp only [ht,pow_zero,one_mul]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  · have small := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num : (3/5:ℝ) ≤ 1) hs
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left small (by positivity))
    rw [pow_mul,← mul_pow]
    exact pow_lt_one₀ (by norm_num) (by norm_num) ht

end ConnectedDegree1044

/- Strict comparison for every admissible quartic with a repeated root. Authors: GreatL. -/

namespace Quartic1044
open Set Polynomial Erdos1044

private theorem horizontal {r x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : |x| ≤ 59/100) :
    |x-r/5| * (1+|4*r/5+x|) < 99/100 := by
  obtain ⟨lo, hi⟩ := abs_le.mp hx
  by_cases ha : 0 ≤ x-r/5
  · rw [abs_of_nonneg ha, abs_of_nonneg (by linarith : 0 ≤ 4*r/5+x)]
    calc
      _ ≤ (59/100-r/5)*(1+4*r/5+59/100) := by apply mul_le_mul <;> linarith
      _ < 99/100 := by nlinarith [sq_nonneg (r-15/32)]
  · rw [abs_of_neg (lt_of_not_ge ha)]
    by_cases hb : 0 ≤ 4*r/5+x
    · rw [abs_of_nonneg hb]
      let t := 4*r/5+x
      change _ * (1+t) < 99/100
      have e : -(x-r/5)*(1+t) = r-(1-r)*t-t^2 := by dsimp [t]; ring
      rw [e]
      have ht : 0 ≤ t := hb
      by_cases h : r < 99/100
      · nlinarith [mul_nonneg (sub_nonneg.mpr hr') ht,sq_nonneg t]
      · have ht' : 1/5 < t := by dsimp [t]; linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr ht'.le) (by linarith : 0 ≤ t+1/5),mul_nonneg (sub_nonneg.mpr hr') ht]
    · rw [abs_of_neg (lt_of_not_ge hb)]
      calc
        _ ≤ (59/100+r/5)*(1+59/100-4*r/5) := by
          apply mul_le_mul <;> linarith
        _ < 99/100 := by nlinarith [sq_nonneg r]

private theorem vertical {r y : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hy : |y| ≤ 46/100) :
    ‖(⟨-r/5,y⟩ : ℂ)‖ * (1+‖(⟨4*r/5,y⟩ : ℂ)‖) < 99/100 := by
  have hr2 : r^2 ≤ 1 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr')]
  have hy2 : y^2 ≤ (46/100:ℝ)^2 := by rw [← sq_abs y]; gcongr
  have bound (a : ℝ) : ‖(⟨a,y⟩ : ℂ)‖^2 = a^2+y^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have h1 : ‖(⟨-r/5,y⟩ : ℂ)‖ ≤ 51/100 := by nlinarith [bound (-r/5)]
  have h2 : ‖(⟨4*r/5,y⟩ : ℂ)‖ ≤ 93/100 := by nlinarith [bound (4*r/5)]
  calc
    _ ≤ (51/100:ℝ)*(1+93/100) := by gcongr
    _ < _ := by norm_num

/-- Lower bound when two quartic roots have midpoint a and half-separation at most 1/25. -/
theorem close_pair_length {a b c v : ℂ} (hv : ‖v‖ ≤ 1/25) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ENNReal.ofReal (4*Real.sqrt ((59/100:ℝ)^2+(46/100:ℝ)^2)) ≤
      maxBoundaryLength ((X-C (a-v))*(X-C (a+v))*(X-C b)*(X-C c)) := by
  let p : ℂ[X] := (X-C (a-v))*(X-C (a+v))*(X-C b)*(X-C c)
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  have inside {z : ℂ} (hz : ‖z-a‖*(1+‖z‖) < 99/100) : z ∈ S := by
    have hz1 : ‖z-a‖ ≤ 1 := by nlinarith [mul_nonneg (norm_nonneg (z-a)) (norm_nonneg z)]
    have hz2 : ‖z‖ ≤ 2 := by
      have H := norm_sub_le_norm_sub_add_norm_sub z a 0
      simp only [sub_zero] at H
      linarith
    have bd {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖z-w‖ ≤ 1+‖z‖ := by linarith [norm_sub_le z w]
    have id : (z-(a-v))*(z-(a+v)) = (z-a)^2-v^2 := by ring
    have hp : 0 ≤ ‖z-a‖*(1+‖z‖) := by positivity
    have ht : (‖z-a‖*(1+‖z‖))^2 ≤ (99/100:ℝ)^2 := pow_le_pow_left₀ hp hz.le 2
    have he : ‖v‖^2*(1+‖z‖)^2 ≤ (1/25:ℝ)^2*3^2 := by gcongr; linarith
    have hpair : ‖(z-a)^2-v^2‖ ≤ ‖z-a‖^2+‖v‖^2 := by
      exact (norm_sub_le _ _).trans_eq (by rw [norm_pow,norm_pow])
    change ‖p.eval z‖ < 1
    simp only [p,eval_mul,eval_sub,eval_X,eval_C,id,norm_mul]
    calc
      _ ≤ (‖z-a‖^2+‖v‖^2)*(1+‖z‖)*(1+‖z‖) := by
        gcongr <;> first | exact hpair | exact bd hb | exact bd hc
      _ = (‖z-a‖*(1+‖z‖))^2+‖v‖^2*(1+‖z‖)^2 := by ring
      _ < 1 := by linarith
  let r := ‖a‖
  obtain ⟨u,hu,ea⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ a = u*(r : ℂ) := by
    by_cases h : a = 0
    · exact ⟨1, norm_one, by simp [r,h]⟩
    · have hr := norm_pos_iff.mpr h
      exact ⟨a/(r:ℂ), by simp [r,hr.ne'], (div_mul_cancel₀ _ (by exact_mod_cast hr.ne')).symm⟩
  let m := u*((4*r/5:ℝ):ℂ)
  let e := Cubic1044.axisIsometry m u hu
  have coords (w : ℂ) : e w = u*(((4*r/5:ℝ):ℂ)+w) := by change m+u*w = _; dsimp [m]; ring
  have criterion (w : ℂ) (h : ‖w-((r/5:ℝ):ℂ)‖*(1+‖((4*r/5:ℝ):ℂ)+w‖)<99/100) : e w ∈ S := by
    apply inside
    rw [coords,ea,← mul_sub,norm_mul,norm_mul,hu,one_mul,one_mul]
    convert h using 3
    push_cast
    ring
  have hx (x : ℝ) (h : |x| ≤ 59/100) : e (x:ℂ) ∈ S := by
    apply criterion
    simpa only [← Complex.ofReal_sub,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs] using
      (horizontal (r := r) (norm_nonneg a) ha h)
  have hy (y : ℝ) (h : |y| ≤ 46/100) : e ((y:ℂ)*Complex.I) ∈ S := by
    apply criterion
    convert vertical (r := r) (norm_nonneg a) ha h using 1
    congr 2 <;> congr 1 <;> apply Complex.ext <;> simp
    ring
  have hm : e 0 ∈ S := by simpa using hx 0 (by norm_num)
  let U := connectedComponentIn S (e 0)
  let V := e ⁻¹' U
  have incl (f : ℝ → ℂ) (cf : Continuous f) (f0 : f 0 = 0) (A : ℝ) (hA : 0 ≤ A)
      (sub : ∀ x, |x| ≤ A → e (f x) ∈ S) : ∀ x, |x| ≤ A → f x ∈ V := by
    let F := e ∘ f
    have conn : IsPreconnected (F '' Icc (-A) A) := isPreconnected_Icc.image F (e.continuous.comp cf).continuousOn
    have hbF : F '' Icc (-A) A ⊆ S := by rintro _ ⟨t,ht,rfl⟩; exact sub t (abs_le.mpr ht)
    exact fun x hx => conn.subset_connectedComponentIn ⟨0,by constructor <;> linarith,by simp [F,f0]⟩ hbF
      ⟨x,abs_le.mp hx,rfl⟩
  have op : IsOpen S := isOpen_lt p.continuous.norm continuous_const
  have deg : 0 < p.natDegree := by simp [p,natDegree_mul,X_sub_C_ne_zero,-map_sub,-map_add]
  have bounded : Bornology.IsBounded S := by
    have compact := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp deg)).isCompact_preimage
      (isCompact_closedBall (0:ℂ) 1)
    apply compact.isBounded.subset
    intro z hz
    exact Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using (show ‖p.eval z‖ < 1 from hz).le)
  have h := Cubic1044.cross_length (U := V) ((op.connectedComponentIn).preimage e.continuous)
    (e.isometry.antilipschitz.isBounded_preimage (bounded.subset (connectedComponentIn_subset _ _)))
    (A := 59/100) (B := 46/100) (L := Real.sqrt ((59/100:ℝ)^2+(46/100:ℝ)^2))
    (by norm_num) (by norm_num) (by positivity) (Real.sq_sqrt (by positivity)).symm
    (incl _ Complex.continuous_ofReal (by simp) _ (by norm_num) hx)
    (incl _ (by fun_prop) (by simp) _ (by norm_num) hy)
  rw [show V = e ⁻¹' U from rfl, Cubic1044.length_frontier_preimage] at h
  exact h.trans (le_iSup_of_le (e 0) (le_iSup_of_le hm le_rfl))

private theorem cross_gt_model : maxBoundaryLength modelQuartic <
    ENNReal.ofReal (4*Real.sqrt ((59/100:ℝ)^2+(46/100:ℝ)^2)) := by
  apply lt_of_le_of_lt model_bound
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (59/100:ℝ)^2+(46/100:ℝ)^2),
    Real.sqrt_nonneg ((59/100:ℝ)^2+(46/100:ℝ)^2)]

theorem quartic_close_pair {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hab : ‖b-a‖ ≤ 2/25) :
    maxBoundaryLength (X^4-1) < maxBoundaryLength ((X-C a)*(X-C b)*(X-C c)*(X-C d)) := by
  let m := (a+b)/2
  let v := (b-a)/2
  have hm : ‖m‖ ≤ 1 := by
    simp only [m,norm_div,Complex.norm_ofNat]
    linarith [norm_add_le a b]
  have hv : ‖v‖ ≤ 1/25 := by
    simp only [v,norm_div,Complex.norm_ofNat]
    linarith
  have h := cross_gt_model.trans_le (close_pair_length hv hm hc hd)
  rwa [show m-v = a by dsimp [m,v]; ring, show m+v = b by dsimp [m,v]; ring] at h

theorem repeated_length {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ENNReal.ofReal (4*Real.sqrt ((59/100:ℝ)^2+(46/100:ℝ)^2)) ≤
      maxBoundaryLength ((X-C a)^2*(X-C b)*(X-C c)) := by
  simpa [pow_two] using close_pair_length (v := 0) (by norm_num) ha hb hc

theorem quartic_repeated_strict {p : ℂ[X]} (hp : IsAdmissible p)
    (hd : p.natDegree = 4) (hn : ¬ p.roots.Nodup) :
    maxBoundaryLength (X^4 - 1) < maxBoundaryLength p := by
  classical
  obtain ⟨n, _, z, hz, hfac⟩ := hp
  rw [hfac, natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero (z i))] at hd
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hd
  subst n
  let a := z 0
  let b := z 1
  let c := z 2
  let d := z 3
  have fac : p = (X-C a)*(X-C b)*(X-C c)*(X-C d) := hfac.trans (Fin.prod_univ_four _)
  have collision : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
    by_contra! h
    apply hn
    rw [fac]
    simp [roots_mul, X_sub_C_ne_zero, h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]
  have usePair (i j k : Fin 4) (he : p = (X-C (z i))^2*(X-C (z j))*(X-C (z k))) :
      maxBoundaryLength modelQuartic < maxBoundaryLength p := by
    rw [he]
    exact cross_gt_model.trans_le (repeated_length (hz i) (hz j) (hz k))
  rcases collision with h|h|h|h|h|h
  · apply usePair 0 2 3
    change p = (X-C a)^2*(X-C c)*(X-C d)
    rw [fac, h]; ring
  · apply usePair 0 1 3
    change p = (X-C a)^2*(X-C b)*(X-C d)
    rw [fac, h]; ring
  · apply usePair 0 1 2
    change p = (X-C a)^2*(X-C b)*(X-C c)
    rw [fac, h]; ring
  · apply usePair 1 0 3
    change p = (X-C b)^2*(X-C a)*(X-C d)
    rw [fac, h]; ring
  · apply usePair 1 0 2
    change p = (X-C b)^2*(X-C a)*(X-C c)
    rw [fac, h]; ring
  · apply usePair 2 0 1
    change p = (X-C c)^2*(X-C a)*(X-C b)
    rw [fac, h]; ring

/-- Two roots in the same component at distance at least 5/4 give that
component a diameter of at least 3/2. -/
theorem quartic_distant_pair {a b c d : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hab : 5/4 ≤ ‖b-a‖)
    (joined : b ∈ connectedComponentIn
      {z : ℂ | ‖z-a‖*‖z-b‖*‖z-c‖*‖z-d‖ < 1} a) :
    maxBoundaryLength (X^4-1) < maxBoundaryLength ((X-C a)*(X-C b)*(X-C c)*(X-C d)) := by
  let S := {z : ℂ | ‖z-a‖*‖z-b‖*‖z-c‖*‖z-d‖ < 1}
  let U := connectedComponentIn S a
  let D := ‖b-a‖
  have hD : 0 < D := by dsimp [D]; linarith
  let u := (b-a)/(D:ℂ)
  have hu : ‖u‖ = 1 := by simp [u,D,hD.ne']
  have delta : u*(D:ℂ) = b-a := div_mul_cancel₀ _ (by exact_mod_cast hD.ne')
  let m := (a+b)/2
  let t := max 0 (3/4-D/2)
  have h0 : 0 ≤ t := le_max_left _ _
  have hsmall : t ≤ 1/8 := max_le (by norm_num) (by change 5/4 ≤ D at hab; linarith)
  have hA : 3/4 ≤ D/2+t := by linarith [le_max_right 0 (3/4-D/2)]
  have ballmem {v w z : ℂ} (hv : ‖v‖ ≤ 1) (hwv : ‖v-w‖ = D) (hz : ‖z-v‖ ≤ t) :
      ‖z-v‖*‖z-w‖*‖z-c‖*‖z-d‖ < 1 := by
    by_cases ht : t = 0
    · have h := norm_le_zero_iff.mp (ht ▸ hz); simp [h]
    have hD' : D ≤ 3/2 := by
      by_contra! h
      exact ht (max_eq_left (by linarith))
    have bound {x : ℂ} (h : ‖x‖ ≤ 1) : ‖z-x‖ ≤ 17/8 := by
      linarith [norm_sub_le_norm_sub_add_norm_sub z v x, norm_sub_le v x]
    have hw : ‖z-w‖ ≤ 13/8 := by linarith [norm_sub_le_norm_sub_add_norm_sub z v w]
    calc
      _ ≤ (1/8:ℝ)*(13/8)*(17/8)*(17/8) := by
        gcongr <;> first | exact bound hd | exact bound hc | exact hz.trans hsmall
      _ < _ := by norm_num
  have lift {v : ℂ} (sub : Metric.closedBall v t ⊆ S) {x : ℂ} (hx : dist x v ≤ t) :
      x ∈ connectedComponentIn S v :=
    (convex_closedBall v t).isPreconnected.subset_connectedComponentIn
      (Metric.mem_closedBall_self h0) sub hx
  have aball : Metric.closedBall a t ⊆ S := fun z hz =>
    ballmem ha (norm_sub_rev _ _) (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz)
  have bball : Metric.closedBall b t ⊆ S := by
    intro z hz
    have h := ballmem hb (w := a) rfl (z := z) (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz)
    change ‖z-a‖*‖z-b‖*‖z-c‖*‖z-d‖ < 1
    rwa [mul_comm ‖z-a‖ ‖z-b‖]
  have e1 : m+u*((D/2+t:ℝ):ℂ) = b+u*(t:ℂ) := by dsimp [m]; push_cast; linear_combination delta/2
  have e2 : m-u*((D/2+t:ℝ):ℂ) = a-u*(t:ℂ) := by dsimp [m]; push_cast; linear_combination -delta/2
  have op : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have bounded : Bornology.IsBounded S := by
    apply (Metric.isBounded_closedBall (x := (0:ℂ)) (r := 2)).subset
    intro z hz
    by_contra! h
    have hz2 : 2 < ‖z‖ := by simpa [Metric.mem_closedBall,dist_zero_right] using h
    have large {x : ℂ} (hx : ‖x‖ ≤ 1) : 1 ≤ ‖z-x‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub z x 0
      simp only [sub_zero] at this
      linarith
    have one := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (large ha) (large hb)) (large hc)) (large hd)
    exact (not_lt_of_ge one) hz
  have H := Cubic1044.long_axis_bound (U := U) op.connectedComponentIn isPreconnected_connectedComponentIn
    (bounded.subset (connectedComponentIn_subset _ _)) hu (A := D/2+t) (by linarith)
    (by rw [e1]; change _ ∈ connectedComponentIn S a; rw [connectedComponentIn_eq joined]
        apply lift bball; simp [dist_eq_norm,hu,abs_of_nonneg h0])
    (by rw [e2]; apply lift aball; simp [hu,abs_of_nonneg h0])
  apply lt_of_le_of_lt model_bound
  apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
    (show 119/40 < 4*(D/2+t) by linarith))
  let p : ℂ[X] := (X-C a)*(X-C b)*(X-C c)*(X-C d)
  change _ ≤ maxBoundaryLength p
  unfold maxBoundaryLength
  rw [show {z : ℂ | ‖p.eval z‖ < 1} = S by ext z; simp [p,S]]
  exact H.trans (le_iSup_of_le a (le_iSup_of_le (aball (Metric.mem_closedBall_self h0)) le_rfl))


end Quartic1044

/- Three roots in one component of a quartic lemniscate. Author: GreatL. -/
namespace Quartic1044
open Polynomial Set Erdos1044

noncomputable def quart (a b c d : ℂ) : ℂ[X] := (X-C a)*(X-C b)*(X-C c)*(X-C d)
lemma degree_quart (a b c d : ℂ) : (quart a b c d).natDegree = 4 := by
  simp [quart,natDegree_mul,X_sub_C_ne_zero]
lemma norm_quart (a b c d z : ℂ) :
    ‖(quart a b c d).eval z‖ = ‖z-a‖*‖z-b‖*‖z-c‖*‖z-d‖ := by simp [quart,mul_assoc]

private lemma rms_three {x y z k : ℝ} (hz : 0 ≤ z) (hk : 0 ≤ k)
    (hs : x^2+y^2+z^2 ≤ 3*k^2) : x*y*z ≤ k^3 := by
  have h : 2*(x*y) ≤ 3*k^2-z^2 := by nlinarith [sq_nonneg (x-y)]
  nlinarith only [mul_le_mul_of_nonneg_right h hz,
    mul_nonneg (sq_nonneg (z-k)) (by linarith : 0 ≤ z+2*k)]

private lemma small_triangle {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hab : ‖b-a‖ ≤ 93/100) (hac : ‖c-a‖ ≤ 93/100) (hbc : ‖c-b‖ ≤ 93/100) :
    maxBoundaryLength (X^4-1) < maxBoundaryLength (quart a b c d) := by
  let m := (a+b+c)/3
  have hm : ‖m‖ ≤ 1 := by
    rw [show ‖m‖ = ‖a+b+c‖/3 by simp [m]]
    linarith [norm_add_le a b,norm_add_le (a+b) c]
  have sub : Metric.closedBall m (1/2) ⊆ {z : ℂ | ‖(quart a b c d).eval z‖ < 1} := by
    intro z hz
    have hr : ‖z-m‖ ≤ 1/2 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hz
    have var : 3*(‖z-a‖^2+‖z-b‖^2+‖z-c‖^2) =
        9*‖z-m‖^2+‖b-a‖^2+‖c-a‖^2+‖c-b‖^2 := by
      simp [Complex.sq_norm,Complex.normSq_apply,m]; ring
    have tri := rms_three (x := ‖z-a‖) (y := ‖z-b‖) (z := ‖z-c‖) (norm_nonneg _)
      (by norm_num : (0:ℝ) ≤ 147/200) (by
        linarith [pow_le_pow_left₀ (norm_nonneg _) hr 2,
          pow_le_pow_left₀ (norm_nonneg _) hab 2,pow_le_pow_left₀ (norm_nonneg _) hac 2,
          pow_le_pow_left₀ (norm_nonneg _) hbc 2])
    have last : ‖z-d‖ ≤ 5/2 := by
      linarith [norm_sub_le_norm_sub_add_norm_sub z m d,norm_sub_le m d]
    change ‖(quart a b c d).eval z‖ < 1
    rw [norm_quart]
    exact (mul_le_mul tri last (norm_nonneg _) (by norm_num)).trans_lt (by norm_num)
  have h := ConnectedDegree1044.disk_bound (p := quart a b c d) (by rw [degree_quart]; decide)
    (by norm_num : (0:ℝ) < 1/2) sub
  apply model_lt_1387_div_500.trans_le (le_trans _ h)
  apply ENNReal.ofReal_le_ofReal
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ (1/2)^2+(1/2)^2),
    Real.sqrt_nonneg ((1/2:ℝ)^2+(1/2)^2)]

/-- Disks at the endpoints of a component chord extend the chord in both directions. -/
lemma extended_chord {p : ℂ[X]} (hd : p.natDegree = 4) {a b : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hne : b ≠ a)
    (joined : b ∈ connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1} a)
    (A : Metric.closedBall a t ⊆ {z : ℂ | ‖p.eval z‖ < 1})
    (B : Metric.closedBall b t ⊆ {z : ℂ | ‖p.eval z‖ < 1})
    (span : 1387/1000 ≤ ‖b-a‖+2*t) :
    maxBoundaryLength (X^4-1) < maxBoundaryLength p := by
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  let D := ‖b-a‖
  let u := (b-a)/(D:ℂ)
  have hp : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hu : ‖u‖ = 1 := by simp [u,D,sub_ne_zero.mpr hne]
  have e : u*(D:ℂ) = b-a := div_mul_cancel₀ _ (by exact_mod_cast hp.ne')
  let x := a-u*(t:ℂ)
  let y := b+u*(t:ℂ)
  have xU : x ∈ connectedComponentIn S a := (convex_closedBall a t).isPreconnected.subset_connectedComponentIn
    (Metric.mem_closedBall_self ht) A (by simp [x,Metric.mem_closedBall,hu,abs_of_nonneg ht])
  have yU : y ∈ connectedComponentIn S b := (convex_closedBall b t).isPreconnected.subset_connectedComponentIn
    (Metric.mem_closedBall_self ht) B (by simp [y,Metric.mem_closedBall,dist_eq_norm,hu,abs_of_nonneg ht])
  have chord : y-x = u*((D+2*t:ℝ):ℂ) := by dsimp only [x,y]; push_cast; linear_combination -e
  have hxy : y ∈ connectedComponentIn S x := by
    rw [← connectedComponentIn_eq xU,connectedComponentIn_eq joined]; exact yU
  have h := ConnectedDegree1044.strict_of_chord (p := p) (by omega)
    (connectedComponentIn_subset S a xU) hxy (by
      rw [chord,norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
      exact span)
  rwa [hd] at h

private theorem triangle_diameter {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hac : ‖c-a‖ ≤ ‖b-a‖) (hbc : ‖c-b‖ ≤ ‖b-a‖)
    (joined : b ∈ connectedComponentIn {z : ℂ | ‖(quart a b c d).eval z‖ < 1} a) :
    maxBoundaryLength (X^4-1) < maxBoundaryLength (quart a b c d) := by
  let D := ‖b-a‖
  by_cases small : D ≤ 93/100
  · exact small_triangle ha hb hc hd small (hac.trans small) (hbc.trans small)
  by_cases large : 139/100 ≤ D
  · have h := ConnectedDegree1044.strict_of_chord (p := quart a b c d) (by rw [degree_quart])
        (x := a) (by simp [norm_quart]) joined (by change 1387/1000 ≤ D; linarith)
    simpa only [degree_quart] using h
  let t := (139/100-D)/2
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht' : t ≤ 23/100 := by dsimp [t]; linarith
  have ball (v w : ℂ) (hv : ‖v‖ ≤ 1) (hw : ‖v-w‖ ≤ D) (hv' : ‖v-c‖ ≤ D)
      (z : ℂ) (hz : dist z v ≤ t) :
      ‖z-v‖*‖z-w‖*‖z-c‖*‖z-d‖ < 1 := by
    rw [dist_eq_norm] at hz
    have aux {q : ℂ} (h : ‖v-q‖ ≤ D) : ‖z-q‖ ≤ 139/100 := by
      dsimp [t] at hz
      linarith [norm_sub_le_norm_sub_add_norm_sub z v q]
    have last : ‖z-d‖ ≤ 223/100 := by
      linarith [norm_sub_le_norm_sub_add_norm_sub z v d,norm_sub_le v d]
    calc
      _ ≤ (23/100:ℝ)*(139/100)*(139/100)*(223/100) := by
        gcongr <;> first | exact hz.trans ht' | exact aux hw | exact aux hv'
      _ < 1 := by norm_num
  apply extended_chord (degree_quart ..) ht (by rintro rfl; norm_num [D] at small) joined
  · intro z hz
    change ‖(quart a b c d).eval z‖ < 1
    rw [norm_quart]
    exact ball a b ha (norm_sub_rev .. |>.le) ((norm_sub_rev ..).le.trans hac) z hz
  · intro z hz
    change ‖(quart a b c d).eval z‖ < 1
    rw [norm_quart,mul_comm ‖z-a‖ ‖z-b‖]
    exact ball b a hb le_rfl ((norm_sub_rev ..).le.trans hbc) z hz
  · change 1387/1000 ≤ D+2*t; dsimp [t]; linarith

/-- Three distinct roots in one component suffice in every admissible quartic. -/
theorem fixed_degree_four_of_three_in_component {p : ℂ[X]} (hp : IsAdmissible p)
    (hd : p.natDegree = 4) {a b c o : ℂ} (ha : a ∈ p.roots) (hb : b ∈ p.roots)
    (hc : c ∈ p.roots) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ca : a ∈ connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1} o)
    (cb : b ∈ connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1} o)
    (cc : c ∈ connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1} o) :
    maxBoundaryLength (X^4-1) < maxBoundaryLength p := by
  classical
  obtain ⟨n,_,w,hw,fac⟩ := hp
  have hm : p.Monic := fac ▸ monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have unit (z : ℂ) (hz : z ∈ p.roots) : ‖z‖ ≤ 1 := by
    have eq := (isRoot_of_mem_roots hz).eq_zero
    rw [fac,eval_prod] at eq
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp eq
    have he : z = w i := by simpa [sub_eq_zero] using hi
    exact he ▸ hw i
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem (show b ∈ s by simpa [hs,hab.symm] using hb)
  obtain ⟨u,hu⟩ := Multiset.exists_cons_of_mem (show c ∈ t by simpa [hs,ht,hac.symm,hbc.symm] using hc)
  have size := (IsAlgClosed.splits p).natDegree_eq_card_roots
  rw [hd,hs,ht,hu] at size
  simp only [Multiset.card_cons] at size
  obtain ⟨d,rfl⟩ := Multiset.card_eq_one.mp (show u.card = 1 by omega)
  have hd' : d ∈ p.roots := by simp [hs,ht,hu]
  have factor := (IsAlgClosed.splits p).eq_prod_roots_of_monic hm
  rw [hs,ht,hu] at factor
  have pq : p = quart a b c d := by simpa [quart,mul_assoc] using factor
  have longest {x y z : ℂ} (eqn : p = quart x y z d)
      (hx : x ∈ p.roots) (hy : y ∈ p.roots) (hz : z ∈ p.roots)
      (cx : x ∈ connectedComponentIn {v : ℂ | ‖p.eval v‖ < 1} o)
      (cy : y ∈ connectedComponentIn {v : ℂ | ‖p.eval v‖ < 1} o)
      (h₁ : ‖z-x‖ ≤ ‖y-x‖) (h₂ : ‖z-y‖ ≤ ‖y-x‖) :
      maxBoundaryLength (X^4-1) < maxBoundaryLength p := by
    have joined : y ∈ connectedComponentIn {v : ℂ | ‖p.eval v‖ < 1} x :=
      (connectedComponentIn_eq cx) ▸ cy
    rw [eqn] at joined ⊢
    exact triangle_diameter (unit _ hx) (unit _ hy) (unit _ hz) (unit _ hd') h₁ h₂ joined
  by_cases ab : ‖c-a‖ ≤ ‖b-a‖
  · by_cases bc : ‖c-b‖ ≤ ‖b-a‖
    · exact longest pq ha hb hc ca cb ab bc
    · apply longest (x := b) (y := c) (z := a) (by rw [pq]; unfold quart; ring) hb hc ha cb cc
      · rw [norm_sub_rev]; exact le_of_not_ge bc
      · rw [norm_sub_rev]; exact ab.trans (le_of_not_ge bc)
  · by_cases bc : ‖c-b‖ ≤ ‖c-a‖
    · apply longest (x := a) (y := c) (z := b) (by rw [pq]; unfold quart; ring) ha hc hb ca cc
      · exact le_of_not_ge ab
      · rwa [norm_sub_rev]
    · apply longest (x := b) (y := c) (z := a) (by rw [pq]; unfold quart; ring) hb hc ha cb cc
      · rw [norm_sub_rev]; exact (le_of_not_ge ab).trans (le_of_not_ge bc)
      · rw [norm_sub_rev]; exact le_of_not_ge bc

end Quartic1044

/- Checked interval certificates for near pairs in a quartic. Coordinates have unit 1/128.
The table only supplies candidate crosses and subdivision points. Author: GreatL. -/
namespace QuarticCover1044

def Good (v m n x y : ℝ) : Prop :=
  ((x^2-v^2)^2+2*y^2*(x^2+v^2)+y^4) *
    (128+Real.sqrt ((x+m)^2+(y+n)^2))^4 < 128^8

def HasCross (v m n : ℝ) : Prop :=
  ∃ X Y l r b t : ℝ, 0 < l ∧ 0 < r ∧ 0 < b ∧ 0 < t ∧
    356 ≤ (Real.sqrt (r^2+t^2)+Real.sqrt (r^2+b^2))+
      (Real.sqrt (l^2+t^2)+Real.sqrt (l^2+b^2)) ∧
    (∀ x ∈ Set.Icc (X-l) (X+r), Good v m n x Y) ∧
    (∀ y ∈ Set.Icc (Y-b) (Y+t), Good v m n X y)

private structure I where
  lo : ℤ
  hi : ℤ
private def I.mem (a : I) (x : ℝ) : Prop := (a.lo:ℝ) ≤ x ∧ x ≤ a.hi
private def I.add (a b : I) : I := ⟨a.lo+b.lo,a.hi+b.hi⟩
private def I.sub (a b : I) : I := ⟨a.lo-b.hi,a.hi-b.lo⟩
private def I.sq (a : I) : I :=
  ⟨(max 0 (max a.lo (-a.hi)))^2,max (a.lo^2) (a.hi^2)⟩
private lemma I.add_mem {a b : I} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x+y) := by
  obtain ⟨h,k⟩ := hx; obtain ⟨h',k'⟩ := hy
  simp only [I.mem,I.add,Int.cast_add]; constructor <;> linarith
private lemma I.sub_mem {a b : I} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.sub b).mem (x-y) := by
  obtain ⟨h,k⟩ := hx; obtain ⟨h',k'⟩ := hy
  simp only [I.mem,I.sub,Int.cast_sub]; constructor <;> linarith
private lemma I.sq_mem {a : I} {x : ℝ} (hx : a.mem x) : a.sq.mem (x^2) := by
  obtain ⟨h,k⟩ := hx
  simp only [I.mem,I.sq,Int.cast_pow,Int.cast_max,Int.cast_zero,Int.cast_neg]
  constructor
  · rw [← sq_abs x]
    apply pow_le_pow_left₀ (le_max_left _ _) _ 2
    exact max_le (abs_nonneg x) (max_le (h.trans (le_abs_self _))
      ((neg_le_neg k).trans (neg_le_abs _)))
  · by_cases pos : 0 ≤ x
    · exact (pow_le_pow_left₀ pos k 2).trans (le_max_right _ _)
    · apply le_trans _ (le_max_left _ _)
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ -x-(a.lo:ℝ))]

private structure Box where
  v : I
  m : I
  n : I
private def Box.mem (C : Box) (v m n : ℝ) := C.v.mem v ∧ C.m.mem m ∧ C.n.mem n
private def rect (C : Box) (x y : I) : Bool :=
  let xx := x.sq
  let yy := y.sq
  let vv := C.v.sq
  let pair := (xx.sub vv).sq.hi+2*yy.hi*(xx.hi+vv.hi)+yy.hi^2
  let rad := Int.sqrt ((x.add C.m).sq.hi+(y.add C.n).sq.hi)+1
  decide (pair*(128+rad)^4 < 128^8)

private lemma floor_sqrt (k : ℤ) (hk : 0 ≤ k) :
    (Int.sqrt k : ℝ)^2 ≤ k ∧ (k:ℝ) < ((Int.sqrt k:ℝ)+1)^2 := by
  lift k to ℕ using hk
  simp only [Int.sqrt_natCast,Int.cast_natCast]
  constructor
  · exact_mod_cast Nat.sqrt_le' k
  · exact_mod_cast Nat.lt_succ_sqrt' k

private lemma rect_sound {C : Box} {X Y : I} {v m n x y : ℝ}
    (hC : C.mem v m n) (hx : X.mem x) (hy : Y.mem y) (h : rect C X Y = true) :
    Good v m n x y := by
  obtain ⟨hv,hm,hn⟩ := hC
  let K := (X.add C.m).sq.hi+(Y.add C.n).sq.hi
  have rad : (x+m)^2+(y+n)^2 ≤ (K:ℝ) := by
    dsimp [K]; push_cast
    exact add_le_add (I.sq_mem (I.add_mem hx hm)).2 (I.sq_mem (I.add_mem hy hn)).2
  have hk : 0 ≤ K := by exact_mod_cast (le_trans (by positivity) rad : (0:ℝ) ≤ K)
  have rbound : Real.sqrt ((x+m)^2+(y+n)^2) ≤ (Int.sqrt K:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by have := (show (0:ℝ) ≤ Int.sqrt K by exact_mod_cast Int.sqrt_nonneg K); linarith,
      rad.trans (floor_sqrt K hk).2.le⟩
  have xd := (I.sq_mem hx).2
  have yd := (I.sq_mem hy).2
  have vd := (I.sq_mem hv).2
  have diff := (I.sq_mem (I.sub_mem (I.sq_mem hx) (I.sq_mem hv))).2
  unfold rect at h
  simp only [decide_eq_true_eq] at h
  change _ * (128+(Int.sqrt K+1))^4 < (128:ℤ)^8 at h
  have H := (Int.cast_lt (R := ℝ)).mpr h
  push_cast at H
  unfold Good
  rw [show (128:ℝ)^8=72057594037927936 by norm_num]
  have rb := pow_le_pow_left₀ (show 0 ≤ 128+Real.sqrt ((x+m)^2+(y+n)^2) by positivity) (show 128+_ ≤ 128+((Int.sqrt K:ℝ)+1) by linarith only [rbound]) 4
  refine lt_of_le_of_lt (mul_le_mul ?_ rb
    (by positivity) ?_) H
  · rw [show y^4=(y^2)^2 by ring]
    gcongr
    nlinarith only [yd,sq_nonneg y]
  · have hn₁ : (0:ℝ) ≤ (X.sq.sub C.v.sq).sq.hi := (sq_nonneg _).trans diff
    have hn₂ : (0:ℝ) ≤ Y.sq.hi := (sq_nonneg _).trans yd
    have hn₃ : (0:ℝ) ≤ X.sq.hi := (sq_nonneg _).trans xd
    have hn₄ : (0:ℝ) ≤ C.v.sq.hi := (sq_nonneg _).trans vd
    positivity

private def strip (test : I → Bool) (s : ℤ) : ℕ → Bool
  | 0 => true
  | k+1 => test ⟨s,s+4⟩ && strip test (s+4) k

private lemma strip_sound {P : ℝ → Prop} {test : I → Bool}
    (ok : ∀ J : I, test J = true → ∀ x, J.mem x → P x) (s : ℤ) (k : ℕ)
    (hk : 0 < k) (checked : strip test s k = true) :
    ∀ x ∈ Set.Icc (s:ℝ) ((s:ℝ)+4*k), P x := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [strip,Bool.and_eq_true] at checked
    intro x hx
    by_cases h : x ≤ (s:ℝ)+4
    · apply ok _ checked.1 x
      simpa [I.mem] using And.intro hx.1 h
    · obtain ⟨hl,hr⟩ := hx
      push_cast at hr
      have pos : 0 < k := by
        by_contra! he
        have eq : k = 0 := by omega
        rw [eq] at hr; norm_num at hr; linarith
      apply ih (s+4) pos checked.2 x
      constructor <;> push_cast <;> linarith

private structure Cross where
  x : ℤ
  y : ℤ
  l : ℕ
  r : ℕ
  b : ℕ
  t : ℕ
private def arm (k : ℕ) : ℤ := 4*(k:ℤ)
private def diag (a b : ℕ) := Int.sqrt ((arm a)^2+(arm b)^2)
private def crossOK (C : Box) (w : Cross) : Bool :=
  decide (0 < w.l ∧ 0 < w.r ∧ 0 < w.b ∧ 0 < w.t ∧
    356 ≤ (diag w.r w.t+diag w.r w.b)+(diag w.l w.t+diag w.l w.b)) &&
  strip (fun J => rect C J ⟨w.y,w.y⟩) (w.x-arm w.l) (w.l+w.r) &&
  strip (fun J => rect C ⟨w.x,w.x⟩ J) (w.y-arm w.b) (w.b+w.t)

private lemma diagonal (a b : ℕ) : (diag a b:ℝ) ≤ Real.sqrt ((arm a:ℝ)^2+(arm b:ℝ)^2) := by
  have h := (floor_sqrt ((arm a)^2+(arm b)^2) (by positivity)).1
  push_cast at h
  apply Real.le_sqrt_of_sq_le
  exact h

private lemma cross_sound {C : Box} {w : Cross} {v m n : ℝ} (hC : C.mem v m n)
    (h : crossOK C w = true) : HasCross v m n := by
  simp only [crossOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,hr,hb,ht,span⟩,horizontal⟩,vertical⟩ := h
  refine ⟨w.x,w.y,arm w.l,arm w.r,arm w.b,arm w.t,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold arm; positivity
  · unfold arm; positivity
  · unfold arm; positivity
  · unfold arm; positivity
  · have sp := (Int.cast_le (R := ℝ)).mpr span
    push_cast at sp
    linarith only [sp,diagonal w.r w.t,diagonal w.r w.b,diagonal w.l w.t,diagonal w.l w.b]
  · have H := strip_sound (P := fun x => Good v m n x w.y)
      (fun J hJ x hx => rect_sound hC hx (show (⟨w.y,w.y⟩:I).mem w.y from ⟨le_rfl,le_rfl⟩) hJ)
      _ _ (by omega) horizontal
    convert H using 2; unfold arm; push_cast; ring
  · have H := strip_sound (P := fun y => Good v m n w.x y)
      (fun J hJ y hy => rect_sound hC (show (⟨w.x,w.x⟩:I).mem w.x from ⟨le_rfl,le_rfl⟩) hy hJ)
      _ _ (by omega) vertical
    convert H using 2; unfold arm; push_cast; ring

private inductive Axis | v | m | n
private def Box.left (C : Box) (i : Axis) (k : ℤ) : Box :=
  match i with
  | .v => {C with v.hi := k}
  | .m => {C with m.hi := k}
  | .n => {C with n.hi := k}
private def Box.right (C : Box) (i : Axis) (k : ℤ) : Box :=
  match i with
  | .v => {C with v.lo := k}
  | .m => {C with m.lo := k}
  | .n => {C with n.lo := k}
private inductive Tree
  | out
  | cross (w : Cross)
  | cut (i : Axis) (k : ℤ) (left right : Tree)
private def Tree.ok (C : Box) : Tree → Bool
  | .out => decide (0 ≤ C.v.lo ∧ 0 ≤ C.m.lo ∧ 0 ≤ C.n.lo ∧
      128^2 < (C.v.lo+C.m.lo)^2+C.n.lo^2)
  | .cross w => crossOK C w
  | .cut i k l r => l.ok (C.left i k) && r.ok (C.right i k)
private lemma tree_sound {v m n : ℝ} (disk : (v+m)^2+n^2 ≤ 128^2)
    (T : Tree) {C : Box} (h : C.mem v m n) (checked : T.ok C = true) : HasCross v m n := by
  induction T generalizing C with
  | out =>
    simp only [Tree.ok,decide_eq_true_eq] at checked
    obtain ⟨hv,hm,hn,hh⟩ := checked
    have hcast := (Int.cast_lt (R := ℝ)).mpr hh
    push_cast at hcast
    obtain ⟨⟨vl,_⟩,⟨ml,_⟩,⟨nl,_⟩⟩ := h
    have pos : (0:ℝ) ≤ (C.v.lo:ℝ)+(C.m.lo:ℝ) := by exact_mod_cast add_nonneg hv hm
    have np : (0:ℝ) ≤ (C.n.lo:ℝ) := by exact_mod_cast hn
    linarith [pow_le_pow_left₀ pos (add_le_add vl ml) 2,pow_le_pow_left₀ np nl 2]
  | cross w => exact cross_sound h checked
  | cut i k l r ih₁ ih₂ =>
    simp only [Tree.ok,Bool.and_eq_true] at checked
    obtain ⟨⟨vl,vh⟩,⟨ml,mh⟩,⟨nl,nh⟩⟩ := h
    cases i
    · rcases le_total v (k:ℝ) with h|h
      · exact ih₁ (C := C.left .v k) ⟨⟨vl,h⟩,⟨ml,mh⟩,nl,nh⟩ checked.1
      · exact ih₂ (C := C.right .v k) ⟨⟨h,vh⟩,⟨ml,mh⟩,nl,nh⟩ checked.2
    · rcases le_total m (k:ℝ) with h|h
      · exact ih₁ (C := C.left .m k) ⟨⟨vl,vh⟩,⟨ml,h⟩,nl,nh⟩ checked.1
      · exact ih₂ (C := C.right .m k) ⟨⟨vl,vh⟩,⟨h,mh⟩,nl,nh⟩ checked.2
    · rcases le_total n (k:ℝ) with h|h
      · exact ih₁ (C := C.left .n k) ⟨⟨vl,vh⟩,⟨ml,mh⟩,nl,h⟩ checked.1
      · exact ih₂ (C := C.right .n k) ⟨⟨vl,vh⟩,⟨ml,mh⟩,h,nh⟩ checked.2

private def table : Tree :=
  (.cut .m 64
    (.cut .n 64
      (.cut .v 35
        (.cross ⟨-24,-16,12,21,13,17⟩)
        (.cut .m 32
          (.cut .n 32
            (.cross ⟨-48,-4,8,31,11,11⟩)
            (.cross ⟨-56,8,5,32,15,6⟩))
          (.cross ⟨-56,0,7,31,13,8⟩)))
      (.cut .v 35
        (.cut .m 32
          (.cut .n 96
            (.cross ⟨-20,8,11,20,25,9⟩)
            (.cut .v 17
              (.cross ⟨-16,0,11,18,23,12⟩)
              (.cut .m 16
                (.cut .n 112
                  (.cross ⟨-8,-4,14,18,26,12⟩)
                  (.cut .v 26
                    (.cross ⟨-12,4,12,18,24,10⟩)
                    (.cross ⟨-12,0,13,19,21,10⟩)))
                (.cut .n 112
                  (.cross ⟨-28,8,9,22,28,8⟩)
                  (.cut .v 26
                    (.cross ⟨-24,-4,10,21,21,12⟩)
                    (.cross ⟨-24,8,10,21,22,8⟩))))))
          (.cut .n 96
            (.cross ⟨-40,4,7,24,22,9⟩)
            (.cut .v 17
              (.cut .m 48
                (.cross ⟨-28,-8,9,21,19,13⟩)
                (.cut .n 112
                  (.cross ⟨-40,-4,7,24,21,11⟩)
                  (.cut .v 8
                    (.cut .m 56
                      (.cut .n 120
                        (.cross ⟨-24,-16,11,20,18,16⟩)
                        .out)
                      (.cut .n 120
                        (.cross ⟨-32,4,8,21,22,10⟩)
                        .out))
                    (.cut .m 56
                      (.cut .n 120
                        (.cross ⟨-36,-12,8,23,19,13⟩)
                        .out)
                      .out))))
              (.cut .m 48
                (.cut .n 112
                  (.cross ⟨-40,0,7,25,25,9⟩)
                  (.cut .v 26
                    (.cut .m 40
                      (.cross ⟨-24,0,10,20,21,11⟩)
                      (.cut .n 120
                        (.cross ⟨-36,8,7,23,24,8⟩)
                        .out))
                    (.cut .m 40
                      (.cross ⟨-20,8,11,20,22,8⟩)
                      .out)))
                (.cut .n 112
                  (.cross ⟨-48,4,5,26,21,7⟩)
                  .out)))))
        (.cut .m 32
          (.cut .n 96
            (.cut .v 53
              (.cross ⟨-16,8,14,21,24,6⟩)
              (.cross ⟨-16,-4,16,23,18,3⟩))
            (.cut .v 53
              (.cut .m 16
                (.cut .n 112
                  (.cross ⟨-8,8,15,19,25,5⟩)
                  (.cut .v 44
                    (.cut .m 8
                      (.cut .n 120
                        (.cross ⟨-8,4,15,19,23,8⟩)
                        (.cut .v 39
                          (.cross ⟨-12,0,14,20,20,9⟩)
                          (.cross ⟨0,8,17,17,21,6⟩)))
                      (.cut .n 120
                        (.cross ⟨-16,4,13,21,23,8⟩)
                        (.cut .v 39
                          (.cross ⟨-16,-4,13,21,19,10⟩)
                          .out)))
                    (.cut .m 8
                      (.cut .n 120
                        (.cross ⟨-12,8,15,21,20,4⟩)
                        (.cut .v 48
                          (.cross ⟨-8,4,16,20,19,6⟩)
                          .out))
                      (.cut .n 120
                        (.cross ⟨-16,-4,15,22,17,8⟩)
                        .out))))
                (.cut .n 112
                  (.cross ⟨-24,0,12,23,21,8⟩)
                  (.cut .v 44
                    (.cut .m 24
                      (.cut .n 120
                        (.cross ⟨-16,12,13,20,25,6⟩)
                        .out)
                      (.cut .n 120
                        (.cross ⟨-24,0,12,22,21,9⟩)
                        .out))
                    (.cut .m 24
                      (.cut .n 120
                        (.cross ⟨-24,0,13,24,18,7⟩)
                        .out)
                      .out))))
              (.cut .m 16
                (.cut .n 112
                  (.cut .v 62
                    (.cross ⟨-8,4,18,21,18,3⟩)
                    (.cut .m 8
                      (.cross ⟨-72,-20,2,38,2,10⟩)
                      (.cut .n 104
                        (.cross ⟨-68,-8,5,38,7,8⟩)
                        (.cut .v 66
                          (.cross ⟨-68,4,4,38,10,5⟩)
                          (.cut .m 12
                            (.cut .n 108
                              (.cross ⟨-68,-16,5,38,5,10⟩)
                              .out)
                            .out)))))
                  (.cut .v 62
                    (.cut .m 8
                      (.cut .n 120
                        (.cut .v 57
                          (.cross ⟨-12,8,16,22,18,3⟩)
                          (.cross ⟨-56,4,6,34,11,5⟩))
                        .out)
                      (.cut .n 120
                        (.cut .v 57
                          (.cross ⟨-20,8,14,24,18,4⟩)
                          .out)
                        .out))
                    .out))
                (.cut .n 112
                  (.cut .v 62
                    (.cross ⟨-24,8,14,25,19,3⟩)
                    (.cut .m 24
                      (.cut .n 104
                        (.cross ⟨-68,-12,5,37,7,9⟩)
                        .out)
                      .out))
                  .out))))
          (.cut .n 96
            (.cut .v 53
              (.cross ⟨-44,4,8,27,22,8⟩)
              (.cut .m 48
                (.cut .n 80
                  (.cross ⟨-44,0,11,30,20,7⟩)
                  (.cut .v 62
                    (.cross ⟨-40,8,11,29,25,5⟩)
                    (.cut .m 40
                      (.cross ⟨-36,-12,13,29,19,8⟩)
                      .out)))
                (.cut .n 80
                  (.cut .v 62
                    (.cross ⟨-60,-4,8,34,19,9⟩)
                    (.cut .m 56
                      (.cross ⟨-64,-8,8,36,17,10⟩)
                      .out))
                  .out)))
            (.cut .v 53
              (.cut .m 48
                (.cut .n 112
                  (.cross ⟨-40,8,8,26,21,6⟩)
                  .out)
                (.cut .n 112
                  (.cross ⟨-48,-8,7,28,15,10⟩)
                  .out))
              .out)))))
    (.cut .n 64
      (.cut .v 35
        (.cut .m 96
          (.cut .n 32
            (.cross ⟨-40,-12,14,24,12,16⟩)
            (.cross ⟨-28,-20,15,20,12,17⟩))
          (.cut .n 32
            (.cut .v 17
              (.cross ⟨8,-16,26,10,10,17⟩)
              (.cross ⟨-36,-12,15,22,10,15⟩))
            (.cut .v 17
              (.cut .m 112
                (.cross ⟨0,-40,23,10,6,23⟩)
                (.cut .n 48
                  (.cross ⟨0,-20,22,12,10,18⟩)
                  (.cut .v 8
                    (.cut .m 120
                      (.cross ⟨0,-24,21,12,10,19⟩)
                      .out)
                    .out)))
              (.cut .m 112
                (.cut .n 48
                  (.cross ⟨16,-32,30,7,5,19⟩)
                  (.cross ⟨-48,-20,10,25,11,15⟩))
                .out))))
        (.cut .m 96
          (.cut .n 32
            (.cut .v 53
              (.cross ⟨-44,-8,14,27,12,14⟩)
              (.cut .m 80
                (.cross ⟨-68,0,9,36,13,10⟩)
                .out))
            (.cut .v 53
              (.cross ⟨-80,-8,3,36,13,7⟩)
              (.cut .m 80
                (.cut .n 48
                  (.cut .v 62
                    (.cross ⟨-72,4,7,37,17,8⟩)
                    .out)
                  (.cut .v 62
                    (.cross ⟨-72,0,6,37,18,8⟩)
                    .out))
                .out)))
          .out))
      (.cut .v 35
        (.cut .m 96
          (.cut .n 96
            (.cut .v 17
              (.cut .m 80
                (.cross ⟨-44,8,6,24,23,8⟩)
                (.cut .n 80
                  (.cross ⟨-4,-44,21,11,7,24⟩)
                  (.cut .v 8
                    (.cut .m 88
                      (.cross ⟨-28,-16,12,20,16,16⟩)
                      (.cut .n 88
                        (.cross ⟨-20,-32,15,17,11,21⟩)
                        (.cut .v 4
                          (.cut .m 92
                            (.cross ⟨-20,-20,14,18,14,18⟩)
                            (.cut .n 92
                              (.cross ⟨-20,-20,14,18,14,18⟩)
                              .out))
                          (.cut .m 92
                            (.cross ⟨-16,-20,15,17,14,18⟩)
                            .out))))
                    (.cut .m 88
                      (.cross ⟨-44,-20,8,24,15,15⟩)
                      (.cut .n 88
                        (.cross ⟨-28,-20,13,20,14,17⟩)
                        .out)))))
              (.cut .m 80
                (.cross ⟨-64,4,2,30,21,4⟩)
                (.cut .n 80
                  (.cross ⟨-68,4,2,31,19,4⟩)
                  (.cut .v 26
                    (.cut .m 88
                      (.cross ⟨-64,4,2,30,20,4⟩)
                      .out)
                    .out))))
            (.cut .v 17
              (.cut .m 80
                (.cut .n 112
                  (.cut .v 8
                    (.cut .m 72
                      (.cross ⟨-40,8,6,23,23,8⟩)
                      (.cut .n 104
                        (.cross ⟨-52,12,3,26,24,5⟩)
                        (.cut .v 4
                          (.cut .m 76
                            (.cross ⟨-12,-24,14,16,14,19⟩)
                            .out)
                          .out)))
                    (.cut .m 72
                      (.cross ⟨-40,12,6,23,23,7⟩)
                      (.cut .n 104
                        (.cross ⟨-52,12,3,26,23,5⟩)
                        .out)))
                  .out)
                (.cut .n 112
                  (.cut .v 8
                    (.cut .m 88
                      (.cut .n 104
                        (.cross ⟨-12,-20,15,16,14,18⟩)
                        .out)
                      .out)
                    .out)
                  .out))
              (.cut .m 80
                (.cut .n 112
                  (.cut .v 26
                    (.cut .m 72
                      (.cross ⟨-44,4,6,25,21,8⟩)
                      .out)
                    .out)
                  .out)
                .out)))
          (.cut .n 96
            (.cut .v 17
              (.cut .m 112
                (.cut .n 80
                  (.cut .v 8
                    (.cut .m 104
                      (.cross ⟨4,-36,22,10,8,22⟩)
                      (.cut .n 72
                        (.cross ⟨-4,-28,20,13,10,20⟩)
                        (.cut .v 4
                          (.cut .m 108
                            (.cross ⟨-24,-16,14,19,14,17⟩)
                            .out)
                          .out)))
                    (.cut .m 104
                      (.cross ⟨-8,-36,19,13,8,22⟩)
                      .out))
                  (.cut .v 8
                    (.cut .m 104
                      (.cut .n 88
                        (.cross ⟨-16,-16,15,17,14,17⟩)
                        .out)
                      .out)
                    .out))
                .out)
              .out)
            .out))
        (.cut .m 96
          (.cut .n 96
            (.cut .v 53
              (.cut .m 80
                (.cross ⟨-60,0,5,31,18,7⟩)
                .out)
              .out)
            .out)
          .out))))
    
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
/-- The finite subdivision covers every normalized near pair in the closed unit disk. -/
theorem near_pair_cover {v m n : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 71)
    (hm : 0 ≤ m) (hm' : m ≤ 128) (hn : 0 ≤ n) (hn' : n ≤ 128)
    (hdisk : (v+m)^2+n^2 ≤ 128^2) : HasCross v m n := by
  apply tree_sound hdisk table (C := ⟨⟨0,71⟩,⟨0,128⟩,⟨0,128⟩⟩)
  · exact ⟨⟨by simpa using hv,by simpa using hv'⟩,⟨by simpa using hm,by simpa using hm'⟩,
      by simpa using hn,by simpa using hn'⟩
  · decide +kernel

end QuarticCover1044

/- The fixed-degree-four Erdős 1044 theorem, including equality. Author: GreatL. -/
namespace Quartic1044
open Polynomial Set Erdos1044
open scoped ENNReal

private noncomputable def pt (m n x y : ℝ) : ℂ := ⟨(m+x)/128,(n+y)/128⟩

private lemma good_product {v m n x y : ℝ} (h : QuarticCover1044.Good v m n x y) :
    let z := pt m n x y
    ‖z-pt m n v 0‖*‖z-pt m n (-v) 0‖*(1+‖z‖)^2 < 1 := by
  let z := pt m n x y
  let A := ‖z-pt m n v 0‖
  let B := ‖z-pt m n (-v) 0‖
  have e₁ : 128^2*A^2 = (x-v)^2+y^2 := by
    dsimp only [A,z]; rw [Complex.sq_norm]; simp [pt,Complex.normSq_apply]; ring
  have e₂ : 128^2*B^2 = (x+v)^2+y^2 := by
    dsimp only [B,z]; rw [Complex.sq_norm]; simp [pt,Complex.normSq_apply]; ring
  have normZ : 128*‖z‖ = Real.sqrt ((x+m)^2+(y+n)^2) := by
    symm
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    rw [show 128*‖z‖*(128*‖z‖) = 128^2*‖z‖^2 by ring,Complex.sq_norm]
    simp [z,pt,Complex.normSq_apply]; ring
  have pair : 128^4*(A*B)^2 = (x^2-v^2)^2+2*y^2*(x^2+v^2)+y^4 := by
    calc
      _ = (128^2*A^2)*(128^2*B^2) := by ring
      _ = _ := by rw [e₁,e₂]; ring
  unfold QuarticCover1044.Good at h
  rw [← pair,← normZ] at h
  change A*B*(1+‖z‖)^2 < 1
  by_contra! hh
  have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hh 2
  nlinarith only [h,H]

private lemma use_cross {p : ℂ[X]} (hd : p.natDegree = 4) (E : ℂ ≃ᵢ ℂ)
    {v m n : ℝ} (cross : QuarticCover1044.HasCross v m n)
    (inside : ∀ x y, QuarticCover1044.Good v m n x y → ‖p.eval (E (pt m n x y))‖ < 1) :
    maxBoundaryLength (X^4-1) < maxBoundaryLength p := by
  obtain ⟨X,Y,l,r,b,t,hl,hr,hb,ht,span,hx,hy⟩ := cross
  let F := (Cubic1044.axisIsometry (pt m n X Y) 1 norm_one).trans E
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  let U := connectedComponentIn S (F 0)
  have horiz (u : ℝ) : F (u:ℂ) = E (pt m n (X+128*u) Y) := by
    apply congrArg E
    change pt m n X Y + 1*(u:ℂ) = _
    apply Complex.ext <;> simp [pt]; ring
  have vert (u : ℝ) : F ((u:ℂ)*Complex.I) = E (pt m n X (Y+128*u)) := by
    apply congrArg E
    change pt m n X Y + 1*((u:ℂ)*Complex.I) = _
    apply Complex.ext <;> simp [pt]; ring
  have incl (f : ℝ → ℂ) (cf : Continuous f) (fz : f 0 = 0) {a b : ℝ}
      (ha : a ≤ 0) (hb : 0 ≤ b) (h : ∀ u ∈ Icc a b, F (f u) ∈ S) :
      ∀ u ∈ Icc a b, f u ∈ F ⁻¹' U := by
    let g := F ∘ f
    have sub : g '' Icc a b ⊆ S := by rintro _ ⟨x,hx,rfl⟩; exact h x hx
    exact fun u hu => (isPreconnected_Icc.image g (F.continuous.comp cf).continuousOn).subset_connectedComponentIn
      ⟨0,⟨ha,hb⟩,by simp [g,fz]⟩ sub ⟨u,hu,rfl⟩
  have hH : ∀ u ∈ Icc (-(l/128)) (r/128), (u:ℂ) ∈ F ⁻¹' U := by
    apply incl _ Complex.continuous_ofReal (by simp) (by linarith) (by linarith)
    intro u hu
    rw [horiz]; exact inside _ _ (hx _ ⟨by linarith [hu.1],by linarith [hu.2]⟩)
  have hV : ∀ u ∈ Icc (-(b/128)) (t/128), (u:ℂ)*Complex.I ∈ F ⁻¹' U := by
    apply incl (fun u : ℝ => (u:ℂ)*Complex.I) (by fun_prop) (by simp) (by linarith) (by linarith)
    intro u hu
    rw [vert]; exact inside _ _ (hy _ ⟨by linarith [hu.1],by linarith [hu.2]⟩)
  have op : IsOpen S := isOpen_lt p.continuous.norm continuous_const
  have bounded : Bornology.IsBounded S := by
    apply ((p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp (by omega))).isCompact_preimage
      (isCompact_closedBall (0:ℂ) 1)).isBounded.subset
    intro z hz
    exact Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using (show ‖p.eval z‖ < 1 from hz).le)
  have H := Cubic1044.asymmetric_cross_length (op.connectedComponentIn.preimage F.continuous)
    (F.isometry.antilipschitz.isBounded_preimage (bounded.subset (connectedComponentIn_subset _ _)))
    (by positivity) (by positivity) (by positivity) (by positivity) hH hV
  have scaled (a b : ℝ) : Real.sqrt ((a/128)^2+(b/128)^2) = Real.sqrt (a^2+b^2)/128 := by
    rw [show (a/128)^2+(b/128)^2=(a^2+b^2)/128^2 by ring, Real.sqrt_div (by positivity)]
    norm_num
  simp only [scaled,Cubic1044.length_frontier_preimage] at H
  have ctr : F 0 ∈ S := by
    have h := horiz 0
    simp only [Complex.ofReal_zero,mul_zero,add_zero] at h
    rw [h]; exact inside _ _ (hx _ ⟨by linarith,by linarith⟩)
  apply model_lt_1387_div_500.trans_le
  exact (ENNReal.ofReal_le_ofReal (by linarith only [span])).trans
    (H.trans (le_iSup_of_le (F 0) (le_iSup_of_le ctr le_rfl)))

private noncomputable def flip (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1) : ℂ ≃ᵢ ℂ :=
  let f (z : ℂ) : ℂ := ⟨s*z.re,t*z.im⟩
  have inv (z : ℂ) : f (f z) = z := by
    apply Complex.ext
    · change s*(s*z.re)=_; linear_combination z.re*hs
    · change t*(t*z.im)=_; linear_combination z.im*ht
  { toEquiv := ⟨f,f,inv,inv⟩
    isometry_toFun := Isometry.of_dist_eq fun z w => by
      rw [dist_eq_norm,dist_eq_norm]
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,f]
      linear_combination (z.re-w.re)^2*hs + (z.im-w.im)^2*ht }

private lemma signedAbs (a : ℝ) : ∃ s : ℝ, (s=1 ∨ s= -1) ∧ s*|a|=a := by
  by_cases h : 0 ≤ a
  · exact ⟨1,Or.inl rfl,by simp [abs_of_nonneg h]⟩
  · exact ⟨-1,Or.inr rfl,by simp [abs_of_neg (lt_of_not_ge h)]⟩

private theorem near_pair {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hne : b ≠ a) (hnear : 64*‖b-a‖ ≤ 71) :
    maxBoundaryLength (X^4-1) < maxBoundaryLength (quart a b c d) := by
  let D := ‖b-a‖
  have pos : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let u := (b-a)/(D:ℂ)
  have hu : ‖u‖ = 1 := by simp [u,D,sub_ne_zero.mpr hne]
  have un : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have diff : u*(D:ℂ) = b-a := div_mul_cancel₀ _ (by exact_mod_cast pos.ne')
  let g := ((a+b)/2)/u
  have mid : u*g=(a+b)/2 := by dsimp only [g]; rw [mul_comm,div_mul_cancel₀ _ un]
  have A : u*(g-(D:ℂ)/2) = a := by linear_combination mid-diff/2
  have B : u*(g+(D:ℂ)/2) = b := by linear_combination mid+diff/2
  let M := 128*|g.re|
  let N := 128*|g.im|
  let v := 64*D
  have gnorm : ‖g‖ ≤ 1 := by
    have eq := congrArg norm mid
    change ‖u*g‖=‖(a+b)/2‖ at eq
    simp only [norm_mul,hu,one_mul] at eq
    have half : ‖(a+b)/2‖ = ‖a+b‖/2 := by simp
    rw [half] at eq
    linarith [norm_add_le a b]
  have m0 : 0 ≤ M := by dsimp [M]; positivity
  have n0 : 0 ≤ N := by dsimp [N]; positivity
  have m1 : M ≤ 128 := by dsimp [M]; linarith [Complex.abs_re_le_norm g]
  have n1 : N ≤ 128 := by dsimp [N]; linarith [Complex.abs_im_le_norm g]
  have disk : (v+M)^2+N^2 ≤ 128^2 := by
    have an : ‖g-(D:ℂ)/2‖ ≤ 1 := by simpa only [← A,norm_mul,hu,one_mul] using ha
    have bn : ‖g+(D:ℂ)/2‖ ≤ 1 := by simpa only [← B,norm_mul,hu,one_mul] using hb
    have a2 := pow_le_pow_left₀ (norm_nonneg _) an 2
    have b2 := pow_le_pow_left₀ (norm_nonneg _) bn 2
    rw [show (D:ℂ)/2 = ((D/2:ℝ):ℂ) by push_cast; rfl] at a2 b2
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,
      Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,add_zero,one_pow] at a2 b2
    dsimp only [v,M,N]; rw [mul_pow (128:ℝ) |g.im|,sq_abs]
    rcases le_total 0 g.re with h|h
    · rw [abs_of_nonneg h]; nlinarith only [b2]
    · rw [abs_of_nonpos h]; nlinarith only [a2]
  obtain ⟨s,hsg,hs⟩ := signedAbs g.re
  obtain ⟨t,htg,ht⟩ := signedAbs g.im
  have hs2 : s^2=1 := by rcases hsg with h|h <;> rw [h] <;> norm_num
  have ht2 : t^2=1 := by rcases htg with h|h <;> rw [h] <;> norm_num
  let E := (flip s t hs2 ht2).trans (Cubic1044.axisIsometry 0 u hu)
  have ec (x y : ℝ) : E (pt M N x y) = u*(g+(⟨s*x/128,t*y/128⟩:ℂ)) := by
    change 0+u*(⟨s*((M+x)/128),t*((N+y)/128)⟩:ℂ) = _
    rw [zero_add]; congr 1
    apply Complex.ext
    · change s*((M+x)/128) = g.re+s*x/128
      dsimp [M]; linear_combination hs
    · change t*((N+y)/128) = g.im+t*y/128
      dsimp [N]; linear_combination ht
  have root (k : ℝ) : E (pt M N (k*v) 0) = u*(g+((s*k*D/2:ℝ):ℂ)) := by
    rw [ec]; congr 2
    apply Complex.ext <;> simp [v]; ring
  have ea : E (pt M N (s*v) 0) = b := by
    rw [root,show s*s*D/2 = D/2 by linear_combination (D/2)*hs2]
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using B
  have eb : E (pt M N ((-s)*v) 0) = a := by
    rw [root,show s*(-s)*D/2 = -(D/2) by linear_combination -(D/2)*hs2]
    simpa only [Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,sub_eq_add_neg] using A
  have e0 : E 0 = 0 := by
    change 0+u*(⟨s*0,t*0⟩:ℂ)=0
    rw [mul_zero,mul_zero,show (⟨0,0⟩:ℂ)=0 from rfl,mul_zero,zero_add]
  have ison (z w : ℂ) : ‖E z-E w‖ = ‖z-w‖ := by simpa only [dist_eq_norm] using E.isometry.dist_eq z w
  apply use_cross (degree_quart ..) E (QuarticCover1044.near_pair_cover (v := v) (m := M) (n := N)
    (by dsimp only [v]; positivity) hnear m0 m1 n0 n1 disk)
  intro x y good
  let z := pt M N x y
  have pair : ‖E z-a‖*‖E z-b‖ = ‖z-pt M N v 0‖*‖z-pt M N (-v) 0‖ := by
    rw [← ea,← eb,ison,ison]
    rcases hsg with h|h <;> simp [h,mul_comm]
  have hnorm : ‖E z‖ = ‖z‖ := by simpa only [e0,sub_zero] using ison z 0
  have other {q : ℂ} (hq : ‖q‖ ≤ 1) : ‖E z-q‖ ≤ 1+‖z‖ := by linarith [norm_sub_le (E z) q]
  change ‖(quart a b c d).eval (E z)‖ < 1
  rw [norm_quart,pair]
  apply lt_of_le_of_lt _ (good_product good)
  change _ ≤ ‖z-pt M N v 0‖*‖z-pt M N (-v) 0‖*(1+‖z‖)^2
  rw [sq,mul_assoc _ ‖E z-c‖]
  gcongr <;> exact other (by assumption)

private theorem paired {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hd : ‖d‖ ≤ 1) (hne : b ≠ a)
    (joined : b ∈ connectedComponentIn {z : ℂ | ‖(quart a b c d).eval z‖ < 1} a) :
    maxBoundaryLength (X^4-1) < maxBoundaryLength (quart a b c d) := by
  by_cases near : 64*‖b-a‖ ≤ 71
  · exact near_pair ha hb hc hd hne near
  by_cases far : 5/4 ≤ ‖b-a‖
  · exact quartic_distant_pair ha hb hc hd far (by simpa only [norm_quart] using joined)
  have ball (v w : ℂ) (hv : ‖v‖ ≤ 1) (hw : ‖v-w‖ < 5/4) (z : ℂ)
      (h : dist z v ≤ 14/100) : ‖z-v‖*‖z-w‖*‖z-c‖*‖z-d‖ < 1 := by
    rw [dist_eq_norm] at h
    have bw : ‖z-w‖ ≤ 139/100 := by linarith [norm_sub_le_norm_sub_add_norm_sub z v w]
    have other {q : ℂ} (hq : ‖q‖ ≤ 1) : ‖z-q‖ ≤ 214/100 := by
      linarith [norm_sub_le_norm_sub_add_norm_sub z v q,norm_sub_le v q]
    exact (mul_le_mul (mul_le_mul (mul_le_mul h bw (norm_nonneg _) (by norm_num))
      (other hc) (norm_nonneg _) (by norm_num)) (other hd) (norm_nonneg _) (by norm_num)).trans_lt
      (by norm_num)
  apply extended_chord (degree_quart ..) (by norm_num : (0:ℝ) ≤ 14/100) hne joined
  · intro z hz
    change ‖(quart a b c d).eval z‖ < 1
    rw [norm_quart]
    exact ball a b ha (by rw [norm_sub_rev]; exact lt_of_not_ge far) z hz
  · intro z hz
    change ‖(quart a b c d).eval z‖ < 1
    rw [norm_quart,mul_comm ‖z-a‖ ‖z-b‖]
    exact ball b a hb (lt_of_not_ge far) z hz
  · linarith

/-- Every admissible quartic is either a rotated model or has strictly longer maximum boundary. -/
theorem quartic_classification {p : ℂ[X]} (hp : IsAdmissible p) (hd : p.natDegree = 4) :
    (∃ u : ℂ, ‖u‖ = 1 ∧ p = X^4-C (u^4)) ∨
    maxBoundaryLength (X^4-1) < maxBoundaryLength p := by
  classical
  by_cases nodup : p.roots.Nodup
  · by_cases inj : InjOn (connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1}) (p.rootSet ℂ)
    · exact Or.inl (by simpa only [hd] using Higher1044.rigid_of_separate_roots hp (by omega) nodup inj)
    right
    obtain ⟨n,_,w,hw,fac⟩ := hp
    have hm : p.Monic := fac ▸ monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    have unit (z : ℂ) (hz : z ∈ p.roots) : ‖z‖ ≤ 1 := by
      have eq := (isRoot_of_mem_roots hz).eq_zero
      rw [fac,eval_prod] at eq
      obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp eq
      have he : z = w i := by simpa [sub_eq_zero] using hi
      exact he ▸ hw i
    unfold InjOn at inj
    push Not at inj
    obtain ⟨a,ha,b,hb,eq,ne⟩ := inj
    have root {z : ℂ} (h : z ∈ p.rootSet ℂ) : z ∈ p.roots := by
      apply (mem_roots hm.ne_zero).mpr
      simpa using (mem_rootSet.mp h).2
    obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem (root ha)
    obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem (show b ∈ s by simpa [hs,ne.symm] using root hb)
    have size := (IsAlgClosed.splits p).natDegree_eq_card_roots
    rw [hd,hs,ht] at size
    simp only [Multiset.card_cons] at size
    obtain ⟨c,d,rfl⟩ := Multiset.card_eq_two.mp (show t.card = 2 by omega)
    have factor := (IsAlgClosed.splits p).eq_prod_roots_of_monic hm
    rw [hs,ht] at factor
    have pq : p = quart a b c d := by simpa [quart,mul_assoc] using factor
    have joined : b ∈ connectedComponentIn {z : ℂ | ‖p.eval z‖ < 1} a := by
      rw [eq]; apply mem_connectedComponentIn
      change ‖p.eval b‖ < 1
      rw [(isRoot_of_mem_roots (root hb)).eq_zero]; norm_num
    rw [pq] at joined ⊢
    exact paired (unit a (root ha)) (unit b (root hb)) (unit c (by simp [hs,ht]))
      (unit d (by simp [hs,ht])) ne.symm joined
  · exact Or.inr (quartic_repeated_strict hp hd nodup)

/-- The only fixed-degree-four minimizers are rotations of the regular inscribed square. -/
theorem quartic_equality_iff {p : ℂ[X]} (hp : IsAdmissible p) (hd : p.natDegree = 4) :
    maxBoundaryLength p = maxBoundaryLength (X^4-1) ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ p = X^4-C (u^4) := by
  constructor
  · intro eq
    exact (quartic_classification hp hd).resolve_right (by rw [eq]; exact lt_irrefl _)
  · rintro ⟨u,hu,rfl⟩
    exact Higher1044.rotated_model_length 4 hu

/-- The official fixed-degree statement specialized to degree four, without additional hypotheses. -/
theorem fixed_degree_four :
    IsLeast {L : ℝ≥0∞ | ∃ p : ℂ[X], IsAdmissible p ∧ p.natDegree = 4 ∧ maxBoundaryLength p = L}
      (maxBoundaryLength (X^4-1)) := by
  constructor
  · refine ⟨X^4-1,?_,?_,rfl⟩
    · refine ⟨4,by decide,![1,-1,Complex.I,-Complex.I],?_,?_⟩
      · intro i; fin_cases i <;> simp
      · rw [Fin.prod_univ_four]; simp
        have e : (C Complex.I)^2 = (-1:ℂ[X]) := by rw [← map_pow,Complex.I_sq]; simp
        linear_combination ((X:ℂ[X])^2-1)*e
    · simpa only [C_1] using (natDegree_X_pow_sub_C (R := ℂ) (n := 4) (r := 1))
  · rintro L ⟨p,hp,hd,rfl⟩
    rcases quartic_classification hp hd with h|h
    · exact ((quartic_equality_iff hp hd).mpr h).symm.le
    · exact h.le

end Quartic1044

open Polynomial Set Erdos1044 in
theorem OMA.solution : OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R1.H1 := by
  intro n hn small p hp hd
  have cases : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact (OMA_E1044.degree_one hp hd).symm.le
  · exact OMA_E1044.degree_two hp hd
  · exact Cubic1044.fixed_degree_three.2 ⟨p,hp,hd,rfl⟩
  · exact Quartic1044.fixed_degree_four.2 ⟨p,hp,hd,rfl⟩
