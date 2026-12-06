import Mathlib
import FormalConjectures.ErdosProblems.«1044»

/-! Elementary certificates for the cubic fixed-degree variant of Erdős 1044. -/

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

#print axioms modelIntegral_bound
#print axioms paired_component_length
#print axioms component_vertices
#print axioms rhombus_side
#print axioms rational_comparisons
#print axioms rotated_model_length
#print axioms rigid_of_critical_values
#print axioms critical_values_of_separate_roots
#print axioms fixed_degree_three_of_estimates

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

#print axioms model_boundary_le_integral
#print axioms fixed_degree_three

end Cubic1044
