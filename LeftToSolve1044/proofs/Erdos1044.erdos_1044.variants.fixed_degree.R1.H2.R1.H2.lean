import OMAReductions.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R1
import Mathlib

-- Credit: @itzGreatL

open Polynomial Set

namespace Cubic1044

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

end Cubic1044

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

end Higher1044

theorem OMA.solution : OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R1.H2 := by
  intro n hn p hp hd
  dsimp only
  intro hs
  simpa only [hd] using Higher1044.boundary_eq_of_separate_roots hp (by omega) hs.1 hs.2
