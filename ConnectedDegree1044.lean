import ModelPetal1044
import QuarticPetalEstimate1044

/-! A diameter criterion and the connected case in arbitrary higher degree. Author: GreatL. -/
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

#print axioms escapes_disk
#print axioms wide_sublevel
#print axioms strict_of_chord
#print axioms strict_of_roots_together
#print axioms strict_of_cluster_product
#print axioms strict_of_two_thirds_cluster
end ConnectedDegree1044
