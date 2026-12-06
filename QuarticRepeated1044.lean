import QuarticModel1044

/-! Strict comparison for every admissible quartic with a repeated root. Authors: GreatL. -/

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


#print axioms quartic_close_pair
#print axioms quartic_distant_pair
#print axioms quartic_repeated_strict
end Quartic1044
