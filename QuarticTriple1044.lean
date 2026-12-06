import ConnectedDegree1044
import QuarticRepeated1044

/-! Three roots in one component of a quartic lemniscate. Author: GreatL. -/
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

#print axioms fixed_degree_four_of_three_in_component
end Quartic1044
