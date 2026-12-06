import QuarticCrossCover1044
import QuarticTriple1044
import Higher1044

/-! The fixed-degree-four Erdős 1044 theorem, including equality. Author: GreatL. -/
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

#print axioms fixed_degree_four
#print axioms quartic_equality_iff
end Quartic1044
