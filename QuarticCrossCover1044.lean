import Mathlib

/-! Checked interval certificates for near pairs in a quartic. Coordinates have unit 1/128.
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

#print axioms near_pair_cover
end QuarticCover1044
