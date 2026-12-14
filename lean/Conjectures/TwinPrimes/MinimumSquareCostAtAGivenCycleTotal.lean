import Mathlib

namespace CycleSquare

def box (u : Fin 4 → ℝ) := ∀ i, u i ∈ Set.Icc (0:ℝ) 1

noncomputable def cap (u : Fin 4 → ℝ) (i : Fin 4) := u i*(1-u (i+1))

def ok (z : Fin 4 → ℝ) := ∃ u, box u ∧ ∀ i, 0 ≤ z i ∧ z i ≤ cap u i

noncomputable def S (z : Fin 4 → ℝ) := ∑ i, z i
noncomputable def Q (z : Fin 4 → ℝ) := ∑ i, z i^2

noncomputable def R (t : ℝ) := min ((1-t)^2) (max 0 (4*t-1-t^2))

noncomputable def F (s : ℝ) :=
  let t := Real.sqrt (s-1)
  if s ≤ 1 then s^2/4 else (s^2+4*t^2+2*(s-4*t)*R t+(R t)^2)/4

def P (s : ℝ) (bal : Bool) := {q : ℝ | ∃ (n : ℕ) (p : Fin n → ℝ) (z : Fin n → Fin 4 → ℝ),
  (∀ i, 0 ≤ p i ∧ ok (z i)) ∧ (∑ i, p i)=1 ∧ (∑ i, p i*S (z i))=s ∧
  (bal=true → ∀ j, (∑ i, p i*z i j)=s/4) ∧ q=(∑ i, p i*Q (z i))}

theorem tight (z : Fin 4 → ℝ) (h : ok z) : ∃ u : Fin 4 → ℝ, box u ∧ z = cap u := by
  rcases h with ⟨u,hu,hz⟩
  let A := fun i : Fin 4 =>
    {x : ℝ | ∃ y : Fin 4 → ℝ, box y ∧ (∀ j, z j ≤ cap y j) ∧ x = y i}
  have hA (i : Fin 4) : u i ∈ A i := ⟨u,hu,fun j => (hz j).2,rfl⟩
  have hne (i : Fin 4) : (A i).Nonempty := ⟨u i,hA i⟩
  have lb (i : Fin 4) : 0 ∈ lowerBounds (A i) := by
    rintro x ⟨y,hy,_,rfl⟩
    exact (hy i).1
  let v := fun i => sInf (A i)
  have hv (i : Fin 4) {x : ℝ} (hx : x ∈ A i) : v i ≤ x :=
    csInf_le ⟨0,lb i⟩ hx
  have hd (i : Fin 4) : 0 ≤ 1-v (i+1) :=
    sub_nonneg.mpr ((hv _ (hA _)).trans (hu _).2)
  have hup (i : Fin 4) {x : ℝ} (hx : x ∈ A i) : z i ≤ x*(1-v (i+1)) := by
    rcases hx with ⟨y,hy,he,rfl⟩
    have hn : v (i+1) ≤ y (i+1) := hv _ ⟨y,hy,he,rfl⟩
    exact (he i).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hn 1) (hy i).1)
  let w := fun i => z i / (1-v (i+1))
  have hw0 (i : Fin 4) : 0 ≤ w i := div_nonneg (hz i).1 (hd i)
  have hw (i : Fin 4) : w i ≤ v i := by
    refine le_csInf (hne i) ?_
    intro x hx
    rcases (hd i).eq_or_lt with he|he
    · rw [show w i = 0 by unfold w; rw [← he, div_zero]]
      exact lb i hx
    · exact (div_le_iff₀ he).mpr (hup i hx)
  have heq (i : Fin 4) : z i = w i * (1-v (i+1)) := by
    rcases (hd i).eq_or_lt with he|he
    · have hz' := hup i (hA i)
      rw [← he,mul_zero] at hz' ⊢
      exact le_antisymm hz' (hz i).1
    · exact (div_mul_cancel₀ _ he.ne').symm
  have hwbox : box w := fun i => ⟨hw0 i,(hw i).trans ((hv i (hA i)).trans (hu i).2)⟩
  have hwcap (i : Fin 4) : z i ≤ cap w i :=
    (heq i).le.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (hw (i+1)) 1) (hw0 i))
  have hvw (i : Fin 4) : v i = w i := le_antisymm (hv i ⟨w,hwbox,hwcap,rfl⟩) (hw i)
  refine ⟨w,hwbox,?_⟩
  funext i
  rw [heq i,hvw (i+1)]
  rfl

theorem wit_cost (t d : ℝ) :
    let u : Fin 4 → ℝ := ![(1+t+d)/2,(1-t+d)/2,(1+t-d)/2,(1-t-d)/2]
    S (cap u) = 1+t^2 ∧
      Q (cap u) = ((1+t^2)^2+4*t^2+2*(1+t^2-4*t)*d^2+(d^2)^2)/4 := by
  intro u
  have h0 : cap u 0 = ((1+t)^2-d^2)/4 := by
    change (1+t+d)/2 * (1-(1-t+d)/2) = _
    ring
  have h1 : cap u 1 = (1-t+d)^2/4 := by
    change (1-t+d)/2 * (1-(1+t-d)/2) = _
    ring
  have h2 : cap u 2 = ((1+t)^2-d^2)/4 := by
    change (1+t-d)/2 * (1-(1-t-d)/2) = _
    ring
  have h3 : cap u 3 = (1-t-d)^2/4 := by
    change (1-t-d)/2 * (1-(1+t+d)/2) = _
    ring
  simp only [S, Q, Fin.sum_univ_four, h0, h1, h2, h3]
  constructor <;> ring

theorem witness (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 2) :
    ∃ z : Fin 4 → ℝ, ok z ∧ S z=s ∧ Q z=F s := by
  by_cases h : s ≤ 1
  · refine ⟨fun _ => s/4, ⟨fun _ => 1/2, ?_, ?_⟩, ?_, ?_⟩
    · intro i
      norm_num [Set.mem_Icc]
    · intro i
      change 0 ≤ s/4 ∧ s/4 ≤ 1/2*(1-1/2)
      constructor <;> linarith [hs.1]
    · simp only [S, Fin.sum_univ_four]
      ring
    · simp only [Q, Fin.sum_univ_four, F, ite_eq_left h]
      ring
  · let t := Real.sqrt (s-1)
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht1 : t ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [hs.2]⟩
    have ht2 : t^2 = s-1 := Real.sq_sqrt (by linarith)
    let d := Real.sqrt (R t)
    have hr : 0 ≤ R t := le_min (sq_nonneg _) (le_max_left _ _)
    have hd0 : 0 ≤ d := Real.sqrt_nonneg _
    have hd1 : d ≤ 1-t := Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr ht1, min_le_left _ _⟩
    have hd2 : d^2 = R t := Real.sq_sqrt hr
    let u : Fin 4 → ℝ := ![(1+t+d)/2,(1-t+d)/2,(1+t-d)/2,(1-t-d)/2]
    have hu : box u := by
      intro i
      fin_cases i <;> simp [u, Set.mem_Icc] <;> constructor <;> linarith
    have hcost := wit_cost t d
    have hs' : 1+t^2 = s := by linarith
    refine ⟨cap u, ⟨u, hu, fun i => ?_⟩, hcost.1.trans hs', ?_⟩
    · exact ⟨mul_nonneg (hu i).1 (sub_nonneg.mpr (hu (i+1)).2), le_rfl⟩
    · rw [show Q (cap u) = _ from hcost.2, hs', hd2]
      simp only [F, ite_eq_right h]
      ring

def mix_rot (z : Fin 4 → ℝ) (i j : Fin 4) : ℝ := z (i+j)

theorem mix_ok {z : Fin 4 → ℝ} (hz : ok z) (i : Fin 4) : ok (mix_rot z i) := by
  obtain ⟨u, hu, h⟩ := hz
  refine ⟨mix_rot u i, fun j => hu (i+j), fun j => ?_⟩
  simpa only [mix_rot, cap, add_assoc] using h (i+j)

theorem mix_S (z : Fin 4 → ℝ) (i : Fin 4) : S (mix_rot z i) = S z :=
  Equiv.sum_comp (Equiv.addLeft i) z

theorem mix_Q (z : Fin 4 → ℝ) (i : Fin 4) : Q (mix_rot z i) = Q z :=
  Equiv.sum_comp (Equiv.addLeft i) (fun k => z k ^ 2)

theorem mix_coord (z : Fin 4 → ℝ) (j : Fin 4) : (∑ i, mix_rot z i j) = S z :=
  Equiv.sum_comp (Equiv.addRight j) z



theorem mix (s r p : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 2) (hr : r ∈ Set.Icc (0:ℝ) 2)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (bal : Bool) :
    (1-p)*F s + p*F r ∈ P ((1-p)*s+p*r) bal := by
  obtain ⟨x, hx, hxs, hxq⟩ := witness s hs
  obtain ⟨y, hy, hys, hyq⟩ := witness r hr
  let e : Fin 8 ≃ Fin 4 ⊕ Fin 4 := (finSumFinEquiv (m := 4) (n := 4)).symm
  let w : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim (fun _ => (1-p)/4) (fun _ => p/4)
  let z := Sum.elim (mix_rot x) (mix_rot y)
  have av (g : (Fin 4 → ℝ) → ℝ) :
      (∑ i, w (e i) * g (z (e i))) =
        (1-p)/4 * (∑ i, g (mix_rot x i)) + p/4 * (∑ i, g (mix_rot y i)) := by
    rw [Equiv.sum_comp e (fun j => w j * g (z j)), Fintype.sum_sum_type,
      Finset.mul_sum, Finset.mul_sum]
    rfl
  have hw (t : Fin 4 ⊕ Fin 4) : 0 ≤ w t ∧ ok (z t) := by
    cases t with
    | inl j =>
      change 0 ≤ (1-p)/4 ∧ ok (mix_rot x j)
      exact ⟨div_nonneg (sub_nonneg.mpr hp.2) (by norm_num), mix_ok hx j⟩
    | inr j =>
      change 0 ≤ p/4 ∧ ok (mix_rot y j)
      exact ⟨div_nonneg hp.1 (by norm_num), mix_ok hy j⟩
  refine ⟨8, fun i => w (e i), fun i => z (e i), fun i => hw (e i), ?_, ?_, ?_, ?_⟩
  · have hv := av (fun _ => 1)
    simp [nsmul_eq_mul] at hv
    linarith only [hv]
  · rw [av S]
    simp [mix_S, hxs, hys, nsmul_eq_mul]
    ring
  · intro _ j
    rw [av (fun v => v j), mix_coord, mix_coord, hxs, hys]
    ring
  · rw [av Q]
    simp [mix_Q, hxq, hyq, nsmul_eq_mul]
    ring

-- After taking absolute values, k is the sum of the two mean parameters
-- and r is the product of the two opposite deviations.
theorem scalar_min (s t k r : ℝ) (ht : 0 ≤ t) (hs : s = 1+t^2)
    (hk : 2*t ≤ k) (hr : 0 ≤ r) (hb : k+r ≤ s) :
    4*t^2 + 2*(s-4*t)*R t + (R t)^2 ≤ k^2 + 2*(s-2*k)*r + r^2 := by
  have hquad : ∀ v : ℝ, 0 ≤ v → v ≤ s-2*t →
      4*t^2 + 2*(s-4*t)*R t + (R t)^2 ≤ 4*t^2 + 2*(s-4*t)*v + v^2 := by
    intro v hv hvu
    have hid : (1-t)^2 = s-2*t := by linarith only [hs]
    have he : 4*t-1-t^2 = 4*t-s := by linarith only [hs]
    unfold R
    rw [hid,he]
    rcases le_total (4*t-s) 0 with h|h
    · rw [max_eq_left h,min_eq_right (by linarith : 0 ≤ s-2*t)]
      nlinarith only [sq_nonneg v,mul_nonneg hv (by linarith : 0 ≤ s-4*t)]
    rw [max_eq_right h]
    rcases le_total (s-2*t) (4*t-s) with h'|h'
    · rw [min_eq_left h']
      nlinarith only [mul_nonneg (sub_nonneg.mpr hvu) (by linarith : 0 ≤ 2*(4*t-s)-(s-2*t)-v)]
    · rw [min_eq_right h']
      nlinarith only [sq_nonneg (v-(4*t-s))]
  rcases le_total r t with h|h
  · apply (hquad r hr (by linarith)).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (by linarith : 0 ≤ k+2*t-4*r)]
  apply (hquad t ht (by linarith)).trans
  rcases le_total (3*r) s with h'|h'
  · nlinarith only [sq_nonneg (k-2*r),
      mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 2*s-3*r-3*t)]
  · have hq : (s-r)^2 + 2*(s-2*(s-r))*r + r^2 ≤ k^2 + 2*(s-2*k)*r + r^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ s-r-k by linarith) (by linarith : 0 ≤ 4*r-k-(s-r))]
    apply le_trans _ hq
    nlinarith only [sq_nonneg (s-3*t),sq_nonneg (s-3*r)]

theorem geometry (m n d e t : ℝ) (hm : |m|+|d| ≤ 1) (hn : |n|+|e| ≤ 1)
    (ht : 0 ≤ t) (ht2 : t^2 = m*n) :
    4*t^2+2*((1+m*n)-4*t)*R t+(R t)^2 ≤
      (m+n)^2 + 4*(m+n)*(d*e) + (d*e)^2 + (1+m^2)*e^2+(1+n^2)*d^2 := by
  have hk : 2*t ≤ |m+n| := by
    have he : (2*t)^2 ≤ |m+n|^2 := by
      rw [sq_abs]
      nlinarith only [sq_nonneg (m-n),ht2]
    exact le_of_sq_le_sq he (abs_nonneg _)
  have hmn : |m| * |n| = m*n := by
    rw [← abs_mul,← ht2,abs_of_nonneg (sq_nonneg _)]
  have hb : |m+n|+|d*e| ≤ 1+m*n := by
    rw [abs_mul]
    have hu : |d| * |e| ≤ (1-|m|)*(1-|n|) :=
      mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by linarith [abs_nonneg d])
    linarith only [hu,hmn,abs_add_le m n]
  apply (scalar_min (1+m*n) t |m+n| |d*e| ht (by rw [ht2]) hk (abs_nonneg _) hb).trans
  have h₁ : 0 ≤ |m+n| * |d*e| + (m+n)*(d*e) := by
    rw [← abs_mul]
    linarith only [neg_le_abs ((m+n)*(d*e))]
  have h₂ : 2*(1+m*n)*|d*e| ≤ (1+m^2)*e^2+(1+n^2)*d^2 := by
    rw [abs_mul,← hmn]
    have ha := sq_nonneg (|d|-|e|)
    have hb' := sq_nonneg (|m| * |e|-|n| * |d|)
    rw [sub_sq,sq_abs,sq_abs] at ha
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs,sq_abs,sq_abs] at hb'
    linarith only [ha,hb']
  rw [sq_abs,sq_abs]
  linarith only [h₁,h₂]

theorem residual_bound (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |x+y-1|+|x-y| ≤ 1 := by
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hy0,hy1⟩ := hy
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> linarith

theorem expand_cost (u : Fin 4 → ℝ) :
    let m := u 0 + u 2 - 1
    let n := (1-u 1) + (1-u 3) - 1
    let d := u 0 - u 2
    let e := (1-u 1) - (1-u 3)
    S (cap u) = 1+m*n ∧ 4*Q (cap u) =
      (1+m*n)^2+(m+n)^2+4*(m+n)*(d*e)+(d*e)^2+(1+m^2)*e^2+(1+n^2)*d^2 := by
  simp [S,Q,cap,Fin.sum_univ_succ]
  constructor <;> ring

theorem square_bound (z : Fin 4 → ℝ) : (S z)^2/4 ≤ Q z := by
  have hn := Finset.sum_nonneg (s := Finset.univ)
    (f := fun i => (z i - S z/4)^2) (fun i _ => sq_nonneg _)
  simp only [S,Q,Fin.sum_univ_succ] at hn ⊢
  linarith only [hn]

theorem pointwise (z : Fin 4 → ℝ) (h : ok z) :
    S z ∈ Set.Icc (0:ℝ) 2 ∧ F (S z) ≤ Q z := by
  have h0 : 0 ≤ S z := by
    obtain ⟨u,_,hz⟩ := h
    exact Finset.sum_nonneg fun i _ => (hz i).1
  obtain ⟨u,hu,rfl⟩ := tight z h
  let m := u 0 + u 2 - 1
  let n := (1-u 1) + (1-u 3) - 1
  let d := u 0 - u 2
  let e := (1-u 1) - (1-u 3)
  have hm : |m|+|d| ≤ 1 := residual_bound _ _ (hu 0) (hu 2)
  have hc (i : Fin 4) : 1-u i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hu i).2,sub_le_self _ (hu i).1⟩
  have hn : |n|+|e| ≤ 1 := residual_bound _ _ (hc 1) (hc 3)
  have he : S (cap u) = 1+m*n := (expand_cost u).1
  have h2 : S (cap u) ≤ 2 := by
    have ha : |m| ≤ 1 := by linarith only [hm,abs_nonneg d]
    have hb : |n| ≤ 1 := by linarith only [hn,abs_nonneg e]
    have hp : |m*n| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg n) ha).trans hb
    linarith only [he,(le_abs_self (m*n)).trans hp]
  refine ⟨⟨h0,h2⟩,?_⟩
  unfold F
  dsimp only
  split
  · exact square_bound _
  · rename_i hgt
    let t := Real.sqrt (S (cap u)-1)
    have ht2 : t^2 = m*n := by
      unfold t
      rw [Real.sq_sqrt (by linarith : 0 ≤ S (cap u)-1),he]
      ring
    have hgeom := geometry m n d e t hm hn (Real.sqrt_nonneg _) ht2
    have heq : 4*Q (cap u) = (1+m*n)^2+(m+n)^2+4*(m+n)*(d*e)+(d*e)^2+
        (1+m^2)*e^2+(1+n^2)*d^2 := (expand_cost u).2
    change ((S (cap u))^2+4*t^2+2*(S (cap u)-4*t)*R t+(R t)^2)/4 ≤ _
    rw [he]
    linarith only [hgeom,heq]

noncomputable def H (x : ℝ) := 2*x^2+(1-x)^4
noncomputable def J (x : ℝ) := 2-2*(1-x)^3/x
noncomputable def C (x : ℝ) := 2+((1-x)^4-1/4)/x^2
def central (t : ℝ) := t ∈ Set.Ioo (0.44:ℝ) 0.45 ∧ (1+t)*(1-t)^3=1/4

theorem get_root : ∃ t, central t := by
  let f := fun x : ℝ => (1+x)*(1-x)^3
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num : (0.44:ℝ) ≤ 0.45)
    hf.continuousOn (show (1/4:ℝ) ∈ Set.Icc (f 0.45) (f 0.44) by norm_num [f])
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl; norm_num [f] at he
  · rintro rfl; norm_num [f] at he

theorem central_eq (t : ℝ) (ht : central t) :
    C t = J t ∧ H t = 1/4+C t*t^2 ∧ 1/2 ≤ C t ∧ C t ≤ 127/100 := by
  obtain ⟨⟨hl,hu⟩,hp⟩ := ht
  have ht0 : 0 < t := by linarith
  have he : C t = J t := by
    unfold C J
    field_simp
    linarith only [hp]
  refine ⟨he,?_,?_⟩
  · unfold C H
    field_simp
    ring
  rw [he]
  have hl' := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.55 by norm_num) (by linarith : 0.55 ≤ 1-t) 3
  have hu' := pow_le_pow_left₀ (by linarith : 0 ≤ 1-t) (by linarith : 1-t ≤ 0.56) 3
  unfold J
  constructor
  · rw [le_sub_comm, div_le_iff₀ ht0]
    linarith
  · rw [sub_le_comm, le_div_iff₀ ht0]
    linarith

theorem tangent (x y : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) (hy : y ≤ 1) :
    H x + J x*(y^2-x^2) ≤ H y := by
  have h0 : 0 ≤ 1-x := by linarith
  have h1 : 0 ≤ 1-y := by linarith
  have he : x*(H y-(H x+J x*(y^2-x^2))) =
      (y-x)^2*(x*((1-y)^2+2*(1-x)*(1-y)+3*(1-x)^2)+2*(1-x)^3) := by
    unfold H J
    field_simp
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hx
  rw [he]
  positivity

theorem high_curve (x : ℝ) (hl : 0.385 ≤ x) (hu : x ≤ 1) :
    F (1+x^2) = H x := by
  have hx : 0 < x := by linarith
  have he : R x = (1-x)^2 := by
    unfold R
    apply min_eq_left
    apply le_max_of_le_right
    nlinarith only [mul_nonneg (show 0 ≤ x-0.385 by linarith) (show 0 ≤ 3-0.385-x by linarith)]
  have hs : 1 < 1+x^2 := by nlinarith
  unfold F H
  dsimp only
  rw [ite_eq_right (not_le.mpr hs), add_sub_cancel_left,Real.sqrt_sq hx.le,he]
  ring

theorem low_curve (x : ℝ) (hx : 0 < x) (hu : x ≤ 0.385) :
    1/4 + 127/100*x^2 ≤ F (1+x^2) := by
  have hs : 1 < 1+x^2 := by nlinarith
  unfold F
  dsimp only
  rw [ite_eq_right (not_le.mpr hs),add_sub_cancel_left,Real.sqrt_sq hx.le]
  rcases le_total x (1/4) with hl|hl
  · have hr : 0 ≤ R x := le_min (sq_nonneg _) (le_max_left _ _)
    have hq : 0 ≤ 1+x^2-4*x := by linarith [sq_nonneg x]
    linarith only [mul_nonneg hq hr,sq_nonneg (R x),sq_nonneg x,sq_nonneg (x^2)]
  · have hpos : 0 ≤ (x-1/4)*(0.385-x)*(3-2*x) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)) (by linarith)
    linarith only [hpos,hu,sq_nonneg (R x + (1+x^2-4*x))]

theorem global_line (t : ℝ) (ht : central t) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 2) :
    1/4 + C t*(u-1) ≤ F u := by
  obtain ⟨hc,hv,hlo,hhi⟩ := central_eq t ht
  rcases le_or_gt u 1 with h|h
  · have he : F u = u^2/4 := by simp [F,h]
    rw [he]
    linarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr h),sq_nonneg (u-1)]
  let y := Real.sqrt (u-1)
  have hy : 0 < y := Real.sqrt_pos.mpr (sub_pos.mpr h)
  have he : y^2 = u-1 := Real.sq_sqrt (sub_nonneg.mpr h.le)
  have hy1 : y ≤ 1 := by nlinarith [hu.2]
  have hf : F u = F (1+y^2) := congrArg F (by linarith only [he])
  rw [hf,← he]
  rcases le_total y 0.385 with hl|hl
  · linarith only [low_curve y hy hl, mul_le_mul_of_nonneg_right hhi (sq_nonneg y)]
  · rw [high_curve y hl hy1]
    have htan := tangent t y (by linarith [ht.1.1]) (by linarith [ht.1.2]) hy1
    rw [← hc,hv] at htan
    linarith only [htan]

theorem high_line (t x : ℝ) (ht : central t) (hx : t ≤ x) (hx1 : x ≤ 1)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 2) :
    H x + J x*(u-(1+x^2)) ≤ F u := by
  have ht0 : 0 < t := by linarith [ht.1.1]
  have ht1 : t ≤ 1 := by linarith [ht.1.2]
  have hx0 := ht0.trans_le hx
  rcases le_total u (1+t^2) with h|h
  · obtain ⟨hc,hv,_⟩ := central_eq t ht
    have hcomp : C t ≤ J x := by
      rw [hc]
      have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hx1) (sub_le_sub_left hx 1) 3
      unfold J
      apply sub_le_sub_left
      exact div_le_div₀ (by have hh := sub_nonneg.mpr ht1; positivity) (by linarith) ht0 hx
    have htan := tangent x t hx0 hx1 ht1
    rw [hv] at htan
    apply le_trans _ (global_line t ht u hu)
    linarith only [htan,mul_nonneg (sub_nonneg.mpr hcomp) (sub_nonneg.mpr h)]
  · let y := Real.sqrt (u-1)
    have hy : 0 ≤ y := Real.sqrt_nonneg _
    have he : y^2 = u-1 := Real.sq_sqrt (by nlinarith : 0 ≤ u-1)
    have hy0 : 0.385 ≤ y := by nlinarith [ht.1.1]
    have hy1 : y ≤ 1 := by nlinarith [hu.2]
    have hf : F u = F (1+y^2) := congrArg F (by linarith only [he])
    rw [hf, high_curve y hy0 hy1]
    have htan := tangent x y hx0 hx1 hy1
    rw [he] at htan
    linarith only [htan]

noncomputable def envelope (t s : ℝ) :=
  if s ≤ 1 ∨ 1+t^2 ≤ s then F s else 1/4+C t*(s-1)

theorem supporting (t s : ℝ) (ht : central t) (hs : s ∈ Set.Icc (0:ℝ) 2) :
    ∃ m : ℝ, ∀ z, ok z → envelope t s + m*(S z-s) ≤ Q z := by
  unfold envelope
  rcases le_or_gt s 1 with h|h
  · rw [ite_eq_left (Or.inl h),show F s = s^2/4 by simp [F,h]]
    refine ⟨s/2,fun z _ => ?_⟩
    linarith only [square_bound z,sq_nonneg (S z-s)]
  rcases le_or_gt (1+t^2) s with hg|hg
  · rw [ite_eq_left (Or.inr hg)]
    let x := Real.sqrt (s-1)
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have he : x^2 = s-1 := Real.sq_sqrt (sub_nonneg.mpr h.le)
    have hx : t ≤ x := by nlinarith
    have hx1 : x ≤ 1 := by nlinarith [hs.2]
    have hfx : F s = F (1+x^2) := congrArg F (by linarith only [he])
    rw [hfx,high_curve x (by linarith [ht.1.1]) hx1]
    refine ⟨J x,?_⟩
    intro z hz
    obtain ⟨hu,hlo⟩ := pointwise z hz
    have hh := high_line t x ht hx hx1 _ hu
    rw [show 1+x^2=s by linarith only [he]] at hh
    exact hh.trans hlo
  · rw [ite_eq_right (not_or.mpr ⟨not_le.mpr h,not_le.mpr hg⟩)]
    refine ⟨C t,?_⟩
    intro z hz
    obtain ⟨hu,hlo⟩ := pointwise z hz
    linarith only [global_line t ht _ hu,hlo]

theorem break_point (t : ℝ) (ht : central t) :
    (1+t^2) ∈ Set.Icc (0:ℝ) 2 ∧ F (1+t^2) = 1/4+C t*t^2 := by
  obtain ⟨hl,hu⟩ := ht.1
  constructor
  · exact ⟨by positivity,by nlinarith⟩
  · rw [high_curve t (by linarith) (by linarith)]
    exact (central_eq t ht).2.1

theorem best (t : ℝ) (ht : central t) :
    IsGreatest {c : ℝ | ∀ z, ok z → 1/4+c*(S z-1) ≤ Q z} (C t) := by
  constructor
  · intro z hz
    obtain ⟨hu,hl⟩ := pointwise z hz
    exact (global_line t ht _ hu).trans hl
  · intro c hc
    obtain ⟨ha,he⟩ := break_point t ht
    obtain ⟨z,hz,hs,hq⟩ := witness _ ha
    have hh : 1/4+c*(S z-1) ≤ Q z := hc z hz
    rw [hs,hq,he,add_sub_cancel_left] at hh
    have ht0 : 0 < t := by linarith [ht.1.1]
    exact le_of_mul_le_mul_right (by linarith only [hh] : c*t^2 ≤ C t*t^2) (by positivity)

theorem cost_min (t s : ℝ) (ht : central t) (hs : s ∈ Set.Icc (0:ℝ) 2) (bal : Bool) :
    IsLeast (P s bal) (envelope t s) := by
  constructor
  · unfold envelope
    split
    · simpa using mix s s 0 hs hs (by norm_num) bal
    · rename_i h
      obtain ⟨ha,he⟩ := break_point t ht
      have ht0 : 0 < t := by linarith [ht.1.1]
      let p := (s-1)/t^2
      have hp : p ∈ Set.Icc (0:ℝ) 1 := by
        obtain ⟨h₁,h₂⟩ := not_or.mp h
        exact ⟨div_nonneg (by linarith) (sq_nonneg _),
          (div_le_iff₀ (by positivity : 0 < t^2)).mpr (by linarith)⟩
      have hh := mix 1 (1+t^2) p (by norm_num) ha hp bal
      have hm : p*t^2 = s-1 := div_mul_cancel₀ _ (by positivity)
      have hs' : (1-p)*1+p*(1+t^2) = s := by linarith only [hm]
      have hf : F 1 = 1/4 := by norm_num [F]
      rw [hs',he,hf] at hh
      have hid : (1-p)*(1/4)+p*(1/4+C t*t^2) = 1/4+C t*(s-1) := by
        linarith only [congrArg (fun y => C t*y) hm]
      rw [hid] at hh
      exact hh
  · rintro q ⟨n,p,z,hp,hone,hmean,_,rfl⟩
    obtain ⟨m,hm⟩ := supporting t s ht hs
    calc
      _ = ∑ i, p i * (envelope t s + m*(S (z i)-s)) := by
        have hlin : ∀ i, p i * (envelope t s + m*(S (z i)-s)) =
            (envelope t s-m*s)*p i + m*(p i*S (z i)) := by intro i; ring
        simp_rw [hlin]
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hone,hmean]
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (hm _ (hp i).2) (hp i).1

theorem fixed_min (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 2) :
    IsLeast {q | ∃ z, ok z ∧ S z=s ∧ q=Q z} (F s) := by
  constructor
  · obtain ⟨z,hz,he,hq⟩ := witness s hs
    exact ⟨z,hz,he,hq.symm⟩
  · rintro q ⟨z,hz,hS,rfl⟩
    rw [← hS]
    exact (pointwise z hz).2

end CycleSquare

theorem Conjectures.TwinPrimes.MinimumSquareCostAtAGivenCycleTotal : (by
  classical
  exact
    let box := fun u : Fin 4 → ℝ => ∀ i, u i ∈ Set.Icc (0:ℝ) 1
    let cap := fun (u : Fin 4 → ℝ) i => u i*(1-u (i+1))
    let ok := fun z : Fin 4 → ℝ => ∃ u, box u ∧ ∀ i, 0 ≤ z i ∧ z i ≤ cap u i
    let S := fun z : Fin 4 → ℝ => ∑ i, z i
    let Q := fun z : Fin 4 → ℝ => ∑ i, z i^2
    let F := fun s : ℝ =>
     let t := Real.sqrt (s-1)
     let R := min ((1-t)^2) (max 0 (4*t-1-t^2))
     if s ≤ 1 then s^2/4 else (s^2+4*t^2+2*(s-4*t)*R+R^2)/4
    let P := fun (s : ℝ) (bal : Bool) => {q : ℝ | ∃ (n : ℕ) (p : Fin n → ℝ) (z : Fin n → Fin 4 → ℝ),
     (∀ i, 0 ≤ p i ∧ ok (z i)) ∧ (∑ i, p i)=1 ∧ (∑ i, p i*S (z i))=s ∧
     (bal=true → ∀ j, (∑ i, p i*z i j)=s/4) ∧ q=(∑ i, p i*Q (z i))}
    ∃ t ∈ Set.Ioo (0.44:ℝ) 0.45, (1+t)*(1-t)^3=1/4 ∧
    let C := 2+((1-t)^4-1/4)/t^2
    (∀ z, ok z → S z ∈ Set.Icc (0:ℝ) 2) ∧
    IsGreatest {c : ℝ | ∀ z, ok z → 1/4+c*(S z-1) ≤ Q z} C ∧
    ∀ s ∈ Set.Icc (0:ℝ) 2, IsLeast {q | ∃ z, ok z ∧ S z=s ∧ q=Q z} (F s) ∧
     ∀ bal, IsLeast (P s bal) (if s ≤ 1 ∨ 1+t^2 ≤ s then F s else 1/4+C*(s-1))) := by
  classical
  intro box cap ok S Q F P
  obtain ⟨t,ht⟩ := CycleSquare.get_root
  refine ⟨t,ht.1,ht.2,?_⟩
  intro C
  exact ⟨fun z hz => (CycleSquare.pointwise z hz).1, CycleSquare.best t ht,
    fun s hs => ⟨CycleSquare.fixed_min s hs,CycleSquare.cost_min t s ht hs⟩⟩
