import Conjectures.Goldbach.Anon16Fermat5p11.Part065

section
noncomputable section
namespace F511Quintic
open F511Field F511Half Polynomial
local instance hirForSignCurve : Fact (Irreducible F511Half.f) := F511Quintic.hir

theorem emb_neg (p : K →+* ℝ) : p B < 0 := by
  have hp := congrArg p B_eq
  simp only [map_add,map_mul,map_pow,map_ofNat,map_zero] at hp
  by_contra! h
  have : 0 < p B ^ 5 + 3025 * p B ^ 4 + 175 * 121 ^ 2 * p B ^ 3 +
      500 * 121 ^ 3 * p B ^ 2 + 625 * 121 ^ 4 * p B + 3125 * 11 ^ 9 := by positivity
  exact this.ne' hp

theorem emb_antitone {p q : K →+* ℝ} (h : p T < q T) : q B < p B := by
  have hp := congrArg p Btheta
  have hq := congrArg q Btheta
  simp only [map_sub,map_mul,map_ofNat] at hp hq
  have ht : p T - 2 < 0 := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg (emb_neg p).le hn]
  by_contra! hn
  have hc := mul_lt_mul_of_neg_left (sub_lt_sub_right h 2) (emb_neg q)
  have hd := mul_le_mul_of_nonpos_right hn ht.le
  linarith only [hp,hq,hc,hd]

theorem positive_real {x : ℚ} (hx : 0 < x) (P : Places K) :
    signs P ((x:K)-B) = (false,false,false,false,false) := by
  have hp (p : K →+* ℝ) : sgn (p ((x:K)-B)) = false := by
    rw [map_sub,map_ratCast]
    exact (pos (sub_pos.mpr ((emb_neg p).trans (by exact_mod_cast hx : (0:ℝ)<x)))).2
  simp only [signs,hp]

def realAt (A : ℚ[X]) : ℝ[X] := A.map (Rat.castHom ℝ)

theorem emb_eval (p : K →+* ℝ) (A : ℚ[X]) :
    p (AdjoinRoot.mk f A) = (realAt A).eval (p B) := by
  unfold realAt B
  induction A using Polynomial.induction_on' with
  | add A D ha hd =>
    simp only [map_add,Polynomial.map_add,eval_add,ha,hd]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,
      Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,eval_mul,eval_pow,eval_C,eval_X]
    have : (AdjoinRoot.of f) b = (b:K) := by
      simp
    rw [this,map_ratCast]
    rfl

theorem emb_root (p : K →+* ℝ) : (realAt f).eval (p B) = 0 := by
  rw [← emb_eval,AdjoinRoot.mk_self,map_zero]

theorem emb_ne {A : ℚ[X]} (ha : A ≠ 0) (hd : A.natDegree ≤ 2)
    (p : K →+* ℝ) : (realAt A).eval (p B) ≠ 0 := by
  rw [← emb_eval]
  intro he
  have h := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp (p.injective (he.trans (map_zero p).symm))) ha
  rw [f_deg] at h
  omega

private theorem peel {n : ℕ} {p : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = n+1)
    {a : ℝ} (ha : p.eval a = 0) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = n ∧ p = (X-C a)*q ∧
    ∀ z : ℝ, z < a → p.eval z = 0 → q.eval z = 0 := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot p a from ha)
  rw [hq] at hm hd
  have hM := (monic_X_sub_C a).of_mul_monic_left hm
  rw [natDegree_mul (monic_X_sub_C a).ne_zero hM.ne_zero,natDegree_X_sub_C] at hd
  refine ⟨q,hM,by omega,hq,?_⟩
  intro z hz he
  rw [hq,eval_mul,eval_sub,eval_X,eval_C] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hz.ne)

theorem at_roots {p : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = 5)
    {a b c d e : ℝ} (ab : b < a) (bc : c < b) (cd : d < c) (de : e < d)
    (ha : p.eval a = 0) (hb : p.eval b = 0) (hc : p.eval c = 0)
    (hd' : p.eval d = 0) (he : p.eval e = 0) (z : ℝ) :
    p.eval z = (z-a)*((z-b)*((z-c)*((z-d)*(z-e)))) := by
  obtain ⟨p1,m1,d1,h1,w1⟩ := peel (n:=4) hm hd ha
  obtain ⟨p2,m2,d2,h2,w2⟩ := peel (n:=3) m1 d1 (w1 b ab hb)
  obtain ⟨p3,m3,d3,h3,w3⟩ := peel (n:=2) m2 d2 (w2 c bc (w1 c (bc.trans ab) hc))
  obtain ⟨p4,m4,d4,h4,w4⟩ := peel (n:=1) m3 d3
    (w3 d cd (w2 d (cd.trans bc) (w1 d ((cd.trans bc).trans ab) hd')))
  have h5 := w4 e de (w3 e (de.trans cd) (w2 e (de.trans (cd.trans bc))
    (w1 e (de.trans ((cd.trans bc).trans ab)) he)))
  have he4 := m4.eq_X_add_C d4
  rw [he4,eval_add,eval_X,eval_C] at h5
  have hc4 : p4.coeff 0 = -e := by linarith
  rw [h1,h2,h3,h4,he4,hc4]
  simp only [eval_mul,eval_neg,eval_X,eval_C,eval_add,sub_eq_add_neg]
end F511Quintic

end
end

section
noncomputable section
namespace F511Quintic
open F511Field F511Half Polynomial
local instance hirForRealSigns : Fact (Irreducible F511Half.f) := F511Quintic.hir

private def w (A : ℚ[X]) (t : ℝ) : ℝ := (-1:ℝ)^A.natDegree * (realAt A).eval t

private theorem nonzero_on {A V : ℚ[X]} (hv : A ∣ f-V^2)
    (z : ℝ) (hz : (realAt f).eval z < 0) : w A z ≠ 0 := by
  intro hw
  have he : (realAt A).eval z = 0 := (mul_eq_zero.mp hw).resolve_left (by simp)
  obtain ⟨r,hr⟩ := hv
  have hi := congrArg (fun p : ℚ[X] => (realAt p).eval z) hr
  unfold realAt at he hi
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,eval_sub,eval_pow,
    eval_mul,he,zero_mul] at hi
  unfold realAt at hz
  linarith only [hi,hz,sq_nonneg ((V.map (Rat.castHom ℝ)).eval z)]

private theorem sameSign {A : ℚ[X]} {a b : ℝ} (hab : b < a)
    (ha : w A a ≠ 0) (hb : w A b ≠ 0)
    (hn : ∀ z : ℝ, b < z → z < a → w A z ≠ 0) : sgn (w A a) = sgn (w A b) := by
  have hc : Continuous (w A) := continuous_const.mul (realAt A).continuous
  have hi : w A a < 0 ↔ w A b < 0 := by
    constructor
    · intro h
      by_contra! h'
      obtain ⟨z,⟨hz,hy⟩,he⟩ := intermediate_value_Ioo' hab.le hc.continuousOn
        (show (0:ℝ) ∈ Set.Ioo (w A a) (w A b) from ⟨h,h'.lt_of_ne hb.symm⟩)
      exact hn z hz hy he
    · intro h
      by_contra! h'
      obtain ⟨z,⟨hz,hy⟩,he⟩ := intermediate_value_Ioo hab.le hc.continuousOn
        (show (0:ℝ) ∈ Set.Ioo (w A b) (w A a) from ⟨h,h'.lt_of_ne ha.symm⟩)
      exact hn z hz hy he
  simp only [sgn,hi]

private theorem far_left {A : ℚ[X]} (hA : A.Monic) (hl : 1 ≤ A.natDegree)
    (hd : A.natDegree ≤ 2) (e : ℝ) : ∃ t : ℝ, t < e ∧ 0 < w A t := by
  have hm : (realAt A).Monic := hA.map _
  have hg : (realAt A).natDegree = A.natDegree := natDegree_map _
  rcases show A.natDegree = 1 ∨ A.natDegree = 2 by omega with h|h
  · let c := (realAt A).coeff 0
    let t := min (e-1) (-c-1)
    have h1 : t ≤ e-1 := min_le_left _ _
    have h2 : t ≤ -c-1 := min_le_right _ _
    refine ⟨t, by linarith, ?_⟩
    unfold w
    rw [h, hm.eq_X_add_C (hg.trans h),eval_add,eval_C,eval_X,pow_one]
    change 0 < -1 * (t+c)
    linarith
  · let u := (realAt A).coeff 1
    let v := (realAt A).coeff 0
    let t := min (e-1) (min (-1) (-u-|v|-1))
    have h1 : t ≤ e-1 := min_le_left _ _
    have h2 : t ≤ -1 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : t ≤ -u-|v|-1 := (min_le_right _ _).trans (min_le_right _ _)
    have hm2 := hm.coeff_natDegree
    rw [hg,h] at hm2
    have hval : (realAt A).eval t = v+u*t+t^2 := by
      rw [(realAt A).as_sum_range_C_mul_X_pow' (n:=3) (by omega)]
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,u,v,zero_add,
        hm2,C_1,pow_zero,mul_one,pow_one,one_mul,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    have h4 := mul_le_mul (show (1:ℝ) ≤ -t by linarith)
      (show |v|+1 ≤ -t-u by linarith) (by positivity) (by linarith)
    refine ⟨t,by linarith,?_⟩
    unfold w
    rw [h,hval]
    nlinarith only [h4,neg_le_abs v]

theorem allowed_real {A V : ℚ[X]} (hA : A.Monic) (hl : 1 ≤ A.natDegree)
    (hd : A.natDegree ≤ 2) (hv : A ∣ f-V^2) (P : Places K) (ho : Ordered P T) :
    Allowed (signs P (AdjoinRoot.mk f ((-1)^A.natDegree*A))) := by
  obtain ⟨h1,h2,h3,h4⟩ := ho
  have ab := emb_antitone h1
  have bc := emb_antitone h2
  have cd := emb_antitone h3
  have de := emb_antitone h4
  have hf := at_roots (p:=realAt f) (f_monic.map _)
    (by unfold realAt; rw [natDegree_map,f_deg]) ab bc cd de
    (emb_root P.a) (emb_root P.b) (emb_root P.c) (emb_root P.d) (emb_root P.e)
  have hw (p : K →+* ℝ) : p (AdjoinRoot.mk f ((-1)^A.natDegree*A)) = w A (p B) := by
    simp only [map_mul,map_pow,map_neg,map_one,emb_eval p A,w]
  have hn (p : K →+* ℝ) : w A (p B) ≠ 0 :=
    mul_ne_zero (by simp) (emb_ne hA.ne_zero hd p)
  simp only [Allowed,signs,hw]
  refine ⟨sameSign ab (hn P.a) (hn P.b) ?_, sameSign cd (hn P.c) (hn P.d) ?_, ?_⟩
  · intro z hzb hza
    apply nonzero_on hv
    rw [hf]
    exact mul_neg_of_neg_of_pos (by linarith) (mul_pos (by linarith)
      (mul_pos (by linarith) (mul_pos (by linarith) (by linarith))))
  · intro z hzd hzc
    apply nonzero_on hv
    rw [hf]
    exact mul_neg_of_neg_of_pos (by linarith) (mul_pos_of_neg_of_neg (by linarith)
      (mul_neg_of_neg_of_pos (by linarith) (mul_pos (by linarith) (by linarith))))
  · obtain ⟨t,ht,htp⟩ := far_left hA hl hd (P.e B)
    rw [sameSign ht (hn P.e) htp.ne' ?_]
    · exact (pos htp).2
    · intro z _ hz
      apply nonzero_on hv
      rw [hf]
      exact mul_neg_of_neg_of_pos (by linarith) (mul_pos_of_neg_of_neg (by linarith)
        (mul_neg_of_neg_of_pos (by linarith) (mul_pos_of_neg_of_neg (by linarith) (by linarith))))
end F511Quintic

end
end
