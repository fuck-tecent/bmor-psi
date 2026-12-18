import Conjectures.Goldbach.AlreadSectorSlope

/-!
# 变动节点上的整系数插值
沿用 goldbach-proofs 中 SectorCurvePackage 的局部近似和插值法（Apache 2.0）。
这里节点随计数区间变化，显式控制拉格朗日插值公式的分母及分子。
-/
namespace Conjectures.Goldbach.ValueCount
open Polynomial Conjectures.Goldbach.SectorPacking.Curve
noncomputable section

/-- 每个基多项式在节点处的取值是两个整数的比，分子分母均有统一幂界。 -/
theorem basis_bound (T : Finset ℕ) (v : ℕ → ℤ) (hv : Set.InjOn v T)
    (i : ℕ) (L : ℤ) (hl : 1 ≤ L)
    (hb : ∀ j ∈ T, ∀ k ∈ insert i T, |v k - v j| ≤ L) :
    ∃ M : ℤ, M ≠ 0 ∧ |M| ≤ (L^T.card)^T.card ∧
      ∀ j ∈ T, ∃ a : ℤ, |a| ≤ (L^T.card)^T.card ∧
        (a:ℚ) = M * (Lagrange.basis T (fun k => (v k:ℚ)) j).eval (v i:ℚ) := by
  let d := fun j k => ∏ l ∈ T.erase j, (v k - v l)
  have bd (j k) (hk : k ∈ insert i T) : |d j k| ≤ L^T.card := by
    unfold d
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun l h => hb l
      (Finset.mem_of_mem_erase h) k hk)).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ hl (Finset.card_le_card (Finset.erase_subset _ _))
  have nz (j) (hj : j ∈ T) : d j j ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro l h
    exact sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp h).1
      (hv (Finset.mem_of_mem_erase h) hj e.symm))
  let b := fun j => d j j
  have mass (U : Finset ℕ) (hu : U ⊆ T) : |∏ j ∈ U, b j| ≤ (L^T.card)^U.card := by
    rw [Finset.abs_prod,← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun j hj => bd j j (Finset.mem_insert_of_mem (hu hj)))
  refine ⟨∏ j ∈ T, b j,Finset.prod_ne_zero_iff.mpr nz,mass T (by exact fun _ h => h),?_⟩
  intro j hj
  refine ⟨d j i * ∏ l ∈ T.erase j, b l,?_,?_⟩
  · rw [abs_mul]
    refine (mul_le_mul (bd j i (Finset.mem_insert_self _ _))
      (mass _ (Finset.erase_subset _ _)) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [← pow_succ',Finset.card_erase_add_one hj]
  · have q : (d j j:ℚ) *
        (Lagrange.basis T (fun k => (v k:ℚ)) j).eval (v i:ℚ) = d j i := by
      rw [Lagrange.basis,eval_prod]
      simp only [d,Int.cast_prod,Int.cast_sub,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro l h
      have ne : (v j:ℚ) - v l ≠ 0 := sub_ne_zero.mpr (by
        exact_mod_cast (show v j ≠ v l from fun e => (Finset.mem_erase.mp h).1
          (hv (Finset.mem_of_mem_erase h) hj e.symm)))
      rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C]
      exact mul_inv_cancel_left₀ ne _
    rw [← Finset.mul_prod_erase T b hj, Int.cast_mul,Int.cast_mul,← q]
    dsimp only [b]
    ring

/-- 一条有理线性关系在模幂下成立且误差严格小于模数时，整数样本也满足它。 -/
theorem rigid (T : Finset ℕ) (i : ℕ) (v x y : ℕ → ℤ) (hv : Set.InjOn v T)
    (L B H : ℤ) (hl : 1 ≤ L) (_hb : 0 ≤ B)
    (hv' : ∀ j ∈ T, ∀ k ∈ insert i T, |v k - v j| ≤ L)
    (hx : ∀ j ∈ insert i T, |x j| ≤ B) (hd : ∀ j ∈ insert i T, H ∣ x j - y j)
    (small : ((T.card:ℤ)+1)*(L^T.card)^T.card*B < H)
    (he : (y i:ℚ) = ∑ j ∈ T, (y j:ℚ)*(Lagrange.basis T (fun k => (v k:ℚ)) j).eval (v i:ℚ)) :
    (x i:ℚ) = ∑ j ∈ T, (x j:ℚ)*(Lagrange.basis T (fun k => (v k:ℚ)) j).eval (v i:ℚ) := by
  obtain ⟨M,hM,hm,ha⟩ := basis_bound T v hv i L hl hv'
  choose! a hbd ha using ha
  let c := fun j => (Lagrange.basis T (fun k => (v k:ℚ)) j).eval (v i:ℚ)
  have hc (z : ℕ → ℤ) : ((z i:ℚ) = ∑ j ∈ T, (z j:ℚ)*c j) ↔
      M*z i = ∑ j ∈ T, a j*z j := by
    rw [← mul_right_inj' (show (M:ℚ) ≠ 0 by exact_mod_cast hM),Finset.mul_sum]
    have hs : (∑ j ∈ T, (M:ℚ)*((z j:ℚ)*c j)) = ∑ j ∈ T, (a j:ℚ)*(z j:ℚ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ha j hj]
      unfold c
      ring
    rw [hs]
    norm_cast
  apply (hc x).mpr
  have hsum := Finset.dvd_sum (s := T) (f := fun j => a j * (x j - y j))
    (fun j hj => dvd_mul_of_dvd_right (hd j (Finset.mem_insert_of_mem hj)) (a j))
  simp only [mul_sub,Finset.sum_sub_distrib,← (hc y).mp he] at hsum
  have ht := dvd_sub (dvd_mul_of_dvd_right (hd i (Finset.mem_insert_self _ _)) M) hsum
  rw [mul_sub,sub_sub_sub_cancel_right] at ht
  by_contra ne
  apply (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne)) (by simpa using ht) : H ≤ _).not_gt
  refine (abs_sub _ _).trans_lt (lt_of_le_of_lt ?_ small)
  rw [abs_mul]
  have hsum' : |∑ j ∈ T, a j*x j| ≤ ∑ _j ∈ T, (L^T.card)^T.card * B := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun j hj => ?_
    rw [abs_mul]
    exact mul_le_mul (hbd j hj) (hx j (Finset.mem_insert_of_mem hj)) (abs_nonneg _) (by positivity)
  refine (add_le_add (mul_le_mul hm (hx _ (Finset.mem_insert_self _ _))
    (abs_nonneg _) (by positivity)) hsum').trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

/-- 模幂近似与分母上界合起来给出精确的有理插值。 -/
theorem interpolate (S : Finset ℕ) (v : ℕ → ℤ) (hv : Set.InjOn v S)
    (D : ℕ) (hS : D < S.card) (B L h : ℤ) (hh : 0 < h) (hl : 1 ≤ L) (hb : 0 ≤ B)
    (hv' : ∀ i ∈ S, 0 ≤ v i ∧ v i ≤ L)
    (small : ((D:ℤ)+2)*(L^(D+1))^(D+1)*B < h^(D+1))
    (b : ℤ) (x : ℕ → ℤ) (w : ℤ[X]) (hw : w.natDegree ≤ D)
    (hx : ∀ j ∈ S, |x j| ≤ B) (hd : ∀ j ∈ S, h^(D+1) ∣ x j - w.eval (v j)) :
    ∃ q : ℚ[X], q.natDegree ≤ D ∧ ∀ j ∈ S, q.eval ((b+h*v j:ℤ):ℚ) = x j := by
  -- 先选出 D+1 个基本节点。其余节点需要成立的线性关系只依赖这些节点。
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq hS
  let u := fun j => (v j:ℚ)
  have hu : Set.InjOn u (T:Set ℕ) := by
    intro i hi j hj he
    exact hv (hTS hi) (hTS hj) (Int.cast_injective he)
  -- c(i,j) 是第 j 个拉格朗日基多项式在节点 i 的值。
  let c := fun i j => (Lagrange.basis T u j).eval (u i)
  have heval (z : ℕ → ℚ) (i : ℕ) :
      ((Lagrange.interpolate T u) z).eval (u i) = ∑ j ∈ T, z j * c i j := by
    rw [Lagrange.interpolate_apply,← coe_evalRingHom,map_sum]
    simp only [coe_evalRingHom,eval_mul,eval_C,c]
  -- 模幂近似多项式本身次数受控，精确满足插值关系。
  let p := w.map (Int.castRingHom ℚ)
  let y := fun i => w.eval (v i)
  have hp (i : ℕ) : p.eval (u i) = y i :=
    eval_intCast_map (Int.castRingHom ℚ) w (v i)
  have hp' : p.degree < T.card := by
    refine degree_le_natDegree.trans_lt ?_
    have hlt : p.natDegree < T.card := by
      rw [hT]
      exact Nat.lt_succ_of_le (natDegree_map_le.trans hw)
    exact_mod_cast hlt
  -- 对近似样本使用低次多项式的拉格朗日插值恒等式。
  have hy (i : ℕ) : (y i:ℚ) = ∑ j ∈ T, (y j:ℚ)*c i j := by
    have he := congrArg (eval (u i)) (Lagrange.eq_interpolate hu hp')
    rw [heval] at he
    simpa only [hp] using he
  -- 用真实样本插值。基本节点外的每一点由刚性引理保证同样满足等式。
  let r := (Lagrange.interpolate T u) (fun j => (x j:ℚ))
  have hrD : r.natDegree ≤ D := by
    by_cases hz : r = 0
    · simp [hz]
    have hrlt : r.degree < T.card := Lagrange.degree_interpolate_lt _ hu
    rw [hT] at hrlt
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr hrlt)
  -- 将通过真实基本样本的插值多项式换回原坐标，并逐点核对全部样本。
  obtain ⟨q,hq,hq'⟩ := unscale r b h hh
  refine ⟨q,hq.trans hrD,?_⟩
  intro i hi
  rw [hq']
  change r.eval (u i) = (x i:ℚ)
  have hs : insert i T ⊆ S := Finset.insert_subset hi hTS
  apply (heval _ i).trans
  symm
  apply rigid T i v x y (hv.mono hTS) L B (h^(D+1)) hl hb _
    (fun j hj => hx j (hs hj)) (fun j hj => hd j (hs hj)) _ (hy i)
  · intro j hj k hk
    have := hv' j (hTS hj)
    have := hv' k (hs hk)
    rw [abs_le]
    omega
  · simpa only [hT,Nat.cast_succ,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using small

/-- 对固定方程选择统一的模数指数、素数下限和样本阈值。 -/
theorem recovery (P : Equation) (hp : P ≠ 0) :
    ∃ K : ℕ, ∀ m r : ℕ, K < m → K ≤ r →
    let h := (m:ℤ)^(r+1)
    ∀ (S : Finset ℕ) (x : ℕ → ℤ) (b z u : ℤ), K < S.card →
    (∀ j ∈ S, (j:ℤ) ≤ h*m^6 ∧ (j:ℤ) % h = b ∧ (m:ℤ) ∣ x j-z ∧
      (m:ℤ) ∣ 1-u*atPoint (derivative P) j (x j) ∧ atPoint P j (x j) = 0) →
    ∃ q ∈ branches P, ∀ j ∈ S, q.eval (j:ℚ) = x j := by
  let D := weight P
  obtain ⟨E,hsub⟩ := substitution_degree (ratEquation P) D
  obtain ⟨B,hB,hbound⟩ := root_bound P 1 D le_rfl
  let R := 6*(D+1)*(D+1)+6*D
  refine ⟨R+D+E+1+(((D:ℤ)+2)*B).toNat,?_⟩
  intro m r hm hr h S x b z u hs ht
  have hm' : 1 < m := by omega
  have mp : 0 < (m:ℤ) := by omega
  have hh : 0 < h := pow_pos mp _
  let v := fun j : ℕ => (j:ℤ) / h
  have eq (j : ℕ) (hj : j ∈ S) : b+h*v j = j := by
    rw [← (ht j hj).2.1]
    exact Int.emod_add_mul_ediv _ _
  have hv : Set.InjOn v S := by
    intro i hi j hj e
    have hi' := eq i hi
    rw [e,eq j hj] at hi'
    omega
  have hv' (j : ℕ) (hj : j ∈ S) : 0 ≤ v j ∧ v j ≤ (m:ℤ)^6 := by
    have h₁ := eq j hj
    have h₂ : 0 ≤ b := (ht j hj).2.1 ▸ Int.emod_nonneg _ hh.ne'
    have h₃ := (ht j hj).1
    exact ⟨Int.ediv_nonneg (by omega) hh.le, le_of_mul_le_mul_left (by linarith) hh⟩
  have hx (j : ℕ) (hj : j ∈ S) : |x j| ≤ B*(h*m^6)^D := by
    obtain ⟨h₁,_,_,hu,hP⟩ := ht j hj
    apply hbound _ _ _ (by have : 0 < h*(m:ℤ)^6 := (by positivity); omega) (by simpa using h₁) hP
    exact unit_ne_zero m hm' _ u hu
  -- 步长的一个额外因子严格超过所有节点分母及增长常数。
  have sm : ((D:ℤ)+2)*(((m:ℤ)^6)^(D+1))^(D+1)*(B*(h*m^6)^D) < h^(D+1) := by
    have hc : ((D:ℤ)+2)*B < m := by omega
    have hR : R ≤ r := by omega
    have lt : ((D:ℤ)+2)*B*(m:ℤ)^R < h := by
      rw [show h = (m:ℤ)^r*m from pow_succ _ _ ,mul_comm (((D:ℤ)+2)*B)]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
        (pow_le_pow_right₀ (by omega) hR) hc (by positivity) (by positivity)
    rw [pow_succ' h]
    apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_right lt (pow_pos hh D))
    unfold R
    rw [pow_add _ (6*(D+1)*(D+1)) (6*D), pow_mul, pow_mul, pow_mul, mul_pow]
    ring
  obtain ⟨w,hw,hw'⟩ := local_approximation P m u z b r D
  obtain ⟨q,hq,hq'⟩ := interpolate S v hv D (by omega) _ _ h hh (by
    have : 0 < (m:ℤ)^6 := by positivity
    omega) (by positivity) hv' sm b x w hw hx (by
      intro i hi
      obtain ⟨_,_,hz,hu,hP⟩ := ht i hi
      apply hw' _ _ hz
      · rwa [show b+(m:ℤ)^(r+1)*v i = i from eq i hi]
      · rwa [show b+(m:ℤ)^(r+1)*v i = i from eq i hi])
  have he (i : ℕ) (hi : i ∈ S) : q.eval (i:ℚ) = x i := by
    simpa [eq i hi] using hq' i hi
  refine ⟨q,?_,he⟩
  rw [branches,Multiset.mem_toFinset,mem_roots (ratEquation_ne_zero P hp),IsRoot.def]
  have cast : Set.InjOn (fun i : ℕ => (i:ℚ)) S := Nat.cast_injective.injOn
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero S cast ?_ (fun i hi => ?_)
  · exact degree_le_natDegree.trans_lt (by exact_mod_cast (hsub q hq).trans_lt (show E < S.card by omega))
  · simpa using eval_branch_eq_zero P q (i:ℤ) (x i) (by simpa using he i hi) (ht i hi).2.2.2.2

end
end Conjectures.Goldbach.ValueCount
