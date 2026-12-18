import Conjectures.Goldbach.AlreadSectorSlope.SectorPositive

/-!
# 压缩既约斜率的面多项式

当 n、k 互素时，同一权重层中所有横指数模 k 同余。
由此将面多项式写成 X^i·Q(X^k)，其中 Q 仍有整系数。正根 a 的重数等于 Q 在 a^k 处的重数。
同时提取 Q 次数所对应的指数，给出最高层权重的精确整数表达式。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

/-- 将每个横指数整除 k 取商，保留原系数，得到压缩面多项式。 -/
noncomputable def compressed (P : Poly) (n k M : ℕ) : ℤ[X] :=
  ∑ e ∈ layer P n k M, monomial (e 0/k) (P.coeff e)

variable {P : Poly} {n k M : ℕ} {a : ℝ}

/-- 把同层等权关系模 k 再消去与 k 互素的 n，得到横指数同余。 -/
theorem layer_mod {e f : Exponent} (he : e ∈ layer P n k M) (hf : f ∈ layer P n k M)
    (cp : Nat.Coprime n k) : e 0 % k = f 0 % k := by
  have eq := congrArg (· % k) ((layer_mem.mp he).2.trans (layer_mem.mp hf).2.symm)
  -- 权重中的纵向部分是 k 的倍数，求余后消失。
  simp only [weight,Nat.add_mul_mod_self_left] at eq
  exact Nat.ModEq.cancel_left_of_coprime cp.symm eq

/-- 选取任一层内指数的余数作公共幂因子，把其余多项式表示为 Q(X^k)。 -/
theorem factor_face {e : Exponent} (he : e ∈ layer P n k M) (cp : Nat.Coprime n k) :
    face P n k M 0 = X^(e 0 % k) * (compressed P n k M).comp (X^k) := by
  apply Polynomial.funext
  intro t
  rw [eval_mul,eval_pow,eval_X,eval_comp,eval_pow,eval_X,face,compressed,
    eval_finsetSum,eval_finsetSum,Finset.mul_sum]
  -- 逐项比较，利用带余除法恢复原横指数。
  apply Finset.sum_congr rfl
  intro f hf
  rw [eval_monomial,eval_monomial,layer_mod he hf cp,mul_left_comm,← pow_mul,
    ← pow_add,Nat.mod_add_div]

/-- 压缩多项式最高非零系数对应原层的一项，由此得到 M = k(nD+j)+ni。 -/
theorem compressed_degree (hp : compressed P n k M ≠ 0) :
    ∃ i j : ℕ, M = k*(n*(compressed P n k M).natDegree+j)+n*i := by
  let D := (compressed P n k M).natDegree
  have hd : (compressed P n k M).coeff D ≠ 0 := by
    rw [show D = (compressed P n k M).natDegree from rfl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp
  -- 若支撑中没有取得商 D 的指数，压缩面最高次系数只能为零。
  have ex : ∃ e ∈ layer P n k M, e 0/k = D := by
    by_contra! bad
    apply hd
    rw [compressed,finsetSum_coeff]
    exact Finset.sum_eq_zero (fun e he => coeff_monomial_of_ne _ (bad e he).symm)
  obtain ⟨e,he,eq⟩ := ex
  refine ⟨HMod.hMod (e 0) k,e 1,?_⟩
  -- 从找到的指数取余数 i 和纵指数 j，再展开权重。
  have hw : n*e 0+k*e 1 = M := (layer_mem.mp he).2
  change M = k*(n*D+e 1)+n*(HMod.hMod (e 0) k)
  rw [← eq]
  calc
    M = n*(HMod.hMod (e 0) k+k*(e 0/k))+k*e 1 := by rw [Nat.mod_add_div,hw]
    _ = _ := by ring

/-- 当 a 为正且 k 非零时，X^k−a^k 在 a 处恰有一个单根。 -/
private theorem simple_power (hk : 0 < k) (ha : 0 < a) :
    rootMultiplicity a (X^k-C (a^k)) = 1 := by
  -- 幂函数在正点的导数为正。
  have hder : (derivative (X^k-C (a^k))).eval a ≠ 0 := by
    rw [derivative_sub,derivative_X_pow,derivative_C,sub_zero,eval_mul,eval_C,eval_pow,eval_X]
    positivity
  have hp : X^k-C (a^k) ≠ 0 := by
    intro he
    rw [he] at hder
    simp at hder
  have root : (X^k-C (a^k)).IsRoot a := by simp [Polynomial.IsRoot.def]
  -- 函数值为零给出重数下界，导数非零排除二重及更高重数。
  have lower := (rootMultiplicity_pos hp).mpr root
  have upper : ¬ 1 < rootMultiplicity a (X^k-C (a^k)) := by
    intro h
    exact hder ((one_lt_rootMultiplicity_iff_isRoot_iterate_derivative hp).mp h 1 le_rfl)
  omega

/-- 非零多项式的 j 次幂在任一点的重数等于原重数的 j 倍。 -/
private theorem root_power {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) (j : ℕ) :
    rootMultiplicity a (p^j) = j * p.rootMultiplicity a := by
  induction j with
  | zero =>
    rw [pow_zero,zero_mul,rootMultiplicity_eq_zero]
    simp [Polynomial.IsRoot.def]
  | succ j ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp),ih,Nat.succ_mul]

/-- 在正根 a 处以 X^k 代入，所得根重数等于压缩多项式在 a^k 处的重数。 -/
private theorem root_subst {q : ℝ[X]} (hq : q.comp (X^k) ≠ 0)
    (hk : 0 < k) (ha : 0 < a) :
    rootMultiplicity a (q.comp (X^k)) = q.rootMultiplicity (a^k) := by
  have hq' : q ≠ 0 := by rintro rfl; simp at hq
  -- 在 a^k 处取尽全部线性因子，记余下的商为 p。
  let m := q.rootMultiplicity (a^k)
  let p := q /ₘ (X-C (a^k))^m
  have eq : q.comp (X^k) = (X^k-C (a^k))^m * p.comp (X^k) := by
    have e := congrArg (fun u : ℝ[X] => u.comp (X^k))
      (pow_mul_divByMonic_rootMultiplicity_eq q (a^k))
    simpa only [mul_comp,pow_comp,sub_comp,X_comp,C_comp] using e.symm
  -- 代入后，余下的因子在 a 处仍不为零。
  have hz : ¬ (p.comp (X^k)).IsRoot a := by
    rw [Polynomial.IsRoot.def,eval_comp,eval_pow,eval_X]
    exact eval_divByMonic_pow_rootMultiplicity_ne_zero (a^k) hq'
  -- 每个被提取出的线性因子在代入后仍贡献一次重数。
  have hs := simple_power hk ha
  have hp : X^k-C (a^k) ≠ 0 := (rootMultiplicity_pos'.mp (by rw [hs]; decide)).1
  rw [eq] at hq ⊢
  rw [rootMultiplicity_mul hq,root_power hp,hs,mul_one,rootMultiplicity_eq_zero hz,add_zero]

/-- 压缩面非零，在 a^k 处有根，且该重数恰好等于原面在正根 a 处的重数。 -/
theorem compress_root (h : TopLayer P n k M) (hn : 0 < n) (hk : 0 < k)
    (cp : Nat.Coprime n k) (ha : 0 < a) (hr : (asReal (face P n k M 0)).IsRoot a) :
    compressed P n k M ≠ 0 ∧ (asReal (compressed P n k M)).IsRoot (a^k) ∧
      (asReal (face P n k M 0)).rootMultiplicity a =
      (asReal (compressed P n k M)).rootMultiplicity (a^k) := by
  obtain ⟨e,he⟩ := h.1
  have hp := asReal_ne ((face_nonzero hn hk 0).mpr h.1)
  have pos := (rootMultiplicity_pos hp).mpr hr
  -- 把整系数分解映入实数域。
  have fac : asReal (face P n k M 0) =
      X^(HMod.hMod (e 0) k) * (asReal (compressed P n k M)).comp (X^k) := by
    rw [factor_face he cp,asReal,Polynomial.map_mul,Polynomial.map_comp,
      Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_X]
    rfl
  -- 公共幂因子在正点不消失，故它对根重数的贡献为零。
  have eq : (asReal (face P n k M 0)).rootMultiplicity a =
      (asReal (compressed P n k M)).rootMultiplicity (a^k) := by
    rw [fac] at hp ⊢
    have hz : ¬ (X^(HMod.hMod (e 0) k) : ℝ[X]).IsRoot a := by simp [Polynomial.IsRoot.def,ha.ne']
    rw [rootMultiplicity_mul hp,rootMultiplicity_eq_zero hz,zero_add,
      root_subst (right_ne_zero_of_mul hp) hk ha]
  -- 原重数为正，因此压缩多项式既非零也有指定的根。
  rw [eq] at pos
  obtain ⟨hne,hroot⟩ := rootMultiplicity_pos'.mp pos
  refine ⟨?_,hroot,eq⟩
  intro bad
  apply hne
  simp [asReal,bad]

end Conjectures.Goldbach.SectorPacking.Newton
