import Conjectures.Goldbach.AlreadSectorDegree.AngleBasic
import Conjectures.Goldbach.AlreadSectorDegree.AngleEscape

/-!
# 有限个整格角扇区的并在代数曲线外仍保留线性多个格点

设 F 在 S 上双射到 K 的非负整数倍。若 S 是标准扇区经过可逆整数矩阵
所得的有限并，就在每个子块上用逆矩阵恢复标准坐标，排除反复命中的
有理多项式支。对于固定支对，在各块共同的尾部排除即可，块只需覆盖 S，
不必互不相交。

对于任意非零 H，对 H=0 的两个坐标分别消元。利用斜率题中已经证明的
模幂插值和等差列计数，得到任意大的截断 N，使这条曲线以外仍有至少
N/C 个不同格点满足函数值绝对值至多 N，其中 C 为固定正整数。
这与曲线外的严格次线性上界矛盾。
-/

namespace Conjectures.Goldbach.SectorPacking.Angle

open Newton Polynomial Filter

namespace Lower

/-- 把两个有理多项式按指定整数行向量组合，形成变换后的单个坐标。 -/
noncomputable def component (u v : ℤ) (p q : ℚ[X]) : ℚ[X] :=
  C (u:ℚ)*p + C (v:ℚ)*q

/-- 在支对命中整点时，线性组合的求值就是整点坐标的相同线性组合。 -/
theorem component_eval (u v : ℤ) {p q : ℚ[X]} {t : ℚ} {z : Pt}
    (hp : p.eval t = z.1) (hq : q.eval t = z.2) :
    (component u v p q).eval t = ((u*z.1+v*z.2:ℤ):ℚ) := by
  -- 先在有理数域求值，最后才将整数的和与积嵌入有理数域。
  rw [component,eval_add,eval_mul,eval_C,eval_mul,eval_C,hp,hq]
  push_cast
  rfl

/-- 一个块上有值域包含关系和单射性，就可以用逆矩阵排除多项式支。
这里把值函数拉回标准坐标，同时把描述原像的支对乘以逆矩阵。 -/
theorem piece_escape {A : Frame} {a : ℝ} {F : Poly} {K : ℕ}
    (hu : A.unit) (ha : 0 < a) (hk : 0 < K)
    (hm : Set.MapsTo (value F) (piece A a) (Set.range (fun n : ℕ => (K:ℤ)*n)))
    (hi : Set.InjOn (value F) (piece A a)) : Escape F K (piece A a) := by
  -- 每个标准格点都映入原块，拉回多项式的值等于块内原多项式的值。
  have hmem (z : Pt) (hz : Inside a z.1 z.2) : A.act z ∈ piece A a := ⟨z,hz,rfl⟩
  have hm' : Set.MapsTo (value (A.pull F)) {z | Inside a z.1 z.2}
      (Set.range (fun n : ℕ => (K:ℤ)*n)) := by
    intro z hz
    rw [Frame.pull_value]
    exact hm (hmem z hz)
  -- 原函数的单射性给出两个像点相同，再用整格坐标变换的单射性还原。
  have hi' : Set.InjOn (value (A.pull F)) {z | Inside a z.1 z.2} := by
    intro z hz w hw he
    rw [Frame.pull_value,Frame.pull_value] at he
    exact A.injective hu (hi (hmem z hz) (hmem w hw) he)
  intro p q
  -- 先固定逆矩阵的两行给出的新支对，因而尾部编号与所取格点无关。
  have hes := standard ha hk hm' hi' (component A.inv.p A.inv.q p q)
    (component A.inv.r A.inv.s p q)
  filter_upwards [hes] with n hn
  rintro _ ⟨z,hz,rfl⟩ he hp hq
  apply hn z hz (by rwa [Frame.pull_value])
  · rw [component_eval _ _ (z := A.act z) hp hq]
    exact congrArg (fun x : Pt => (x.1:ℚ)) (A.left hu z)
  · rw [component_eval _ _ (z := A.act z) hp hq]
    exact congrArg (fun x : Pt => (x.2:ℚ)) (A.left hu z)

/-- 子块只继承值域包含关系和单射性。对每一对支，有限并的排除阈值
可由两个子集的充分大条件取交得到。 -/
theorem covered_escape {S : Set Pt} {F : Poly} {K : ℕ}
    (hs : Covered S) (hk : 0 < K)
    (hm : Set.MapsTo (value F) S (Set.range (fun n : ℕ => (K:ℤ)*n)))
    (hi : Set.InjOn (value F) S) : Escape F K S := by
  -- 归纳命题保留值域与单射性这两个前提，避免在单个子块上要求满射。
  revert hm hi
  refine hs (fun U => Set.MapsTo (value F) U (Set.range (fun n : ℕ => (K:ℤ)*n)) →
    Set.InjOn (value F) U → Escape F K U) (fun _ _ hu ha => piece_escape hu ha hk) ?_
  intro U V left right hmap hinj p q
  have hU := left (fun _ hz => hmap (Or.inl hz)) (hinj.mono Set.subset_union_left) p q
  have hV := right (fun _ hz => hmap (Or.inr hz)) (hinj.mono Set.subset_union_right) p q
  -- 落在交集中的点可用任一侧的排除结论，无须处理边界的重复计数。
  filter_upwards [hU,hV] with n hu hv
  rintro z (hz|hz)
  · exact hu z hz
  · exact hv z hz

/-- 在任意格点集上，只要有满射性与支对排除条件，就能直接沿用斜率题的
曲线消元和模幂插值计数。抽取原像的过程只使用满射性。 -/
theorem dense {S : Set Pt} {F : Poly} {K : ℕ} (hk : 0 < K)
    (honto : Set.SurjOn (value F) S (Set.range (fun n : ℕ => (K:ℤ)*n)))
    (hes : Escape F K S) (H : Poly) (hH : H ≠ 0) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∃ᶠ N : ℕ in atTop, ∃ T : Finset Pt, 0 < N ∧
      (∀ z ∈ T, z ∈ S ∧ value H z ≠ 0 ∧ |(value F z:ℝ)| ≤ (N:ℝ)) ∧
      N ≤ C₀*T.card := by
  -- 对每个编号选一次原像。不同编号有不同函数值，故选择函数自动是单射。
  have hpre (n : ℕ) : ∃ z ∈ S, value F z = (K:ℤ)*n := honto (Set.mem_range_self n)
  choose z hz hval using hpre
  have hinj : Function.Injective z := by
    intro i j he
    have hv := hval i
    rw [he,hval] at hv
    have hk' : (K:ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    exact Nat.cast_injective (mul_left_cancel₀ hk' hv.symm)
  -- 两坐标的消元多项式共用相同的参数与同一条例外曲线。
  let hit := fun n => value H (z n) = 0
  obtain ⟨P,D,hP,hD,hx⟩ := Curve.coordinate_control F H hH K z hval 0
  obtain ⟨Q,E,hQ,hE,hy⟩ := Curve.coordinate_control F H hH K z hval 1
  -- 一条足够长的等差列若全被曲线命中，就会恢复一对有理支。
  -- 已证支对最终不再命中，因此每条这样的列都至少有一个曲线外的编号。
  have gaps := Curve.block_gap P Q D E hP hQ hD hE K hk (fun n => (z n).1)
    (fun n => (z n).2) hit hx hy (by
      intro p _ q _
      filter_upwards [hes p q] with n hn
      exact fun _ => hn (z n) (hz n) (hval n))
  -- 选取互不相交的列并统计缺口。用原像映射把编号集变成不重复的格点集。
  obtain ⟨C₀,hC,hcount⟩ := Curve.count_gaps K hk hit gaps
  refine ⟨C₀,hC,hcount.mono ?_⟩
  rintro N ⟨T,hN,hout,hcard⟩
  refine ⟨T.image z,hN,?_,?_⟩
  · intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    refine ⟨hz i,(hout i hi).1,?_⟩
    rw [hval]
    push_cast
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact_mod_cast (hout i hi).2
  · rwa [Finset.card_image_of_injective T hinj]

end Lower

/-- 由有限个整格扇区块组成的区域上，整数双射不能在一条固定的代数曲线外
取得严格次线性的计数上界。 -/
theorem lower {S : Set Pt} {F : Poly} {K : ℕ}
    (hs : Covered S) (hk : 0 < K) (hf : Bij F S K) : ¬ OffSparse F S := by
  -- 先从值域包含和单射性得到支的排除，再用全局满射性得到正比例下界。
  have he := Lower.covered_escape hs hk hf.mapsTo hf.injOn
  exact fun h => h.not_dense (Lower.dense hk hf.surjOn he)

end Conjectures.Goldbach.SectorPacking.Angle
