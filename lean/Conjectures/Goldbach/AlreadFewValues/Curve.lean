import Conjectures.Goldbach.AlreadFewValues.Interpolation
import Mathlib.NumberTheory.Bertrand

/-!
# 例外曲线上的不同值
对素数 m 以及充分大的固定指数 k，按值模 m^k 和两坐标与导数逆元模 m 分类。
每个好类中同时恢复两条有理支。坏类由固定非零多项式在有限域上的根数控制。
-/
namespace Conjectures.Goldbach.ValueCount
open Conjectures.Goldbach.SectorPacking Conjectures.Goldbach.SectorPacking.Curve
open Conjectures.Goldbach.SectorPacking.Newton Polynomial Filter

/-- 全格非负性排除在无穷多个整数上同时取整数值的右逆。 -/
theorem no_inverse {F : Poly} (hf : ∀ z, 0 ≤ value F z) (p q : ℚ[X]) :
    ∀ᶠ n : ℕ in atTop, ∀ z, value F z = n → p.eval (n:ℚ) = z.1 →
      q.eval (n:ℚ) = z.2 → False := by
  by_contra! h
  have e : branch_composition p q F = X := by
    apply branch_frequent_eq _ _ Nat.cast_injective (x := fun n : ℕ => (n:ℚ))
    apply h.mono
    rintro n ⟨z,hz,hp,hq,_⟩
    rw [branch_specialize p q F _ _ _ hp hq,eval_X]
    simpa [value] using congrArg (Int.cast : ℤ → ℚ) hz
  obtain ⟨n,z,_,hp,hq,_⟩ := h.exists
  obtain ⟨a,ha,pa⟩ := branch_modulus p
  obtain ⟨b,hb,qb⟩ := branch_modulus q
  -- 在同一剩余类上选择一个负数，两个坐标仍然是整数。
  let t := (n:ℤ)-a*b*(n+1)
  have ht : t < 0 := by
    have h₁ : 1 ≤ a*b := by have := mul_pos ha hb; omega
    unfold t
    nlinarith
  have hd : a*b ∣ t-n := ⟨-((n:ℤ)+1),by unfold t; ring⟩
  obtain ⟨u,hu⟩ := pa n t z.1 ((dvd_mul_right _ _).trans hd) (by simpa using hp)
  obtain ⟨v,hv⟩ := qb n t z.2 ((dvd_mul_left _ _).trans hd) (by simpa using hq)
  have he := branch_specialize p q F _ _ _ hu hv
  rw [e,eval_X] at he
  have hv' : t = value F (u,v) := Int.cast_injective he
  exact ht.not_ge (hv' ▸ hf (u,v))

/-- 模素数非零的整数有整数逆元代表。 -/
theorem inv_mod (m : ℕ) (hm : Nat.Prime m) (a : ℤ) (ha : ¬ (m:ℤ) ∣ a) :
    ∃ u : ℤ, (m:ℤ) ∣ 1-u*a := by
  let : Fact m.Prime := ⟨hm⟩
  have hn := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a m).mp ha
  refine ⟨((a:ZMod m)⁻¹).val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_⟩
  simp [inv_mul_cancel₀ hn]

/-- 一个固定非零多项式在坏类中至多产生次数乘以商区间长度个整数。 -/
theorem bad_card (D : ℤ[X]) (hD : D ≠ 0) (m k : ℕ) (hm : m.Prime)
    (hlarge : D.leadingCoeff.natAbs < m) (T : Finset ℕ)
    (ht : ∀ j ∈ T, j < m^(k+1) ∧ (m:ℤ) ∣ D.eval j) :
    T.card ≤ D.natDegree*m^k := by
  let : Fact m.Prime := ⟨hm⟩
  let g := D.map (Int.castRingHom (ZMod m))
  have hn : g ≠ 0 := by
    intro he
    have e : (D.leadingCoeff:ZMod m) = 0 := by
      simpa only [g,coeff_map,coeff_zero,Int.coe_castRingHom,coeff_natDegree] using congrArg (fun p : (ZMod m)[X] => p.coeff D.natDegree) he
    have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
    exact hlarge.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hD)) (by simpa using hd))
  let U := g.roots.toFinset
  have hu : U.card ≤ D.natDegree :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  refine le_trans (b := (U ×ˢ Finset.range (m^k)).card) ?_ (by
    rw [Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_right _ hu)
  apply Finset.card_le_card_of_injOn (fun j : ℕ => ((j:ZMod m),j/m))
  · intro j hj
    obtain ⟨hl,hd⟩ := ht j hj
    refine Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ?_),
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm.pos).mpr (by rwa [← pow_succ]))⟩
    simp [IsRoot.def,g,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd]
  · intro i _ j _ e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    have h₃ : i % m = j % m := by simpa [ZMod.val_natCast] using congrArg ZMod.val h₁
    exact (Nat.mod_add_div i m).symm.trans (by rw [h₃,h₂,Nat.mod_add_div])

/-- 每个坐标各自的方程、判别因子和导数整除关系。 -/
theorem coordinate (F H : Poly) (hH : H ≠ 0) (i : Fin 2) :
    ∃ (P : Equation) (D : ℤ[X]), P ≠ 0 ∧ D ≠ 0 ∧
      ∀ z : Pt, value H z = 0 → let x := ![z.1,z.2] i
      atPoint P (value F z) x = 0 ∧ atPoint (derivative P) (value F z) x ∣ D.eval (value F z) := by
  obtain ⟨P,D,hp,hd,h₁,h₂⟩ := eliminate_coordinate F H hH i
  refine ⟨P,D,hp,hd,fun z hz => ?_⟩
  dsimp only
  rw [atPoint_eq,atPoint_eq]
  have h := h₁ ![z.1,z.2] hz
  exact ⟨h,h₂ _ _ h⟩

set_option maxHeartbeats 1000000 in
/-- 在素数幂尺度上，例外曲线值的个数至少节省一个素因子。 -/
theorem curve_count (F H : Poly) (hf : ∀ z, 0 ≤ value F z) (hH : H ≠ 0) :
    ∃ k C : ℕ, ∀ m : ℕ, m.Prime → C < m → ∀ T : Finset ℕ,
      (∀ j ∈ T, j < m^(k+1) ∧ ∃ z, value F z = j ∧ value H z = 0) →
      T.card ≤ C*m^k := by
  classical
  obtain ⟨P,D,hP,hD,hp⟩ := coordinate F H hH 0
  obtain ⟨Q,E,hQ,hE,hq⟩ := coordinate F H hH 1
  obtain ⟨a,ha⟩ := recovery P hP
  obtain ⟨b,hb⟩ := recovery Q hQ
  have no : ∀ᶠ n : ℕ in atTop, ∀ p ∈ branches P, ∀ q ∈ branches Q,
      ∀ z, value F z = n → p.eval (n:ℚ) = z.1 → q.eval (n:ℚ) = z.2 → False :=
    (eventually_all_finset _).mpr fun p _ =>
      (eventually_all_finset _).mpr fun q _ => no_inverse hf p q
  obtain ⟨N,hN⟩ := eventually_atTop.mp no
  let G := D*E
  let r := a+b
  let k := (r+1)+5
  let C := G.leadingCoeff.natAbs + G.natDegree + N + r
  refine ⟨k,C,?_⟩
  intro m hm hc T ht
  have ma : a < m := by unfold C r at hc; omega
  have mb : b < m := by unfold C r at hc; omega
  -- 所有小值和模判别式的根可以直接计数。
  let bad := fun j : ℕ => (m:ℤ) ∣ G.eval j
  let U := T.filter (fun j => ¬ bad j)
  let V := U.filter (fun j => ¬ j < N)
  have badBound : (T.filter bad).card ≤ G.natDegree*m^k := by
    apply bad_card G (mul_ne_zero hD hE) m k hm (by unfold C at hc; omega)
    intro j hj
    exact ⟨(ht j (Finset.mem_filter.mp hj).1).1,(Finset.mem_filter.mp hj).2⟩
  have small : (U.filter (fun j => j < N)).card ≤ N :=
    (Finset.card_le_card (t := Finset.range N) (fun _ h =>
      Finset.mem_range.mpr (Finset.mem_filter.mp h).2)).trans_eq (Finset.card_range _)
  have good (j : ℕ) (hj : j ∈ V) : j ∈ T ∧ ¬ bad j ∧ N ≤ j := by
    obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hj
    exact ⟨(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2,by omega⟩
  choose! z hz using fun j hj => (ht j (good j hj).1).2
  let x := fun j => (z j).1
  let y := fun j => (z j).2
  let d := fun j : ℕ => atPoint (derivative P) j (x j)
  let e := fun j : ℕ => atPoint (derivative Q) j (y j)
  have eqs (j : ℕ) (hj : j ∈ V) :
      atPoint P j (x j) = 0 ∧ atPoint Q j (y j) = 0 ∧
      (∃ u : ℤ, (m:ℤ) ∣ 1-u*d j) ∧ (∃ u : ℤ, (m:ℤ) ∣ 1-u*e j) := by
    have l := hp (z j) (hz j hj).2
    have w := hq (z j) (hz j hj).2
    rw [(hz j hj).1] at l w
    have ng : ¬ (m:ℤ) ∣ D.eval (j:ℤ) * E.eval (j:ℤ) := by
      simpa [bad,G,eval_mul] using (good j hj).2.1
    exact ⟨l.1,w.1,inv_mod _ hm _ (fun h => ng (dvd_mul_of_dvd_left (h.trans l.2) _)),
      inv_mod _ hm _ (fun h => ng (dvd_mul_of_dvd_right (h.trans w.2) _))⟩
  -- 同色点同时共用两坐标的起始值和导数逆元。
  let : NeZero m := ⟨hm.ne_zero⟩
  choose! f hf' using fun j hj => code m hm.one_lt (x j) (d j) (eqs j hj).2.2.1
  choose! g hg' using fun j hj => code m hm.one_lt (y j) (e j) (eqs j hj).2.2.2
  let h := m^(r+1)
  have hpos : 0 < h := pow_pos hm.pos _
  let color : ℕ → Fin h × Palette m := fun j => (⟨j % h,Nat.mod_lt j hpos⟩,f j,g j)
  have card : V.card ≤ Fintype.card (Fin h × Palette m) * r := by
    by_contra! lt
    obtain ⟨c,_,hc'⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := V) (t := Finset.univ) (f := color) (n := r)
      (fun _ _ => Finset.mem_univ _) (by simpa using lt)
    let S := V.filter fun j => color j = c
    have mem (j) (hj : j ∈ S) := (Finset.mem_filter.mp hj).1
    have data (j) (hj : j ∈ S) :
        (j:ℤ) ≤ (m:ℤ)^(r+1)*m^6 ∧ (j:ℤ) % (m:ℤ)^(r+1) = c.1.val ∧
        f j = c.2.1 ∧ g j = c.2.2 := by
      rw [← (Finset.mem_filter.mp hj).2]
      refine ⟨?_,by rw [Int.natCast_emod]; simp [h], rfl,rfl⟩
      have le := (ht j (good j (mem j hj)).1).1.le
      change j ≤ m^((r+1)+6) at le
      rw [pow_add m (r+1)] at le
      exact_mod_cast le
    obtain ⟨p,hp',px⟩ := ha m r ma (by unfold r; omega) S x c.1.val c.2.1.1.val c.2.1.2.val
      ((Nat.le_add_right a b).trans_lt hc') (by
        intro j hj
        obtain ⟨hl,hr,he,_⟩ := data j hj
        rw [← he]
        exact ⟨hl,hr,(hf' j (mem j hj)).1,(hf' j (mem j hj)).2,(eqs j (mem j hj)).1⟩)
    obtain ⟨q,hq',qy⟩ := hb m r mb (by unfold r; omega) S y c.1.val c.2.2.1.val c.2.2.2.val
      ((Nat.le_add_left b a).trans_lt hc') (by
        intro j hj
        obtain ⟨hl,hr,_,he⟩ := data j hj
        rw [← he]
        exact ⟨hl,hr,(hg' j (mem j hj)).1,(hg' j (mem j hj)).2,(eqs j (mem j hj)).2.1⟩)
    obtain ⟨j,hj⟩ := Finset.card_pos.mp ((Nat.zero_le r).trans_lt hc')
    exact hN j (good j (mem j hj)).2.2 p hp' q hq' (z j)
      (hz j (mem j hj)).1 (px j hj) (qy j hj)
  -- 颜色数是 m 的 k−1 次幂，留出一个冗余因子。
  have col : Fintype.card (Fin h × Palette m) ≤ m^k := by
    simp only [Palette,Fintype.card_prod,Fintype.card_fin]
    unfold k
    rw [pow_add m (r+1)]
    apply Nat.mul_le_mul_left
    exact (show m*m*(m*m) = m^4 by ring).trans_le (Nat.pow_le_pow_right hm.pos (by decide))
  have bound := card.trans (Nat.mul_le_mul_right r col)
  have sp : N ≤ N*m^k := Nat.le_mul_of_pos_right N (pow_pos hm.pos _)
  have part : (T.filter bad).card + U.card = T.card := Finset.card_filter_add_card_filter_not _
  have part' : (U.filter (fun j => j<N)).card + V.card = U.card :=
    Finset.card_filter_add_card_filter_not _
  unfold C
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,mul_comm r]
  omega

end Conjectures.Goldbach.ValueCount
