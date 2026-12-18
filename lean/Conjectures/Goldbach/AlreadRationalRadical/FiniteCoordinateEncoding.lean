import Conjectures.Goldbach.AlreadRationalRadical.WeightedModelPairs
import Conjectures.Goldbach.AlreadRationalRadical.TaggedSubmoduleRecovery

/-! 将有限坐标按指标分组，比较限制映射前后的条件并控制编码规模。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType60 {T:Sort*} (_:T) := T

/- P.M84683 -/
section
open Finset Filter Topology
namespace APF
open ForTranscendental.ProdType in
/-- 选取n₀控制J -/
theorem expBd112 {O:MemMaxMax} (h: ¬ Max2 O) {η:ℝ} (hη:0 < η): ∃ n₀ ∈ O.mem, ∀ C:ℝ, 1 ≤ C → ∀ n:ℕ,
    n₀ C ≤ n → ∀ θ:ℝ, ∃ J:ℕ, (J:ℝ) ≤ Real.exp (η*n) ∧ HasDyadCycApprox n J θ (Real.exp (-C*n)) := by
  have existsCongr:0 < η/3 := by positivity
  obtain ⟨L, hL1Aux, hL⟩: ∃ L:ℕ, 1 ≤ L ∧ Real.log 2 ≤ η/3*L :=
    ⟨⌈Real.log 2/(η/3)⌉₊ + 1, by omega, (div_le_iff₀' existsCongr).1 ((Nat.le_ceil _).trans (by simp))⟩
  have hL':(1:ℝ) ≤ L := by exact_mod_cast hL1Aux
  refine ((MemMaxMax.ChainValid.evalIff (topNeIff (Q := Fin (2^L)) h _ existsCongr) (K := 2*L) (by linarith)).depGt
    (O.constLe (4^L/(η/3)))).mono ?_
  rintro C hC n ⟨⟨short3, H⟩, hn⟩ θ
  obtain ⟨l, r, hr, rfl⟩: ∃ l r, r < L ∧ n = L*l+r := ⟨n/L, n % L, Nat.mod_lt _ hL1Aux, (Nat.div_add_mod n L).symm⟩
  set n := L*l+r with hnl
  have hn':(n:ℝ) = L*l+r := by simp [hnl]
  have hr':(r:ℝ) ≤ L := by exact_mod_cast hr.le
  have hr0:(0:ℝ) ≤ r := r.cast_nonneg
  have loc62:(L:ℝ) ≤ L*C := le_mul_of_one_le_right L.cast_nonneg hC
  have hl:(l:ℝ) ≤ L*l := le_mul_of_one_le_left l.cast_nonneg hL'
  have hn2:(n:ℝ) ≤ 2*L*l := by linarith
  obtain ⟨J, hJA, hA⟩ := H l hn2 θ
  have e:Fin (2^n) ≃ (Fin l → Fin (2^L)) × Fin (2^r) :=
    Fintype.equivOfCardEq (by simp [hnl, pow_add, pow_mul])
  obtain ⟨J', hJ', hI⟩ := ((topAcc (Fintype.card_fin _) hA).mvPId6 e).accBd (Nat.le_add_right _ r)
  refine ⟨J', hJ'.trans ?_, hI.mono (Real.exp_le_exp.2 (by nlinarith))⟩
  have h1:(J:ℝ) ≤ Real.exp (η/3*n) := hJA.trans (by gcongr Real.exp (_ * ?_); linarith)
  have h2:(2:ℝ)^l ≤ Real.exp (η/3*n) := by
    rw [← Real.exp_log two_pos, ← Real.exp_nat_mul, Real.exp_le_exp]
    calc l*Real.log 2 ≤ l*(η/3*L) := by gcongr
      _ = η/3*(L*l) := by ring
      _ ≤ η/3*n := by gcongr; linarith
  have h3:(Fintype.card (Fin (2^r)):ℝ)^2 ≤ Real.exp (η/3*n) := by
    rw [div_le_iff₀' existsCongr] at hn
    refine le_trans ?_ (hn.trans (AccPow.expBd9 _))
    calc _ = (4:ℝ)^r := by rw [Fintype.card_fin, Nat.cast_pow, ← pow_mul, pow_mul']; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr.le
  calc _ ≤ Real.exp (η/3*n)*Real.exp (η/3*n)*Real.exp (η/3*n) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
/-- 反证得Max2 MemMaxMax.memUniv -/
theorem DyadicBd.maxUniv (h:DyadicBd):Max2 MemMaxMax.memUniv := by
  obtain ⟨δ, C, hδ, H⟩ := h
  by_contra hc
  have l2A:0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨n₀, -, h1⟩ := expBd112 hc (mul_pos hδ l2A)
  obtain ⟨N, hN, hN'⟩ := (H.and_eventually (eventually_ge_atTop ⌈n₀ (2*C+1)⌉₊)).exists
  obtain ⟨J, hJA, hI⟩ := h1 (2*C+1) (by linarith [Nat.cast_nonneg (α := ℝ) C]) N (Nat.ceil_le.1 hN')
    (1/2^(C*N))
  refine hN J (hJA.trans_eq ?_) (hI.mono ?_)
  · rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
  · rw [one_div, ← Real.exp_log (x := 2^(2*C*N)) (by positivity), ← Real.exp_neg, Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have:Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (Nat.cast_nonneg (α := ℝ) N), Nat.cast_nonneg (α := ℝ) N]
namespace ForTranscendental
open DCB
/-- 通过memConst2构造memConst -/
abbrev memConst:MemMaxMax := MemMaxMax.memConst2 3 (by norm_num)
open ProdType in
/-- 构造MvPHouse所需见证 -/
private theorem permGt {n J J' lo hi acc z:ℕ} (hhi:0 < hi) (hJA:J ≤ J') (hJ':J' ≤ 2^n)
    (hlo:acc+3*n+1 ≤ lo) (hz:3*n+2 ≤ z) (h:HasDyadCycApprox n J (1/2^hi) (1/2^(hi+acc+1))) :
    MvPHouse (oppositeIndicator n) (fun t => ∃ p ≤ n, SignTypeH (curveSubm := fun _ => Fin (2^n)) resultantIffRoots ![p, p, n-p, n-p] t)
      J' lo hi acc z := by
  obtain ⟨t, Z, h⟩ := h
  refine valAcc ⟨0, n.zero_le, fun _ _ _ => 0, fun _ _ _ _ _ => rfl, fun x => by simp⟩ hhi
    (fun j => signType2 (t j).table) (fun j => ⟨_, (t j).hp, finCases3 _⟩) (fun j => (t j).h) Z
    (fun x => ⟨?_, ?_⟩) hlo hz hJA fun x => by simpa only [intgEqExp] using h x
  · refine le_trans ?_ (one_le_pow₀ one_le_two)
    unfold oppositeIndicator
    split_ifs <;> simp
  · have hj: ∀ j, |signType2 (t j).table x| ≤ (2^n)^2 := fun j => by
      simpa only [Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' (t j).hp, Nat.cast_pow, Nat.cast_ofNat]
        using cardType (t j).table x
    have hJn:(J:ℤ) ≤ 2^n := by exact_mod_cast hJA.trans hJ'
    calc _ ≤ (J:ℤ)*(2^n)^2 := by simpa using sum_le_card_nsmul univ _ _ fun j _ => hj j
      _ ≤ 2^n*(2^n)^2 := by gcongr
      _ = _ := by ring
/-- 选取n₀满足MvPHouse -/
theorem logLogPos5 (h: ¬ Max2 memConst):Perm2 := by
  intro ρ hρ
  have l2A:0 < Real.log 2 := Real.log_pos one_lt_two
  have hLamBd4:(0:ℝ) < ρ := by exact_mod_cast hρ
  obtain ⟨f, ⟨a, ha⟩, H⟩ := expBd112 h (η := Real.log 2/(2*ρ)) (by positivity)
  refine ⟨8 * ⌈a⌉₊ + ρ, 5, fun C C' n hC hC' hn => ?_⟩
  have hLeTrans4:ρ ≤ n := le_trans (Nat.le_add_left _ _) ((Nat.le_mul_of_pos_right _ (by positivity)).trans hn)
  have hcomapA:(1:ℝ) ≤ (C+C'+1:ℕ) := by exact_mod_cast Nat.le_add_left 1 _
  have hAddEqBy_86:f (C+C'+1:ℕ) ≤ n := by
    have h1: ⌈a⌉₊ * (C+C'+1)^3 ≤ n :=
      calc _ ≤ ⌈a⌉₊ * (2*(C+C'))^3 := by gcongr; omega
        _ = 8 * ⌈a⌉₊ * (C+C')^3 := by ring
        _ ≤ (8 * ⌈a⌉₊ + ρ)*(C+C')^3 := by gcongr; omega
        _ ≤ n := hn
    calc _ ≤ a*((C+C'+1:ℕ):ℝ)^3 := ha _ hcomapA
      _ ≤ ⌈a⌉₊ * ((C+C'+1:ℕ):ℝ)^3 := by gcongr; exact Nat.le_ceil a
      _ ≤ n := by exact_mod_cast h1
  obtain ⟨J, hJA, hI⟩ := H _ hcomapA n hAddEqBy_86 (1/2^(C'*n))
  have hJ':J ≤ 2^(n/ρ) := by
    have h1:n ≤ 2*ρ*(n/ρ) := by
      have := Nat.lt_mul_div_succ n hρ
      have := Nat.mul_le_mul_left ρ (Nat.div_pos hLeTrans4 hρ)
      nlinarith
    have h2:(n:ℝ) ≤ 2*ρ*(n/ρ:ℕ) := by exact_mod_cast h1
    have h3:Real.exp (Real.log 2/(2*ρ)*n) ≤ 2^(n/ρ) := by
      rw [← Real.exp_log (x := 2^(n/ρ)) (by positivity), Real.log_pow, Real.exp_le_exp, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast hJA.trans h3
  refine permGt (Nat.mul_pos hC' (by omega)) hJ' (Nat.pow_le_pow_right two_pos (n.div_le_self ρ))
    (by rw [add_mul]; omega) (by omega) (hI.mono ?_)
  have h1:((C'*n+C*n+1:ℕ):ℝ) ≤ (C+C'+1:ℕ)*n := by
    exact_mod_cast (show C'*n+C*n+1 ≤ (C+C'+1)*n by rw [add_mul, add_mul]; omega)
  have h2:Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  rw [one_div, ← Real.exp_log (x := 2^(C'*n+C*n+1)) (by positivity), ← Real.exp_neg, Real.log_pow,
    Real.exp_le_exp, neg_mul, neg_le_neg_iff]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h2).trans h1
end ForTranscendental
end APF
end

/- P.M12252 -/
section
open Finset Filter Topology
namespace APF
namespace ForTranscendental
open DCB
/-- 选取g控制乘4^a的积 -/
theorem powIffAdd (a:ℕ): ∃ g:Fin (4^a) → Fin (a*a) → NumLam, Submodule.span NumLam (Set.range g) = ⊤ ∧
    ∀ (S:(Fin (a*a) → NumLam) → Prop) [DecidablePred S],
      4^a*min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p:(Fin (a*a) → NumLam) × Fin (4^a) | ¬ (S p.1 ↔ S (p.1+g p.2))} :=
  UnusedVars.powIffAdd a
/-- 求和保持SignTypeH -/
theorem sumGt15 {V P:Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
    {curveSubm:V → Type} (en:P → Bool → V)
    (hc: ∀ S:V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) {l w J:ℕ} (hJA:J ≤ 2^w)
    (t:Fin J → (∀ v, curveSubm v) → ℤ) (s:Finset (Fin J)) (ht: ∀ j, SignTypeH en (fun _ => l) (t j)) :
    SignTypeH en (fun _ => l+w) (∑ j ∈ s, t j) :=
  UnusedVars.sumGt15 hc hJA t s ht
/-- 推出Real.exp (-(2*m))≤1/2^(m+1) -/
private theorem expLePow9 {m:ℕ} (hm:0 < m):Real.exp (-(2*m)) ≤ 1/2^(m+1) := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  calc (2:ℝ)^(m+1) ≤ 2^(2*m) := pow_le_pow_right₀ one_le_two (by omega)
    _ ≤ Real.exp 1^(2*m) := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = Real.exp (2*m) := by rw [← Real.exp_nat_mul]; simp
section
variable {V P:Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P] {en:P → Bool → V}
open UnusedVars in
/-- 用le_trans推出MvPHouse -/
private theorem card71
    (hc: ∀ S:V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π:Equiv.Perm V)
    {β l C C' n J:ℕ} (hC':0 < C') (hn:0 < n) (hJA:J ≤ 2^n)
    (h:SignCard (1/2^(C'*n)) (1/2^(C'*n+C*n+1)) J (tensPow n (filter3 π (Fin (2^β))))
      (tensPow n (edgeA en (Fin (2^l))))) :
    MvPHouse (X := V → Fin (2^(β*n)) × Fin (2^(β*n))) (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (SignTypeH en fun _ => (l+1)*n) ((C+C'+(l*Fintype.card P+3))*n)
      ((C+(l*Fintype.card P+3))*n) (C'*n) (C*n) ((l*Fintype.card P+3)*n) := by
  obtain ⟨A, e, Z, h⟩ := h
  let w:Fin (2^(β*n)) ≃ (Fin n → Fin (2^β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r:Fin (2^(β*n)) × Fin (2^(β*n)) → Fin n → Fin (2^β) × Fin (2^β) := fun x i => (w x.1 i, w x.2 i)
  choose t ht hA using fun j => exSumInj (A j) fun _ => r
  have hgood: ∀ j, SignTypeH en (fun _ => l*n) (t j) := fun j =>
    powIff5.2 ((ht j).equivEqEquiv (by simp [pow_mul]))
  have:Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  have hzeroA:SignTypeH (curveSubm := fun _ => Fin (2^(β*n)) × Fin (2^(β*n))) en (fun _ => l*n) 0 :=
    powIff5.2 edge2
  rw [show (C+C'+(l*Fintype.card P+3))*n = (C+(l*Fintype.card P+3))*n+C'*n by ring, add_one_mul]
  refine MvPHouse.accA (J := 2^n) (fun t s ht => sumGt15 en hc le_rfl t s ht) ?_
  refine valAcc (b := l*n*Fintype.card P+n) hzeroA (by positivity) t hgood e
    (fun x => Z fun v => r (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) hJA fun x => ?_
  · exact le_trans (by split_ifs <;> simp) (one_le_pow₀ one_le_two)
  · refine (sum_le_card_nsmul _ _ _ fun j _ => (powIff5.1 (hgood j)).eqNeAbsZero x).trans ?_
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, pow_add, mul_comm]
    gcongr
    exact_mod_cast hJA
  · have := h fun v => r (x v)
    simp only [hA, r, filter9] at this
    simpa [filter3, apply_ite] using this
open UnusedVars in
/-- 选取n₀满足MvPHouse -/
private theorem powBd722
    (hc: ∀ S:V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π:Equiv.Perm V) {β l:ℕ}
    (h:MemExp memConst (filter3 π (Fin (2^β))) (edgeA en (Fin (2^l)))) :
    ∃ n₀:ℕ, ∀ C C' n:ℕ, 1 ≤ C → 1 ≤ C' → n₀*(C+C')^3 ≤ n →
      MvPHouse (X := V → Fin (2^(β*n)) × Fin (2^(β*n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0) (SignTypeH en fun _ => (l+1)*n)
        ((C+C'+(l*Fintype.card P+3))*n) ((C+(l*Fintype.card P+3))*n) (C'*n) (C*n)
        ((l*Fintype.card P+3)*n) := by
  obtain ⟨f, ⟨c, hf⟩, h⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have hn0Aux:0 < n := lt_of_lt_of_le (by positivity) hn
  have hs:(1:ℝ) ≤ ((2*(C+C'):ℕ):ℝ) := by exact_mod_cast (by omega:1 ≤ 2*(C+C'))
  have hAddEqBy_86:f (2*(C+C'):ℕ) ≤ n := by
    refine (hf _ hs).trans ((mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)).trans ?_)
    exact_mod_cast le_trans (by nlinarith [Nat.zero_le ((C+C')^3)]) hn
  obtain ⟨J, hJA, A, e, Z, hA⟩ := h _ hs n hAddEqBy_86 (1/2^(C'*n))
  refine card71 hc π hC' hn0Aux (J := J) ?_ ⟨A, e, Z, fun x => (hA x).trans ?_⟩
  · rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at hJA
    exact_mod_cast hJA
  · refine le_trans (le_of_eq ?_) (expLePow9 (m := C'*n+C*n) (by positivity))
    push_cast
    ring_nf
end
/-- 选取K控制0 -/
theorem hspanH (h: ¬ Max2 memConst):SmSpan8 := by
  refine ⟨5, fun ν k₀ => ?_⟩
  set a := 2*ν+k₀+1 with ha
  obtain ⟨g, hspanA, hexpAux⟩ := powIffAdd a
  have hD:0 < 4^a := by positivity
  have:Nonempty (Fin (4^a)) := ⟨⟨0, hD⟩⟩
  let en:(Fin (a*a) → NumLam) × Fin (4^a) → Bool → Fin (a*a) → NumLam := fun p c => cond c (p.1+g p.2) p.1
  have hc: ∀ S:(Fin (a*a) → NumLam) → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v :=
    fun S hS => UnusedVars.notTrueFalse hD hexpAux S fun u p => hS (u, p)
  choose n₀ hn₀ using fun π => powBd722 hc π (UnusedVars.filter22 h en hexpAux π)
  refine ⟨a*a, by nlinarith, 4^a, g, 4^a, 5, hD, ?_, le_rfl, hspanA, le_rfl, univ.sup n₀, _,
    fun C C' n hC hC' hn π => hn₀ π C C' n hC hC' (le_trans ?_ hn)⟩
  · rw [show 4 = 2^2 from rfl, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  · exact Nat.mul_le_mul_right _ (le_sup (mem_univ π))
end ForTranscendental
end APF
end

/- P.M44935 -/
section
open Finset Filter Topology
namespace APF
namespace GridNetworks
/-- 要求存在R满足有界条件 -/
def ElimExp (u J:ℕ) (D:(curveSubm → Fin (2^u)) → ℚ):Prop :=
  ∃ R:Fin J → (curveSubm → Fin (2^u)) → ℚ, D = ∑ j, R j ∧ ∀ j, ∃ p ≤ u,
    RatTens (R j) (logE loadA fun i => Fin (2 ^ ![p, p, u-p, u-p] i))
/-- 反证证最终满足幂条件 -/
theorem subLeRexp (h: ¬ DyadicBd) {δ:ℝ} (hδ:δ ∈ Set.Ioc (0:ℝ) 1) (C₀:ℕ) :
    ∀ᶠ u:ℕ in atTop, ∃ (L:Fin 3 → (curveSubm → Fin (2^u)) → ℚ) (J:ℕ), 0 < J ∧ (J:ℝ) ≤ 2^(δ*u) ∧
      ElimExp u J (L 0) ∧ ArH L (1/2^(C₀*u)) (2^(8*u)) := by
  have htRank: ∀ᶠ u:ℕ in atTop, ∃ J:ℕ, (J:ℝ) ≤ 2^(δ*u) ∧ HasDyadCycApprox u J (1/2) (1/2^((C₀+5)*u)) := by
    by_contra hc
    refine h (FilterTop5.andFilter ⟨δ, C₀+5, hδ.1, (not_eventually.1 hc).mono fun u hu J hJA hI => ?_⟩)
    exact hu ⟨J, hJA, hI⟩
  filter_upwards [htRank, eventually_ge_atTop 2]
  rintro u ⟨J, hJA, hI⟩ hu
  have hJ':(J:ℝ) ≤ 2^u := by
    rw [← Real.rpow_natCast]
    exact hJA.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2))
  obtain ⟨L, t, hL, hsplit⟩ := tableE hu hJ' hI
  rcases J.eq_zero_or_pos with rfl | hJ0Aux
  ·
    refine ⟨L, 1, one_pos, ?_, ⟨fun _ => 0, by simpa using hL, fun _ => ⟨0, u.zero_le, LogH.aevalIff.rkBd⟩⟩, hsplit⟩
    exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg)
  · exact ⟨L, J, hJ0Aux, hJA, ⟨_, hL, fun j => ⟨_, (t j).hp, (RatTens.smul _ _).trans (tableGt (t j)).rkBd⟩⟩, hsplit⟩
/-- 构造MaxH所需见证 -/
private theorem smulComm {Q:Type} [Fintype Q] {a q:ℕ} (h:a ∣ q) (T:(curveSubm → Q) → ℚ) :
    MaxH ((q:ℚ) • T) ((a:ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using MaxH.applyCast c ((a:ℚ) • T)
/-- 选取H控制1 -/
theorem logIdL {u J:ℕ} (hJA:0 < J) (L:Fin 3 → (curveSubm → Fin (2^u)) → ℚ) (hL:ElimExp u J (L 0)) :
    ∃ H:ℝ, 1 ≤ H ∧ ∀ (k:ℕ) (τ:Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R:Fin (u*k+1) → (curveSubm → Fin k → Fin (2^u)) → ℚ) (sz:Fin (u*k+1) → Fin 4 → ℕ),
        expInt L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ MaxCondL (H^k) (R P) (logE loadA fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z:ℝ)| ≤ H^k ∧
          ∑ i, Real.log (sz P i) ≤ (2*u*k+2*u*(k-τ 0)+3*k)*Real.log 2+3*k*Real.log J := by
  obtain ⟨R, hR, hres⟩ := hL
  choose p hp hres using hres
  choose a ha hres using fun j => (hres j).exCardPosCard.choose_spec.imp fun _ h => And.intro h.1 h.2.2
  choose b hb hint using fun c => cNeAbs (L c)
  set q := (∏ j, a j) * ∏ c, b c with hq
  have hq0Aux:0 < q := Nat.mul_pos (prod_pos fun j _ => ha j) (prod_pos fun c _ => hb c)
  have hq1Aux:(1:ℝ) ≤ q := Nat.one_le_cast.2 hq0Aux
  have hL': ∀ c, Integral (((q:ℚ) • L) c) := fun c =>
    (smulComm ((dvd_prod_of_mem b (mem_univ c)).mul_left _) _).valLeMul (hint c)
  have hR': ∀ j, LogH loadA (((q:ℚ) • R) j) fun e => 2 ^ ![p j, p j, u-p j, u-p j] e := fun j =>
    (smulComm ((dvd_prod_of_mem a (mem_univ j)).mul_right _) _).trans (hres j)
  set B:ℝ := ∑ o, ∑ c, ∑ z, |(zRange L R c o z:ℝ)| with hB
  have hB0:0 ≤ B := by positivity
  refine ⟨q+B, by linarith, fun k τ hτ => ⟨fun P => ∑ ν, if ∑ i, (ν i).elim 0 p = P.1 then localNeZero L R τ ν else 0,
    fun P e => _, ?_, fun P => ⟨fun _ => ?_, ⟨q^k, pow_pos hq0Aux k, ?_, ?_⟩, ?_, infLeC hJA hτ P⟩⟩⟩
  · rw [expEqSum hR, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    have: ∑ i, (ν i).elim 0 p ≤ u*k := by
      refine (sum_le_card_nsmul _ _ u fun i _ => ?_).trans_eq (by simp [mul_comm])
      cases ν i <;> simp [hp]
    rw [Fintype.sum_eq_single (⟨_, Nat.lt_succ_of_le this⟩:Fin (u*k+1)), ite_eq_left rfl]
    exact fun P hP => ite_eq_right fun h => hP (Fin.ext h.symm)
  · positivity
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  · simpa [pow139, smul_sum] using elimEqMin (k := k) (Fintype.card_fin _) hL' hp hR' τ P
  · refine le_trans ?_ ((sumBd50 τ).trans (pow_le_pow_left₀ hB0 (by linarith) k))
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    simp only [Finset.sum_apply, Rat.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => ?_)
    split_ifs <;> simp
/-- 化简传递MaxCondL条件 -/
theorem pushLog {g:ℕ} {Q Λ:Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ] [DecidableEq Λ]
    (R:DenseD g → (curveSubm → Q) → ℚ) (sz:DenseD g → Fin 4 → ℕ) (htLeRk: ∀ s i, 0 < sz s i) {H:ℝ}
    (hR: ∀ s, MaxCondL H (R s) (logE loadA fun i => Fin (sz s i))) (π:MesProd g → Λ) (hm:mvMat g → Λ) :
    MaxCondL (H^g^2) (push hm (algMap15 R))
      (logE (E := DenseD g × Fin 4 ⊕ mvMat g)
        (Sum.elim (fun w b => π (succSucc w.1 (loadA w.2 b))) fun e b => cond b (hm e) (π (lastA e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q hq hMvPDvd hR using hR
  refine ⟨∏ s, q s, prod_pos fun s _ => hq s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    exact (prod_le_prod₀ (fun s _ => (q s).cast_nonneg) fun s _ => hMvPDvd s).trans_eq (by simp)
  · have := pushLog2 loadA _ sz htLeRk hR π hm
    rw [prod30] at this
    rw [Nat.cast_prod]
    exact this
end GridNetworks
end APF
end

/- P.M62864 -/
section
open Finset
namespace APF.ForTranscendental.OffOneLtTwo
open GridNetworks
variable {Λ:Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u:ℕ}
/-- 由expLen构造expUniv -/
noncomputable abbrev expUniv (pos:Λ → EuPl) (u:ℕ) :=
  expLen (univ:Finset Λ).offDiag (fun e => dist (pos e.1) (pos e.2)) u
/-- 要求存在π满足有界条件 -/
def LoadDist (pos:Λ → EuPl) (hm:mvMat κ → Λ) (h:ℕ):Prop :=
  ∀ load:DenseD (κ*h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π:MesProd (κ*h) → Λ,
    ∑ s, ∑ i, load s i*dist (pos (π (succSucc s (loadA i false)))) (pos (π (succSucc s (loadA i true)))) ≤
      √2/(2*h) * ∑ s, ∑ i, load s i ∧
    ∀ e, dist (pos (π (lastA e))) (pos (hm (exTop e))) ≤ 3
/-- 用inl推出MaxCondL -/
theorem pushTop2 [Nontrivial Λ] {pos:Λ → EuPl} (hpos:Function.Injective pos) {hm:mvMat κ → Λ}
    (hcoAux:LoadDist pos hm h) {Q:Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (R:DenseD (κ*h) → (curveSubm → Q) → ℚ) (sz:DenseD (κ*h) → Fin 4 → ℕ) (htLeRk: ∀ s i, 0 < sz s i) {H:ℝ}
    (hR: ∀ s, MaxCondL H (R s) (logE loadA fun i => Fin (sz s i))) (hu:0 < u) {m:ℕ}
    (hlen: √2/(2*h) * ∑ s, ∑ i, Real.log (sz s i)+4*(κ*h)*(3*Real.log (Fintype.card Q)) +
      u * #(univ:Finset Λ).offDiag ≤ u*m) :
    MaxCondL (H^(κ*h)^2) (push (hm ∘ exTop) (algMap15 R)) (tensPow m (expUniv pos u)) := by
  obtain ⟨π, hinAux, hend⟩ := hcoAux (fun s i => Real.log (sz s i)) fun s i => Real.log_natCast_nonneg _
  refine (pushLog R sz htLeRk hR π (hm ∘ exTop)).leRfl5 ?_
  have hNeA: ∀ w:DenseD (κ*h) × Fin 4 ⊕ mvMat (κ*h),
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | w)
    · exact ⟨⟨0, htLeRk _ _⟩⟩
    · exact ⟨⟨0, Fintype.card_pos⟩⟩
  set en:DenseD (κ*h) × Fin 4 ⊕ mvMat (κ*h) → Bool → Λ :=
    Sum.elim (fun w b => π (succSucc w.1 (loadA w.2 b))) fun e b => cond b ((hm ∘ exTop) e) (π (lastA e)) with residueEqZero_2
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  refine logLen en _ (fun w => dist (pos (en w false)) (pos (en w true)))
    ⟨(p, q), by simp [hpq]⟩ (by exact_mod_cast hu) (fun e he => dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2))
    (fun _ => dist_nonneg) (fun w => ?_) (le_trans ?_ hlen)
  · by_cases hw:en w false = en w true
    · exact Or.inl hw
    · exact Or.inr ⟨by simp [hw], le_rfl⟩
  · simp only [Fintype.card_fin]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [residueEqZero_2, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Function.comp]
    gcongr
    · simpa only [mul_comm] using hinAux
    · have hQ:0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
      calc _ ≤ ∑ _e:mvMat (κ*h), 3*Real.log (Fintype.card Q) :=
            sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hend e) hQ
        _ = 4*(κ*h)*(3*Real.log (Fintype.card Q)) := by
            have hc:(Fintype.card (mvMat (κ*h)):ℝ) = 4*(κ*h) := by simp; ring
            rw [sum_const, card_univ, nsmul_eq_mul, hc]
/-- 用对数控制和式 -/
theorem cardInlLeCard {g J:ℕ} (hu:300 ≤ u) (hJ0Aux:0 < J) (hJA:(J:ℝ) ≤ 2^(1/100*(u:ℝ)))
    {τ:Fin 1 → GeneratorsH g k} (hτ:τ ∈ comapBd g k 1 (k*g^2/100+1) (k*g^2/100+1))
    (x:DenseD g → ℝ) (hx: ∀ s, x s ≤ (2*u*k+2*u*(k-(τ 0 s 0:ℕ))+3*k)*Real.log 2 +
      3*k*Real.log J): ∑ s, x s ≤ 208/100*u*(k*g^2)*Real.log 2 := by
  have l2A:0 < Real.log 2 := Real.log_pos one_lt_two
  have hu':(300:ℝ) ≤ u := by exact_mod_cast hu
  simp only [comapBd, mem_filter, mem_univ, true_and, Fin.sum_univ_three, univ_unique, sum_singleton,
    Fin.default_eq_zero] at hτ
  obtain ⟨hsum, h2, h1⟩ := hτ
  have diffExp:Real.log J ≤ 1/100*u*Real.log 2 := by
    rw [← Real.log_rpow two_pos]; exact Real.log_le_log (by exact_mod_cast hJ0Aux) hJA
  have hrestA:100 * ∑ s, ((k:ℝ)-(τ 0 s 0:ℕ)) ≤ 2*(k*g^2) := by
    have e: ∀ s, (k:ℝ)-(τ 0 s 0:ℕ) = (τ 0 s 1:ℕ)+(τ 0 s 2:ℕ) := fun s => by
      have:(((τ 0 s 0:ℕ)+(τ 0 s 1:ℕ)+(τ 0 s 2:ℕ):ℕ):ℝ) = k := by rw [hsum 0 s]
      push_cast at this; linarith
    have:100*(∑ s, (τ 0 s 1:ℕ) + ∑ s, (τ 0 s 2:ℕ)) ≤ 2*(k*g^2) := by omega
    simp only [e, sum_add_distrib]
    exact_mod_cast this
  have hN:(0:ℝ) ≤ k*g^2 := by positivity
  calc ∑ s, x s ≤ ∑ s, (((2*u*k+3*k+3/100*u*k)*Real.log 2) +
        2*u*Real.log 2*((k:ℝ)-(τ 0 s 0:ℕ))) := by
        refine sum_le_sum fun s _ => (hx s).trans ?_
        have := mul_le_mul_of_nonneg_left diffExp (show (0:ℝ) ≤ 3*k by positivity)
        linarith
    _ = (2*u+3+3/100*u)*(k*g^2)*Real.log 2 +
        2*u*Real.log 2 * ∑ s, ((k:ℝ)-(τ 0 s 0:ℕ)) := by
        rw [sum_add_distrib, sum_const, ← mul_sum]; simp [- sum_sub_distrib]; ring
    _ ≤ (2*u+1/100*u+3/100*u)*(k*g^2)*Real.log 2 +
        2*u*Real.log 2*(2/100*(k*g^2)) := by gcongr <;> linarith
    _ = _ := by ring
end APF.ForTranscendental.OffOneLtTwo
end

/- P.M40126 -/
section
open Finset
namespace APF.ForTranscendental.OffOneLtTwo
open GridNetworks
variable {Λ:Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u J β:ℕ} {pos:Λ → EuPl} {hm:mvMat κ → Λ}
  {L:Fin 3 → (curveSubm → Fin (2^u)) → ℚ} {H:ℝ}
/-- 要求存在R满足有界条件 -/
def LogLogH (u J:ℕ) (L:Fin 3 → (curveSubm → Fin (2^u)) → ℚ) (H:ℝ):Prop :=
  ∀ (k:ℕ) (τ:Fin 3 → ℕ), τ 0 ≤ k →
    ∃ (R:Fin (u*k+1) → (curveSubm → Fin k → Fin (2^u)) → ℚ) (sz:Fin (u*k+1) → Fin 4 → ℕ),
      expInt L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ MaxCondL (H^k) (R P) (logE loadA fun i => Fin (sz P i)) ∧
        ∑ z, |(R P z:ℝ)| ≤ H^k ∧
        ∑ i, Real.log (sz P i) ≤ (2*u*k+2*u*(k-τ 0)+3*k)*Real.log 2+3*k*Real.log J
/-- 选取R满足MaxCondL -/
theorem push4 [Nontrivial Λ] (hpos:Function.Injective pos) (hh:0 < h) (hcoAux:LoadDist pos hm h)
    (hu:300 ≤ u) (hJ0Aux:0 < J) (hJA:(J:ℝ) ≤ 2^(1/100*(u:ℝ))) (hH:LogLogH u J L H)
    (hβ:(3/2*κ^2+13*κ)*Real.log 2+1 ≤ β) (hk:100*(h*k) ≤ 101*n)
    (hE: #(univ:Finset Λ).offDiag ≤ n) {τ:Fin 1 → GeneratorsH (κ*h) k}
    (hτ:τ ∈ comapBd (κ*h) k 1 (k*(κ*h)^2/100+1) (k*(κ*h)^2/100+1)) :
    ∃ R:(DenseD (κ*h) → Fin (u*k+1)) → (mvMat (κ*h) → Fin k → Fin (2^u)) → ℚ, elimEqMat L (τ 0) = ∑ P, R P ∧
      ∀ P, MaxCondL ((H^k)^(κ*h)^2) (push (hm ∘ exTop) (R P)) (tensPow n (tensPow β (expUniv pos u))) ∧
        ∀ x, |(R P x:ℝ)| ≤ (H^k)^(κ*h)^2 := by
  choose R sz hsum hP using fun s:DenseD (κ*h) => hH k (fun c => τ 0 s c) (Nat.lt_succ_iff.1 (τ 0 s 0).2)
  refine ⟨fun P => algMap15 fun s => R s (P s), ?_, fun P => ⟨?_, fun x => ?_⟩⟩
  · simp only [elimEqMat, hsum, algPolyGt]
  · refine MaxCondL.leRfl5 (pushTop2 hpos hcoAux _ (fun s => sz s (P s)) (fun s => (hP s _).1)
      (fun s => (hP s _).2.1) (show 0 < u by omega) ?_) (ofIsomorphicEquiv _ n β).1
    have hOffDiag := cardInlLeCard hu hJ0Aux hJA hτ _ fun s => (hP s (P s)).2.2.2
    have hlen := logBd126 (n := n) (Nat.cast_nonneg κ) (Nat.cast_pos.2 hh) (Nat.cast_nonneg k) (Nat.cast_nonneg u)
      (by exact_mod_cast hk) (by simpa only [Nat.cast_mul] using hOffDiag)
    have hcard:Real.log (Fintype.card (Fin k → Fin (2^u))) = k*u*Real.log 2 := by simp [mul_assoc]
    have hEImpl:(#(univ:Finset Λ).offDiag:ℝ) ≤ n := by exact_mod_cast hE
    rw [hcard]
    calc _ ≤ u*(n*((3/2*κ^2+13*κ)*Real.log 2))+(u:ℝ)*n := by gcongr
      _ = u*(n*((3/2*κ^2+13*κ)*Real.log 2+1)) := by ring
      _ ≤ u*(n*β) := by gcongr
      _ = _ := by push_cast; rfl
  · calc _ ≤ ∏ s, ∑ z, |(R s (P s) z:ℝ)| := sumBd25 _ x
      _ ≤ ∏ _s:DenseD (κ*h), H^k := prod_le_prod₀ (fun _ _ => by positivity) fun s _ => (hP s _).2.2.1
      _ = _ := by simp
/-- 用mul_le_mul推出CardAcc -/
theorem pushEval2 [Nontrivial Λ] (hpos:Function.Injective pos) (hh:0 < h) (hcoAux:LoadDist pos hm h)
    (hu:300 ≤ u) (hJ0Aux:0 < J) (hJA:(J:ℝ) ≤ 2^(1/100*(u:ℝ))) (hH:LogLogH u J L H) {e b:ℝ}
    (hL:ArH L e b) (hβ:(3/2*κ^2+13*κ)*Real.log 2+1 ≤ β) (hn:n ≤ h*k)
    (hk:100*(h*k) ≤ 101*n) (hE: #(univ:Finset Λ).offDiag ≤ n) (θ:ℝ) :
    CardAcc θ (1/2^(k*(κ*h)^2/100+1)+3^(k*(κ*h)^2)*e^(k*(κ*h)^2/100+1) *
        b^(k*(κ*h)^2-(k*(κ*h)^2/100+1)))
      ((((k+1)^3)^(κ*h)^2*(u*k+1)^(κ*h)^2:ℕ):ℝ) ((H^k)^(κ*h)^2)
      (tensPow n (push hm (eval9 κ (Fin (2^u))))) (tensPow n (tensPow β (expUniv pos u))) := by
  set A := k*(κ*h)^2/100+1 with hA
  obtain ⟨θ₁, Z, hZImpl⟩ := pSExpand L hL (κ*h) k 1 A A θ
  obtain ⟨r, hr⟩ := exTopGt (Q := Fin (2^u)) (a := κ) (h := h) (k := k) (j := 1) (n := n) (by omega)
  choose R hsum hR using fun τ:comapBd (κ*h) k 1 A A => push4 hpos hh hcoAux hu hJ0Aux hJA hH hβ hk hE τ.2
  let x:(Λ → Fin n → mvMat κ → Fin (2^u)) → mvMat (κ*h) → Fin 1 → Fin k → Fin (2^u) :=
    fun z e => r e fun i => z (hm (exTop e)) i (exTop e)
  refine ⟨comapBd (κ*h) k 1 A A × (DenseD (κ*h) → Fin (u*k+1)), inferInstance,
    fun t z => R t.1 t.2 fun e => x z e 0, fun _ => θ₁, fun z => Z (x z), ?_, fun t => ⟨?_, fun z => (hR _ _).2 _⟩,
    fun z => ?_⟩
  · have:Fintype.card (comapBd (κ*h) k 1 A A) ≤ ((k+1)^3)^(κ*h)^2 := by
      rw [Fintype.card_coe]
      exact (card_le_univ _).trans_eq (by simp)
    rw [Nat.cast_le, Fintype.card_prod]
    exact Nat.mul_le_mul this (by simp)
  · refine MaxH.leOneLeRightZeroLeOne ?_ (hR t.1 t.2).1
    exact MaxH.sub' (fun _ w e => r e (fun i => w i (exTop e)) 0) fun _ => rfl
  · have h1:tensPow n (push hm (eval9 κ (Fin (2^u)))) z = tensPow 1 (eval9 (κ*h) (Fin k → Fin (2^u))) (x z) :=
      hr fun e i => z (hm e) i e
    have h2: ∑ τ ∈ comapBd (κ*h) k 1 A A,
        (intA (X := fun _ _ => Fin k → Fin (2^u)) (fun i => elimEqMat L (τ i)) (x z):ℝ) =
        ∑ t:comapBd (κ*h) k 1 A A × (DenseD (κ*h) → Fin (u*k+1)), (R t.1 t.2 fun e => x z e 0:ℝ) := by
      rw [Fintype.sum_prod_type, ← sum_coe_sort]
      refine sum_congr rfl fun τ _ => ?_
      simp [intA, hsum τ]
    have h3 := hZImpl (x z)
    rw [one_mul, h2] at h3
    rw [h1, ← mul_sum]
    exact h3
/-- 用mul_div_le推出MemExp -/
theorem pushEval [Nontrivial Λ] (hpos:Function.Injective pos) (hκ:20 ≤ κ)
    (hcoAux: ∀ h, 0 < h → LoadDist pos hm h) (hu:300 ≤ u) (hJ0Aux:0 < J) (hJA:(J:ℝ) ≤ 2^(1/100*(u:ℝ)))
    (exp149:1 ≤ H) (hH:LogLogH u J L H) (hL:ArH L (1/2^(1100*u)) (2^(8*u)))
    (hβ:(3/2*κ^2+13*κ)*Real.log 2+1 ≤ β) :
    MemExp memConst (push hm (eval9 κ (Fin (2^u)))) (tensPow β (expUniv pos u)) := by
  refine MemExp.algMap20 (intLen.rkEqSm β) fun η hη => ?_
  have hu':(300:ℝ) ≤ u := by exact_mod_cast hu
  have hκ':(20:ℝ) ≤ κ := by exact_mod_cast hκ
  have hlH:0 ≤ Real.log H := Real.log_nonneg exp149
  obtain ⟨n₁, hn₁⟩ := logLeMul10 (16*κ^2) (3*u) (by positivity) (by linarith) hη
  obtain ⟨n₂, hn₂⟩ := expBd69 (4*κ^2*Real.log H) hη
  obtain ⟨n₀, hPowEqLeTrans_8, hE, h₁, h₂⟩: ∃ n₀:ℝ, 200 ≤ n₀ ∧ #(univ:Finset Λ).offDiag ≤ n₀ ∧ n₁ ≤ n₀ ∧ n₂ ≤ n₀ :=
    ⟨max (max 200 #(univ:Finset Λ).offDiag) (max n₁ n₂), by simp, by simp, by simp, by simp⟩
  refine ⟨fun C => n₀*C^3, ⟨n₀, fun _ _ => le_rfl⟩, fun C hC n hn θ => ?_⟩
  replace hn:n₀*C^3 ≤ n := hn
  have hC3:C ≤ C^3 := le_self_pow₀ hC (by norm_num)
  have hn₀:n₀ ≤ n := (le_mul_of_one_le_right (by linarith) (hC.trans hC3)).trans hn
  have short3:200*C ≤ n := le_trans (by gcongr) hn
  obtain ⟨h, pderiv11, hCastNeZeroDistinct_5⟩: ∃ h:ℕ, C ≤ h ∧ (h:ℝ) ≤ 2*C :=
    ⟨⌈C⌉₊, Nat.le_ceil C, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hC)]⟩
  have hh:0 < h := by exact_mod_cast (show (0:ℝ) < h by linarith)
  have hNatEqComp:100*h ≤ n := by exact_mod_cast (show (100:ℝ)*h ≤ n by linarith)
  obtain ⟨k, hnk, hknAux⟩: ∃ k, n ≤ h*k ∧ h*k ≤ n+h :=
    ⟨n/h+1, (Nat.lt_mul_div_succ n hh).le, by rw [mul_add, mul_one]; gcongr; exact Nat.mul_div_le n h⟩
  have hk2Aux:k ≤ 2*n := le_trans (Nat.le_mul_of_pos_left k hh) (by omega)
  have hPowEqHk:(n:ℝ) ≤ h*k := by exact_mod_cast hnk
  have hSuppHouseEqBy2:(h:ℝ)*k ≤ 2*n := by exact_mod_cast (show h*k ≤ 2*n by omega)
  have hN:((k*(κ*h)^2:ℕ):ℝ) = κ^2*(h*(h*k)) := by push_cast; ring
  refine (pushEval2 hpos hh (hcoAux h hh) hu hJ0Aux hJA hH hL hβ hnk (by omega)
    (by exact_mod_cast hE.trans hn₀) θ).mono ?_ ?_ ?_
  · refine powLeExp15 (by omega) (by omega) hC ?_
    rw [hN]
    gcongr
    nlinarith
  · refine (finsuppLeCard (by omega) (by omega) hk2Aux).trans (Real.exp_le_exp.2 ?_)
    refine le_trans ?_ (hn₁ C hC n (le_trans (by gcongr) hn))
    have:0 ≤ Real.log (3*u*n) := Real.log_nonneg (by nlinarith)
    push_cast
    calc _ ≤ 4*(κ*(2*C))^2*Real.log (3*u*n) := by gcongr
      _ = _ := by ring
  · rw [← pow_mul, ← Real.exp_log (zero_lt_one.trans_le exp149), ← Real.exp_nat_mul, Real.exp_le_exp, hN]
    refine le_trans ?_ (hn₂ n n.cast_nonneg (h₂.trans hn₀))
    calc _ ≤ κ^2*(2*n*(2*n))*Real.log H := by gcongr; linarith
      _ = _ := by ring
end APF.ForTranscendental.OffOneLtTwo
end

/- P.M72641 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
variable {J:Type} [Fintype J]
omit [Val] in
/-- 归纳时用积控制基数 -/
lemma equivLeCard (A B:Finset J): #{g:Equiv.Perm J | ∀ a ∈ A, g a ∉ B}*card J ^ #A ≤
    card (Equiv.Perm J)*(card J - #B) ^ #A := by
  have k: ∀ n b a:ℕ, (n-b).descFactorial a*n^a ≤ n.descFactorial a*(n-b)^a := fun n b a => by
    induction a with
    | zero => simp
    | succ a i =>
      have:(n-b-a)*n ≤ (n-a)*(n-b) := by
        rw [Nat.sub_mul, Nat.sub_mul n a, mul_comm n]; exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (by omega)) _
      simp only [Nat.descFactorial_succ, pow_succ]; linarith [Nat.mul_le_mul this i]
  have := Fintype.card_le_of_injective (β := Σ e:A ↪ ↥Bᶜ, ↥Aᶜ ↪ ↥(univ.map (e.trans (.subtype _)))ᶜ)
    (fun g:{g:Equiv.Perm J // ∀ a ∈ A, g a ∉ B} => ⟨⟨fun a => ⟨g.1 a, mem_compl.2 (g.2 _ a.2)⟩, fun a b h =>
      Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩, ⟨fun a => ⟨g.1 a, mem_compl.2 fun h => by
      obtain ⟨b, -, h⟩ := mem_map.1 h
      exact mem_compl.1 a.2 (g.1.injective h ▸ b.2)⟩,
      fun a b h => Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩⟩) fun g g' h => Subtype.ext (Equiv.ext fun x => by
      by_cases q:x ∈ A
      exacts [congrArg (fun s => (s.1 ⟨x, q⟩).1) h, congrArg (fun s => (s.2 ⟨x, mem_compl.2 q⟩).1) h])
  simp only [Fintype.card_subtype, Fintype.card_sigma, Fintype.card_embedding_eq, filter_univ_mem, card_compl, card_map,
    card_univ, sum_const, smul_eq_mul, Nat.descFactorial_self] at this
  rw [Fintype.card_perm, ← Nat.factorial_mul_descFactorial (card_le_univ A)]
  linarith [Nat.mul_le_mul_right (card J ^ #A) this, Nat.mul_le_mul_left (card J - #A).factorial (k (card J) #B #A)]
omit [Val] in
/-- 选取置换满足归属条件 -/
lemma cardLtMul (Q:ℕ): ∃ g:Fin (2*Q*Q) → Equiv.Perm J, ∀ A B:Finset J, card J < Q * #A → card J < Q * #B →
    ∃ r, ∃ a ∈ A, g r a ∈ B := by
  by_contra h
  push Not at h
  obtain ⟨-, B, -, n0, -⟩ := h 1
  have n0:0 < card J := (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt n0)).trans_le (card_le_univ B)
  have n1:(0:ℝ) < card J := by exact_mod_cast n0
  have p0:(0:ℝ) < card (Equiv.Perm J) := by exact_mod_cast Fintype.card_pos
  have := (Nat.cast_le (α := ℝ)).2 ((card_le_card (s := univ) (t := ({p:Finset J × Finset J | card J < Q * #p.1 ∧
    card J < Q * #p.2}:Finset _).biUnion fun p => Fintype.piFinset fun _ => {g:Equiv.Perm J | ∀ a ∈ p.1, g a ∉ p.2})
    fun g _ => by obtain ⟨A, B, h⟩ := h g; exact mem_biUnion.2 ⟨(A, B), by simp [h], by simpa using h.2.2⟩).trans
    card_biUnion_le)
  rw [Nat.cast_sum] at this
  have := this.trans ((sum_le_card_nsmul _ _ (card (Equiv.Perm J)^(2*Q*Q)*Real.exp (-1)^(2*card J))
    fun p q => by
      obtain ⟨-, a, b⟩ := mem_filter.1 q
      have u := (Nat.cast_le (α := ℝ)).2 (equivLeCard p.1 p.2)
      push_cast [Nat.cast_sub (card_le_univ p.2)] at u
      rw [← le_div_iff₀ (by positivity), mul_div_assoc, ← div_pow, sub_div, div_self n1.ne'] at u
      rw [Fintype.card_piFinset_const, Nat.cast_pow]
      refine (pow_le_pow_left₀ (by positivity) (u.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
        rw [sub_nonneg, div_le_one n1]; exact_mod_cast card_le_univ _) (Real.one_sub_le_exp_neg _) _) p0.le)) _).trans ?_
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; gcongr _*Real.exp ?_
      have:(card J*card J:ℝ) ≤ Q * #p.1*(Q * #p.2) := by exact_mod_cast Nat.mul_le_mul a.le b.le
      push_cast; rw [← neg_div, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ n1]; linarith).trans (nsmul_le_nsmul_left (by positivity) (card_le_univ _)))
  simp only [card_univ, Fintype.card_prod, Fintype.card_finset, nsmul_eq_mul, ← pow_add, ← two_mul] at this
  rw [show card (Fin (2*Q*Q) → Equiv.Perm J) = card (Equiv.Perm J)^(2*Q*Q) by simp, mul_left_comm] at this
  push_cast at this
  rw [← mul_pow, le_mul_iff_one_le_right (by positivity)] at this
  refine this.not_gt (pow_lt_one₀ (by positivity) ?_ (by omega))
  rw [Real.exp_neg, mul_inv_lt_iff₀ (by positivity)]; linarith [Real.add_one_lt_exp one_ne_zero]
/-- 要求二进循环中传递a条件 -/
def ComplIsRev (e:ℕ) (b a:Fin 3 → ℕ):Prop :=
  a 0 = b 0 ∧ a 0 ≤ e ∧ (a 0 = e → a 1 = 0 ∧ b 2 = 0) ∧ (a 0 ≠ e → a 1 = b 1+1 ∧ b 2 = a 2+1)
omit [Val] in
/-- 选取函数a控制a y i -/
lemma exEquivPerm (τ:Equiv.Perm J) (e:J → ℕ) (he:e.Injective) (h1: ∀ y, e y < card J) :
    ∃ (a:J → Fin 3 → ℕ) (σ:Bool → J → J), (∀ y i, a y i < card J) ∧
    (∀ b:J → Fin 3 → ℕ, (∀ y, ComplIsRev (e (τ y)) (b y) (b (τ y))) ↔ b = a) ∧
    (∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z) ∧ (∀ s y, σ s (σ s y) = y ∧ a (σ s y) 0 = a y 0 ∧
      a (σ s y) 1 = a (cond s (τ⁻¹ y) y) 2 ∧ (τ y = y → σ s y = y)) ∧ ∀ y, σ true (σ false y) = τ y := by
  have submoduleEqM: ∀ a b:J → Fin 3 → ℕ, (∀ y, ComplIsRev (e (τ y)) (a y) (a (τ y))) → (∀ y, ComplIsRev (e (τ y)) (b y) (b (τ y))) →
      a = b := fun a b ha hb => by
    have k: ∀ a b:J → Fin 3 → ℕ, (∀ y, ComplIsRev (e (τ y)) (a y) (a (τ y))) → (∀ y, ComplIsRev (e (τ y)) (b y) (b (τ y))) →
        ∀ n y, a y 2 = n → b y 0 ≤ a y 0 := fun a b ha hb n => by
      induction n with
      | zero => intro y q; have := ha y; have := hb y; unfold ComplIsRev at *; omega
      | succ n i => intro y q; have := ha y; have := hb y; have := i (τ y); unfold ComplIsRev at *; omega
    have mvPA: ∀ y, a y 0 = b y 0 := fun y => le_antisymm (k b a hb ha _ y rfl) (k a b ha hb _ y rfl)
    have k1A: ∀ n y, a y 1 = n → b y 1 = n := fun n => by
      induction n with
      | zero => exact τ.surjective.forall.2 fun y q => by
                  have := ha y; have := hb y; have := mvPA y; unfold ComplIsRev at *; omega
      | succ n i => exact τ.surjective.forall.2 fun y q => by
                      have := ha y; have := hb y; have := mvPA y; have := i y; unfold ComplIsRev at *; omega
    have k2A: ∀ n y, a y 2 = n → b y 2 = n := fun n => by
      induction n with
      | zero => intro y q; have := ha y; have := hb y; have := mvPA y; unfold ComplIsRev at *; omega
      | succ n i => intro y q; have := ha y; have := hb y; have := mvPA y; have := i (τ y); unfold ComplIsRev at *; omega
    ext y i; fin_cases i
    exacts [mvPA y, (k1A _ y rfl).symm, (k2A _ y rfl).symm]
  choose l l1 l2A using fun y => exists_min_image {z | τ.SameCycle z y} e ⟨y, by simp; rfl⟩
  simp only [mem_filter, mem_univ, true_and] at l1 l2A
  have expLeNorm: ∀ y z, τ.SameCycle y z → l y = l z := fun y z h =>
    he (le_antisymm (l2A _ _ ((l1 z).trans h.symm)) (l2A _ _ ((l1 y).trans h)))
  let n := fun y => Function.minimalPeriod τ (l y)
  have n0: ∀ y, 0 < n y := fun y => Function.minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts _)
  choose p p1 p2 using fun y => show ∃ i < n y, τ^[i] (l y) = y from by
    obtain ⟨i, -, h⟩ := (l1 y).exists_pow_eq'
    exact ⟨_, Nat.mod_lt i (n0 y), Function.iterate_mod_minimalPeriod_eq.trans h⟩
  have logLeMul: ∀ y i, l (τ^[i] (l y)) = l y := fun y i => expLeNorm _ _ (Equiv.Perm.sameCycle_pow_left.2 (l1 y))
  have p3A: ∀ y i, i ≤ n y → p (τ^[i] (l y)) = if i = n y then 0 else i := fun y i h => by
    have a := p1 (τ^[i] (l y)); have b := p2 (τ^[i] (l y))
    simp only [n, logLeMul] at a b
    split_ifs with q
    · exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod a (n0 y)).1 (b.trans (q ▸ Function.iterate_minimalPeriod))
    · exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod a (h.lt_of_ne q)).1 b
  have inj: ∀ y z, l y = l z → p y = p z → y = z := fun y z a b => by rw [← p2 y, a, b, p2]
  have addBd3: ∀ y, l (τ y) = l y := fun y => expLeNorm _ _ (by simp; rfl)
  have addLePow: ∀ y, n (τ y) = n y := fun y => congrArg (Function.minimalPeriod τ) (addBd3 y)
  have powBdA3: ∀ y i, n (τ^[i] (l y)) = n y := fun y i => congrArg (Function.minimalPeriod τ) (logLeMul y i)
  have primrecGtPair: ∀ y, p (τ y) = if p y+1 = n y then 0 else p y+1 := fun y => by
    rw [← p3A y _ (p1 y), Function.iterate_succ_apply', p2]
  have primrecGt: ∀ y, l y = y ↔ p y = 0 := fun y => ⟨fun h => by simpa [h] using p3A y 0 zero_le, fun h => by
    simpa [h] using p2 y⟩
  have ok: ∀ y, ComplIsRev (e (τ y)) ![e (l y), p y, n y-1-p y] ![e (l (τ y)), p (τ y), n (τ y)-1-p (τ y)] := fun y => by
    have := p1 y; have := primrecGtPair y
    simp only [ComplIsRev, Matrix.cons_val, Ne, he.eq_iff, primrecGt, addLePow]
    exact ⟨addBd3 y, l2A _ _ (.refl ..), by split_ifs at this <;> omega⟩
  refine ⟨_, fun s y => τ^[n y-p y-cond s 0 1] (l y), fun y i => ?_, fun b => ⟨fun h => submoduleEqM _ _ h ok, by
    rintro rfl; exact ok⟩, fun y z a b => inj y z (he a) b, fun s y => ?_, fun y => ?_⟩
  · have:n y ≤ card J := Function.minimalPeriod_le_card
    have := p1 y; fin_cases i <;> simp [h1] <;> omega
  · have a := p1 y
    have b := p3A y (n y-p y-cond s 0 1) (by omega)
    have c := primrecGtPair (τ⁻¹ y); have c' := addLePow (τ⁻¹ y); have := p1 (τ⁻¹ y)
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at c c' this ⊢
    refine ⟨inj _ _ (by simp only [logLeMul]) ?_, congrArg e (logLeMul ..), ?_, fun q => ?_⟩
    · rw [p3A _ _ (by omega), powBdA3, b]; cases s <;> simp only [cond] <;> split_ifs <;> omega
    · cases s <;> simp only [cond, Matrix.cons_val] at b ⊢ <;> rw [b] <;> split_ifs at c ⊢ <;> omega
    · rw [(l1 y).eq_of_right q]; exact Function.iterate_fixed q _
  · have a := p1 y
    refine inj _ _ (by simp only [logLeMul, addBd3]) ?_
    rw [p3A _ _ (by omega), powBdA3, p3A _ _ (by omega), primrecGtPair]; simp only [cond]; split_ifs <;> omega
/-- 要求存在j满足各项条件 -/
def InlInl {J T V:Type} (ac:J → Prop) (toPAct:J → F) (tg:J → T) (polyMvP3:J → V):Prop := ∀ i, ac i →
  ∃ j, ac j ∧ tg i = tg j ∧ toPAct i ≠ toPAct j ∧ polyMvP3 i = polyMvP3 j ∧ ∀ k, ac k → tg i = tg k → k = i ∨ k = j
omit [Val] in
/-- 逐点，把PrA y化为adjTop -/
lemma inl3 {J smEnd Kv:Type} (y:J × ((Bool ⊕ smEnd) ⊕ Kv) → F):PrA y = adjTop (InlInl (fun j => y (j, .inl (.inl true)) = 1)
    (fun j => y (j, .inl (.inl false))) (fun j k => y (j, .inl (.inr k))) fun j k => y (j, .inr k)) := by
  refine propextExactsEq ⟨fun h i a => ?_, fun h => ⟨fun i a => ?_, fun i j m => ?_⟩⟩
  · obtain ⟨j, m, r, u⟩ := h.1 i a
    exact ⟨j, m.2.1, funext m.2.2, r, funext (h.2 i j m), fun k b e => u k ⟨a, b, congrFun e⟩⟩
  · obtain ⟨j, b, e, r, -, u⟩ := h i a
    exact ⟨j, ⟨a, b, congrFun e⟩, r, fun k m => u k m.2.1 (funext m.2.2)⟩
  · obtain ⟨k, -, -, -, v, u⟩ := h i m.1
    rcases u j m.2.1 (funext m.2.2) with rfl | rfl
    exacts [fun _ => rfl, congrFun v]
section
variable {J J' T T' V V':Type} {ac:J → Prop} {toPAct:J → F} {tg:J → T} {polyMvP3:J → V}
omit [Val] in
/-- 用量化式刻画InlInl -/
lemma iffInrExacts (σ:J → J) (h: ∀ i, ac i → ac (σ i) ∧ toPAct i ≠ toPAct (σ i) ∧ ∀ k, ac k → (tg i = tg k ↔ k = i ∨ k = σ i)) :
    InlInl ac toPAct tg polyMvP3 ↔ ∀ i, ac i → polyMvP3 i = polyMvP3 (σ i) := by
  refine forall₂_congr fun i a => ⟨fun ⟨j, b, e, r, v, _⟩ => ?_, fun v => ⟨_, (h i a).1, ((h i a).2.2 _ (h i a).1).2
    (.inr rfl), (h i a).2.1, v, fun k b => ((h i a).2.2 k b).1⟩⟩
  rcases ((h i a).2.2 j b).1 e with rfl | rfl
  exacts [absurd rfl r, v]
omit [Val] in
/-- 用量化式刻画InlInl -/
lemma iffImp {ι:Type} {I:ι → Type} (e: ∀ κ, I κ → J) (he: ∀ κ, (e κ).Injective)
    (h1: ∀ j, ac j → ∃ κ i, e κ i = j) (h2: ∀ κ i κ' i', tg (e κ i) = tg (e κ' i') → κ = κ') :
    InlInl ac toPAct tg polyMvP3 ↔ ∀ κ, InlInl (ac ∘ e κ) (toPAct ∘ e κ) (tg ∘ e κ) (polyMvP3 ∘ e κ) := by
  refine ⟨fun h κ i a => ?_, fun h i a => ?_⟩
  · obtain ⟨j, b, t, r, v, u⟩ := h _ a
    obtain ⟨κ', j, rfl⟩ := h1 j b
    obtain rfl := h2 _ _ _ _ t
    exact ⟨j, b, t, r, v, fun k c t => (u _ c t).imp (he _ ·) (he _ ·)⟩
  · obtain ⟨κ, i, rfl⟩ := h1 i a
    obtain ⟨j, b, t, r, v, u⟩ := h κ i a
    refine ⟨_, b, t, r, v, fun k c t => ?_⟩
    obtain ⟨κ', k, rfl⟩ := h1 k c
    obtain rfl := h2 _ _ _ _ t
    exact (u k c t).imp (congrArg _) (congrArg _)
end
end
end APF.DCB
end

/- P.M87538 -/
section
namespace APF.DCB.MinInfDist
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 实现projectionType60实例 -/
local instance gi702x15x0:projectionType60 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
section ratIm
variable {I G N A B T V:Type} {ac:I → Prop}
/-- 用量化式刻画InlInl -/
lemma iffAbsurd (σ:I → I) (p:I → G) (k:I → N) {fa:G → N → Prop} {toPAct:G → N → F} {tg:G → N → T}
    {polyMvP3:G → N → V} (ha: ∀ g n, fa g n ↔ ∃ i, ac i ∧ p i = g ∧ k i = n)
    (hσ: ∀ i, ac i → ac (σ i) ∧ p (σ i) = p i ∧ toPAct (p i) (k i) ≠ toPAct (p i) (k (σ i)))
    (ht: ∀ i j, ac i → ac j → p i = p j → (tg (p i) (k i) = tg (p i) (k j) ↔ j = i ∨ j = σ i)) :
    (∀ g, InlInl (fa g) (toPAct g) (tg g) (polyMvP3 g)) ↔ ∀ i, ac i → polyMvP3 (p i) (k i) = polyMvP3 (p i) (k (σ i)) := by
  constructor
  · intro H i hi
    obtain ⟨n, hn, e, r, v, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl
    exacts [absurd rfl r, v]
  · intro H g n hn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha _ _).1 hn
    obtain ⟨s1, s2, s3A⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨_, s1, s2, rfl⟩, (ht i _ hi s1 s2.symm).2 (.inr rfl), s3A, H i hi, fun n hn e => ?_⟩
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    exact ((ht i j hi hj pj.symm).1 e).imp (congrArg k) (congrArg k)
/-- 用量化式刻画InlInl -/
lemma cardFacE (p:I → G) (isNonarchimedeanFactorial:I → A) (cardFac:I → B) {fa:G → A → F} {fb:G → B → F} {ta:G → A → T}
    {tb:G → B → T} {va:G → A → V} {vb:G → B → V}
    (ha: ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ isNonarchimedeanFactorial i = n)
    (hb: ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ cardFac i = n)
    (ht: ∀ i, ac i → tb (p i) (cardFac i) = ta (p i) (isNonarchimedeanFactorial i))
    (hi: ∀ i j, ac i → ac j → p i = p j → ta (p i) (isNonarchimedeanFactorial i) = ta (p j) (isNonarchimedeanFactorial j) → i = j) :
    (∀ g, InlInl (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (isNonarchimedeanFactorial i) = vb (p i) (cardFac i) := by
  have tag: ∀ i j, ac i → ac j → p i = p j → (ta (p i) (isNonarchimedeanFactorial i) = ta (p j) (isNonarchimedeanFactorial j) ↔ j = i) :=
    fun i j a b e => ⟨fun t => (hi i j a b e t).symm, by rintro rfl; rfl⟩
  refine (iffAbsurd (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map isNonarchimedeanFactorial cardFac) ?_ ?_ ?_).trans ?_
  · rintro g (n | n)
    · simpa using ha g n
    · simpa using hb g n
  · rintro (i | i) a <;> simpa using a
  · rintro (i | i) (j | j) a b e <;> simp only [Sum.elim_inl, Sum.elim_inr] at a b e <;>
      have t := tag i j a b e <;> have tiA := ht i a <;> have tj := ht j b <;>
      simp only [← e] at t tj <;> simp [t, tiA, tj]
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr, Sum.map_inl, Sum.map_inr]
    exact ⟨fun h => h.1, fun h => ⟨h, fun i a => (h i a).symm⟩⟩
end ratIm
section mv
variable {I S V:Type} [Zero V] {ac:I → Prop} {ν:I → S} {v:I → V}
/-- 按条件分段定义valStrictBd -/
def valStrictBd (ac:I → Prop) (ν:I → S) (v:I → V) (s:S):V := if h: ∃ i, ac i ∧ ν i = s then v h.choose else 0
/-- 推出valStrictBd ac ν v (ν i)=v i -/
lemma diteEqLeftEqRightEq (hν: ∀ i j, ac i → ac j → ν i = ν j → i = j) {i:I} (h:ac i):valStrictBd ac ν v (ν i) = v i := by
  have e: ∃ j, ac j ∧ ν j = ν i := ⟨i, h, rfl⟩
  rw [valStrictBd, dite_eq_left e, hν _ _ e.choose_spec.1 h e.choose_spec.2]
/-- 推出valStrictBd ac ν v s=0 -/
lemma valEqZero687 {s:S} (h: ¬ ∃ i, ac i ∧ ν i = s):valStrictBd ac ν v s = 0 := dite_eq_right h
/-- 用存在性刻画u -/
lemma valEqZero74 (hν: ∀ i j, ac i → ac j → ν i = ν j → i = j) {u:S → V}:u = valStrictBd ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  refine ⟨?_, fun h => funext fun s => ?_⟩
  · rintro rfl
    exact ⟨fun i => diteEqLeftEqRightEq hν, fun s => valEqZero687⟩
  · by_cases e: ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, a, rfl⟩ := e
      rw [diteEqLeftEqRightEq hν a, h.1 i a]
    · rw [valEqZero687 e, h.2 s e]
/-- 用存在性刻画valStrictBd -/
lemma iffUnfold {R:Type} {v:I → R → F} {r:R} (hvAux: ∀ i, v i r = 1) (s:S) :
    valStrictBd ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold valStrictBd
  split_ifs with h <;> simp [h, hvAux]
end mv
section fderivInl
variable {J smEnd Kv L:Type} {c:J → Bool ⊕ smEnd → F} {i j:J}
/-- 要求c i (.inl true)=1 -/
abbrev AppD (c:J → Bool ⊕ smEnd → F) (i:J):Prop := c i (.inl true) = 1
/-- 取inlSubDep为c i (.inl false) -/
abbrev inlSubDep (c:J → Bool ⊕ smEnd → F) (i:J):F := c i (.inl false)
/-- 取subDep为(fderivE c).choose -/
def subDep (c:J → Bool ⊕ smEnd → F):J → J := (fderivE c).choose
/-- 按条件分段定义valLtOne5 -/
def valLtOne5 (c:J → Bool ⊕ smEnd → F) (i:J):J := if inlSubDep c i = 0 then i else subDep c i
/-- 按条件分段定义lead -/
def lead [Zero L] (c:J → Bool ⊕ smEnd → F) (lab:J → L) (i:J):L := if AppD c i then lab (valLtOne5 c i) else 0
/-- 推出IsAlgInlIdCond c (subDep c) -/
lemma subDep8 (h:rangeRenaming c):IsAlgInlIdCond c (subDep c) := (fderivE c).choose_spec h
/-- 推出subDep c (subDep c i)=i -/
lemma subEqI (h:rangeRenaming c) (i:J):subDep c (subDep c i) = i := (subDep8 h i).1
/-- 用j=i∨j=subDep c i刻画InlInrH -/
lemma subDepIff3 (h:rangeRenaming c) (a:AppD c i):InlInrH c i j ↔ j = i ∨ j = subDep c i := (((subDep8 h) i).2.2 a).2 j
/-- 按定义得InlInrH c i (subDep c i) -/
lemma subDep6 (h:rangeRenaming c) (a:AppD c i):InlInrH c i (subDep c i) := (subDepIff3 h a).2 (.inr rfl)
/-- 推出AppD c (subDep c i) -/
lemma subDep4 (h:rangeRenaming c) (a:AppD c i):AppD c (subDep c i) := (subDep6 h a).2.1
/-- inlSubDep c i与inlSubDep不等 -/
lemma subDepNe (h:rangeRenaming c) (a:AppD c i):inlSubDep c i ≠ inlSubDep c (subDep c i) := (((subDep8 h) i).2.2 a).1
/-- 分类验证valLtOne5 -/
lemma subDep3 (i:J):valLtOne5 c i = i ∨ valLtOne5 c i = subDep c i := by
  unfold valLtOne5
  split_ifs <;> simp
/-- 分情形得AppD c (valLtOne5 c i) -/
lemma exactsDep (h:rangeRenaming c) (a:AppD c i):AppD c (valLtOne5 c i) := by
  rcases subDep3 (c := c) i with e | e <;> rw [e]
  exacts [a, subDep4 h a]
/-- 分类证inlSubDep为零 -/
lemma valEqZero270 (h:rangeRenaming c) (a:AppD c i):inlSubDep c (valLtOne5 c i) = 0 := by
  have := subDepNe h a
  unfold valLtOne5
  split_ifs with r
  · exact r
  · exact (by decide: ∀ x y:F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this
/-- 核对subDep对valLtOne5的影响 -/
lemma subDepE4 (h:rangeRenaming c) (a:AppD c i):valLtOne5 c (subDep c i) = valLtOne5 c i := by
  have := subDepNe h a
  unfold valLtOne5
  rw [subEqI h]
  by_cases r:inlSubDep c i = 0
  · rw [ite_eq_left r, ite_eq_right fun e => this (r.trans e.symm)]
  · rw [ite_eq_right r, ite_eq_left ((by decide: ∀ x y:F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this)]
/-- 分情形得j=i∨j=subDep c i -/
lemma log16 (h:rangeRenaming c) (e:valLtOne5 c i = valLtOne5 c j):j = i ∨ j = subDep c i := by
  rcases subDep3 (c := c) i with a | a <;> rcases subDep3 (c := c) j with b | b <;> rw [a, b] at e
  · exact .inl e.symm
  · exact .inr (by rw [e, subEqI h])
  · exact .inr e.symm
  · exact .inl (by rw [← subEqI h j, ← e, subEqI h])
/-- 用rangeRenaming刻画InlInl -/
lemma subDep5 {V:Type} (w:J → V):InlInl (AppD c) (inlSubDep c) (fun j k => c j (.inr k)) w ↔
    rangeRenaming c ∧ ∀ i, AppD c i → w i = w (subDep c i) := by
  by_cases h:rangeRenaming c
  · simp only [h, true_and]
    refine iffInrExacts (subDep c) fun i a => ⟨subDep4 h a, subDepNe h a, fun k b => ?_⟩
    rw [← subDepIff3 h a, funext_iff]
    exact ⟨fun e => ⟨a, b, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, b, e, r, -, u⟩ := H i a
    exact ⟨j, ⟨a, b, congrFun e⟩, r, fun k m => u k m.2.1 (funext m.2.2)⟩
/-- 把PrA x化为adjTop -/
lemma rangeRenaming2 (x:J × ((Bool ⊕ smEnd) ⊕ Kv) → F):PrA x = adjTop (rangeRenaming (fun j k => x (j, .inl k)) ∧
    ∀ i, AppD (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (subDep (fun j k => x (j, .inl k)) i, .inr k)) :=
  (inl3 x).trans (propextExactsEq (subDep5 (c := fun j k => x (j, .inl k)) fun j k => x (j, .inr k)))
/-- 用量化式刻画InlInl -/
lemma subDepE {G X mat2 V:Type} [Zero L] (h:rangeRenaming c) (p:J → G) (k:J → mat2) (lab:J → L) {fb:G → F × mat2 → F}
    {ta:G → X → L} {tb:G → F × mat2 → L} {va:G → X → V} {vb:G → F × mat2 → V}
    (hb: ∀ g n, fb g n = 1 ↔ ∃ i, AppD c i ∧ p i = g ∧ (inlSubDep c i, k i) = n)
    (hp: ∀ i, AppD c i → p (subDep c i) = p i) (ht: ∀ i, AppD c i → tb (p i) (inlSubDep c i, k i) = lead c lab i)
    (hi: ∀ i j, AppD c i → AppD c j → p i = p j → inlSubDep c i = inlSubDep c j → lab i = lab j → i = j) :
    (∀ g, InlInl (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, AppD c i → vb (p i) (inlSubDep c i, k i) = vb (p (subDep c i)) (inlSubDep c (subDep c i), k (subDep c i)) := by
  have pl: ∀ i, AppD c i → p (valLtOne5 c i) = p i := fun i a => by
    rcases subDep3 (c := c) i with e | e <;> rw [e]
    exact hp i a
  refine (iffAbsurd (subDep c) p (fun i => .inr (inlSubDep c i, k i)) ?_ (fun i a => ⟨subDep4 h a, hp i a, subDepNe h a⟩) ?_).trans
    (forall₂_congr fun i a => by rw [hp i a]; rfl)
  · rintro g (n | n)
    · simp
    · simpa only [Sum.elim_inr, Sum.inr.injEq] using hb g n
  · intro i j a b e
    have tj := ht j b
    rw [← e] at tj
    simp only [Sum.elim_inr, ht i a, tj, lead, ite_eq_left a, ite_eq_left b]
    refine ⟨fun t => log16 h (hi _ _ (exactsDep h a) (exactsDep h b) ?_ ?_ t), ?_⟩
    · rw [pl i a, pl j b, e]
    · rw [valEqZero270 h a, valEqZero270 h b]
    · rintro (rfl | rfl)
      exacts [rfl, by rw [subDepE4 h a]]
end fderivInl
end
end APF.DCB.MinInfDist
end

/- P.M77173 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι κ J smEnd Kv:Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype smEnd] [Fintype Kv] {s s':ℕ}
/-- 按条件分段定义mvPPoly3 -/
def mvPPoly3 (u f:F):sm3 := if u = 1 then adjTop (f = 1) else if f = 1 then -1 else 1
omit [Val] in
/-- 分类证和为零 -/
lemma addEqZero11 {α:Type} {P:α → Prop} {f:α → α} {W:α → sm3} (e: ∀ a, f (f a) = a) (h: ∀ a, P a → P (f a))
    (w: ∀ a, P a → W (f a) = -W a) (a):W a*adjTop (P a)+W (f a)*adjTop (P (f a)) = 0 := by
  rw [propext (⟨fun o => e a ▸ h _ o, h a⟩:P (f a) ↔ P a)]
  by_cases q:P a <;> simp [q, w]
omit [Val] in
/-- 将求和化为adjTop q -/
lemma valBd10 {A:Type} [Fintype A] {p:A → Prop} {q:Prop} {W:A → sm3} (a:A) (w:W a = 1)
    (h: ∀ b, p b ↔ b = a ∧ q): ∑ b, W b*adjTop (p b) = adjTop q := by
  simp only [h, ← mul11, mul_left_comm (W _), sum4, w, one_mul]
omit [Fintype smEnd] in
/-- 选取A控制card A -/
lemma elim21 {k:ℕ} (hJA:card J ≤ 2^k): ∃ (A:Type) (_:Fintype A) (L:(_ ⊕ A → F) → sm3)
    (r:J × ((Unit ⊕ smEnd) ⊕ Kv ⊕ Bool × Fin (k+1)) → _ ⊕ A), card A ≤ card J*(card Kv+2*k+2) ∧
    sm14 (card J*(card Kv+2*k+3)) L ∧ (∀ x, SignExacts (L x)) ∧ ∀ x:J × ((Bool ⊕ smEnd) ⊕ Kv) → F,
      PrA x = ∑ a, L (Sum.elim x a)*DeductionA fun i => Sum.elim x a (r i) := by
  obtain ⟨e, e0⟩: ∃ e:J ↪ (Fin (k+1) → F), ∀ j, e j 0 = 0 := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin k → F) (by simpa using hJA)
    exact ⟨⟨fun j => Fin.cons 0 (e j), (Fin.cons_right_injective _).comp e.injective⟩, fun _ => rfl⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k+1)), inferInstance, _, fun y => y.2.elim (fun t => .inl (y.1, .inl (t.map (fun _ => true) id)))
    fun t => .inr (y.1, t), by simp [mul_add, add_assoc], sm27 (sm14.mul (smGtProd fun j => sm14.val (.exHt (.inr (j, .inr (false, 0))))
      (.exHt (.inr (j, .inr (true, 0)))) (.exHt (.inr (j, .inr (true, 0)))) fun u v _ => mvPPoly3 0 (u+v)) (smGt fun j => smGt3 (smGt fun t => smGt2 (.exHt (.inr (j, .inl t)))
      (.exHt (.inl (j, .inl (.inl true)))) (.exHt (.inl (j, .inr t))) fun u a v => u = a*v) (smGt fun t:Bool × _ =>
      smGt2 (.exHt (.inr (j, .inr t))) (.exHt (.inl (j, .inl (.inl true)))) (.exHt (.inl (j, .inl (.inl false)))) fun u a r =>
      (a = 0 → u = 0) ∧ (a = 1 → decide (r = 1) = t.1 → u = e j t.2)))) (by simp; linarith),
    fun _ => (SignExacts.inlMemInr fun _ => by unfold mvPPoly3; (repeat' first | exact SignExacts.adjTop _ | exact SignExacts.ackMem | exact SignExacts.signInd | apply SignExacts.computableGt2)).mul (SignExacts.adjTop _), fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, DeductionA, mul_assoc, mul11, PrA, Sum.forall, Sum.map_inl, Sum.map_inr, id, forall_const, Prod.forall]
  generalize hc:(fun j k => x (j, .inl k)) = c
  simp only [congrFun₂ hc]
  have toPAct: ∀ i j, decide (c i (.inl false) = 1) = decide (c j (.inl false) = 1) ↔ c i (.inl false) = c j (.inl false) :=
    fun i j => by generalize c i _ = p, c j _ = q; revert p q; decide
  have ac := fun j => aId3 (c j (.inl true))
  by_cases q: ∀ i, c i (.inl true) = 1 → ∃ j, InlInrH c i j ∧ c i (.inl false) ≠ c j (.inl false)
  · choose! μ hμ using q
    refine (valBd10 (fun y => c y.1 (.inl true)*y.2.elim (fun t => x (y.1, .inr t)) fun t =>
      e (if decide (c y.1 (.inl false) = 1) = t.1 then y.1 else μ y.1) t.2) (by simp [e0, mvPPoly3]) fun a => ⟨?_, ?_⟩).symm
    · rintro ⟨h1, h2⟩
      have m := fun i j (m:InlInrH c i j) => h2 i j ⟨m.1.trans m.2.1.symm, m.2.2⟩
      have u: ∀ i j, InlInrH c i j → c i (.inl false) = c j (.inl false) → i = j := fun i j o r => e.injective (funext fun t =>
        (((h1 i).2 _ t).2 o.1 rfl).symm.trans (((m i j o).2 _ t).trans (((h1 j).2 _ t).2 o.2.1 (by rw [r]))))
      refine ⟨funext ?_, fun i o => ⟨_, (hμ i o).1, (hμ i o).2, fun j p => or_iff_not_imp_left.2 fun n =>
        (u _ _ ⟨(hμ i o).1.2.1, p.2.1, fun t => ((hμ i o).1.2.2 t).symm.trans (p.2.2 t)⟩ ?_).symm⟩, fun i j o t => by
        simpa [(h1 _).1, o.1, o.2.1] using (m i j o).1 t⟩
      · rintro ⟨j, t | ⟨b, t⟩⟩
        · exact (h1 j).1 t
        rcases ac j with o | o
        · simp [o, ((h1 j).2 b t).1 o]
        simp only [o, one_mul, Sum.elim_inr]; split_ifs with r
        · exact ((h1 j).2 b t).2 o r
        · exact ((m _ _ (hμ j o).1).2 b t).trans (((h1 _).2 b t).2 (hμ j o).1.2.1 (by have := mt (toPAct _ _).1 (hμ j o).2; grind))
      · have := mt (toPAct _ _).1 (hμ i o).2; have := mt (toPAct _ _).1 (mt (u i j p) (Ne.symm n))
        exact (toPAct _ _).1 (by grind)
    · rintro ⟨rfl, h1, h2⟩
      refine ⟨fun j => ⟨fun _ => rfl, fun b t => ⟨fun o => by simp [o], fun o r => by simp [o, r]⟩⟩, fun i j o => ?_⟩
      rcases ac i with r | r
      · simp [← o.1, r]
      have m:InlInrH c i j := ⟨r, o.1 ▸ r, o.2⟩
      refine ⟨fun t => by simp [o.1, h2 i j m], fun b t => ?_⟩
      obtain ⟨l, l1, l2A, expLeNorm⟩ := h1 i r
      rcases expLeNorm j m with rfl | rfl
      · rfl
      have a1 := (expLeNorm _ (hμ i r).1).resolve_left fun p => (hμ i r).2 (by rw [p])
      have a2 := (expLeNorm (μ j) ⟨r, (hμ j m.2.1).1.2.1, fun t => (o.2 t).trans ((hμ j m.2.1).1.2.2 t)⟩).resolve_right
        fun p => (hμ j m.2.1).2 (by rw [p])
      have := mt (toPAct _ _).1 l2A
      simp only [o.1, a1, a2, Sum.elim_inr]; congr 2; grind
  rw [valEqZero9 fun o => q fun i r => (o.1 i r).imp fun _ o => ⟨o.1, o.2.1⟩]
  push Not at q
  obtain ⟨i, i1A, i2A⟩ := q
  let δ:J × (Kv ⊕ Bool × Fin (k+1)) → F := fun y => adjTop (InlInrH c i y.1 ∧ y.2 = .inr (!decide (c i (.inl false) = 1), 0))
  have ddA: ∀ a, a+δ+δ = a := fun a => by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
  refine (sum_ninvolution (· + δ) (addEqZero11 ddA ?_ fun a ⟨h1, h2⟩ => ?_) (fun a _ o => by
    simpa [δ, InlInrH, i1A] using congrFun o (i, .inr (!decide (c i (.inl false) = 1), 0))) (fun _ => mem_univ _) ddA).symm
  swap
  · have u: ∀ j, InlInrH c i j ↔ j = i := fun j => ⟨fun o => e.injective (funext fun t => (((h1 j).2 _ t).2 o.2.1
      (by rw [i2A j o])).symm.trans (((h2 i j ⟨o.1.trans o.2.1.symm, o.2.2⟩).2 _ t).symm.trans (((h1 i).2 _ t).2 o.1 rfl))),
      by rintro rfl; exact ⟨i1A, i1A, fun _ => rfl⟩⟩
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← neg_mul]
    refine congrArg₂ _ ?_ (prod_congr rfl fun j hj => by simp [δ, u, (mem_erase.1 hj).1])
    simp only [Pi.add_apply, δ, u]
    cases decide (c i (.inl false) = 1) <;> rcases aId3 (a (i, .inr (false, 0))) with p | p <;>
      rcases aId3 (a (i, .inr (true, 0))) with q | q <;> simp [p, q, mvPPoly3, CharTwo.add_self_eq_zero]
  refine fun a ⟨h1, h2⟩ => ⟨fun j => ⟨fun t => by simp [δ, (h1 j).1], fun b t => ⟨fun o => ?_, fun o r => ?_⟩⟩, fun j l o => ?_⟩
  · simp [δ, InlInrH, o, ((h1 j).2 b t).1 o]
  · rw [Pi.add_apply, ((h1 j).2 b t).2 o r, add_eq_left]
    exact valEqZero9 fun p => by have := (toPAct _ _).2 (i2A j p.1); grind
  · simp only [Pi.add_apply, δ, InlInrH, o.1, o.2, (h2 j l o).1, (h2 j l o).2, implies_true, and_self]
omit [Fintype smEnd] in
/-- 选取A控制card A -/
lemma elim119 {k:ℕ} (hJA:card J ≤ 2^k): ∃ (A:Type) (_:Fintype A) (L:(_ ⊕ A → F) → sm3)
    (r:J × ((Unit ⊕ smEnd) ⊕ Kv ⊕ Bool × Fin (k+1)) → _ ⊕ A), card A ≤ card J*(card Kv+2*k+2) ∧
    sm14 (card J*(card Kv+2*k+3)) L ∧ ∀ x:J × ((Bool ⊕ smEnd) ⊕ Kv) → F,
      PrA x = ∑ a, L (Sum.elim x a)*DeductionA fun i => Sum.elim x a (r i) :=
  let ⟨A, i, L, r, h1, h2, _, h3⟩ := elim21 hJA
  ⟨A, i, L, r, h1, h2, h3⟩
/-- 化简验证sm14 -/
lemma smCard8 {σ:ℕ} (h:card J ≤ 2^σ) :
    sm14 (1000*card J*(card smEnd+card Kv+1)*(σ+1)^2) (DeductionA (J := J) (smEnd := smEnd) (Kv := Kv)) :=
  sm40 (consMvP _ J smEnd Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h (fun _ _ => .exHt _)
    fun _ _ => .exHt _) fun x => by simp only [DeductionA, funext_iff]
variable {N k τ v b:ℕ}
/-- 构造sm14所需见证 -/
lemma sm126 (hJA:card J ≤ N) (hN:N ≤ 2^k) (hb:card smEnd+card Kv+2*k+4 ≤ b) :
    sm14 (1002*(N*b*(k+1)^2)) (PrA (J := J) (smEnd := smEnd) (Kv := Kv)) := by
  obtain ⟨A, _, L, ρ, a1, a2, a3⟩ := elim119 (J := J) (smEnd := smEnd) (Kv := Kv) (k := k) (by omega)
  have := (card J).zero_le
  have := (Nat.mul_le_mul hJA (show card Kv+2*k+3 ≤ b by omega)).trans (Nat.le_mul_of_pos_right _ (pow_pos k.succ_pos 2))
  refine sm40 (sm27 (smCard (a2.mul (sm27 (s' := 1000*N*b*(k+1)^2) (smGt5 (smCard8 (hJA.trans hN)) ρ)
    (by gcongr; simp; omega)))) (by linarith)) a3
/-- 由adjTop构造sm134 -/
def sm134 {n h:ℕ} (grpOverEqSpan:Fin h → Kv) (z:Bool × Fin n × Kv → F):sm3 :=
  adjTop (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => fldNorm fun b => z (false, q, grpOverEqSpan b)) p, i))
omit [Fintype Kv] in
/-- 选取L满足CompH -/
lemma exSm5 {n h:ℕ} (grpOverEqSpan:Fin h → Kv) (hn:n+1 ≤ 2^τ) [Nonempty Kv]: ∃ (L:(_ ⊕ Fin (n+1) × Fin τ → F) → sm3)
    (r:(_ ⊕ Fin (n+1) × Fin τ → F) → (Bool × Fin (n+1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, CompH (r · i)) ∧
    sm14 (n*(5*(h+τ)+3)) L ∧ (∀ x, SignExacts (L x)) ∧
    ∀ z, sm134 (n := n+1) grpOverEqSpan z = ∑ a, L (Sum.elim z a)*PrA (r (Sum.elim z a)) := by
  refine ⟨_, fun x y => y.2.elim (Sum.elim (fun b => cond (b || y.1.1) 1 0) fun t => cond y.1.1 (x (.inr (y.1.2, t)))
    (valLeOne τ y.1.2 t)) fun i => x (.inl (y.1.1, y.1.2, i)), ?_, sm27 (smGt fun p:Fin n => sm14.xLeExp2
    (fun b => .exHt (.inl (true, p.castSucc, grpOverEqSpan b))) (fun b => .exHt (.inl (true, p.succ, grpOverEqSpan b)))
    (fun b => .exHt (.inr (p.castSucc, b))) fun b => .exHt (.inr (p.succ, b))) (by simp), fun _ => SignExacts.adjTop _, fun z => ?_⟩
  · rintro ⟨⟨_ | _, p⟩, (_ | _) | _⟩ <;> first | exact .exHt _ | exact .const _
  have hTransLe5: ∀ p:Fin (n+1), fldNorm (valLeOne τ p) = p := fun p => kId (p.2.trans_le hn)
  have ideal6: ∀ p q:Fin (n+1), (∀ t, valLeOne τ p t = valLeOne τ q t) ↔ p = q := fun p q =>
    ⟨fun e => Fin.ext (by rw [← hTransLe5, funext e, hTransLe5]), fun e _ => e ▸ rfl⟩
  have lex: ∀ (f:Fin (n+1) → ℕ) (σ:Equiv.Perm (Fin (n+1))), σ = Tuple.sort f ↔ ∀ p:Fin n,
      f (σ p.castSucc)*2^τ+σ p.castSucc < f (σ p.succ)*2^τ+σ p.succ := fun f σ => by
    rw [Tuple.eq_sort_iff', Fin.strictMono_iff_lt_succ]
    refine forall_congr' fun p => Prod.Lex.toLex_lt_toLex.trans ?_
    generalize σ p.castSucc = u, σ p.succ = v
    have := u.2; have := v.2
    rcases lt_trichotomy (f u) (f v) with o | o | o
    · simp [o]; nlinarith
    · simp [o]
    · simp [o.ne', o.not_gt]; nlinarith
  simp only [sm134, PrA, mul11, Sum.elim_inl, Sum.elim_inr, rangeRenaming, InlInrH, Bool.true_or, Bool.false_or, Bool.cond_true, true_and,
    forall_const]
  refine (DCB.smSmGt5.sumEqP (fun y => valLeOne τ (Tuple.sort (fun q => fldNorm fun b => z (false, q, grpOverEqSpan b)) y.1) y.2) fun a =>
    ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩).symm
  · choose σ s1 s2 using fun p => show ∃ q:Fin (n+1), (∀ t, a (p, t) = valLeOne τ q t) ∧ ∀ p', (∀ t, a (p, t) = a (p', t)) → p' = p from by
      obtain ⟨⟨_ | _, q⟩, onePow, powBd, oneBd⟩ := h2 (true, p)
      exacts [⟨q, onePow, fun p' e => by simpa using oneBd (true, p') e⟩, absurd rfl powBd]
    have e := fun p => h3 (true, p) (false, σ p) (s1 p)
    rw [← (lex _ (.ofBijective σ (Finite.injective_iff_bijective.1 fun p q o => s2 q p fun t => by rw [s1, s1, o]))).2
      (by simpa only [s1, e, hTransLe5, Equiv.ofBijective_apply] using h1)]
    exact ⟨funext fun y => s1 _ _, e⟩
  · generalize hσ:Tuple.sort (α := ℕ) _ = σ at h1 h2
    subst h1
    refine ⟨by simpa only [h2, hTransLe5] using (lex _ σ).1 hσ.symm, ?_, ?_⟩
    · rintro ⟨_ | _, p⟩
      · exact ⟨(true, σ.symm p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [ideal6, eq_comm (a := p), σ.eq_symm_apply]⟩
      · exact ⟨(false, σ p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [ideal6, eq_comm (a := q)]⟩
    · rintro ⟨_ | _, p⟩ ⟨_ | _, q⟩ <;> simp +contextual [ideal6, h2]
omit [Fintype Kv] in
/-- 选取L满足CompH -/
lemma exSm2 {n h:ℕ} (grpOverEqSpan:Fin h → Kv) (hn:n+1 ≤ 2^τ) [Nonempty Kv]: ∃ (L:(_ ⊕ Fin (n+1) × Fin τ → F) → sm3)
    (r:(_ ⊕ Fin (n+1) × Fin τ → F) → (Bool × Fin (n+1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, CompH (r · i)) ∧
    sm14 (n*(5*(h+τ)+3)) L ∧ ∀ z, sm134 (n := n+1) grpOverEqSpan z = ∑ a, L (Sum.elim z a)*PrA (r (Sum.elim z a)) :=
  let ⟨L, r, h1, h2, _, h3⟩ := exSm5 grpOverEqSpan hn
  ⟨L, r, h1, h2, h3⟩
end
end APF.DCB
end

/- P.M50238 -/
section
namespace APF.DCB.MinInfDist
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 实现projectionType60实例 -/
local instance gi687x16x0:projectionType60 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {ι I J S N T V R sa15 smEnd sgElim:Type}
/-- 由p.2.elim构造elimH -/
def elimH (fa toPAct:N → F) (tg:N → T → F) (polyMvP3:N → V → F) (p:N × ((Bool ⊕ T) ⊕ V)):F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (toPAct p.1)) (tg p.1)) (polyMvP3 p.1)
/-- 把PrA化为adjTop -/
lemma elimE (fa toPAct:N → F) (tg:N → T → F) (polyMvP3:N → V → F) :
    PrA (elimH fa toPAct tg polyMvP3) = adjTop (InlInl (fun n => fa n = 1) toPAct tg polyMvP3) := inl3 _
/-- 分情形传递CompH条件 -/
lemma elimGt {fa toPAct:(ι → F) → N → F} {tg:(ι → F) → N → T → F} {polyMvP3:(ι → F) → N → V → F}
    (h1: ∀ n, CompH (fa · n)) (h2: ∀ n, CompH (toPAct · n)) (h3: ∀ n k, CompH (tg · n k)) (h4: ∀ n k, CompH (polyMvP3 · n k)) (p) :
    CompH fun x => elimH (fa x) (toPAct x) (tg x) (polyMvP3 x) p := by
  rcases p with ⟨n, ((_ | _) | k) | k⟩
  exacts [h2 n, h1 n, h3 n k, h4 n k]
variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype sa15] [Fintype smEnd]
  [Fintype sgElim] {M k b:ℕ}
/-- 由单调性验证sm14 -/
lemma smGt72 {fa toPAct:(ι → F) → N → F} {tg:(ι → F) → N → T → F} {polyMvP3:(ι → F) → N → V → F}
    (h1: ∀ n, CompH (fa · n)) (h2: ∀ n, CompH (toPAct · n)) (h3: ∀ n k, CompH (tg · n k)) (h4: ∀ n k, CompH (polyMvP3 · n k))
    (hN:card N ≤ M) (hM:M ≤ 2^k) (hb:card T+card V+2*k+4 ≤ b) :
    sm14 (1002*(M*b^3)) fun x => adjTop (InlInl (fun n => fa x n = 1) (toPAct x) (tg x) (polyMvP3 x)) := by
  refine ((sm126 hN hM hb).comp (elimGt h1 h2 h3 h4)).mono ?_ fun x => elimE ..
  have:(k+1)^2 ≤ b^2 := Nat.pow_le_pow_left (by omega) 2
  calc 1002*(M*b*(k+1)^2) ≤ 1002*(M*b*b^2) := by gcongr
    _ = _ := by ring
/-- 整数运算得card N*a≤M*b^3 -/
lemma cardLePow6 (h1:card N ≤ M) {a:ℕ} (h:a ≤ b):card N*a ≤ M*b^3 :=
  Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by omega) b))
/-- 取elim40为o.elim 1 v -/
def elim40 (v:R → F) (o:Option R):F := o.elim 1 v
/-- 要求out s (some r)=0 -/
def ElimAct2 (act:I → F) (ν:I → S) (val:I → R → F) (nm:S → sa15 → F) (out:S → Option R → F):Prop :=
  InlInl (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0
omit [Fintype I] [Fintype S] [Fintype R] [Fintype sa15] in
/-- 反证证ElimAct2的等价判据 -/
lemma actIffOut {act:I → F} {ν:I → S} {val:I → R → F} {nm:S → sa15 → F} {out:S → Option R → F}
    (hn:nm.Injective) (hν: ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    ElimAct2 act ν val nm out ↔ out = valStrictBd (act · = 1) ν fun i => elim40 (val i) := by
  have hopAux := fun hb: ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s =>
    cardFacE (G := Unit) (ac := (act · = 1)) (fun _ => ()) id ν (fa := fun _ => act) (fb := fun _ s => out s none)
      (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val) (vb := fun _ s r => out s (some r))
      (by simp) (by simpa using hb) (fun _ _ => rfl) fun i j a b _ e => hν i j a b (hn e)
  constructor
  · rintro ⟨H, Z⟩
    have hb: ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => by
      constructor
      · intro a
        obtain ⟨i | s', b, e, r, -⟩ := H (.inr s) a
        exacts [⟨i, b, hn e.symm⟩, absurd rfl r]
      · rintro ⟨i, a, rfl⟩
        obtain ⟨i' | s', b, e, r, -⟩ := H (.inl i) a
        exacts [absurd rfl r, hn e ▸ b]
    refine (valEqZero74 hν).2 ⟨fun i a => funext ?_, fun s a => funext ?_⟩
    · rintro (_ | r)
      exacts [(hb _).2 ⟨i, a, rfl⟩, (congrFun ((hopAux hb).1 (fun _ => H) i a) r).symm]
    · rintro (_ | r)
      exacts [(aId3 _).resolve_right (a ∘ (hb s).1), Z s r (a ∘ (hb s).1)]
  · intro e
    have hb: ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => e ▸ iffUnfold (r := none) (fun _ => rfl) s
    obtain ⟨e1, e2⟩ := (valEqZero74 hν).1 e
    exact ⟨(hopAux hb).2 (fun i a => funext fun r => (congrFun (e1 i a) (some r)).symm) (),
      fun s r a => congrFun (e2 s (a ∘ (hb s).2)) _⟩
/-- 用const推出sm14 -/
lemma smGtAct2 [Nonempty ι] {act:(ι → F) → I → F} {ν:(ι → F) → I → S} {val:(ι → F) → I → R → F}
    (nm:S → sa15 → F) {out:(ι → F) → S → Option R → F} (h1: ∀ i, CompH (act · i))
    (h2: ∀ i t, CompH fun x => nm (ν x i) t) (h3: ∀ i r, CompH (val · i r)) (h4: ∀ s o, CompH (out · s o))
    (hN:card I+card S ≤ M) (hM:M ≤ 2^k) (hb:card sa15+card R+2*k+4 ≤ b) :
    sm14 (1003*(M*b^3)) fun x => adjTop (ElimAct2 (act x) (ν x) (val x) nm (out x)) := by
  refine sm27 (smGt3 (smGt72 (fa := fun x => Sum.elim (act x) fun s => out x s none) ?_ ?_ ?_ ?_ (by simpa) hM hb)
    (smGt fun s => smGt fun r => smGt2 (h4 s none) (h4 s (some r)) (h4 s none) fun a b _ => a ≠ 1 → b = 0)) ?_
  · rintro (i | s)
    exacts [h1 i, h4 s none]
  · rintro (i | s) <;> exact .const _
  · rintro (i | s) t
    exacts [h2 i t, .const _]
  · rintro (i | s) r
    exacts [h3 i r, h4 s _]
  · have := cardLePow6 (N := S) (M := M) (b := b) (a := card R*1) (by omega) (by omega)
    omega
/-- 验证二进循环的InlInl -/
def TotalDeg2 (c:J → Bool ⊕ smEnd → F) (lab w:J → sgElim → F):Prop :=
  InlInl (AppD c) (inlSubDep c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ AppD c j → w j t = 0) ∧ (AppD c j → (inlSubDep c j = 0 → w j t = lab j t))
omit [Fintype J] [Fintype smEnd] [Fintype sgElim] in
/-- 用w刻画TotalDeg2 c lab w -/
lemma repr2 {c:J → Bool ⊕ smEnd → F} {lab w:J → sgElim → F}:TotalDeg2 c lab w ↔ w = lead c lab ∧ rangeRenaming c := by
  rw [TotalDeg2, subDep5]
  constructor
  · rintro ⟨⟨h, H⟩, Z⟩
    refine ⟨funext₂ fun j t => ?_, h⟩
    by_cases a:AppD c j
    · rw [lead, ite_eq_left a, ← (Z _ t).2 (exactsDep h a) (valEqZero270 h a)]
      rcases subDep3 (c := c) j with e | e <;> rw [e]
      exact congrFun (H j a) t
    · rw [lead, ite_eq_right a]
      exact (Z j t).1 a
  · rintro ⟨rfl, h⟩
    refine ⟨⟨h, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · simp only [lead, ite_eq_left a, ite_eq_left (subDep4 h a), subDepE4 h a]
    · simp only [lead, ite_eq_right a, Pi.zero_apply]
    · simp only [lead, ite_eq_left a, valLtOne5, ite_eq_left r]
/-- 改写证整数运算验证sm14 -/
lemma smGtLab {c:(ι → F) → J → Bool ⊕ smEnd → F} {lab w:(ι → F) → J → sgElim → F} (h1: ∀ j t, CompH (c · j t))
    (h2: ∀ j t, CompH (lab · j t)) (h3: ∀ j t, CompH (w · j t)) (hN:card J ≤ M) (hM:M ≤ 2^k)
    (hb:card smEnd+card sgElim+2*k+4 ≤ b) :
    sm14 (1131*(M*b^3)) fun x => adjTop (TotalDeg2 (c x) (lab x) (w x)) := by
  refine sm27 (smGt3 (smGt72 (fun j => h1 j _) (fun j => h1 j _) (fun j t => h1 j _) h3 hN hM hb)
    (smGt fun j => smGt fun t => smGt3
      (smGt2 (h1 j (.inl true)) (h3 j t) (h3 j t) fun a b _ => ¬ a = 1 → b = 0)
      (smGt10 (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t) fun a r p q => a = 1 → (r = 0 → p = q)))) ?_
  have := cardLePow6 (N := J) (M := M) (b := b) (a := card sgElim) hN (by omega)
  rw [← mul_assoc (card J)]
  omega
/-- 要求存在col满足各项条件 -/
def CardCol:Prop := ∀ (J smEnd Kg:Type) [Fintype J] [Fintype smEnd] [Fintype Kg] (σ η:ℕ), card J ≤ 2^σ → η ≤ σ →
    ∃ col:(J × ((Bool ⊕ smEnd) ⊕ Kg) → F) → J × Fin η → F,
      sm4 (10^12*card J*(card smEnd+card Kg+σ+1)^5) col ∧ ∀ c, rangeRenaming (fun j k => c (j, .inl k)) →
        (∀ i j, InlInrH (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ:Kg → F) (m:Fin η → F) (ρ:F),
          2^η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t}+2^η
/-- 要求i=j -/
def NameKind {A B:Type} (c:J → Bool ⊕ smEnd → F) (γ:J → A) (nm:J → B):Prop :=
  ∀ i j, AppD c i → AppD c j → γ i = γ j → inlSubDep c i = inlSubDep c j → nm i = nm j → i = j
omit [Fintype J] in
/-- 化简证整数运算得i=j -/
lemma iEqJ9 {η:ℕ} {A B:Finset J} (nm:J → zMod η) (h:2^η * #A < #B+2^η)
    (hn: ∀ i ∈ B, ∀ j ∈ B, nm i = nm j → i = j) {i j:J} (hi:i ∈ A) (hj:j ∈ A):i = j := by
  have k: #B ≤ 2^η := (card_le_card_of_injOn nm (fun _ _ => mem_univ _) hn).trans (by simp)
  have := Nat.lt_of_mul_lt_mul_left (h.trans_le (show _ ≤ 2^η*2 by omega))
  exact card_le_one.1 (Nat.le_of_lt_succ this) i hi j hj
/-- 选取函数col满足NameKind -/
lemma exColSm (hc:CardCol) (J smEnd Kg:Type) [Fintype J] [Fintype smEnd] [Fintype Kg] {σ η:ℕ}
    (hJA:card J ≤ 2^σ) (hη:η ≤ σ): ∃ col:(J → Bool ⊕ smEnd → F) → (J → Kg → F) → J → zMod η,
      (∀ (ι:Type) (c:(ι → F) → J → Bool ⊕ smEnd → F) (γ:(ι → F) → J → Kg → F) (o:(ι → F) → J → zMod η),
        (∀ j t, CompH (c · j t)) → (∀ j t, CompH (γ · j t)) → (∀ j t, CompH (o · j t)) →
        sm14 (10^12*card J*(card smEnd+card Kg+σ+1)^5) fun x => adjTop (o x = col (c x) (γ x))) ∧
      ∀ c γ, rangeRenaming c → (∀ i, AppD c i → col c γ (subDep c i) = col c γ i) ∧
        ∀ nm:J → zMod η, NameKind c γ nm → NameKind c γ (col c γ) := by
  obtain ⟨col, h1, h2⟩ := hc J smEnd Kg σ η hJA hη
  refine ⟨fun c γ j t => col (fun p => p.2.elim (c p.1) (γ p.1)) (j, t), fun ι c γ o l1 l2A expLeNorm => ?_, fun c γ h => ?_⟩
  · refine (sm14.comp h1 (g := fun x => Sum.elim (fun p => p.2.elim (c x p.1) (γ x p.1)) fun p => o x p.1 p.2) ?_).mono
      le_rfl fun x => propextExactsEq ?_
    · rintro (⟨j, t | t⟩ | ⟨j, t⟩)
      exacts [l1 j t, l2A j t, expLeNorm j t]
    · simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Prod.forall]
  · obtain ⟨k1A, k2A⟩ := h2 (fun p => p.2.elim (c p.1) (γ p.1)) h
    refine ⟨fun i a => funext fun t => (k1A i _ (subDep6 h a) t).symm, fun nm hn i j a b e r m => ?_⟩
    refine iEqJ9 nm (k2A (γ i) (fun t => col (fun p => p.2.elim (c p.1) (γ p.1)) (i, t)) (inlSubDep c i))
      (fun p hp q hq e => ?_) (mem_filter.2 ⟨mem_univ _, ⟨a, rfl, fun _ => rfl⟩, fun _ => rfl⟩)
      (mem_filter.2 ⟨mem_univ _, ⟨b, r.symm, fun t => (congrFun e t).symm⟩, fun t => (congrFun m t).symm⟩)
    obtain ⟨-, p1, p2, p3A⟩ := mem_filter.1 hp
    obtain ⟨-, q1A, q2A, q3A⟩ := mem_filter.1 hq
    exact hn p q p1 q1A (funext fun t => (p3A t).trans (q3A t).symm) (p2.trans q2A.symm) e
/-- 按左右分支定义elimInjective -/
def elimInjective {a η:ℕ} (s:zMod a × F × zMod η):Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
/-- 逐点证elimInjective为单射 -/
lemma injElimInj {a η:ℕ}:Function.Injective (elimInjective (a := a) (η := η)) := fun _s _s' e =>
  Prod.ext (funext fun t => congrFun e (.inl t))
    (Prod.ext (congrFun e (.inr (.inl ()))) (funext fun t => congrFun e (.inr (.inr t))))
/-- 分情形传递CompH条件 -/
lemma elimInjGt {a η:ℕ} {g:(ι → F) → zMod a} {r:(ι → F) → F} {m:(ι → F) → zMod η} (hg: ∀ t, CompH (g · t))
    (hr:CompH r) (hm: ∀ t, CompH (m · t)) (t):CompH fun x => elimInjective (g x, r x, m x) t := by
  rcases t with t | t | t
  exacts [hg t, hr, hm t]
/-- 由cond构造condExacts -/
def condExacts {η:ℕ} (nm w:zMod η) (r:Bool × Fin η):F := cond r.1 (w r.2) (nm r.2)
/-- 分情形传递CompH条件 -/
lemma condExactsGt {η:ℕ} {nm w:(ι → F) → zMod η} (hn: ∀ t, CompH (nm · t)) (hw: ∀ t, CompH (w · t)) (r) :
    CompH fun x => condExacts (nm x) (w x) r := by
  rcases r with ⟨_ | _, t⟩
  exacts [hn t, hw t]
end
end APF.DCB.MinInfDist
end

/- P.M35346 -/
section
namespace APF.DCB.MinInfDist
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 实现projectionType60实例 -/
local instance gi685x15x0:projectionType60 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
/-- MatZeroLocus含H及φ -/
structure MatZeroLocus (T η:ℕ) where
  H:Fin T → Bool
  φ:Fin T → Fin η
  inj: ∀ t t', H t = H t' → φ t = φ t' → t = t'
/-- 用外延性证MatZeroLocus非空 -/
lemma decideEqInjEq {T η:ℕ} (h:T/2+1 ≤ η):Nonempty (MatZeroLocus T η) := by
  refine ⟨⟨fun t => decide (T/2 ≤ t), fun t => ⟨if T/2 ≤ t then t-T/2 else t, ?_⟩, fun t t' e e' => ?_⟩⟩
  · split_ifs <;> omega
  · simp only [decide_eq_decide, Fin.mk.injEq] at e e'
    apply Fin.ext
    split_ifs at e' <;> omega
/-- 取encodeElim2为zMod T×zMod η -/
abbrev encodeElim2 (T η:ℕ) := zMod T × zMod η
/-- 取encodeElim为zMod T×F×zMod η -/
abbrev encodeElim (T η:ℕ) := zMod T × F × zMod η
/-- 取encodeBd2为o.elim n.1 n.2 -/
def encodeBd2 {η:ℕ} (n:F × zMod η) (o:Option (Fin η)):F := o.elim n.1 n.2
/-- 逐点证encodeBd2为单射 -/
lemma injBd {η:ℕ}:Function.Injective (encodeBd2 (η := η)) := fun _n _n' e =>
  Prod.ext (congrFun e none) (funext fun t => congrFun e (some t))
/-- 用外延性得a+b+b=a -/
lemma addEqA3 {T:ℕ} (a b:zMod T):a+b+b = a := by
  ext t
  simp [add_assoc, CharTwo.add_self_eq_zero]
namespace MatZeroLocus
variable {T η:ℕ} {smEnd:Type} (G:MatZeroLocus T η)
/-- 按条件分段定义mvPPoly2 -/
def mvPPoly2 (s:Bool) (d:zMod η):zMod T := fun t => if G.H t = s then d (G.φ t) else 0
/-- 由valStrictBd构造zRange -/
def zRange (s:Bool) (g:zMod T):zMod η := valStrictBd (G.H · = s) G.φ g
/-- 取elimBind为m i+G.zRange s i.1 -/
def elimBind (s:Bool) (m:encodeElim2 T η → zMod η) (i:encodeElim2 T η):zMod η := m i+G.zRange s i.1
/-- 用和定义mid -/
def mid (m:encodeElim2 T η → zMod η) (i:encodeElim2 T η):zMod T := i.1+G.mvPPoly2 false (G.elimBind false m i)
/-- 由cond构造numSpan -/
def numSpan (m:Bool → encodeElim2 T η → zMod η) (s:Bool) (i:encodeElim2 T η):zMod T := cond s (G.mid (m false) i) i.1
/-- 用和定义instMidFldDist -/
def instMidFldDist (m:Bool → encodeElim2 T η → zMod η) (s:Bool) (i:encodeElim2 T η):zMod T := G.numSpan m s i+G.mvPPoly2 s (G.elimBind s (m s) i)
/-- 由G.numSpan构造evalEqUniv -/
def evalEqUniv (c:encodeElim2 T η → Bool ⊕ smEnd → F) (m:Bool → encodeElim2 T η → zMod η) (s:Bool) (i:encodeElim2 T η):encodeElim T η :=
  (G.numSpan m s i, inlSubDep c i, G.elimBind s (m s) i)
/-- 由valStrictBd构造valBd20 -/
def valBd20 (c:encodeElim2 T η → Bool ⊕ smEnd → F) (m:Bool → encodeElim2 T η → zMod η) (s:Bool):encodeElim T η → Option (Bool × Fin η) → F :=
  valStrictBd (AppD c) (G.evalEqUniv c m s) fun i =>
    elim40 (condExacts (cond s (G.elimBind false (m false) i) i.2) (lead c (G.elimBind true (m true)) i))
/-- 通过u构造charTwo -/
def charTwo {V:Type} (s:Bool) (u:encodeElim T η → V) (g:zMod T) (n:F × zMod η):V := u (g+G.mvPPoly2 s n.2, n)
variable {G} {c:encodeElim2 T η → Bool ⊕ smEnd → F} {m:Bool → encodeElim2 T η → zMod η}
/-- 推出G.zRange s g (G.φ t)=g t -/
lemma injUnfoldEq {s:Bool} {t:Fin T} (h:G.H t = s) (g:zMod T):G.zRange s g (G.φ t) = g t :=
  diteEqLeftEqRightEq (ac := (G.H · = s)) (fun a b ha hb => G.inj a b (ha.trans hb.symm)) h
/-- 逐点得G.zRange s g=G.zRange s g' -/
lemma unfoldExactsEq3 {s:Bool} {g g':zMod T} (h: ∀ t, G.H t = s → g t = g' t):G.zRange s g = G.zRange s g' := by
  funext r
  unfold zRange valStrictBd
  split_ifs with e
  exacts [h _ e.choose_spec.1, rfl]
/-- 分类求G.mid的值 -/
lemma mid7 (m:encodeElim2 T η → zMod η) (i:encodeElim2 T η) (t:Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, mvPPoly2, elimBind, Pi.add_apply]
  split_ifs with h
  · rw [injUnfoldEq h, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · exact add_zero _
/-- 分情形求G.instMidFldDist的值 -/
lemma condTrueApplyEq (i:encodeElim2 T η) (t:Fin T):G.instMidFldDist m true i t = m (G.H t) i (G.φ t) := by
  simp only [instMidFldDist, numSpan, Bool.cond_true, Pi.add_apply, mid7, mvPPoly2, elimBind]
  cases h:G.H t
  · simp
  · simp [injUnfoldEq h, add_comm, ← add_assoc, CharTwo.add_self_eq_zero]
/-- 改写求G.charTwo的值 -/
lemma elimBindE {V:Type} (s:Bool) (u:encodeElim T η → V) (i:encodeElim2 T η) :
    G.charTwo s u (G.instMidFldDist m s i) (inlSubDep c i, G.elimBind s (m s) i) = u (G.evalEqUniv c m s i) := by
  rw [charTwo, instMidFldDist, addEqA3, evalEqUniv]
/-- 用instMidFldDist刻画evalEqUniv -/
lemma addIffBind (s:Bool) (i:encodeElim2 T η) (g:zMod T) (n:F × zMod η):G.evalEqUniv c m s i = (g+G.mvPPoly2 s n.2, n) ↔
    G.instMidFldDist m s i = g ∧ (inlSubDep c i, G.elimBind s (m s) i) = n := by
  rw [evalEqUniv, Prod.mk.injEq]
  refine and_congr_left ?_
  rintro rfl
  exact ⟨fun e => by rw [instMidFldDist, e, addEqA3], by rintro rfl; rw [instMidFldDist, addEqA3]⟩
/-- 用h推出NameKind -/
lemma midBind {m:encodeElim2 T η → zMod η} (h:NameKind c Prod.fst m):NameKind c (G.mid m) (G.elimBind false m) := by
  intro i j a b e r d
  rw [mid, mid, d, add_left_inj] at e
  rw [elimBind, elimBind, e, add_left_inj] at d
  exact h i j a b e r d
/-- 要求SrLam含fderivInl及names -/
structure SrLam (G:MatZeroLocus T η) (c:encodeElim2 T η → Bool ⊕ smEnd → F) (m:Bool → encodeElim2 T η → zMod η):Prop where
  fderivInl: ∀ s i, AppD c i → m s (subDep c i) = m s i
  names: ∀ s, NameKind c (G.numSpan m s) (m s)
/-- 分情形得i=j -/
lemma SrLam.rowInj (h:G.SrLam c m) (s:Bool) (i j:encodeElim2 T η) (a:AppD c i) (b:AppD c j)
    (e:G.evalEqUniv c m s i = G.evalEqUniv c m s j):i = j := by
  simp only [evalEqUniv, Prod.mk.injEq] at e
  refine h.names s i j a b e.1 e.2.1 ?_
  have:G.zRange s i.1 = G.zRange s j.1 := unfoldExactsEq3 fun t ht => by
    have := congrFun e.1 t
    cases s
    · exact this
    · simpa [numSpan, mid7, ht] using this
  simpa only [elimBind, this, add_left_inj] using e.2.2
/-- 用valStrictBd刻画G.valBd20 -/
lemma elim19 {V:Type} [Zero V] (h:rangeRenaming c) (ok:G.SrLam c m) (v:encodeElim2 T η → V) (u:Bool → encodeElim T η → V) :
    ((∀ s p, G.valBd20 c m s p none ≠ 1 → u s p = 0) ∧
      (∀ g, InlInl (fun n => Sum.elim (fun n:F × zMod η => if n.1 = 0 then c (g, n.2) (.inl true) else 0)
          (fun n => G.valBd20 c m false (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim encodeBd2 fun n => encodeBd2 (0, fun t => G.valBd20 c m false (g, n) (some (false, t))))
        (Sum.elim (fun n => v (g, n.2)) fun n => u false (g, n))) ∧
      (∀ g, InlInl (fun n => Sum.elim (fun n => G.charTwo false (G.valBd20 c m false) g n none)
          (fun n => G.valBd20 c m true (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim encodeBd2 fun n => encodeBd2 (n.1, fun t => G.valBd20 c m true (g, n) (some (false, t))))
        (Sum.elim (G.charTwo false (u false) g) fun n => u true (g, n))) ∧
      ∀ g, InlInl (fun n:(F × zMod η) ⊕ F × zMod η =>
          Sum.elim (fun _ => 0) (fun n => G.charTwo true (G.valBd20 c m true) g n none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst)
        (Sum.elim encodeBd2 fun n => encodeBd2 (0, fun t => G.charTwo true (G.valBd20 c m true) g n (some (true, t))))
        (Sum.elim (fun _ => 0) (G.charTwo true (u true) g))) ↔
    (∀ s, u s = valStrictBd (AppD c) (G.evalEqUniv c m s) v) ∧ ∀ i, AppD c i → v i = v (subDep c i) := by
  have fl: ∀ s p, G.valBd20 c m s p none = 1 ↔ ∃ i, AppD c i ∧ G.evalEqUniv c m s i = p :=
    fun s => iffUnfold (r := none) fun _ => rfl
  have fr: ∀ s g n, G.charTwo s (G.valBd20 c m s) g n none = 1 ↔
      ∃ i, AppD c i ∧ G.instMidFldDist m s i = g ∧ (inlSubDep c i, G.elimBind s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [addIffBind])
  have fs: ∀ s g n, G.valBd20 c m s (g, n) none = 1 ↔ ∃ i, AppD c i ∧ G.numSpan m s i = g ∧ (inlSubDep c i, G.elimBind s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [evalEqUniv, Prod.mk.injEq])
  have polyA: ∀ s i, AppD c i → G.valBd20 c m s (G.evalEqUniv c m s i) = _ := fun s i a => diteEqLeftEqRightEq (ok.rowInj s) a
  have nm: ∀ s i j, AppD c i → AppD c j → G.instMidFldDist m s i = G.instMidFldDist m s j →
      (inlSubDep c i, G.elimBind s (m s) i) = (inlSubDep c j, G.elimBind s (m s) j) → i = j := fun s i j a b e e' =>
    ok.rowInj s i j a b (((addIffBind s i _ _).2 ⟨e, e'⟩).trans ((addIffBind s j _ _).2 ⟨rfl, rfl⟩).symm)
  rw [subDepE h (G.instMidFldDist m true) (G.elimBind true (m true)) (fun i => encodeBd2 (0, G.elimBind true (m true) i)) (fr true),
    cardFacE (ac := AppD c) (G.instMidFldDist m false) (fun i => (inlSubDep c i, G.elimBind false (m false) i))
      (fun i => (inlSubDep c i, G.elimBind true (m true) i)) (fr false) (fs true),
    cardFacE (ac := AppD c) Prod.fst (fun i => (0, i.2)) (fun i => (inlSubDep c i, G.elimBind false (m false) i)) ?_ (fs false)]
  · simp only [ne_eq, fl, elimBindE, valEqZero74 (ok.rowInj _), forall_and]
    constructor
    · rintro ⟨z, e1, e2, e3A⟩
      have k: ∀ i, AppD c i → u true (G.evalEqUniv c m true i) = v i := fun i a => ((e1 i a).trans (e2 i a)).symm
      refine ⟨⟨?_, z⟩, fun i a => (k i a).symm.trans ((e3A i a).trans (k _ (subDep4 h a)))⟩
      rintro (_ | _) i a
      exacts [(e1 i a).symm, k i a]
    · rintro ⟨⟨k, z⟩, e⟩
      exact ⟨z, fun i a => (k false i a).symm, fun i a => (k false i a).trans (k true i a).symm,
        fun i a => (k true i a).trans ((e i a).trans (k true _ (subDep4 h a)).symm)⟩
  · exact fun i a => congrArg (fun w => encodeBd2 (0, w)) (funext fun t => congrFun (polyA false i a) (some (false, t)))
  · exact fun i j _ _ e e' => Prod.ext e (Prod.mk.inj (injBd e')).2
  · rintro g ⟨ρ, n⟩
    refine ⟨fun a => ?_, by rintro ⟨i, a, rfl, ⟨⟩⟩; simpa using a⟩
    by_cases r:ρ = 0
    · exact ⟨(g, n), by simpa [r] using a, rfl, by rw [r]⟩
    · simp [r] at a
  · exact fun i a => congrArg (fun w => encodeBd2 (inlSubDep c i, w)) (funext fun t => congrFun (polyA true i a) (some (false, t)))
  · exact fun i j a b e e' => nm false i j a b e (injBd e')
  · exact fun i a => funext fun t => by rw [condTrueApplyEq, condTrueApplyEq, ok.fderivInl _ i a]
  · intro i a
    rw [elimBindE, polyA true i a]
    simp only [lead, ite_eq_left a]
    rfl
  · exact fun i j a b e r d => nm true i j a b e (Prod.ext r (Prod.mk.inj (injBd d)).2)
end MatZeroLocus
end
end APF.DCB.MinInfDist
end

/- P.M60074 -/
section
namespace APF.DCB.PlaceA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType60实例 -/
local instance gi681x15x0:projectionType60 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {J:Type} [Fintype J] {b:ℕ}
/-- 定义SA6 -/
def SA6 (c:ℕ):Prop := ∀ (J sa15 Kv:Type) [Fintype J] [Fintype sa15] [Fintype Kv] (q:ℕ), 0 < q →
  ∃ μ:(Bool × J × Option sa15 → F) → J → Option J,
    (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
    (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
      ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
    (∀ k (γ:sa15 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
      q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
    sm14 (c*q^2*card J*(card sa15+card Kv+1)) fun x:Bool × J × Option sa15 ⊕ J ⊕ Bool × J × Kv → F =>
      adjTop ((∀ a, x (.inr (.inl a)) = adjTop (μ (fun p => x (.inl p)) a ≠ none)) ∧
        ∀ s v, x (.inr (.inr (true, s, v))) = exMatFull (fun _ => 1) (μ fun p => x (.inl p))
          (fun a => x (.inr (.inr (false, a, v)))) (some s))
/-- 取arActA为t.elim 1 γ -/
def arActA (γ:Fin b → F) (t:Option (Fin b)):F := t.elim 1 γ
/-- 用r刻画r=arActA γ -/
lemma arActIff5 {r:Option (Fin b) → F} {γ:Fin b → F}:r = arActA γ ↔ r none = 1 ∧ ∀ t, r (some t) = γ t := by
  simp [funext_iff, Option.forall, arActA]
/-- 用基数定义distBd5 -/
def distBd5 (p:J → Prop):ℕ := #{a | p a}
/-- 把基数化为distBd5 p -/
lemma distBd9 (p:J → Prop) [DecidablePred p]: #{a | p a} = distBd5 p := by unfold distBd5; congr
/-- 验证和满足distBd5 -/
lemma distBdE28 {R:Type} (c k:J → R) (μ:J → Option J) (hμ: ∀ a s, μ a = some s → c a = k s) (r:R) :
    distBd5 (fun a => c a = r ∧ μ a = none)+distBd5 (k · = r) ≤ distBd5 (c · = r)+distBd5 fun s => k s = r ∧ ∀ a, μ a ≠ some s := by
  have h1 := card_filter_add_card_filter_not (s := ({a | c a = r}:Finset J)) fun a => μ a = none
  have h2 := card_filter_add_card_filter_not (s := ({s | k s = r}:Finset J)) fun s => ∀ a, μ a ≠ some s
  have h3: #{s | k s = r ∧ ¬ ∀ a, μ a ≠ some s} ≤ #{a | c a = r ∧ ¬ μ a = none} := by
    refine card_le_card_of_surjOn (fun a => (μ a).getD a) fun s hs => ?_
    obtain ⟨e, n⟩ := (mem_filter.1 hs).2
    obtain ⟨a, ha⟩ := not_forall.1 n
    have ha := not_not.1 ha
    exact ⟨a, by simp [hμ a s ha, e, ha], by simp [ha]⟩
  simp only [filter_filter, distBd9] at h1 h2 h3
  omega
/-- 化简得q*distBd5 S≤B*m -/
lemma distBdLeMul {B q m:ℕ} (S:J → Prop) (key:J → Fin b → F) (h1: ∀ a, S a → fldNorm (key a) < B)
    (h2: ∀ γ, fldNorm γ < B → q*distBd5 (fun a => S a ∧ key a = γ) ≤ m):q*distBd5 S ≤ B*m := by
  rw [distBd5, card_eq_sum_card_fiberwise (f := key) (t := {γ | fldNorm γ < B}) fun a ha => by
    simpa using h1 a (by simpa using ha), mul_sum]
  simp only [filter_filter, distBd9]
  refine (sum_le_card_nsmul _ _ m fun γ hγ => h2 γ (mem_filter.1 hγ).2).trans (Nat.mul_le_mul_right _ ?_)
  exact (card_le_card_of_injOn fldNorm (fun γ hγ => by simpa using hγ) injA.injOn).trans (card_range B).le
/-- 选取a控制N -/
lemma expGt3 {N B q:ℕ} (hq:0 < q) (hB:0 < B) (hN:q ≤ N): ∃ a ≤ N, N ≤ 2^(Nat.log 2 q+1)*a ∧
    q*a ≤ 3*(B*N) ∧ ∀ n ≤ N, q*n ≤ B*(2*N) → n ≤ a := by
  have h1 := Nat.lt_pow_succ_log_self one_lt_two q
  have h2 := Nat.div_mul_le_self (B*(2*N)) q
  have h3 := Nat.lt_mul_div_succ (B*(2*N)) hq
  have h4 := Nat.le_mul_of_pos_left N hB
  refine ⟨min N (B*(2*N)/q+1), min_le_left .., ?_, ?_, fun n h h' => le_min h ?_⟩
  · rcases min_choice N (B*(2*N)/q+1) with e | e <;> rw [e]
    · exact Nat.le_mul_of_pos_left _ (by positivity)
    · exact le_trans (by nlinarith) (h3.le.trans (Nat.mul_le_mul_right _ h1.le))
  · nlinarith [Nat.mul_le_mul_left q (min_le_right N (B*(2*N)/q+1))]
  · exact ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])).trans (Nat.le_succ _)
/-- 要求MatAlg含inj及total -/
structure MatAlg {J':Type} (k c:J → Option (Fin b) → F) (φ:J → Option (J ⊕ J')):Prop where
  inj:Place4 φ
  total: ∀ a, c a none = 1 → φ a ≠ none
  key: ∀ a s, φ a = some (.inl s) → c a = k s ∧ c a none = 1
/-- 用和控制积 -/
def DistAct (B q:ℕ) (k c:J → Option (Fin b) → F):Prop := (∀ a, c a none = 1 → fldNorm (fun t => c a (some t)) < B) ∧
  ∀ γ, fldNorm γ < B → q*distBd5 (c · = arActA γ) ≤ q*distBd5 (k · = arActA γ)+card J
/-- 验证二进循环的sm14 -/
def SmVal2 {J':Type} (Kv:Type) (s:ℕ) (ValH:(J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
    (φ:(J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')):Prop :=
  sm14 s fun x:(J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F =>
    adjTop (ValH (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) ∧ ∀ p r, x (.inl (.inr p, r)) =
      valStrictBd (φ (fun a t => x (.inr (a, t))) fun a t => x (.inl (.inl a, .inl t))) (fun a => x (.inl (.inl a, r))) p)
/-- 用elim定义equivEqCard -/
def equivEqCard {J':Type} (μ:J → Option J) (l:J → F) (ν:J → J') (a:J):Option (J ⊕ J') :=
  (μ a).elim (if l a = 1 then some (.inr (ν a)) else none) fun s => some (.inl s)
section
variable {J':Type} {μ:J → Option J} {l:J → F} {ν:J → J'} {a:J}
omit [Fintype J] in
/-- 用μ a=some s刻画equivEqCard -/
lemma inlIff8 {s:J}:equivEqCard μ l ν a = some (.inl s) ↔ μ a = some s := by
  unfold equivEqCard
  cases μ a <;> simp
omit [Fintype J] in
/-- 用l a=1∧ν a=j刻画equivEqCard -/
lemma inrIff13 (h:l a = 1 → μ a = none) {j:J'}:equivEqCard μ l ν a = some (.inr j) ↔ l a = 1 ∧ ν a = j := by
  unfold equivEqCard
  cases e:μ a <;> simp_all
/-- 核对valStrictBd的等式 -/
lemma inl99 (v:J → F) (s:J):valStrictBd (equivEqCard μ l ν) v (.inl s) = valStrictBd μ v s := sumEq2 fun _ => inlIff8
/-- 将valStrictBd展开为求和 -/
lemma inrEqSum (h: ∀ a, l a = 1 → μ a = none) (v:J → F) (j:J') :
    valStrictBd (equivEqCard μ l ν) v (.inr j) = ∑ a, adjTop (l a = 1 ∧ ν a = j)*v a := by
  simp only [sum32, inrIff13 (h _)]
end
/-- 选取c控制乘q的积 -/
theorem dAt {c₁:ℕ} (hM:SA6 c₁): ∃ c, ∀ (J Kv:Type) [Fintype J] [Fintype Kv] (b B q T w:ℕ), 0 < q →
    0 < B → q ≤ card J → card J ≤ 2^T → card Kv+b+T+1 ≤ w →
    ∃ (J':Type) (_:Fintype J') (ValH:(J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop)
      (φ:(J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')),
      q*card J' ≤ c*(Nat.log 2 q+1)*B*card J ∧ card J' ≤ c*q*card J ∧
      (∀ k c, DistAct B q k c → ValH k c) ∧ (∀ k c, ValH k c → MatAlg k c (φ k c)) ∧
      SmVal2 Kv (c*q^2*card J*w) ValH φ := by
  obtain ⟨c₂, hC⟩ := intSubr
  refine ⟨2*c₁+20*c₂+4, fun J Kv _ _ b B q T w hq hB real60 hJA hw => ?_⟩
  obtain ⟨μ, μ1, μ2, hAbsLe4, hCond_2⟩ := hM J (Fin b) (Option (Fin b) ⊕ Kv) q hq
  obtain ⟨a, a1, a2, a3, a4A⟩ := expGt3 hq hB real60
  obtain ⟨J', _, ν, hNe2, hLeLeft, hPow77⟩ := hC J (Option (Fin b) ⊕ Kv) _ a T a2 (a1.trans hJA)
  have hl:Nat.log 2 q < q := Nat.log_lt_self 2 hq.ne'
  let μ' := fun (k c:J → Option (Fin b) → F) => μ fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)
  let l := fun (k c:J → Option (Fin b) → F) (a:J) => (adjTop (c a none = 1 ∧ μ' k c a = none):F)
  have hkeyAux: ∀ k c a s, μ' k c a = some s → c a = k s ∧ c a none = 1 := fun k c a s e =>
    have := μ2 _ _ _ e
    ⟨funext fun t => t.rec (this.1.trans this.2.1.symm) this.2.2, this.1⟩
  have hl1Aux: ∀ k c a, l k c a = 1 → μ' k c a = none := fun k c a e => (pIff.1 e).2
  refine ⟨J', inferInstance, fun k c => wt (l k c) ≤ a, fun k c => equivEqCard (μ' k c) (l k c) (ν (l k c)), ?_, ?_,
    fun k c ⟨h1, h2⟩ => ?_, fun k c h => ⟨?_, fun a e => ?_, fun a s e => hkeyAux _ _ _ _ (inlIff8.1 e)⟩, ?_⟩
  · calc q*card J' ≤ q*(c₂*(Nat.log 2 q+1+1)*a) := by gcongr
      _ = c₂*(Nat.log 2 q+1+1)*(q*a) := by ring
      _ ≤ c₂*(2*(Nat.log 2 q+1))*(3*(B*card J)) := by gcongr; omega
      _ = 6*c₂*(Nat.log 2 q+1)*B*card J := by ring
      _ ≤ _ := by gcongr; omega
  · calc card J' ≤ c₂*(2*q)*card J := hNe2.trans (by gcongr; omega)
      _ = 2*c₂*q*card J := by ring
      _ ≤ _ := by gcongr; omega
  · refine a4A _ (card_le_univ _) ?_
    rw [wt, distBd9]
    refine distBdLeMul _ (fun a t => c a (some t)) (fun a e => h1 a (pIff.1 e).1) fun γ hγ => ?_
    have e1 := Nat.mul_le_mul_left q (distBdE28 c k (μ' k c) (fun a s e => (hkeyAux _ _ _ _ e).1) (arActA γ))
    have e2 := h2 γ hγ
    have e3A := hAbsLe4 (fun p => cond p.1 (k p.2.1 p.2.2) (c p.2.1 p.2.2)) γ
    simp only [distBd9, Bool.cond_true, Bool.cond_false, ← and_assoc, ← arActIff5] at e3A
    have e4:(fun a => l k c a = 1 ∧ (fun t => c a (some t)) = γ) = fun a => c a = arActA γ ∧ μ' k c a = none := by
      ext a; simp only [l, pIff, arActIff5, funext_iff (g := γ)]; tauto
    rw [e4]
    simp only [μ', mul_add] at e1 ⊢
    omega
  · rintro a a' (s | j) e e'
    · exact μ1 _ _ _ _ (inlIff8.1 e) (inlIff8.1 e')
    · obtain ⟨e1, e2⟩ := (inrIff13 (hl1Aux k c a)).1 e
      obtain ⟨e3A, e4⟩ := (inrIff13 (hl1Aux k c a')).1 e'
      exact hLeLeft _ h e1 e3A (e2.trans e4.symm)
  · unfold equivEqCard
    cases e':μ' k c a <;> simp [l, e, e']
  have n1 := hCond_2.comp (g := fun (y:((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun p => .inl (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) (Sum.elim (fun a => .inr (false, a))
      fun p => .inl (.inl (cond p.1 (.inr (.inl p.2.1)) (.inl p.2.1), p.2.2))))) fun _ => CompH.exHt _
  have n2A := hPow77.comp (g := fun (y:((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J → F) i =>
    y (i.elim (fun a => .inr (true, a)) fun p => .inl (.inl (p.1.map id .inr, p.2)))) fun _ => CompH.exHt _
  have toNNRealSubm := smGt (ι := ((J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b)) ⊕ Bool × J) fun a:J =>
    smGt2 (CompH.exHt (.inr (true, a))) (CompH.exHt (.inl (.inl (.inl a, .inl none)))) (CompH.exHt (.inr (false, a)))
      fun u v m => u = adjTop (v = 1 ∧ m ≠ 1)
  refine sm27 (smGt6 (smGt3 n1 (smGt3 toNNRealSubm n2A)) (fun x i => cond i.1
    (l (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2)
    (adjTop (μ' (fun a t => x (.inr (a, t))) (fun a t => x (.inl (.inl a, .inl t))) i.2 ≠ none))) fun x u => ?_) ?_
  · have e:(fun p:Bool × J × Option (Fin b) => x (cond p.1 (.inr p.2) (.inl (.inl p.2.1, .inl p.2.2)))) =
        fun p => cond p.1 (x (.inr (p.2.1, p.2.2))) (x (.inl (.inl p.2.1, .inl p.2.2))) :=
      funext fun ⟨s, _⟩ => by cases s <;> rfl
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Sum.map_inl, Sum.map_inr, id, e,
      Sum.forall (α := J) (β := J'), inl99, inrEqSum (hl1Aux _ _)]
    set k := fun a t => x (.inr (a, t))
    set c := fun a t => x (.inl (.inl a, .inl t))
    change ((∀ a, u (false, a) = adjTop (μ' k c a ≠ none)) ∧ ∀ s v, _ = valStrictBd (μ' k c) _ s) ∧
      (∀ a, u (true, a) = adjTop (c a none = 1 ∧ _)) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨e1, e2⟩, e3A, e4⟩
      have e5:(fun a => u (true, a)) = l k c := funext fun a => by
        rw [e3A, e1]; simp only [l, ne_eq, pIff, not_not]
      simp only [congrFun e5] at e4
      exact ⟨funext fun ⟨s, a⟩ => s.rec (e1 a) (congrFun e5 a), e4.1, e2, e4.2⟩
    · rintro ⟨rfl, e1, e2, e3A⟩
      exact ⟨⟨fun _ => rfl, e2⟩, fun a => by simp only [l, Bool.cond_true, Bool.cond_false, ne_eq, pIff, not_not],
        e1, e3A⟩
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    have h1:2^(Nat.log 2 q+1) ≤ 2*q := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hq.ne')
    have h2:Nat.log 2 q ≤ T := (Nat.log_mono_right (real60.trans hJA)).trans_eq (Nat.log_pow one_lt_two T)
    have h3:card J*1 ≤ card J*(q^2*w) := Nat.mul_le_mul_left _ (Nat.mul_pos (by positivity) (by omega))
    have h4:c₁*q^2*card J*(b+(b+1+card Kv)+1) ≤ c₁*q^2*card J*(2*w) := by gcongr; omega
    have h5:c₂*(Nat.log 2 q+1+1)*(2^(Nat.log 2 q+1)*a)*(b+1+card Kv+T+(Nat.log 2 q+1)+1) ≤
        c₂*(2*q)*(2*q*card J)*(3*w) := by gcongr <;> omega
    nlinarith [Nat.zero_le (c₂*q^2*card J*w)]
end
end APF.DCB.PlaceA
end

/- P.M93018 -/
section
namespace APF.DCB.PlaceA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType60实例 -/
local instance gi697x16x0:projectionType60 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {J:Type} [Fintype J] {n:ℕ}
/-- 要求k s'=k s -/
def SCond {R:Type} (e:J ≃ Fin n) (k:J → R):Prop :=
  ∀ s s' s'', e s ≤ e s' → e s' ≤ e s'' → k s = k s'' → k s' = k s
omit [Fintype J] in
/-- 选取函数σ满足SCond -/
lemma exSSm {C:Type} [Fintype C] [Nonempty C] (e:J ≃ Fin (n+1)) {T:ℕ} (hn:n+1 ≤ 2^T)
    (hC:card C ≤ T+1): ∃ σ:(J → C → F) → J ≃ J, (∀ c:J → C → F, SCond e fun s => c (σ c s)) ∧
      sm14 (10^5*(n+1)*(T+1)^3) fun x:Bool × J × C → F =>
        adjTop (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t)) := by
  let grpOverEqSpan := (Fintype.equivFin C).symm
  let f := fun (c:J → C → F) (p:Fin (n+1)) => fldNorm fun i => c (e.symm p) (grpOverEqSpan i)
  obtain ⟨L, r, h1, h2, h3⟩ := exSm2 (n := n) grpOverEqSpan hn
  refine ⟨fun c => e.trans ((Tuple.sort (f c)).trans e.symm), fun c s s' s'' l l' k => ?_, ?_⟩
  · have m := Tuple.monotone_sort (f c)
    have k':f c (Tuple.sort (f c) (e s)) = f c (Tuple.sort (f c) (e s'')) :=
      congrArg (fun r:C → F => fldNorm fun i => r (grpOverEqSpan i)) k
    have := injA (le_antisymm ((m l').trans k'.ge) (m l))
    exact funext (grpOverEqSpan.surjective.forall.2 (congrFun this))
  have h4 := sm126 (J := Bool × Fin (n+1)) (smEnd := Fin T) (Kv := C) (N := 2*(n+1)) (k := T+1) (b := 8*(T+1))
    (by simp) (by rw [pow_succ]; omega) (by simp; omega)
  have h5:sm14 _ (sm134 (n := n+1) grpOverEqSpan) := sm40 (smCard (h2.mul (h4.comp h1))) h3
  refine (smGt5 h5 fun y => (y.1, e.symm y.2.1, y.2.2)).mono ?_ fun x => propextExactsEq ?_
  · have a1:(T+1+1)^2 ≤ (2*(T+1))^2 := by gcongr; omega
    have a2:T+1 ≤ (T+1)^3 := Nat.le_self_pow (by simp) _
    have a3:n*(5*(card C+T)+3) ≤ (n+1)*(13*(T+1)^3) := by gcongr <;> omega
    have a4A:(n+1)*T ≤ (n+1)*(T+1)^3 := by gcongr; omega
    have ackBd2 := Nat.mul_le_mul_left (2*(n+1)*(8*(T+1))) a1
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((n+1)*(T+1)^3)]
  · simp only [e.symm.surjective.forall, Equiv.trans_apply, Equiv.apply_symm_apply, f]
variable {J' Kv:Type} {b s s':ℕ} {ValH:(J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ:(J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
/-- 推出SmValH Kv s (ValH k) (φ k) -/
lemma SmVal2.isLocRingId [Nonempty J] (h:SmVal2 Kv s ValH φ) (k:J → Option (Fin b) → F) :
    SmValH Kv s (ValH k) (φ k) :=
  sm14.comp h (g := fun x => Sum.elim x fun p => k p.1 p.2) (by rintro (_ | _); exacts [CompH.exHt _, CompH.const _])
/-- 构造SmValH所需见证 -/
lemma SmVal2.sorted (h:SmVal2 Kv s ValH φ) {σ:(J → Option (Fin b) → F) → J ≃ J}
    (h':sm14 s' fun x:Bool × J × Option (Fin b) → F =>
      adjTop (∀ s t, x (true, s, t) = x (false, σ (fun a t => x (false, a, t)) s, t))) :
    SmValH Kv (card J*(b+1)+(s'+s)) (fun c => ValH (fun s => c (σ c s)) c) fun c => φ (fun s => c (σ c s)) c := by
  have n1 := h'.comp (g := fun (y:(J ⊕ J ⊕ J') × (Option (Fin b) ⊕ Kv) ⊕ J × Option (Fin b) → F) i =>
    y (cond i.1 (.inr i.2) (.inl (.inl i.2.1, .inl i.2.2)))) fun _ => CompH.exHt _
  refine sm27 (smGt6 (smGt3 n1 h) (fun x i => x (.inl (σ (fun a t => x (.inl a, .inl t)) i.1), .inl i.2))
    fun x u => ?_) (by simp)
  simp only [Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun H => funext fun i => H i.1 i.2, fun H _ _ => congrFun H _⟩).trans (and_congr_right ?_)
  rintro rfl
  rfl
end
end APF.DCB.PlaceA
end

/- P.M57633 -/
section
namespace APF.DCB.PlaceA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType60实例 -/
local instance gi696x15x0:projectionType60 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {J J':Type} [Fintype J] {n b T:ℕ}
omit [Fintype J] in
/-- 逐点得rangeEqD Ψ c p=c o -/
lemma placeEq2 {O G P C:Type} [Fintype O] {Ψ:O → Option (G × (J ⊕ P))} (h:Place4 Ψ) (c:O → C → F) {o:O}
    {p:G × J} (e:mvPEqT Ψ o = some p):rangeEqD Ψ c p = c o := funext fun _ => sumEqZeroMulEq h.mvPEqT e
omit [Fintype J] in
/-- 选取o使mvPEqT Ψ o=some p -/
lemma exPlace {O G P C:Type} [Fintype O] {Ψ:O → Option (G × (J ⊕ P))} {c:O → C → F} {p:G × J} {t:C}
    (e:rangeEqD Ψ c p t = 1): ∃ o, mvPEqT Ψ o = some p := exZeroNeOne e
/-- 用和控制乘m的积 -/
lemma SCond.injectiveGt {R:Type} {e:J ≃ Fin n} {k:J → R} (h:SCond e k) (r:R) (m j:ℕ) :
    m*distBd5 (fun s => k s = r ∧ (e s:ℕ) % m = j) ≤ distBd5 (k · = r)+m := by
  have hi:Function.Injective fun s => (e s:ℕ) := Fin.val_injective.comp e.injective
  have := Comp.injectiveGt (q := m) (j := j) (({s | k s = r}:Finset J).image fun s => (e s:ℕ)) (by
    simp only [mem_image, mem_filter, mem_univ, true_and]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s'', hs'', rfl⟩ i l l'
    have hi:i < n := l'.trans_lt (e s'').2
    exact ⟨e.symm ⟨i, hi⟩, (h s _ s'' (by simpa [Fin.le_def] using l) (by simpa [Fin.le_def] using l')
      (hs.trans hs''.symm)).trans hs, by simp⟩)
  rwa [filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter, distBd9, distBd9,
    mul_comm] at this
/-- 按左右分支定义shift -/
def shift (e:J ≃ Fin n) (m:ℕ) (ι:ℕ → zMod T):J ⊕ J' → zMod T := Sum.elim (fun s => ι (e s % m)) 0
/-- 用和式控制乘m的积 -/
lemma distLeRange (e:J ≃ Fin n) {m:ℕ} (hm:0 < m) (ι:ℕ → zMod T) (c:zMod T × J → Option (Fin b) → F)
    (k:zMod T → J → Option (Fin b) → F) (φ:zMod T → J → Option (J ⊕ J'))
    (hφ: ∀ g, MatAlg (k g) (fun a => c (g, a)) (φ g)) (hk: ∀ g, SCond e (k g)) (γ:Fin b → F) (g:zMod T) :
    m*distBd5 (fun s => rangeEqD (addGtCard (shift e m ι) φ) c (g, s) = arActA γ) ≤
      ∑ j ∈ range m, distBd5 (k (g-ι j) · = arActA γ)+m*m := by
  have h1:distBd5 (fun s => rangeEqD (addGtCard (shift e m ι) φ) c (g, s) = arActA γ) ≤
      ∑ j ∈ range m, distBd5 fun s => k (g-ι j) s = arActA γ ∧ (e s:ℕ) % m = j := by
    simp only [← distBd9]
    refine (card_le_card fun s hs => ?_).trans card_biUnion_le
    have hs := (mem_filter.1 hs).2
    obtain ⟨o, ho⟩ := exPlace (arActIff5.1 hs).1
    rw [placeEq2 (Place4.addGtCard fun g => (hφ g).inj) c ho] at hs
    obtain ⟨e1, e2⟩ := latEqPair.1 (inlIff_2.1 ho)
    refine mem_biUnion.2 ⟨e s % m, mem_range.2 (Nat.mod_lt _ hm), mem_filter.2 ⟨mem_univ _, ?_, rfl⟩⟩
    rw [show g-ι (e s % m) = o.1 from (eq_sub_of_add_eq e2).symm, ← ((hφ o.1).key _ _ e1).1, hs]
  refine (Nat.mul_le_mul_left m h1).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun j _ => (hk (g-ι j)).injectiveGt (arActA γ) m j).trans (by simp [sum_add_distrib])
/-- 用外延性得a₂ g≤p+m₁+m₂ -/
lemma addBd162 {G:Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p:ℕ} (h₁:0 < m₁) (h₂:0 < m₂) (ι₁ ι₂:ℕ → G)
    (hι: ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i+ι₂ j = ι₁ i'+ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂:G → ℕ) (e₀: ∑ g, a₀ g ≤ p*(m₁*m₂))
    (e₁: ∀ g, m₁*a₁ g ≤ ∑ i ∈ range m₁, a₀ (g-ι₁ i)+m₁*m₁)
    (e₂: ∀ g, m₂*a₂ g ≤ ∑ j ∈ range m₂, a₁ (g-ι₂ j)+m₂*m₂) (g:G):a₂ g ≤ p+m₁+m₂ := by
  have h3: ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g-ι₂ j-ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (g := fun x:ℕ × ℕ => g-ι₂ x.1-ι₁ x.2) fun x hx y hy e => ?_]
    · exact sum_le_sum_of_subset (subset_univ _)
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [sub_sub, sub_right_inj, add_comm (ι₂ _)] at e
    exact Prod.ext (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).2 (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).1
  have h4 := sum_le_sum fun j (_:j ∈ range m₂) => e₁ (g-ι₂ j)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum] at h4
  refine Nat.le_of_mul_le_mul_left (c := m₁*m₂) ?_ (Nat.mul_pos h₁ h₂)
  nlinarith [Nat.mul_le_mul_left m₁ (e₂ g)]
/-- 由同余性证使i与i'相等 -/
lemma iId2 {T₁ T₂:ℕ} (h:T₁+T₂ = T): ∃ ι₁ ι₂:ℕ → zMod T, ∀ i < 2^T₁, ∀ j < 2^T₂, ∀ i' < 2^T₁,
    ∀ j' < 2^T₂, ι₁ i+ι₂ j = ι₁ i'+ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i => Fin.append (valLeOne T₁ i) 0, fun j => Fin.append 0 (valLeOne T₂ j), fun i hi j hj i' hi' j' hj' e => ⟨?_, ?_⟩⟩
  · rw [← kId hi, ← kId hi']
    exact congrArg fldNorm (funext fun t => by simpa using congrFun e (t.castAdd T₂))
  · rw [← kId hj, ← kId hj']
    exact congrArg fldNorm (funext fun t => by simpa using congrFun e (t.natAdd T₁))
end
end APF.DCB.PlaceA
end

/- P.M26311 -/
section
namespace APF.DCB.PlaceA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType60实例 -/
local instance gi695x15x0:projectionType60 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {J J' O:Type} [Fintype J] {n b B q T:ℕ}
/-- 用B控制fldNorm -/
def SmH (B:ℕ) (c:O → Option (Fin b) → F):Prop := ∀ o, c o none = 1 → fldNorm (fun t => c o (some t)) < B
omit [Fintype J] in
/-- 改写得SmH B (rangeEqD Ψ c) -/
lemma SmH.rangeEqD {G P:Type} [Fintype O] {c:O → Option (Fin b) → F} (h:SmH B c) {Ψ:O → Option (G × (J ⊕ P))}
    (hΨ:Place4 Ψ):SmH B (rangeEqD Ψ c) := fun p e => by
  obtain ⟨o, ho⟩ := exPlace e
  rw [placeEq2 hΨ c ho] at e ⊢
  exact h o e
/-- 将distBd5值化为distBd5 p -/
lemma distBdE12 (σ:J ≃ J) (p:J → Prop):distBd5 (fun s => p (σ s)) = distBd5 p :=
  card_bij (fun s _ => σ s) (by simp) (by simp) fun s hs => ⟨σ.symm s, by simpa using hs, by simp⟩
/-- 将求和化为distBd5 p -/
lemma distBdE20 {G:Type} [Fintype G] (p:G × J → Prop): ∑ g, distBd5 (fun a => p (g, a)) = distBd5 p := by
  simp only [distBd5, card_filter, Fintype.sum_prod_type]
/-- 由arActA构造arAct13 -/
def arAct13 {π:ℕ} (b:ℕ) (s:Fin B × Fin π):Option (Fin b) → F := arActA (valLeOne b s.1)
/-- 用distBd5控制π -/
lemma distEqAct {π:ℕ} {γ:Fin b → F} (h:fldNorm γ < B) :
    π ≤ distBd5 fun s:Fin B × Fin π => arAct13 b s = arActA γ := by
  rw [← distBd9]
  refine (card_fin π).ge.trans (card_le_card_of_injOn (fun p => (⟨_, h⟩, p)) (fun p _ => ?_) fun _ _ _ _ e => by
    simpa using e)
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, congrArg arActA (aId2 rfl).symm⟩)
/-- 逐点得γ=γ' -/
lemma injAct {γ γ':Fin b → F} (h:arActA γ = arActA γ'):γ = γ' := funext (arActIff5.1 h).2
section
variable {ValH:(J → Option (Fin b) → F) → (J → Option (Fin b) → F) → Prop}
  {φ:(J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J')}
  {σ:(J → Option (Fin b) → F) → J ≃ J} {e:J ≃ Fin n}
/-- 由addGtCard构造inlBd -/
def inlBd (φ:(J → Option (Fin b) → F) → (J → Option (Fin b) → F) → J → Option (J ⊕ J'))
    (σ:(J → Option (Fin b) → F) → J ≃ J) (d:J ⊕ J' → zMod T) (c:zMod T × J → Option (Fin b) → F) :
    zMod T × J → Option (zMod T × (J ⊕ J')) :=
  addGtCard d fun g => φ (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)
omit [Fintype J] in
/-- 化简得addGtCard d φ o≠none -/
lemma noneNe {k:zMod T → J → Option (Fin b) → F} {c:zMod T × J → Option (Fin b) → F}
    {φ:zMod T → J → Option (J ⊕ J')} (h: ∀ g, MatAlg (k g) (fun a => c (g, a)) (φ g)) (d:J ⊕ J' → zMod T)
    (o:zMod T × J) (e:c o none = 1):addGtCard d φ o ≠ none := by
  simpa [addGtCard] using (h o.1).total o.2 e
/-- 由le_add_right推得inlNeBd -/
lemma inlNeBd (h1: ∀ k c, DistAct B q k c → ValH k c) (h2: ∀ k c, ValH k c → MatAlg k c (φ k c))
    (hσ: ∀ c:J → Option (Fin b) → F, SCond e fun s => c (σ c s)) {m:ℕ} (hm:0 < m) (ι:ℕ → zMod T)
    {c:zMod T × J → Option (Fin b) → F} (hc:SmH B c) :
    (∀ g, ValH (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a)) ∧ Place4 (inlBd φ σ (shift e m ι) c) ∧
    (∀ o, c o none = 1 → inlBd φ σ (shift e m ι) c o ≠ none) ∧
    ∀ γ g, m*distBd5 (fun s => rangeEqD (inlBd φ σ (shift e m ι) c) c (g, s) = arActA γ) ≤
      ∑ j ∈ range m, distBd5 (fun a => c (g-ι j, a) = arActA γ)+m*m := by
  have g1: ∀ g, ValH (fun s => c (g, σ (fun a => c (g, a)) s)) fun a => c (g, a) := fun g =>
    h1 _ _ ⟨fun a => hc (g, a), fun γ _ => by rw [distBdE12 _ fun a => c (g, a) = arActA γ]; exact Nat.le_add_right ..⟩
  have g2 := fun g => h2 _ _ (g1 g)
  refine ⟨g1, Place4.addGtCard fun g => (g2 g).inj, noneNe g2 _, fun γ g => ?_⟩
  exact (distLeRange e hm ι c _ _ g2 (fun g => hσ fun a => c (g, a)) γ g).trans_eq
    (congrArg (· + m*m) (sum_congr rfl fun j _ => distBdE12 _ fun a => c (g-ι j, a) = arActA γ))
end
/-- 按两类分支定义PostCarrier -/
abbrev PostCarrier (J J':Type) := ((J ⊕ J') ⊕ J') ⊕ J'
/-- 选取c控制乘q的积 -/
theorem eval8 {c₁:ℕ} (hM:SA6 c₁): ∃ c, ∀ (T B π q b:ℕ), 0 < q → 0 < B → B ≤ 2^b → b ≤ T →
    q*B*2^(T/2+3) ≤ B*π → B*π ≤ 2^T →
    ∃ (J':Type) (_:Fintype J') (ValH:(zMod T × Fin B × Fin π → Option (Fin b) → F) → Prop)
      (Ψ:(zMod T × Fin B × Fin π → Option (Fin b) → F) → zMod T × Fin B × Fin π →
        Option (zMod T × PostCarrier (Fin B × Fin π) J')),
      q*card J' ≤ c*(Nat.log 2 q+1)*B*(B*π) ∧
      (∀ k:zMod T × Fin B × Fin π → Fin b → F, (∀ γ:Fin B, #{o | fldNorm (k o) = γ} ≤ (π+1)*2^T) →
        (∀ o, fldNorm (k o) < B) → ValH (fun o => arActA (k o)) ∧ Place4 (Ψ fun o => arActA (k o)) ∧
          (∀ o, Ψ (fun o => arActA (k o)) o ≠ none) ∧
          ∀ o g s, Ψ (fun o => arActA (k o)) o = some (g, .inl (.inl (.inl s))) → fldNorm (k o) = s.1) ∧
      ValInl (Fin ((T+1)^4)) (c*q^2*(B*π)*(T+1)^4) ValH Ψ := by
  obtain ⟨c, hS⟩ := dAt hM
  refine ⟨9*c+10^6, fun T B π q b hq hB hb hT h1 h2 => ?_⟩
  have hJA:card (Fin B × Fin π) = B*π := by simp
  have hq':q*2^(T/2+3) ≤ B*π := le_trans (by gcongr; exact Nat.le_mul_of_pos_right _ hB) h1
  have real60:q ≤ B*π := (Nat.le_mul_of_pos_right _ (by positivity)).trans hq'
  obtain ⟨n, hn⟩: ∃ n, B*π = n+1 := ⟨B*π-1, by omega⟩
  have w1A:T+1 ≤ (T+1)^4 := Nat.le_self_pow (by simp) _
  obtain ⟨J', _, ValH, φ, s1, -, s3A, s4A, cardGt⟩ := hS (Fin B × Fin π) (Fin ((T+1)^4)) b B q T (3*(T+1)^4) hq hB
    (hJA ▸ real60) (hJA ▸ h2) (by simp; omega)
  let e:Fin B × Fin π ≃ Fin (n+1) := Fintype.equivFinOfCardEq (hJA.trans hn)
  have:Nonempty (Fin B × Fin π) := ⟨e.symm 0⟩
  obtain ⟨σ, hσ, hZDistinct⟩ := exSSm (C := Option (Fin b)) e (hn ▸ h2) (by simpa)
  obtain ⟨ι₁, ι₂, hι⟩ := iId2 (show T/2+(T-T/2) = T by omega)
  have inlGt := ((cardGt.sorted hZDistinct).addGtCard (shift e (2^(T/2)) ι₁)).evalE5
    (((cardGt.sorted hZDistinct).addGtCard (shift e (2^(T-T/2)) ι₂)).evalE5 ((cardGt.isLocRingId (arAct13 b)).addGtCard 0))
  refine ⟨J', inferInstance, _, _, s1.trans (by rw [hJA]; gcongr; omega), fun k k1A k2A => ?_, inlGt.mono ?_⟩
  swap
  · simp only [hJA, Fintype.card_option, Fintype.card_fin, ← hn]
    have a1:(T+1)^3 ≤ (T+1)^4 := Nat.pow_le_pow_right (by omega) (by omega)
    have a2:1 ≤ q^2 := by apply Nat.one_le_pow; exact hq
    have a3:B*π*(b+1) ≤ B*π*(T+1)^4 := by gcongr; omega
    have a4A := Nat.mul_le_mul_left (B*π) a1
    have ackBd2 := Nat.mul_le_mul_right (B*π*(T+1)^4) a2
    generalize (T+1)^4 = w, (T+1)^3 = w', B*π = N, q^2 = Q at a3 a4A ackBd2 ⊢
    nlinarith
  have analyticAtA:SmH B fun o => arActA (k o) := fun o _ => k2A o
  obtain ⟨g1, i1A, t1, n1⟩ := inlNeBd s3A s4A hσ (Nat.two_pow_pos (T/2)) ι₁ analyticAtA
  have l1 := analyticAtA.rangeEqD i1A
  obtain ⟨g2, i2A, t2, n2A⟩ := inlNeBd s3A s4A hσ (Nat.two_pow_pos (T-T/2)) ι₂ l1
  have l2A := l1.rangeEqD i2A
  set Ψ₁ := inlBd φ σ (shift e (2^(T/2)) ι₁) fun o => arActA (k o)
  set x₁ := rangeEqD Ψ₁ fun o => arActA (k o)
  set Ψ₂ := inlBd φ σ (shift e (2^(T-T/2)) ι₂) x₁
  set x₂ := rangeEqD Ψ₂ x₁
  have contMap: ∀ g, ValH (arAct13 b) fun a => x₂ (g, a) := fun g => s3A _ _ ⟨fun a => l2A (g, a), fun γ hγ => by
    have e0: ∑ g, distBd5 (fun a => arActA (k (g, a)) = arActA γ) ≤ (π+1)*(2^(T/2)*2^(T-T/2)) := by
      rw [distBdE20 fun o => arActA (k o) = arActA γ, ← pow_add, show T/2+(T-T/2) = T by omega, ← distBd9]
      exact (card_le_card fun o ho => by simpa using congrArg fldNorm (injAct (mem_filter.1 ho).2)).trans (k1A ⟨_, hγ⟩)
    have e1 := addBd162 (Nat.two_pow_pos _) (Nat.two_pow_pos _) ι₁ ι₂ hι _ _ _ e0 (n1 γ) (n2A γ) g
    have e2 := distEqAct (π := π) hγ
    have e3A:2^(T-T/2) ≤ 2^(T/2+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have e4:1+2^(T/2)+2^(T-T/2) ≤ 2^(T/2+3) := by
      have := Nat.two_pow_pos (T/2); simp only [pow_succ] at e3A ⊢; omega
    rw [hJA]
    exact (Nat.mul_le_mul_left q (e1.trans (by omega))).trans ((mul_add q _ _).le.trans (Nat.add_le_add_left hq' _))⟩
  have maxLeMaxRightMap := fun g => s4A _ _ (contMap g)
  refine ⟨⟨g1, g2, contMap⟩, i1A.evalE5 (i2A.evalE5 (Place4.addGtCard fun g => (maxLeMaxRightMap g).inj)), fun o => evalNeNone (t1 o rfl) fun p hp => ?_,
    fun o g s h => ?_⟩
  · have a1:x₁ p none = 1 := congrFun (placeEq2 i1A _ hp) none
    exact evalNeNone (t2 p a1) fun p' hp' => noneNe maxLeMaxRightMap _ _ ((congrFun (placeEq2 i2A _ hp') none).trans a1)
  · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 (evalIffBind.1 h)
    obtain ⟨p', hp', h⟩ := Option.bind_eq_some_iff.1 (evalIffBind.1 h)
    have := ((placeEq2 i2A x₁ hp').trans (placeEq2 i1A _ hp)).symm.trans ((maxLeMaxRightMap p'.1).key _ _ (latEqPair.1 h).1).1
    rw [injAct this, kId (s.1.2.trans_le hb)]
end
end APF.DCB.PlaceA
end

/- P.M12343 -/
section
namespace APF.DCB.GalIsDom
open Finset hPow7 Classical
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 实现projectionType60实例 -/
local instance gi700x12x0:projectionType60 @Val.aevalEqZero_2.{0} := @Val.aevalEqZero_2.{0}
variable {ι κ:Type} {s s':ℕ} {P P' p q q':(ι → F) → Prop}
/-- 要求存在Φ满足各项条件 -/
def SMS (P:(ι → F) → Prop) (s:ℕ) (q:(ι → F) → Prop):Prop :=
  ∃ Φ:(ι → F) → sm3, SmVal s Φ ∧ ∀ x, P x → Φ x = adjTop (q x)
/-- 二进循环中有SMS P s q -/
lemma SMS.srMap (h:SmVal s fun x => adjTop (p x)) (e: ∀ x, P x → (p x ↔ q x)):SMS P s q :=
  ⟨_, h, fun x hx => propextExactsEq (e x hx)⟩
/-- 二进循环中有SMS P' s' q' -/
lemma SMS.mono (h:SMS P s q) (hs:s ≤ s') (hP: ∀ x, P' x → P x) (e: ∀ x, P' x → (q x ↔ q' x)):SMS P' s' q' :=
  let ⟨Φ, h1, h2⟩ := h
  ⟨Φ, sm27 h1 hs, fun x hx => (h2 x (hP x hx)).trans (propextExactsEq (e x hx))⟩
/-- 分类传递SMS条件 -/
lemma SMS.depGt (h:SMS P s p) (h':SMS (fun x => P x ∧ p x) s' q):SMS P (s+s') fun x => p x ∧ q x := by
  obtain ⟨Φ, h1, h2⟩ := h
  obtain ⟨Ψ, k1A, k2A⟩ := h'
  refine ⟨_, h1.mul k1A, fun x hx => ?_⟩
  rw [h2 x hx, smEqMul]
  by_cases hp:p x
  · rw [k2A x ⟨hx, hp⟩]
  · simp [hp]
/-- 逐项得SMS P (card B+s) q -/
lemma SMS.elim {B:Type} [Fintype B] {p:(ι ⊕ B → F) → Prop} (h:SMS (fun z => P fun i => z (.inl i)) s p)
    (f:(ι → F) → B → F) (e: ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)):SMS P (card B+s) q := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, smCard h1, fun x hx => ?_⟩
  rw [← DCB.smSmGt5.sumEqP (f x) fun b => e x b hx]
  exact sum_congr rfl fun b _ => h2 _ hx
/-- 分类传递SmVal条件 -/
lemma addGt107 (h:SmVal s fun x => adjTop (P x)) {o:(ι → F) → F} (ho:CompH o) :
    SmVal (10*s+2) fun x => adjTop (o x = adjTop (P x)) := by
  have v:CompH fun z:ι ⊕ Unit → F => z (.inr ()) := .exHt _
  refine sm40 (sm27 (smCard ((sm14.val (ho.suppAlg Sum.inl) v v fun a b _ =>
    if a = 1 then adjTop (b = 1) else if b = 1 then -1 else 1).mul (actOutMat _ _ _ _ v (smGt5 h Sum.inl))))
    (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (univ:Finset F) = {0, 1} from rfl, Finset.sum_pair (show (0:F) ≠ 1 from zero_ne_one)]
  rcases aId3 (o x) with a | a <;> by_cases b:P x <;> simp [a, b]
/-- 二进循环中有sm4 s' g -/
lemma sm198 {g:(ι → F) → κ → F} (h:sm4 s g) (hs:s ≤ s'):sm4 s' g := sm27 h hs
/-- 构造sm4所需见证 -/
lemma SMS.disjointUnionA [Fintype κ] {g:(ι → F) → κ → F} (hP:SmVal s fun x => adjTop (P x))
    (h:SMS (fun z:ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    sm4 (10*(s+s'+card κ)+3) fun x => if P x then g x else 0 := by
  obtain ⟨Φ, h1, h2⟩ := h
  have v:CompH fun z:(ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := .exHt _
  refine sm40 (sm27 (smCard ((addGt107 (smGt5 hP fun i => Sum.inl (Sum.inl i)) v).mul
    (sm8 v (smGt5 h1 Sum.inl) (smGt8 (fun k => CompH.exHt (Sum.inl (Sum.inr k))) (g := fun _ => 0)
    fun _ => .const 0)))) (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Sum.elim_inl, Sum.elim_inr, Equiv.funUnique_symm_apply, uniqueElim_const, sum4]
  by_cases b:P fun i => x (.inl i)
  · simp [b, h2 x b]
  · simp [b]
variable {X smEnd Kv:Type}
/-- 用y=φ x刻画T -/
def FlipH (T:X → smEnd → F) (r:X → F) (φ:X → X):Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x
namespace FlipH
variable {T:X → smEnd → F} {r:X → F} {φ:X → X} (h:FlipH T r φ)
include h
/-- 按定义得φ (φ x)=x -/
lemma xE14 (x:X):φ (φ x) = x :=
  have k := (h x _).2 rfl
  ((h _ x).1 ⟨k.1.symm, k.2.symm⟩).symm
/-- 按定义得φ x≠x -/
lemma evalIffFilter (x:X):φ x ≠ x := fun e => ((h x x).2 e.symm).2 rfl
/-- 改写得x=y -/
lemma statement_eq_proof_type {x y:X} (a:T x = T y) (b:r x = r y):x = y := by
  have k := (h y _).2 rfl
  rw [← h.xE14 y, (h x _).1 ⟨a.trans k.1, b ▸ k.2⟩, h.xE14]
end FlipH
/-- 将SMS值化为v x (φ x z) -/
lemma sms21 [Fintype X] [Fintype smEnd] [Fintype Kv] {w:ℕ} (hX:card X ≤ 2^w) {T:(ι → F) → X → smEnd → F}
    {r:(ι → F) → X → F} {v o:(ι → F) → X → Kv → F} (hT: ∀ z k, CompH (T · z k)) (hr: ∀ z, CompH (r · z))
    (hvAux: ∀ z k, CompH (v · z k)) (ho: ∀ z k, CompH (o · z k)) (φ:(ι → F) → X → X) :
    SMS (fun x => FlipH (T x) (r x) (φ x)) (2000*card X*(card smEnd+card Kv+2)*(w+2)^2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  refine SMS.srMap (sm27 (consMvP ι (X × Bool) (Option smEnd) Kv (w+1)
    (fun x z k => k.elim (r x z.1+cond z.2 1 0) (T x z.1)) (fun x z => cond z.2 (o x z.1) (v x z.1))
    (by simp [pow_succ]; omega) ?_ ?_) (by simp; ring_nf; omega)) fun x h => ?_
  · rintro z (_ | k)
    exacts [(hr z.1).map (· + cond z.2 1 0), hT _ _]
  · rintro ⟨z, _ | _⟩ k
    exacts [hvAux _ _, ho _ _]
  have flip: ∀ a b:F, a+1 = b ↔ a ≠ b := by decide
  have flip': ∀ a b:F, a = b+1 ↔ a ≠ b := by decide
  have tag: ∀ (a b:F) (t u:smEnd → F),
      ((fun k:Option smEnd => k.elim a t) = fun k => k.elim b u) ↔ t = u ∧ a = b := fun a b t u => by
    simp only [funext_iff, Option.forall, Option.elim, and_comm]
  simp only [tag, Prod.forall, Bool.forall_bool, cond, add_zero, add_left_inj]
  simp only [flip, flip', h _ _]
  refine ⟨fun H z => ((H z).2 _).1 rfl, fun H z => ⟨fun y => ⟨fun e => ?_, fun e => ?_⟩, fun y => ⟨fun e => ?_,
    fun e => ?_⟩⟩⟩
  · rw [h.statement_eq_proof_type e.1 e.2]
  · rw [H, e, h.xE14]
  · rw [H, e]
  · rw [h.statement_eq_proof_type e.1 e.2]
end
end APF.DCB.GalIsDom
end

/- P.M47425 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace PreShift
variable {T:Type} [Preorder T] (τ:PreShift T)
/-- 高斯模型中τ.Real非空 -/
theorem localNeZero2:Nonempty τ.Real :=
  let ⟨P⟩ := τ.smsSub9
  let ⟨_, ⟨e⟩⟩ := P.N.exClosedsMvP P.powDvdIdeal
  P.localNeZero2 e
end PreShift
end APF
end
end
