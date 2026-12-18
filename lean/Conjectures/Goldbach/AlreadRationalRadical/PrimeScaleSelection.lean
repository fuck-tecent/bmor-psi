import Conjectures.Goldbach.AlreadRationalRadical.ResidueLogarithms

/-! 根据素数大小和窗口质量选取缩放参数，逐项估计由此产生的误差。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M23956 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd
open APF APF.Ultralimits APF.Ultralimits.BddDeg
/-- 要求LogScale含logBd7及hJBound -/
structure LogScale (n b C:ℕ) (c₀ J t:ℝ):Prop where
  logBd7:Real.log J ≤ t
  hJBound:20 ≤ J
  hBBd2:20 ≤ b
  hPowBd14:(C:ℝ) ≤ t ∧ 11*(n:ℝ)+20 ≤ t ∧ c₀ ≤ t^2
  hPowLeJ_4:t^C ≤ J
  hPowLeJ_3:t^(10*(b+30)) ≤ J
/-- RootScale含natural14及natural19 -/
structure RootScale {A:AGG} (d:ArakDeg A) (n:ℕ) where
  natural14:ℕ
  natural19:ℕ
  rootAck:ℝ
  scale:ℝ
  rkRkPos2:d.NumMap rootAck
  largeAux:LogScale n natural14 natural19 rootAck scale (Real.log scale)
  matNeZero: ∀ P:Nat.Primes, BotCases (p := P) (A.res P) n
  hResE: ∀ P:Nat.Primes, BotCases (p := P) (A.res P) n
  log11:PrimesResErr d natural14 natural19 scale
    (cardLI (1/2) (srMem scale) (Real.log scale^natural14)) matNeZero
  comapSm3: ∀ P:Nat.Primes, scale^10 ≤ (P:ℕ) → (P:ℕ) ≤ 2*scale^10 →
    PPM.SideWindows.PrNeZeroSide (srMem scale)
      (cardLI (1/2) (srMem scale) (Real.log scale^natural14))
      (lePrimes natural14 scale) (hResE P) (matNeZero P)
namespace RootScale
variable {A:AGG} {d:ArakDeg A} {n:ℕ}
/-- 取logScale3为Real.log W.scale -/
def logScale3 (W:RootScale d n):ℝ := Real.log W.scale
/-- 由cardLI构造srScale3 -/
def srScale3 (W:RootScale d n):Finset ℝ :=
  cardLI (1/2) (srMem W.scale) (Real.log W.scale^W.natural14)
end RootScale
/-- 要求OutAbsLeClass含abs_le等字段 -/
class OutAbsLeClass (Q x:ℝ) (w:outParam ℤ):Prop where
  abs_le: |x| ≤ Q^w
/-- 用subtype定义primes5 -/
def primes5 (J:ℝ):Finset Nat.Primes :=
  ((Finset.Icc ⌈J^10⌉₊ ⌊2*J^10⌋₊).filter Nat.Prime).subtype Nat.Prime
namespace RootScale
variable {A:AGG} {d:ArakDeg A} {n:ℕ} (W:RootScale d n)
/-- 用下取整定义hEvenA -/
def hEvenA:ℕ := ⌊W.logScale3^(W.natural14+5)⌋₊
/-- 取logScale为3/√W.logScale3 -/
def logScale:ℝ := 3 / √W.logScale3
/-- 用积定义logAck -/
def logAck:ℝ :=
  2*W.logScale3^2*(W.logScale3^(W.natural14+W.natural19) +
    2*W.rootAck*W.logScale3^(2*W.natural14+10))
/-- 用积定义logScale2 -/
def logScale2:ℝ := 2*W.logScale3^2*(3+2*W.logScale3^(W.natural14-5))
/-- 用积定义srScale -/
def srScale:ℝ := √(2*n)*srMem W.scale*(lePrimes W.natural14 W.scale:ℝ)
/-- 用和定义srScale2 -/
def srScale2 (k:ℕ) (s:ℝ):ℝ := srMem W.scale*(n*zilberHeights W.scale W.srScale3) +
  2*n*k*(2+2*n+n*s)*(W.srScale3.card+1)^2 *
    (lePrimes W.natural14 W.scale:ℝ)^2 / ⌈W.scale^10⌉₊
end RootScale
end ExpBd
end
end

/- P.M70215 -/
section
noncomputable section
namespace ExpBd
open APF APF.Ultralimits APF.Ultralimits.BddDeg
/-- 用idealNeZero控制J^9 -/
def ExpBd39:Prop := ∀ J:ℝ, (361:ℝ)^2 ≤ J → J^9 ≤ (idealNeZero J:ℝ)
/-- 要求J对积的封闭性 -/
def PrimesCard7:Prop := ∀ J:ℝ, (361:ℝ)^2 ≤ J → ∀ B:Finset Nat.Primes,
  (B.card:ℝ) ≤ (idealNeZero J:ℝ)/50+J^5 → J^9/2 ≤ ((primes5 J) \ B).card ∧
    ∀ P ∈ primes5 J, J^10 ≤ ((P:ℕ):ℝ) ∧ ((P:ℕ):ℝ) ≤ 2*J^10 ∧
      ⌈J^10⌉₊ ≤ (P:ℕ) ∧ Real.log (P:ℕ) ≤ 11*Real.log J
/-- 要求ExpBd39→PrimesCard7 -/
def ExpBd33:Prop := ExpBd39 → PrimesCard7
/-- 推出(primes5 J).card=idealNeZero J -/
private theorem primesE5 (J:ℝ):(primes5 J).card = idealNeZero J :=
  (Finset.card_subtype Nat.Prime _).trans (by simp [idealNeZero, Finset.filter_filter])
/-- 合并上取整与积的条件 -/
private theorem powBoundInProof_425P220 {J:ℝ} {P:Nat.Primes}
    (hP:P ∈ primes5 J) :
    ⌈J^10⌉₊ ≤ (P:ℕ) ∧ J^10 ≤ ((P:ℕ):ℝ) ∧ ((P:ℕ):ℝ) ≤ 2*J^10 := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  exact ⟨h₁, Nat.ceil_le.1 h₁, (Nat.le_floor_iff (by positivity)).1 h₂⟩
/-- 用idealNeZero控制J的幂 -/
theorem oneLeLeTrans2:ExpBd39 := by
  intro J hJA
  have hx:(1:ℝ) ≤ J^10 := one_le_pow₀ (le_trans (by norm_num) hJA)
  set m := ⌊J^10⌋₊
  have hlt:J^10 < m+1 := Nat.lt_floor_add_one _
  have hle:(m:ℝ) ≤ J^10 := Nat.floor_le (by positivity)
  have hm:(1:ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hsub:APF.ResGeo.UFRep.iocFilter m ⊆
      (Finset.Icc ⌈J^10⌉₊ ⌊2*J^10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_Ioc.1 hq
    have h₁:(m:ℝ)+1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq₁
    have h₂:(q:ℝ) ≤ 2*m := by exact_mod_cast hq₂
    exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩
  exact (APF.ResGeo.UFRep.powLeFilter hJA (by linarith)).trans
    (Nat.cast_le.2 (Finset.card_le_card hsub))
/-- 构造PrimesCard7所需见证 -/
theorem leTransPrimes:ExpBd33 := by
  intro hW J hJA B hB
  have h₁:(1:ℝ) ≤ J := le_trans (by norm_num) hJA
  have hValueNeZero_34:(0:ℝ) < J^10 := by positivity
  refine ⟨?_, fun P hP => ?_⟩
  · have hr:(idealNeZero J:ℝ) ≤ ((primes5 J \ B).card:ℝ)+B.card := by
      rw [← primesE5]
      exact_mod_cast Finset.card_le_card_sdiff_add_card
    have h₄:(3:ℝ) ≤ J^4 := le_trans (by linarith) (le_self_pow₀ h₁ (by norm_num))
    have h₅:3*J^5 ≤ J^9 :=
      calc 3*J^5 ≤ J^4*J^5 := by gcongr
        _ = J^9 := by ring
    linarith [hW J hJA]
  · obtain ⟨hc, hA, hB₂⟩ := powBoundInProof_425P220 hP
    refine ⟨hA, hB₂, hc, ?_⟩
    have hl:Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log (P:ℕ) ≤ Real.log (2*J^10) := Real.log_le_log (hValueNeZero_34.trans_le hA) hB₂
      _ = Real.log 2+10*Real.log J := by
        rw [Real.log_mul two_ne_zero hValueNeZero_34.ne', Real.log_pow]
        push_cast
        ring
      _ ≤ 11*Real.log J := by linarith
end ExpBd
end
end

/- P.M79145 -/
section
noncomputable section
namespace ExpBd
open APF APF.Ultralimits APF.Ultralimits.BddDeg
/-- 要求合并商与积的条件 -/
def ScaleSrMemH:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (W:RootScale d n),
  ((lePrimes W.natural14 W.scale:ℕ):ℝ)^2/3 ≤ zilberHeights W.scale W.srScale3 ∧
  zilberHeights W.scale W.srScale3 ≤ PPM.zetaA (srMem W.scale) W.srScale3 ∧
  PPM.zetaA (srMem W.scale) W.srScale3 ≤ (1+3/W.logScale3^2)*zilberHeights W.scale W.srScale3 ∧
  PPM.zetaA (srMem W.scale) W.srScale3 ≤
    2/5*((lePrimes W.natural14 W.scale:ℕ):ℝ)^2
/-- 推出(1+η)^2*(3/8+3*η)≤2/5 -/
private theorem powBd828 {η:ℝ} (h₀:0 ≤ η) (h₁:η ≤ 1/400) :
    (1+η)^2*(3/8+3*η) ≤ 2/5 := by
  nlinarith [mul_nonneg h₀ h₀, mul_nonneg (mul_nonneg h₀ h₀) h₀]
/-- 由单调性合并商与积的条件 -/
theorem logLarge:ScaleSrMemH := by
  intro A d n W
  have ht:(20:ℝ) ≤ W.logScale3 := by
    have := W.largeAux.hPowBd14.2.1
    exact le_of_add_le_of_nonneg_right this (by positivity)
  have hb:W.natural14 ≠ 0 := by have := W.largeAux.hBBd2; omega
  set t := W.logScale3
  set L := t^W.natural14
  set η := srMem W.scale
  set lam := ((lePrimes W.natural14 W.scale:ℕ):ℝ)
  have hη:η = (t^2)⁻¹ := inv_pow _ _
  have hValueNonneg_4:0 < η := by rw [hη]; positivity
  have hη₁:η ≤ 1/400 := by
    rw [hη, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have hL:20 ≤ L := ht.trans (le_self_pow₀ (by linarith) hb)
  have hs := rangeBdNonneg (θ := 1/2) (η := η) (L := L) (by norm_num) (by norm_num)
    hValueNonneg_4 (by linarith) (by linarith)
  have hmem := memPosMem (θ := 1/2) (η := η) (L := L) (by norm_num) (by norm_num)
    hValueNonneg_4 (by linarith) (by linarith)
  have hX := PPM.SideWindows.sumBd18 (Λ := W.srScale3) hValueNonneg_4 (by linarith)
    fun l hl => by linarith [(hmem l hl).1]
  change |zilberHeights W.scale W.srScale3-_| ≤ _ at hs
  change zilberHeights W.scale W.srScale3 ≤ _ ∧ _ ≤ (1+η)^2*zilberHeights W.scale W.srScale3 at hX
  set K := zilberHeights W.scale W.srScale3
  set X := PPM.zetaA η W.srScale3
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  have hLogEqBd:L ≤ lam := logBd17
  have hLogEqCeilLtAddOne:lam < L+1 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ L by linarith)
  have hLBd2:η*L^2 ≤ L^2/400 := by nlinarith [sq_nonneg L]
  have hK:lam^2/3 ≤ K := by nlinarith
  have hK₀:0 ≤ K := (by positivity:0 ≤ lam^2/3).trans hK
  have hsq:(1+η)^2 ≤ 1+3/t^2 := by rw [div_eq_mul_inv, ← hη]; nlinarith
  refine ⟨hK, hX.1, hX.2.trans (mul_le_mul_of_nonneg_right hsq hK₀), hX.2.trans ?_⟩
  have hPow538:K ≤ (3/8+3*η)*L^2 := by nlinarith
  calc (1+η)^2*K ≤ (1+η)^2*(3/8+3*η)*L^2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hPow538 (sq_nonneg _)
    _ ≤ 2/5*L^2 :=
        mul_le_mul_of_nonneg_right (powBd828 hValueNonneg_4.le hη₁) (sq_nonneg _)
    _ ≤ 2/5*lam^2 := by gcongr
end ExpBd
end
end

/- P.M39810 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 验证多素数提升的Ar5 -/
def PrNeZero82:Prop := ∀ {n:ℕ} {σ:Type} [Fintype σ] [DecidableEq σ] {α γ:σ}, α ≠ γ →
  ∀ (a:σ × Fin n → ℝ≥0), SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
  ∀ (k p:ℕ) [Fact p.Prime] [NeZero p] (W:ResGeo.ResGG p) (η:ℝ) (Λ:Finset ℝ)
    (𝒥:ResGeo.ExpSr W n η Λ) (l:ℝ),
  𝒥.SmMod2 → 0 < η → η < 1/4 → (∀ x ∈ Λ, 0 < x ∧ ResGeo.hiEnd η x ≤ l) → 2*k+8 ≤ p →
  Ar5 (limNe 𝒥) (∑ x ∈ Λ, ResGeo.lo η x^2*ResGeo.winMass η) α γ a k
    (η*(n * ∑ x ∈ Λ, ResGeo.lo η x^2*ResGeo.winMass η) +
      2*n*k*(2+2*n+n * ∑ q, (a q:ℝ))*(Λ.card+1)^2*l^2/p)
/-- 要求W.srScale2的上下界 -/
def PrimesScale:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (W:RootScale d n),
  (∀ P ∈ primes5 W.scale, ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (α γ:σ)
    (a:σ × Fin n → ℝ≥0) (k:ℕ), α ≠ γ → SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
    2*k+8 ≤ ⌈W.scale^10⌉₊ →
    Ar5 (W.matNeZero P) (zilberHeights W.scale W.srScale3) α γ a k (W.srScale2 k (∑ q, (a q:ℝ)))) ∧
  ∀ (k:ℕ) (s:ℝ), (k:ℝ) ≤ W.scale → 0 ≤ s → s ≤ W.scale →
    0 ≤ W.srScale2 k s ∧
      W.srScale2 k s ≤ n*((lePrimes W.natural14 W.scale:ℕ):ℝ)^2/(2*W.logScale3^2)
/-- 要求PrNeZero82→PrimesScale -/
def ExpBd37:Prop := PrNeZero82 → PrimesScale
/-- 构造Ar5所需见证 -/
theorem partsDep2:PrNeZero82 := by
  intro n σ _ _ α γ hNeA a ha k p _ _ W η Λ 𝒥 l hK hη existsCongr hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, hENNRealGt, parts⟩ := CombToNNRealThry.cardBdE3 hNeA ha
  have dep: ∀ (l:Λ) m, subMemL (fun j => CombToNNRealThry.cardBd η Λ a (α, l, j)) (m+1) ≤
      subMemL (fun j => CombToNNRealThry.cardBd η Λ a (γ, l, j)) m := fun l m => by
    rw [CombToNNRealThry.subMem5, CombToNNRealThry.subMem5]
    exact mul_le_mul_left (ha m).2.2 _
  have label: ∀ v, limNe 𝒥 (Function.update E α fun ω => E α ω+N v*E γ ω) a =
      𝒥.comb (CombToNNRealThry.evNIdl E α γ (zMod32 (N v))) (CombToNNRealThry.cardBd η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := CombToNNRealThry.zMod34 (N v)
    simpa only [one_mul, CombToNNRealThry.expEqPoly] using CombToNNRealThry.comb3 hE hNeA 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := CombToNNRealThry.exliftA hs
  simp only [label]
  rw [CombToNNRealThry.expEqPoly, CombToNNRealThry.expEqPoly, CombToNNRealThry.comb3 hE hNeA 𝒥 hβ hχ dep,
    CombToNNRealThry.comb4 𝒥 hE, hENNRealGt,
    CombToNNRealThry.evalIdEqUniv hN fun t => 𝒥.comb (CombToNNRealThry.evNIdl E α γ t) (CombToNNRealThry.cardBd η Λ a)]
  have card:(Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := CombToNNRealThry.sumEqCard 𝒥 hE hNeA hK hη existsCongr hl (b := CombToNNRealThry.cardBd η Λ b)
    (fun l m => by simp only [CombToNNRealThry.completionE, CombToNNRealThry.subMem5, hb, sub_self]) hc (parts η Λ)
    (card.symm ▸ hp) s
  have size := (CombToNNRealThry.sumBd29 (Finset.univ.map ⟨_, hN⟩) _ s).trans
    (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      CombToNNRealThry.combLeCard 𝒥 (CombToNNRealThry.zInfty hE hNeA t) hη existsCongr hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ:0 ≤ ∑ x ∈ Λ, ResGeo.lo η x^2*ResGeo.winMass η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (CombToNNRealThry.valNonneg31 hη existsCongr)
  have hsum:(∑ j, c j:ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j:ℝ)) 1 fun j _ => hc j
  have err := CombToNNRealThry.numNonneg (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (CombToNNRealThry.cardNonneg hη existsCongr hl) (size.trans_eq (nsmul_eq_mul _ _))
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]
/-- 展开合并上取整与积的条件 -/
private theorem powBoundInProof_425P219 {J:ℝ} {P:Nat.Primes} (hP:P ∈ primes5 J) :
    ⌈J^10⌉₊ ≤ (P:ℕ) ∧ J^10 ≤ (P:ℕ) ∧ ((P:ℕ):ℝ) ≤ 2*J^10 := by
  unfold primes5 at hP
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_subtype.mp hP)).1
  exact ⟨h₁, Nat.ceil_le.mp h₁, (Nat.le_floor_iff (by positivity)).mp h₂⟩
/-- 清分母证和的上下界 -/
private theorem lamNonneg12 {n k t J lam zilberHeights m s P:ℝ} (hn:0 ≤ n) (hnt:n ≤ t)
    (ht:20 ≤ t) (htJ:t^7 ≤ J) (real51:0 ≤ zilberHeights) (hLamBd10:zilberHeights ≤ 2/5*lam^2) (hm:0 ≤ m)
    (hm':m ≤ 2*t^2) (hk:0 ≤ k) (hk':k ≤ J) (hs:0 ≤ s) (hs':s ≤ J)
    (hP:J^10 ≤ P) :
    0 ≤ t⁻¹^2*(n*zilberHeights)+2*n*k*(2+2*n+n*s)*(m+1)^2*lam^2/P ∧
      t⁻¹^2*(n*zilberHeights)+2*n*k*(2+2*n+n*s)*(m+1)^2*lam^2/P ≤
        n*lam^2/(2*t^2) := by
  have ht₀:0 < t := by linarith
  have hJA:20 ≤ J := ht.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans htJ)
  have hP₀:0 < P := lt_of_lt_of_le (by positivity) hP
  have hQ:2*k*(2+2*n+n*s)*(m+1)^2*(10*t^2) ≤ P :=
    calc _ ≤ 2*J*(3*t*J)*(3*t^2)^2*(10*t^2) := by
          gcongr
          · nlinarith [mul_le_mul hnt hs' hs ht₀.le]
          · nlinarith
      _ = 540*t^7*J^2 := by ring
      _ ≤ 540*J*J^2 := by gcongr
      _ = 540*J^3 := by ring
      _ ≤ J^7*J^3 := by
          gcongr
          calc (540:ℝ) ≤ 20^7 := by norm_num
            _ ≤ J^7 := by gcongr
      _ = J^10 := by ring
      _ ≤ P := hP
  have h₁:t⁻¹^2*(n*zilberHeights) ≤ n*(2/5*lam^2)/t^2 := by
    rw [inv_pow, ← div_eq_inv_mul]
    gcongr
  have h₂:2*n*k*(2+2*n+n*s)*(m+1)^2*lam^2/P ≤
      n*lam^2*(1/(10*t^2)) := by
    rw [div_le_iff₀ hP₀, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity:0 ≤ n*lam^2)]
  have h₃:n*(2/5*lam^2)/t^2+n*lam^2*(1/(10*t^2)) =
      n*lam^2/(2*t^2) := by
    field_simp
    ring
  exact ⟨by positivity, by linarith⟩
/-- 构造PrimesScale所需见证 -/
theorem logValNonneg:ExpBd37 := by
  intro evalEval14 A d n W
  have hT := W.log11
  have hη := valNonneg19 hT.largeAux
  obtain ⟨𝒥, msSet35, -⟩ := hT.matNeZero
  have hl: ∀ x ∈ W.srScale3, 0 < x ∧
      ResGeo.hiEnd (srMem W.scale) x ≤ ((lePrimes W.natural14 W.scale:ℕ):ℝ) :=
    fun x hx => ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans logBd17⟩
  refine ⟨fun P hP σ _ _ α γ a k hNeA ha hk => ?_, fun k s hk hs₀ hs => ?_⟩
  · obtain ⟨hc, h₁, h₂⟩ := powBoundInProof_425P219 hP
    obtain ⟨hK, hζ⟩ := msSet35 P h₁ h₂
    have key := evalEval14 hNeA a ha k P (A.res P) (srMem W.scale) W.srScale3 (𝒥 P h₁ h₂) _ hK hη.1 hη.2
      hl (hk.trans hc)
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    unfold RootScale.srScale2
    refine (key E N β χ s hE hN hβ hs).trans' (sub_le_sub_left (add_le_add le_rfl ?_) _)
    have hpos:(0:ℝ) < ⌈W.scale^10⌉₊ := by exact_mod_cast (by omega:0 < ⌈W.scale^10⌉₊)
    exact div_le_div_of_nonneg_left (by positivity) hpos (by exact_mod_cast hc)
  · have hn:11*(n:ℝ)+20 ≤ W.logScale3 := W.largeAux.hPowBd14.2.1
    have htJ:W.logScale3^7 ≤ W.scale :=
      (pow_le_pow_right₀ (by linarith) (by omega)).trans W.largeAux.hPowLeJ_3
    obtain ⟨hκ, hEval35, -, hX⟩ := logLarge W
    exact lamNonneg12 (t := W.logScale3) (by positivity) (by linarith) (by linarith) htJ
      ((by positivity:(0:ℝ) ≤ _/3).trans hκ) (hEval35.trans hX) (by positivity) hT.card
      (by positivity) hk hs₀ hs (Nat.le_ceil _)
end ExpBd
end
end

/- P.M63142 -/
section
open scoped NNReal
namespace ExpBd
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 要求核对W.matNeZero的等式 -/
def PrimesScale2:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (W:RootScale d n),
  ∀ P ∈ primes5 W.scale,
  SmOnePt (W.matNeZero P) (zilberHeights W.scale W.srScale3) (srMem3 W.scale W.srScale3)
    (lePrimes W.natural14 W.scale) ∧
  PPM.ValMvP (W.hResE P) (PPM.zetaA (srMem W.scale) W.srScale3) ∧
  (∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod ((P:ℕ)^n))
    (a:σ × Fin n → ℝ≥0), LocU (fun ω α => E α ω) →
    dist (W.hResE P E a) (W.matNeZero P E a) ≤ W.srScale * ∑ q, (a q:ℝ)) ∧
  ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod ((P:ℕ)^n)) a
    (β:σ → (ZMod ((P:ℕ)^n))ˣ), LocU (fun ω α => E α ω) →
    W.matNeZero P (fun α ω => β α*E α ω) a = W.matNeZero P E a
/-- 比较matNeZero第2个输入 -/
theorem hPIcc:PrimesScale2 := by
  intro A d n W P hP
  have hP' := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  have h₀:(0:ℝ) ≤ 2*W.scale^10 := by positivity
  have hlo:W.scale^10 ≤ (P:ℕ) := Nat.ceil_le.1 hP'.1
  have hhi:((P:ℕ):ℝ) ≤ 2*W.scale^10 := (Nat.le_floor_iff h₀).1 hP'.2
  obtain ⟨𝒥, msSet35, -⟩ := W.log11.matNeZero
  have top65 := (msSet35 P hlo hhi).2
  have hComapSm2 := W.comapSm3 P hlo hhi
  refine ⟨?_, hComapSm2.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [top65]
    exact sumMem5 _ _ (valNonneg19 W.log11.largeAux) fun x hx =>
      ⟨(W.log11.mem x hx).1, (W.log11.mem x hx).2.trans logBd17⟩
  · refine (hComapSm2.opTgt E a hE).trans_eq ?_
    rw [RootScale.srScale]
    push_cast
    ring
  · rw [top65]
    exact (𝒥 P hlo hhi).unit E _ β hE
end ExpBd
end

/- P.M53846 -/
section
namespace ExpBd
/-- 要求OutAbsLeClass Q x w' -/
def ExpBd21:Prop := ∀ (Q x:ℝ) (w w':ℤ), 1 ≤ Q → OutAbsLeClass Q x w → w ≤ w' →
  OutAbsLeClass Q x w'
/-- 要求OutAbsLeClass Q (x*y) (w+w') -/
def ExpBd26:Prop := ∀ (Q x y:ℝ) (w w':ℤ) [Fact (1 ≤ Q)] [OutAbsLeClass Q x w]
  [OutAbsLeClass Q y w'], OutAbsLeClass Q (x*y) (w+w')
/-- 验证x满足OutAbsLeClass -/
def Max37:Prop := ∀ (Q x y:ℝ) (w w':ℤ) [Fact (2 ≤ Q)] [OutAbsLeClass Q x w]
  [OutAbsLeClass Q y w'], OutAbsLeClass Q (x+y) (max w w'+1)
/-- 要求OutAbsLeClass Q (x^k) (k*w) -/
def ExpBd14:Prop := ∀ (Q x:ℝ) (w:ℤ) (k:ℕ) [Fact (1 ≤ Q)] [OutAbsLeClass Q x w],
  OutAbsLeClass Q (x^k) (k*w)
/-- 验证x满足OutAbsLeClass -/
def ExpBd22:Prop := ∀ (Q x:ℝ) (w:ℤ) [Fact (1 ≤ Q)] [OutAbsLeClass Q x w],
  OutAbsLeClass Q (√x) ((w+1)/2)
/-- 要求Q (k:ℝ) k满足OutAbsLeClass -/
def ExpBd32:Prop := ∀ (Q:ℝ) (k:ℕ) [Fact (2 ≤ Q)], OutAbsLeClass Q (k:ℝ) k
/-- 要求求和保持OutAbsLeClass -/
def Card54:Prop := ∀ {ι:Type} (Q:ℝ) (s:Finset ι) (f:ι → ℝ) (w:ℤ) (k:ℕ),
  1 ≤ Q → (s.card:ℝ) ≤ Q^k → (∀ i ∈ s, OutAbsLeClass Q (f i) w) → OutAbsLeClass Q (∑ i ∈ s, f i) (k+w)
/-- 推出OutAbsLeClass Q x w' -/
theorem absLeLeRight:ExpBd21 := fun _ _ _ _ hQ hx hw =>
  ⟨hx.abs_le.trans (zpow_le_zpow_right₀ hQ hw)⟩
/-- 改写得OutAbsLeClass Q (x*y) (w+w') -/
theorem zeroLtOneTransLe2:ExpBd26 := by
  intro Q x y w w' hQ hx hy
  have hAevalGtElim:0 < Q := zero_lt_one.trans_le hQ.out
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ hAevalGtElim.ne']
  exact mul_le_mul hx.abs_le hy.abs_le (abs_nonneg _) (zpow_nonneg hAevalGtElim.le _)
/-- 线性组合传递OutAbsLeClass条件 -/
theorem max10:Max37 := by
  intro Q x y w w' hQ hx hy
  have hQ2Aux:(2:ℝ) ≤ Q := hQ.out
  have hQ1Aux:(1:ℝ) ≤ Q := by linarith
  have h1 := hx.abs_le.trans (zpow_le_zpow_right₀ hQ1Aux (le_max_left w w'))
  have h2 := hy.abs_le.trans (zpow_le_zpow_right₀ hQ1Aux (le_max_right w w'))
  have h3:0 ≤ Q^max w w' := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  rw [zpow_add_one₀ (by linarith)]
  nlinarith [abs_add_le x y]
/-- 改写得OutAbsLeClass Q (x^k) (k*w) -/
theorem absComm2:ExpBd14 := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.abs_le
/-- 整数运算传递OutAbsLeClass条件 -/
theorem outZeroLtOne:ExpBd22 := by
  intro Q x w hQ hx
  have hQ1Aux:(1:ℝ) ≤ Q := hQ.out
  have hAevalGtElim:0 < Q := zero_lt_one.trans_le hQ1Aux
  set m:ℤ := (w+1)/2
  have hx':x ≤ Q^m*Q^m := by
    rw [← zpow_add₀ hAevalGtElim.ne']
    exact (le_abs_self x).trans (hx.abs_le.trans (zpow_le_zpow_right₀ hQ1Aux (by omega)))
  refine ⟨?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  exact (Real.sqrt_le_sqrt hx').trans_eq (Real.sqrt_mul_self (zpow_nonneg hAevalGtElim.le m))
/-- Q (k:ℝ) k满足OutAbsLeClass -/
theorem zpowAbsCast:ExpBd32 := by
  intro Q k hQ
  refine ⟨?_⟩
  rw [zpow_natCast, Nat.abs_cast]
  calc (k:ℝ) ≤ 2^k := mod_cast Nat.lt_two_pow_self.le
    _ ≤ Q^k := by gcongr; exact hQ.out
/-- 求和保持OutAbsLeClass -/
theorem card34:Card54 := by
  intro ι Q s f w k hQ hcard hf
  have hAevalGtElim:0 < Q := zero_lt_one.trans_le hQ
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _i ∈ s, Q^w := Finset.sum_le_sum fun i hi => (hf i hi).abs_le
    _ = s.card*Q^w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q^k*Q^w := by gcongr
    _ = Q^((k:ℤ)+w) := by rw [zpow_add₀ hAevalGtElim.ne', zpow_natCast]
end ExpBd
end

/- P.M69332 -/
section
namespace ExpBd
/-- 取max18为max (max n 10) M -/
def max18 (M n:ℕ):ℕ := max (max n 10) M
end ExpBd
end

/- P.M86499 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 要求存在y满足各项条件 -/
def LogScale2:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (W:RootScale d n)
  (j:Fin n) (z:ℝ), W.logScale3^2 ≤ z → z ≤ 2*W.scale →
  ∃ (y:A.M.F) (suppLeLog:Finset ℕ) (err:Nat.Primes → ℝ),
    (A.IsFinGenerated y ∧ BinFm.IntStep y ⌊W.logScale3^(W.natural14+5)⌋₊) ∧
    PrimesSmErr d W.rootAck W.natural14 W.natural19 W.scale
      (zilberHeights W.scale W.srScale3) W.matNeZero j z (ResGeo.sm60 z 0) y suppLeLog err
/-- 要求存在y满足有界条件 -/
def LogScaleScale:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (W:RootScale d n)
  (j:Fin n) (z:ℝ), W.logScale3^2 ≤ z → z ≤ 2*W.scale →
  ∃ (y:A.M.F) (B:Finset Nat.Primes),
    A.IsFinGenerated y ∧ BinFm.IntStep y W.hEvenA ∧
    d.D y ≤ (1+W.logScale)*((j:ℕ)+1)*zilberHeights W.scale W.srScale3*z+W.logAck ∧
    (B.card:ℝ) ≤ 2*W.logScale3⁻¹^3*idealNeZero W.scale+2*W.scale^4 ∧
    ∀ P ∈ primes5 W.scale, P ∉ B →
      ∃ E, ZMod2 ((P:ℕ)^n) (fun _:Unit => ResGeo.sm60 z 0) E (W.scale⁻¹^4) ∧
        dist (A.reduceFil P y) (W.matNeZero P E (Pi.single ((), j) 1)) ≤ W.logScale2
/-- 要求LogScale2→LogScaleScale -/
def ScaleH:Prop := LogScale2 → LogScaleScale
namespace RootScale
variable {A:AGG} {d:ArakDeg A} {n:ℕ} (W:RootScale d n)
/-- 用对数控制和 -/
private theorem addLeLog29:11*(n:ℝ)+20 ≤ Real.log W.scale := W.largeAux.hPowBd14.2.1
/-- 线性组合得20≤Real.log W.scale -/
private theorem logBd524:20 ≤ Real.log W.scale := by
  linarith [W.addLeLog29, (n.cast_nonneg:(0:ℝ) ≤ n)]
end RootScale
/-- 选取y满足A.IsFinGenerated -/
theorem hzLogBd:LogScale2 := by
  intro A d n W j z hz hz'
  have ht := W.logBd524
  have hC:(W.natural19:ℝ)*Real.log W.scale ≤ z :=
    (mul_le_mul_of_nonneg_right W.largeAux.hPowBd14.1 (by linarith)).trans (by rw [← sq]; exact hz)
  exact W.log11.exErrLog W.rkRkPos2 j hC hz'
    (ResGeo.sm83 (by linarith [W.largeAux.hJBound])
      (le_trans (sq_nonneg _) hz) 0)
set_option maxRecDepth 4096 in
/-- 由单调性得16*t^k≤J -/
private theorem powLeJ3 {t J:ℝ} {b:ℕ} (ht:20 ≤ t) (hJA:t^(10*(b+30)) ≤ J)
    (k:ℕ) (hk:k+4 ≤ 10*(b+30)):16*t^k ≤ J := by
  have exp148:(16:ℝ) ≤ t^4 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 4]
  calc 16*t^k ≤ t^4*t^k := by gcongr
    _ = t^(k+4) := by ring
    _ ≤ J := (pow_le_pow_right₀ (by linarith) hk).trans hJA
/-- 环化简证zilberHeights的上下界 -/
private theorem powNonneg10 {J t:ℝ} {b:ℕ} {Λ:Finset ℝ}
    (hη:0 < srMem J ∧ srMem J < 1/4) (hmem: ∀ l ∈ Λ, 0 < l ∧ ResGeo.hiEnd (srMem J) l ≤ t^b)
    (hcard:(Λ.card:ℝ) ≤ 2*t^2) :
    0 ≤ zilberHeights J Λ ∧ zilberHeights J Λ ≤ 2*t^2*t^(2*b) := by
  obtain ⟨hValueNonneg_21, hOneBd22⟩ := hη
  have hlo: ∀ l ∈ Λ, 0 ≤ ResGeo.lo (srMem J) l ∧ ResGeo.lo (srMem J) l ≤ t^b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold ResGeo.hiEnd at h1
    unfold ResGeo.lo
    exact ⟨mul_nonneg h0.le (by linarith), le_trans (by gcongr; linarith) h1⟩
  have hWLeD:0 ≤ ResGeo.winMass (srMem J) ∧ ResGeo.winMass (srMem J) ≤ 1 := by
    unfold ResGeo.winMass
    have hpos:0 < 1-srMem J/4 := by linarith
    have hr:0 < (1+srMem J/2)/(1-srMem J/4) := by positivity
    refine ⟨Real.log_nonneg ((one_le_div hpos).2 (by linarith)), ?_⟩
    have h2:(1+srMem J/2)/(1-srMem J/4) ≤ 2 := (div_le_iff₀ hpos).2 (by linarith)
    linarith [Real.log_le_sub_one_of_pos hr]
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) hWLeD.1, ?_⟩
  calc zilberHeights J Λ ≤ Λ.card • (t^b)^2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) hWLeD.2).trans
          (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card:ℝ)*(t^b)^2 := nsmul_eq_mul _ _
    _ ≤ 2*t^2*(t^b)^2 := by gcongr
    _ = 2*t^2*t^(2*b) := by ring
/-- 用J^2控制和 -/
private theorem powBd927 {t J κ z c x:ℝ} {b C:ℕ} (ht:20 ≤ t) (hJA:20 ≤ J)
    (hz0Aux:0 ≤ z) (hz:z ≤ 2*J) (hValueNonneg_22:0 ≤ κ) (hκ:κ ≤ 2*t^2*t^(2*b)) (hx0:0 ≤ x)
    (hx:x+1 ≤ t) (hc:c ≤ t^2) (hC:t^C ≤ J) (hb:t^(10*(b+30)) ≤ J) :
    (1+3 / √t)*(x+1)*κ*z +
      2*t^2*(t^b*t^C+2*c*(t^(b+5))^2) ≤ J^2 := by
  have h3:3 / √t ≤ 1 := by
    rw [div_le_one (by positivity), show (3:ℝ) = √(3^2) by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have e1:(1+3 / √t)*(x+1)*κ*z ≤ 2*t*(2*t^2*t^(2*b))*(2*J) := by
    gcongr
    linarith
  have e2:2*t^2*(t^b*t^C+2*c*(t^(b+5))^2) ≤
      2*t^2*(t^b*J+2*t^2*(t^(b+5))^2) := by
    gcongr
  have k1A := powLeJ3 ht hb (2*b+3) (by omega)
  have k2A := powLeJ3 ht hb (b+2) (by omega)
  have k3 := powLeJ3 ht hb (2*b+14) (by omega)
  have i1A:2*t*(2*t^2*t^(2*b))*(2*J) = 8*t^(2*b+3)*J := by ring
  have i2A:2*t^2*(t^b*J+2*t^2*(t^(b+5))^2) =
      2*t^(b+2)*J+4*t^(2*b+14) := by ring
  nlinarith
/-- 用J⁻¹^4控制指数 -/
private theorem expLePow21 {J z:ℝ} {n p:ℕ} (hJA:20 ≤ J)
    (ht:11*(n:ℝ)+20 ≤ Real.log J) (hz:Real.log J^2 ≤ z) (hp:(p:ℝ) ≤ 2*J^10) :
    2*((p^n:ℕ):ℝ)/Real.exp z ≤ J⁻¹^4 := by
  have hJ0Aux:0 < J := by linarith
  have hn0Aux:(0:ℝ) ≤ n := n.cast_nonneg
  have hp':((p^n:ℕ):ℝ) ≤ J^(11*n) := by
    rw [Nat.cast_pow, pow_mul]
    gcongr
    calc (p:ℝ) ≤ 2*J^10 := hp
      _ ≤ J*J^10 := by gcongr; linarith
      _ = J^11 := by ring
  have hexpAux:J^(11*n+5) ≤ Real.exp z := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hJ0Aux, Real.exp_le_exp]
    push_cast
    nlinarith
  rw [div_le_iff₀ (Real.exp_pos z), ← div_le_iff₀' (by positivity), div_eq_mul_inv, inv_pow,
    inv_inv]
  calc 2*((p^n:ℕ):ℝ)*J^4 ≤ J*J^(11*n)*J^4 := by gcongr; linarith
    _ = J^(11*n+5) := by ring
    _ ≤ Real.exp z := hexpAux
set_option maxRecDepth 4096 in
/-- 清分母估计积的上界 -/
private theorem powBd864 {t J e:ℝ} {b:ℕ} (ht:20 ≤ t) (hb:20 ≤ b)
    (hJA:t^(10*(b+30)) ≤ J) (he0:0 ≤ e) (he:e ≤ J⁻¹^2) :
    2*t^2*(2+t^b*(2*t⁻¹^5) + √(8*t^(b+5)*e)) ≤
      2*t^2*(3+2*t^(b-5)) := by
  have hBernoulliEqBernoulli'EqZeroOfOdd:t^b*(2*t⁻¹^5) = 2*t^(b-5) := by
    rw [← Nat.sub_add_cancel (show 5 ≤ b by omega), pow_add, Nat.add_sub_cancel]
    field_simp
  have k := powLeJ3 ht hJA (b+5) (by omega)
  have hJ1:1 ≤ J := by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := t) (n := b+5) (by linarith)]
  have hs:8*t^(b+5)*e ≤ 1 :=
    calc 8*t^(b+5)*e ≤ J^2*J⁻¹^2 := by gcongr; nlinarith
      _ = 1 := by field_simp
  have := Real.sqrt_le_one.mpr hs
  rw [hBernoulliEqBernoulli'EqZeroOfOdd]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
/-- 用2*T控制积 -/
private theorem filterLeMul5 (S:Finset Nat.Primes) {f:Nat.Primes → ℝ}
    (hf: ∀ P, 0 ≤ f P) {T ε:ℝ} (h: ∑ P ∈ S, f P*Real.log (P:ℕ) ≤ T) :
    ((S.filter fun P => ε < f P).card:ℝ)*ε ≤ 2*T := by
  have diffExp: ∀ P:Nat.Primes, 0 ≤ Real.log (P:ℕ) := fun P => Real.log_natCast_nonneg _
  calc ((S.filter fun P => ε < f P).card:ℝ)*ε
      = 2*((S.filter fun P => ε < f P).card • (ε*(1/2))) := by rw [nsmul_eq_mul]; ring
    _ ≤ 2 * ∑ P ∈ S.filter (fun P => ε < f P), f P*Real.log (P:ℕ) := by
        gcongr
        exact Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (PrimesCard2.logBd26 P.2) (by norm_num) (hf P)
    _ ≤ 2*T := by
        gcongr
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hf P) (diffExp P)).trans h
/-- 改写证(P:ℕ):ℝ的上下界 -/
private theorem powBoundInProof_425P226 {J:ℝ} {P:Nat.Primes}
    (hP:P ∈ primes5 J):J^10 ≤ ((P:ℕ):ℝ) ∧ ((P:ℕ):ℝ) ≤ 2*J^10 := by
  have hP' := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩
/-- 用add_le_add推出LogScaleScale -/
theorem hzErr2:ScaleH := by
  intro hL A d n W j z hz hz'
  obtain ⟨y, suppLeLog, err, ⟨fin, lab⟩, sl⟩ := hL W j z hz hz'
  have hl := W.largeAux
  have ht := W.logBd524
  simp only [RootScale.logScale, RootScale.logAck, RootScale.logScale2,
    RootScale.logScale3] at hz ⊢
  have hJ0Aux:0 < W.scale := by linarith [hl.hJBound]
  have hz0Aux:0 ≤ z := by nlinarith
  have hκ:0 ≤ zilberHeights W.scale W.srScale3 ∧ _ :=
    powNonneg10 (valNonneg19 W.log11.largeAux) W.log11.mem W.log11.card
  have hj:((j:ℕ):ℝ)+1 ≤ Real.log W.scale := by
    have:((j:ℕ):ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    linarith [W.addLeLog29]
  have hH := powBd927 ht hl.hJBound hz0Aux hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj
    hl.hPowBd14.2.2 hl.hPowLeJ_4 hl.hPowLeJ_3
  have hsum := filterLeMul5 (primes5 W.scale) sl.valueNonneg_13
    (T := W.scale^2) (ε := W.scale⁻¹^2)
    (by linarith [sl.height (primes5 W.scale), d.valNonneg4 fin])
  have exp151:(((primes5 W.scale).filter fun P => W.scale⁻¹^2 < err P).card:ℝ) ≤
      2*W.scale^4 :=
    calc _ = (((primes5 W.scale).filter fun P => W.scale⁻¹^2 < err P).card:ℝ) *
          W.scale⁻¹^2*W.scale^2 := by field_simp
      _ ≤ 2*W.scale^2*W.scale^2 := by gcongr
      _ = 2*W.scale^4 := by ring
  have hUnivGtGood:(((primes5 W.scale).filter fun P:Nat.Primes => P.1 ∈ suppLeLog).card:ℝ) ≤
      suppLeLog.card := by
    exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
      (fun P hP => (Finset.mem_filter.1 hP).2) Subtype.val_injective.injOn
  refine ⟨y, (primes5 W.scale).filter fun P => P.1 ∈ suppLeLog ∨ W.scale⁻¹^2 < err P, fin, lab,
    ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    convert h0 using 3
    ring
  · rw [Finset.filter_or]
    exact (Nat.cast_le.2 (Finset.card_union_le _ _)).trans
      (by push_cast; exact add_le_add (hUnivGtGood.trans sl.hCardLeLog) exp151)
  · intro P hP logHt8
    simp only [Finset.mem_filter, hP, true_and, not_or, not_lt] at logHt8
    obtain ⟨h1, h2⟩ := powBoundInProof_425P226 hP
    obtain ⟨E, hE, hMaxEqBy⟩ := zLeExp z ((P:ℕ)^n)
    have hat := (hMaxEqBy hz0Aux).trans (expLePow21 hl.hJBound W.addLeLog29 hz h2)
    exact ⟨E, ⟨hE, hat⟩, (sl.red P h1 h2 logHt8.1 E hE hat).trans
      (powBd864 ht hl.hBBd2 hl.hPowLeJ_3 (sl.valueNonneg_13 P) logHt8.2)⟩
end ExpBd
end
end

/- P.M32193 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- PrLog含rootAck及rkRkPos2 -/
structure PrLog {A:AGG} (d:ArakDeg A) (n:ℕ) where
  rootAck:ℝ
  rkRkPos2:d.NumMap rootAck
  idealNeZero:Finset Nat.Primes
  natural17:ℕ
  real18:ℝ
  hLogBd17: ∀ P ∈ idealNeZero, natural17 ≤ (P:ℕ) ∧ Real.log (P:ℕ) ≤ real18
  lam:ℝ≥0
  κ:ℝ
  κ₁:ℝ
  κ':ℝ
  hValueNonneg_3:0 ≤ κ
  srScale:ℝ
  matNeZero: ∀ P:Nat.Primes, BotCases (p := P) (A.res P) n
  hResE: ∀ P:Nat.Primes, BotCases (p := P) (A.res P) n
  lam16: ∀ P ∈ idealNeZero, SmOnePt (matNeZero P) κ κ₁ lam
  carrier11: ∀ P ∈ idealNeZero, ∀ {σ:Type} [Fintype σ] [DecidableEq σ]
    (E:σ → MSS → ZMod ((P:ℕ)^n)) a (β:σ → (ZMod ((P:ℕ)^n))ˣ),
    LocU (fun ω α => E α ω) → matNeZero P (fun α ω => β α*E α ω) a = matNeZero P E a
  isExact: ∀ P ∈ idealNeZero, PPM.ValMvP (hResE P) κ'
  carrier10: ∀ P ∈ idealNeZero, ∀ {σ:Type} [Fintype σ] [DecidableEq σ]
    (E:σ → MSS → ZMod ((P:ℕ)^n)) (a:σ × Fin n → ℝ≥0),
    LocU (fun ω α => E α ω) → dist (hResE P E a) (matNeZero P E a) ≤ srScale * ∑ q, (a q:ℝ)
  srScale2:ℕ → ℝ → ℝ
  range3: ∀ P ∈ idealNeZero, ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (α γ:σ)
    (a:σ × Fin n → ℝ≥0) (k:ℕ), α ≠ γ → SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
    2*k+8 ≤ natural17 → Ar5 (matNeZero P) κ α γ a k (srScale2 k (∑ q, (a q:ℝ)))
  sizes:Finset ℝ
  hZNonneg: ∀ z ∈ sizes, 0 ≤ z
  hEvenA:ℕ
  logScale:ℝ
  logAck:ℝ
  logScale2:ℝ
  real26:ℝ
  lift:ℝ → Fin n → A.M.F
  lift_spec: ∀ z ∈ sizes, ∀ j:Fin n, A.IsFinGenerated (lift z j) ∧ BinFm.IntStep (lift z j) hEvenA ∧
    d.D (lift z j) ≤ (1+logScale)*((j:ℕ)+1)*κ*z+logAck ∧
    ∀ P ∈ idealNeZero, ∃ E, ZMod2 ((P:ℕ)^n) (fun _:Unit => ResGeo.sm60 z 0) E real26 ∧
      dist (A.reduceFil P (lift z j)) (matNeZero P E (Pi.single ((), j) 1)) ≤ logScale2
  dimCond:ℕ
  ackCondition:ℝ
  η:ℝ
  hOneLeDim:1 ≤ dimCond
  hValuePos_2:0 < η
namespace PrLog
variable {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n)
/-- 定义NumHt3 -/
def NumHt3 (y:A.M.F):Prop := A.IsFinGenerated y ∧ BinFm.IntStep y S.dimCond ∧ d.D y ≤ S.ackCondition
/-- 用积定义rootAck2 -/
def rootAck2:ℝ := 4*(S.ackCondition+S.rootAck*(S.dimCond:ℝ)^2)/S.η
/-- 取值为√(8*S.dimCond*S.η) -/
def dim2:ℝ := √(8*S.dimCond*S.η)
/-- 用积定义lamBinEnt3 -/
def lamBinEnt3 (p:ℝ):ℝ := 4*S.lam * √(Real.binEntropy p+p*(n*S.real18))
/-- 要求PrimesCard2要求存在见证 -/
def PrimesCard2 (m:ℝ) (q:Nat.Primes → Prop):Prop :=
  ∃ B:Finset Nat.Primes, (B.card:ℝ) ≤ m ∧ ∀ P ∈ S.idealNeZero, P ∉ B → q P
end PrLog
variable {A:AGG} {d:ArakDeg A} {n:ℕ}
/-- CardSizes含hPowBd41及natural17 -/
structure CardSizes (S:PrLog d n) (b:ℕ) (J t:ℝ):Prop where
  hPowLeCard:J^9/2 ≤ S.idealNeZero.card
  hPowBd41: ∀ P ∈ S.idealNeZero, J^10 ≤ (P:ℕ) ∧ ((P:ℕ):ℝ) ≤ 2*J^10
  natural17:J^10 ≤ S.natural17
  real18:S.real18 = 11*t
  rootAck:S.rootAck ≤ t^2
  lam:(S.lam:ℝ) = (⌈t^b⌉₊ : ℕ)
  toFunToLex:(S.lam:ℝ)^2/3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1+3/t^2)*S.κ ∧
    S.κ' ≤ 2/5*(S.lam:ℝ)^2
  srScale:0 ≤ S.srScale ∧ S.srScale ≤ √(2*n)*S.lam/t^2
  srScale2: ∀ (k:ℕ) (s:ℝ), k ≤ J → 0 ≤ s → s ≤ J →
    0 ≤ S.srScale2 k s ∧ S.srScale2 k s ≤ n*(S.lam:ℝ)^2/(2*t^2)
  hEvenA:(S.hEvenA:ℝ) ≤ t^(b+5)
  logScale:S.logScale = 3 / √(t)
  logAck:0 ≤ S.logAck ∧ S.logAck ≤ (S.lam:ℝ)^2*J/t^17
  logScale2:S.logScale2 ≤ S.lam*(4/t^3+1/t^5)
  real26:0 ≤ S.real26 ∧ S.real26 ≤ J⁻¹^4
  sizes: ∀ z ∈ S.sizes, t^2 ≤ z ∧ z ≤ 2*J
  dimCond:S.dimCond = ⌊J^(1/4:ℝ)⌋₊
  ackCondition:S.ackCondition = J^3
  η:S.η = J⁻¹^2
end ExpBd
end
end

/- P.M17847 -/
section
noncomputable section
namespace ExpBd
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 要求ScaleCard要求存在见证 -/
def ScaleCard:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (W:RootScale d n)
  (𝔖:Finset ℝ), (∀ z ∈ 𝔖, W.logScale3^2 ≤ z ∧ z ≤ 2*W.scale) →
  100*(n:ℝ)*𝔖.card ≤ W.logScale3^3 →
  ∃ S:PrLog d n, CardSizes S W.natural14 W.scale W.logScale3 ∧ S.sizes = 𝔖 ∧
    S.rootAck = W.rootAck ∧ S.matNeZero = W.matNeZero ∧ S.hResE = W.hResE
/-- 验证多素数提升的ScaleCard -/
def ExpBd38:Prop := PrimesCard7 → LogScaleScale → PrimesScale →
  PrimesScale2 → ScaleSrMemH → ScaleCard
/-- 用L^2*J/t^17控制乘2的积 -/
private theorem powBd640 {t X Y J c L:ℝ} (ht:1 ≤ t) (hX:4*t^19 ≤ X) (hY0Aux:0 ≤ Y)
    (hY:Y ≤ J) (hJA:8*t^31 ≤ J) (hc:c ≤ t^2) (hL:X ≤ L) :
    2*t^2*(X*Y+2*c*(X^2*t^10)) ≤ L^2*J/t^17 := by
  have hClBallMem:0 ≤ X := le_trans (by positivity) hX
  have hJ0Aux:0 ≤ J := le_trans (by positivity) hJA
  rw [le_div_iff₀ (by positivity)]
  have h1:2*t^19*Y ≤ X/2*J := mul_le_mul (by linarith) hY hY0Aux (by linarith)
  have h2:4*c*t^29 ≤ J/2 := by
    have:c*t^29 ≤ t^2*t^29 := mul_le_mul_of_nonneg_right hc (by positivity)
    linarith [show t^2*t^29 = t^31 by ring]
  have h3:X^2 ≤ L^2 := pow_le_pow_left₀ hClBallMem hL 2
  calc 2*t^2*(X*Y+2*c*(X^2*t^10))*t^17
        = X*(2*t^19*Y)+X^2*(4*c*t^29) := by ring
    _ ≤ X*(X/2*J)+X^2*(J/2) := by gcongr
    _ = X^2*J := by ring
    _ ≤ L^2*J := mul_le_mul_of_nonneg_right h3 hJ0Aux
/-- 以乘L的积约束乘2的积 -/
private theorem powBd823 {t L:ℝ} {k:ℕ} (ht:20 ≤ t) (hk:15 ≤ k)
    (hL:t^k*t^5 ≤ L) :
    2*t^2*(3+2*t^k) ≤ L*(4/t^3+1/t^5) := by
  have ht0Aux:0 < t := by linarith
  have h3:t^3 ≤ t^k := pow_le_pow_right₀ (by linarith) (by omega)
  have h6Aux:6*t^2 ≤ t^k := by nlinarith [show t^3 = t*t^2 by ring, sq_nonneg t]
  calc 2*t^2*(3+2*t^k) ≤ 4*t^2*t^k+t^k := by nlinarith
    _ = t^k*t^5*(4/t^3+1/t^5) := by field_simp
    _ ≤ L*(4/t^3+1/t^5) := by gcongr
/-- 构造ScaleCard所需见证 -/
theorem hcardAck:ExpBd38 := by
  intro sizes7 submatAux9 argument14 logHt12 hcard21 A d n W 𝔖 h𝔖 hcard
  have hL:LogScale n W.natural14 W.natural19 W.rootAck W.scale W.logScale3 :=
    W.largeAux
  have ht:(20:ℝ) ≤ W.logScale3 := by linarith [hL.hPowBd14.2.1, (n.cast_nonneg:(0:ℝ) ≤ n)]
  have ht1Aux:1 ≤ W.logScale3 := by linarith
  have htJ: ∀ i ≤ 500, W.logScale3^i ≤ W.scale := fun i hi =>
    (pow_le_pow_right₀ ht1Aux (by have := hL.hBBd2; omega)).trans hL.hPowLeJ_3
  have hJA:(361:ℝ)^2 ≤ W.scale := by
    nlinarith [pow_le_pow_left₀ (by norm_num) ht 4, htJ 4 (by norm_num)]
  have hJ0Aux:0 < W.scale := by linarith
  choose! y B hy using fun z (hz:z ∈ 𝔖) (j:Fin n) => submatAux9 W j z (h𝔖 z hz).1 (h𝔖 z hz).2
  set suppLeLog := 𝔖.biUnion fun z => Finset.univ.biUnion fun j => B z j
  have hCardEqBy_150:(suppLeLog.card:ℝ) ≤ (idealNeZero W.scale:ℝ)/50+W.scale^5 := by
    set X := 2*W.logScale3⁻¹^3*idealNeZero W.scale+2*W.scale^4
    have h1:(suppLeLog.card:ℝ) ≤ 𝔖.card*n*X := by
      calc (suppLeLog.card:ℝ) ≤ ∑ z ∈ 𝔖, ∑ j, ((B z j).card:ℝ) := by
            exact_mod_cast Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
        _ ≤ ∑ z ∈ 𝔖, ∑ _j:Fin n, X :=
            Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (hy z hz j).2.2.2.1
        _ = 𝔖.card*n*X := by simp [mul_assoc]
    have hm:(n:ℝ)*𝔖.card*W.logScale3⁻¹^3 ≤ 1/100 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have hIsEqIdeal:(n:ℝ)*𝔖.card ≤ W.scale/100 := by linarith [htJ 3 (by norm_num)]
    have hP:(0:ℝ) ≤ idealNeZero W.scale := Nat.cast_nonneg _
    calc (suppLeLog.card:ℝ) ≤ 𝔖.card*n*X := h1
      _ = 2*((n*𝔖.card*W.logScale3⁻¹^3)*idealNeZero W.scale) +
          2*((n*𝔖.card)*W.scale^4) := by ring
      _ ≤ 2*(1/100*idealNeZero W.scale)+2*(W.scale/100*W.scale^4) := by gcongr
      _ ≤ (idealNeZero W.scale:ℝ)/50+W.scale^5 := by nlinarith [pow_pos hJ0Aux 5]
  obtain ⟨hMultisetEqDeg, hIcoInclusion⟩ := sizes7 W.scale hJA suppLeLog hCardEqBy_150
  have mem: ∀ P ∈ primes5 W.scale \ suppLeLog, P ∈ primes5 W.scale :=
    fun P hP => (Finset.mem_sdiff.1 hP).1
  have hK := hcard21 W
  have hlam:W.logScale3^W.natural14 ≤ (lePrimes W.natural14 W.scale:ℝ) := Nat.le_ceil _
  refine ⟨{
    rootAck := W.rootAck
    rkRkPos2 := W.rkRkPos2
    idealNeZero := primes5 W.scale \ suppLeLog
    natural17 := ⌈W.scale^10⌉₊
    real18 := 11*W.logScale3
    hLogBd17 := fun P hP => ⟨(hIcoInclusion P (mem P hP)).2.2.1, (hIcoInclusion P (mem P hP)).2.2.2⟩
    lam := lePrimes W.natural14 W.scale
    κ := zilberHeights W.scale W.srScale3
    κ₁ := srMem3 W.scale W.srScale3
    κ' := PPM.zetaA (srMem W.scale) W.srScale3
    hValueNonneg_3 := le_trans (by positivity) hK.1
    srScale := W.srScale
    matNeZero := W.matNeZero
    hResE := W.hResE
    lam16 := fun P hP => (logHt12 W P (mem P hP)).1
    carrier11 := fun P hP => (logHt12 W P (mem P hP)).2.2.2
    isExact := fun P hP => (logHt12 W P (mem P hP)).2.1
    carrier10 := fun P hP => (logHt12 W P (mem P hP)).2.2.1
    srScale2 := W.srScale2
    range3 := fun P hP => (argument14 W).1 P (mem P hP)
    sizes := 𝔖
    hZNonneg := fun z hz => (sq_nonneg _).trans (h𝔖 z hz).1
    hEvenA := W.hEvenA
    logScale := W.logScale
    logAck := W.logAck
    logScale2 := W.logScale2
    real26 := W.scale⁻¹^4
    lift := y
    lift_spec := fun z hz j => by
      obtain ⟨h1, h2, h3, -, h5⟩ := hy z hz j
      refine ⟨h1, h2, h3, fun P hP => h5 P (mem P hP) fun logHt8 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, logHt8⟩⟩
    dimCond := ⌊W.scale^(1/4:ℝ)⌋₊
    ackCondition := W.scale^3
    η := W.scale⁻¹^2
    hOneLeDim := Nat.le_floor <| by
      rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)
    hValuePos_2 := by positivity }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { hPowLeCard := hMultisetEqDeg
      hPowBd41 := fun P hP => ⟨(hIcoInclusion P (mem P hP)).1, (hIcoInclusion P (mem P hP)).2.1⟩
      natural17 := Nat.le_ceil _
      real18 := rfl
      rootAck := hL.hPowBd14.2.2
      lam := NNReal.coe_natCast _
      toFunToLex := by dsimp only; exact_mod_cast hK
      srScale := ?_
      srScale2 := fun k s hk hs0 hs => by dsimp only; exact_mod_cast (argument14 W).2 k s hk hs0 hs
      hEvenA := Nat.floor_le (by positivity)
      logScale := rfl
      logAck := ?_
      logScale2 := ?_
      real26 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      dimCond := rfl
      ackCondition := rfl
      η := rfl }
  · simp only [RootScale.srScale, srMem, NNReal.coe_natCast, RootScale.logScale3]
    exact ⟨by positivity, le_of_eq (by ring)⟩
  · simp only [RootScale.logAck, NNReal.coe_natCast]
    have h0 := W.rkRkPos2.nonneg
    refine ⟨by positivity, ?_⟩
    have hX:4*W.logScale3^19 ≤ W.logScale3^W.natural14 := by
      calc 4*W.logScale3^19 ≤ W.logScale3*W.logScale3^19 := by gcongr; linarith
        _ = W.logScale3^20 := by ring
        _ ≤ W.logScale3^W.natural14 := pow_le_pow_right₀ ht1Aux hL.hBBd2
    have h8Aux:8*W.logScale3^31 ≤ W.scale := by
      calc 8*W.logScale3^31 ≤ W.logScale3*W.logScale3^31 := by gcongr; linarith
        _ = W.logScale3^32 := by ring
        _ ≤ W.scale := htJ 32 (by norm_num)
    convert powBd640 ht1Aux hX (by positivity) hL.hPowLeJ_4 h8Aux hL.hPowBd14.2.2 hlam
      using 2
    ring
  · simp only [RootScale.logScale2, NNReal.coe_natCast]
    have hb := hL.hBBd2
    refine powBd823 ht (by omega) ?_
    rwa [← pow_add, Nat.sub_add_cancel (by omega)]
/-- 选取S满足CardSizes -/
theorem hzDep:ScaleCard :=
  hcardAck (leTransPrimes oneLeLeTrans2)
    (hzErr2 hzLogBd) (logValNonneg partsDep2)
    hPIcc logLarge
end ExpBd
end
end

/- P.M13860 -/
section
open scoped NNReal
noncomputable section
namespace ExpBd
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 用积控制Real.binEntropy -/
private lemma binLeLog3 {q:ℝ} (hq1Aux:q < 1) :
    Real.binEntropy q ≤ q*(Real.log q⁻¹+1) := by
  have hResDistinct:0 < 1-q := sub_pos.2 hq1Aux
  have h:(1-q)*Real.log (1-q)⁻¹ ≤ q :=
    calc (1-q)*Real.log (1-q)⁻¹ ≤ (1-q)*((1-q)⁻¹-1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hResDistinct)) hResDistinct.le
      _ = q := by rw [mul_sub, mul_inv_cancel₀ hResDistinct.ne']; ring
  rw [Real.binEntropy]
  linarith
/-- 要求S.lamBinEnt3 p≤S.lam/t^6 -/
def RootLam:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n)
  (b C:ℕ) (J t:ℝ), CardSizes S b J t → LogScale n b C S.rootAck J t →
  S.rootAck2 ≤ 5*J^5 ∧ S.dim2 ≤ 3*J^(-7/8:ℝ) ∧
    ∀ p:ℝ, 0 ≤ p → p ≤ 2*J^(-1/3:ℝ) → S.lamBinEnt3 p ≤ S.lam/t^6
/-- 推出S.lamBinEnt3 p≤S.lam/t^6 -/
theorem castNonneg3:RootLam := by
  intro A d n S b C J t hS hL
  have hJA:(20:ℝ) ≤ J := hL.hJBound
  have hJ0Aux:(0:ℝ) ≤ J := by linarith
  have ht:(20:ℝ) ≤ t := by linarith [hL.hPowBd14.2.1, (Nat.cast_nonneg n:(0:ℝ) ≤ n)]
  have ht1Aux:(1:ℝ) ≤ t := by linarith
  have hPowEqBy_529:t^500 ≤ J := by
    have hb := hL.hBBd2
    exact (pow_le_pow_right₀ ht1Aux (by omega)).trans hL.hPowLeJ_3
  have ht2Aux:t^2 ≤ J := (pow_le_pow_right₀ ht1Aux (by norm_num)).trans hPowEqBy_529
  set w:ℝ := J^(1/24:ℝ) with hw
  have hw1:1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hwJ:w^24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux]; norm_num
  have hAlgSz5:J^(1/4:ℝ) = w^6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux]; norm_num
  have hMaxEqBy_18:J^(-7/8:ℝ) = (w^21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux, ← Real.rpow_neg hJ0Aux]; norm_num
  have hPowEqLeSelfPow_3:J^(-1/3:ℝ) = (w^8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux, ← Real.rpow_neg hJ0Aux]; norm_num
  have hR:(S.dimCond:ℝ) ≤ w^6 := by
    rw [hS.dimCond, ← hAlgSz5]; exact Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  ·
    have hR2Aux:(S.dimCond:ℝ)^2 ≤ J :=
      calc (S.dimCond:ℝ)^2 ≤ (w^6)^2 := by gcongr
        _ ≤ w^24 := by rw [← pow_mul]; exact pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := hwJ
    have hc:S.rootAck*(S.dimCond:ℝ)^2 ≤ J^2 :=
      calc S.rootAck*(S.dimCond:ℝ)^2 ≤ t^2*(S.dimCond:ℝ)^2 := by
            gcongr; exact hS.rootAck
        _ ≤ J*J := by gcongr
        _ = J^2 := by ring
    rw [PrLog.rootAck2, hS.ackCondition, hS.η, inv_pow, div_inv_eq_mul]
    calc 4*(J^3+S.rootAck*(S.dimCond:ℝ)^2)*J^2
        ≤ 4*(J^3+J^2)*J^2 := by gcongr
      _ ≤ 5*J^5 := by linarith [mul_nonneg (pow_nonneg hJ0Aux 4) (by linarith:(0:ℝ) ≤ J-4)]
  ·
    rw [PrLog.dim2, hS.η, hMaxEqBy_18, ← hwJ]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc 8*(S.dimCond:ℝ)*((w^24)⁻¹)^2 ≤ 9*w^6*((w^24)⁻¹)^2 := by
          gcongr; norm_num
      _ = (3*(w^21)⁻¹)^2 := by field_simp; ring
  ·
    intro p hp0 hp
    rw [hPowEqLeSelfPow_3] at hp
    have hwt:32*t^14 ≤ w^8 := by
      have h3:(32*t^14)^3 ≤ (w^8)^3 :=
        calc (32*t^14)^3 = 32768*t^42 := by ring
          _ ≤ t^4*t^42 := by
            gcongr
            exact (by norm_num:(32768:ℝ) ≤ 20^4).trans (pow_le_pow_left₀ (by norm_num) ht 4)
          _ = t^46 := by ring
          _ ≤ J := (pow_le_pow_right₀ ht1Aux (by norm_num)).trans hPowEqBy_529
          _ = (w^8)^3 := by rw [← hwJ]; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
    have hPowEqU:(32:ℝ) ≤ w^8 := by linarith [one_le_pow₀ (n := 14) ht1Aux]
    set q:ℝ := 2*(w^8)⁻¹ with hq
    have hq0Aux:0 < q := by positivity
    have hq2Aux:q ≤ 2⁻¹ :=
      calc q ≤ 2*(4:ℝ)⁻¹ := by rw [hq]; gcongr; linarith
        _ = 2⁻¹ := by norm_num
    have real60:q⁻¹ ≤ J := by
      rw [hq, mul_inv, inv_inv, ← hwJ]
      linarith [pow_le_pow_right₀ hw1 (show 8 ≤ 24 by norm_num)]
    have hH:Real.binEntropy p ≤ q*(t+1) :=
      calc Real.binEntropy p ≤ Real.binEntropy q :=
            Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans hq2Aux⟩ ⟨hq0Aux.le, hq2Aux⟩ hp
        _ ≤ q*(Real.log q⁻¹+1) := binLeLog3 (by linarith)
        _ ≤ q*(t+1) := by
            gcongr; exact (Real.log_le_log (by positivity) real60).trans hL.logBd7
    have hsum:Real.binEntropy p+p*(n*S.real18) ≤ (1/(4*t^6))^2 := by
      rw [hS.real18]
      have hpn:p*(n*(11*t)) ≤ q*(n*(11*t)) := by gcongr
      have subIff_4:t+1+n*(11*t) ≤ t^2 := by
        linarith [mul_le_mul_of_nonneg_left hL.hPowBd14.2.1 (by linarith:(0:ℝ) ≤ t)]
      have hqt:q*t^2 ≤ (1/(4*t^6))^2 := by
        rw [hq, show (1/(4*t^6))^2 = 1/(16*t^12) by ring,
          le_div_iff₀ (by positivity)]
        calc 2*(w^8)⁻¹*t^2*(16*t^12) = 32*t^14/w^8 := by ring
          _ ≤ 1 := (div_le_one (by positivity)).2 hwt
      linarith [mul_le_mul_of_nonneg_left subIff_4 hq0Aux.le]
    rw [PrLog.lamBinEnt3]
    calc 4*(S.lam:ℝ) * √(Real.binEntropy p+p*(n*S.real18))
        ≤ 4*S.lam*(1/(4*t^6)) := by
          gcongr; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩
      _ = S.lam/t^6 := by field_simp
end ExpBd
end
end

/- P.M89334 -/
section
noncomputable section
namespace ExpBd
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 要求S.PrimesCard2 m' q' -/
def Primes5:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) (m m':ℝ)
  (q q':Nat.Primes → Prop), S.PrimesCard2 m q → m ≤ m' → (∀ P ∈ S.idealNeZero, q P → q' P) →
  S.PrimesCard2 m' q'
/-- 验证多素数提升的S.PrimesCard2 -/
def Primes7:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) (m m':ℝ)
  (q q':Nat.Primes → Prop), S.PrimesCard2 m q → S.PrimesCard2 m' q' →
  S.PrimesCard2 (m+m') fun P => q P ∧ q' P
/-- 定义PrimesCard9 -/
def PrimesCard9:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n)
  {ι:Type} (s:Finset ι) (m:ℝ) (r:ι → Nat.Primes → Prop), (∀ i ∈ s, S.PrimesCard2 m (r i)) →
  S.PrimesCard2 (s.card*m) fun P => ∀ i ∈ s, r i P
/-- 要求存在P使q P -/
def PrimesCard8:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) (m:ℝ)
  (q:Nat.Primes → Prop), S.PrimesCard2 m q → m < S.idealNeZero.card → ∃ P ∈ S.idealNeZero, q P
/-- 要求S.PrimesCard2 0 q -/
def Primes6:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n)
  (q:Nat.Primes → Prop), (∀ P ∈ S.idealNeZero, q P) → S.PrimesCard2 0 q
/-- 定义PrimesLog10 -/
def PrimesLog10:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n)
  (f:Nat.Primes → ℝ) (T ε:ℝ), (∀ P, 0 ≤ f P) → 0 < ε →
  (∀ s:Finset Nat.Primes, ∑ P ∈ s, f P*Real.log (P:ℕ) ≤ T) →
  S.PrimesCard2 (2*T/ε) fun P => f P ≤ ε
/-- 要求多素数提升中传递u条件 -/
def ExpIsUnit2:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (S:PrLog d n) (u:ℤ)
  (T:ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.PrimesCard2 (2*T) fun P => ¬ ((P:ℕ):ℤ) ∣ u ∧ IsUnit (u:ZMod ((P:ℕ)^n))
/-- 推出S.PrimesCard2 m' q' -/
theorem primes3:Primes5 := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ hm hqqAux
  exact ⟨B, hB.trans hm, fun P hP logHt8 => hqqAux P hP (hq P hP logHt8)⟩
/-- 构造S.PrimesCard2所需见证 -/
theorem primesH:Primes7 := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ ⟨B', hB', hq'⟩
  refine ⟨B ∪ B', ?_, fun P hP logHt8 => ?_⟩
  · have:((B ∪ B').card:ℝ) ≤ B.card+B'.card := mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at logHt8
    exact ⟨hq P hP logHt8.1, hq' P hP logHt8.2⟩
/-- 由sum_const推得biUnionUnion -/
theorem biUnionUnion:PrimesCard9 := by
  intro A d n S ι s m r h
  choose! B hB hr using h
  refine ⟨s.biUnion B, ?_, fun P hP logHt8 i hi =>
    hr i hi P hP fun hPi => logHt8 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card:ℝ) ≤ ∑ i ∈ s, ((B i).card:ℝ) := mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card*m := by rw [Finset.sum_const, nsmul_eq_mul]
/-- 选取P使q P -/
theorem cardCast:PrimesCard8 := by
  rintro A d n S m q ⟨B, hB, hq⟩ hm
  have hlt:B.card < S.idealNeZero.card := mod_cast hB.trans_lt hm
  obtain ⟨P, hP, logHt8⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨P, hP, hq P hP logHt8⟩
/-- 化简得S.PrimesCard2 0 q -/
theorem primes4:Primes6 :=
  fun _S _q h => ⟨∅, by simp, fun P hP _ => h P hP⟩
/-- 用2*T/ε控制基数 -/
private theorem filterLeMul7 (s:Finset Nat.Primes) (f:Nat.Primes → ℝ)
    (hf: ∀ P, 0 ≤ f P) {T ε:ℝ} (hε:0 < ε)
    (h: ∑ P ∈ s, f P*Real.log (P:ℕ) ≤ T) :
    ((s.filter fun P => ε < f P).card:ℝ) ≤ 2*T/ε := by
  rw [le_div_iff₀ hε]
  have hsum:(s.filter fun P => ε < f P).card • (ε/2) ≤
      ∑ P ∈ s.filter fun P => ε < f P, f P*Real.log (P:ℕ) :=
    Finset.card_nsmul_le_sum _ _ _ fun P hP => by
      have := APF.Ultralimits.PrimesCard2.logBd26 P.2
      have hP := (Finset.mem_filter.1 hP).2
      nlinarith
  have hsub: ∑ P ∈ s.filter fun P => ε < f P, f P*Real.log (P:ℕ) ≤
      ∑ P ∈ s, f P*Real.log (P:ℕ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (hf P) (Real.log_natCast_nonneg _)
  rw [nsmul_eq_mul] at hsum
  linarith
/-- 构造filterNotLt的见证 -/
theorem filterNotLt:PrimesLog10 := by
  intro A d n S f T ε hf hε hT
  exact ⟨S.idealNeZero.filter fun P => ε < f P,
    filterLeMul7 S.idealNeZero f hf hε (hT S.idealNeZero),
    fun P hP logHt8 => not_lt.1 fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
/-- 用外延性传递u条件 -/
theorem filterPrimes4:ExpIsUnit2 := by
  intro A d n S u T hu logNumberField_3
  refine ⟨S.idealNeZero.filter fun P => ((P:ℕ):ℤ) ∣ u, ?_, fun P hP logHt8 => ?_⟩
  · have hc:(S.idealNeZero.filter fun P:Nat.Primes => ((P:ℕ):ℤ) ∣ u).card ≤
        u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P:Nat.Primes => (P:ℕ)) (fun P hP => ?_)
        fun _ _ _ _ h => Subtype.ext h
      exact Nat.mem_primeFactors.2 ⟨P.2, Int.natCast_dvd.1 (Finset.mem_filter.1 hP).2,
        Int.natAbs_ne_zero.2 hu⟩
    exact (Nat.cast_le.2 hc).trans (APF.Ultralimits.PrimesCard2.prBd hu logNumberField_3)
  · have hnd: ¬ ((P:ℕ):ℤ) ∣ u := fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.isUnit_intCast_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left
end ExpBd
end
end

/- P.M62700 -/
section
namespace ExpBd
/-- 验证多素数提升的ExpBd21 -/
def MaxCard2:Prop :=
  ExpBd21 ∧ ExpBd26 ∧ Max37 ∧ ExpBd14 ∧ ExpBd22 ∧ ExpBd32 ∧
  Card54 ∧ Primes5 ∧ Primes7 ∧ PrimesCard9 ∧ PrimesCard8 ∧
  Primes6 ∧ PrimesLog10 ∧ ExpIsUnit2 ∧ ScaleCard ∧
  RootLam
/-- 构造ExpBd21所需见证 -/
theorem maxCard:MaxCard2 :=
  ⟨absLeLeRight, zeroLtOneTransLe2, max10, absComm2, outZeroLtOne, zpowAbsCast,
    card34, primes3, primesH, biUnionUnion, cardCast,
    primes4, filterNotLt, filterPrimes4, hzDep,
    castNonneg3⟩
end ExpBd
end

/- P.M36416 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.LeIffPrimes
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- PairUpper含b及C -/
structure PairUpper {A:AGG} (d:ArakDeg A) (n:ℕ) where
  b:ℕ
  C:ℕ
  c₀:ℝ
  J:ℝ
  t:ℝ
  hA:d.NumMap c₀
  containsSpecialLinearLog:ExpBd.LogScale n b C c₀ J t
  ζ: ∀ P:Nat.Primes, BotCases (p := P) (A.res P) n
  ζ': ∀ P:Nat.Primes, BotCases (p := P) (A.res P) n
  log11:PrimesResErr d b C J t (cardLI (1/2) (srMem t) (t^b)) ζ
  comapSm3: ∀ P:Nat.Primes, J^10 ≤ (P:ℕ) → (P:ℕ) ≤ 2*J^10 →
    PPM.SideWindows.PrNeZeroSide (srMem t) (cardLI (1/2) (srMem t) (t^b)) (lePrimes b t) (ζ' P) (ζ P)
/-- 由cardLI构造Λ -/
def PairUpper.Λ {A:AGG} {d:ArakDeg A} {n:ℕ} (W:PairUpper d n):Finset ℝ := cardLI (1/2) (srMem W.t) (W.t^W.b)
/-- 要求存在y满足各项条件 -/
def ErrPrimes:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (W:PairUpper d n) (j:Fin n) (z:ℝ),
  W.t^2 ≤ z → z ≤ 2*W.J → ∃ (y:A.M.F) (suppLeLog:Finset ℕ) (err:Nat.Primes → ℝ),
    (A.IsFinGenerated y ∧ BinFm.IntStep y ⌊W.t^(W.b+5)⌋₊) ∧ PrimesSmErr d W.c₀ W.b W.C W.J W.t (zilberHeights W.t W.Λ) W.ζ j z (ResGeo.sm60 z 0) y suppLeLog err
/-- 要求合并商与积的条件 -/
def SrMem:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (W:PairUpper d n),
  ((lePrimes W.b W.t:ℕ):ℝ)^2/3 ≤ zilberHeights W.t W.Λ ∧ zilberHeights W.t W.Λ ≤ PPM.zetaA (srMem W.t) W.Λ ∧
  PPM.zetaA (srMem W.t) W.Λ ≤ (1+3/W.t^2)*zilberHeights W.t W.Λ ∧
  PPM.zetaA (srMem W.t) W.Λ ≤ 2/5*((lePrimes W.b W.t:ℕ):ℝ)^2
namespace PairUpper
variable {A:AGG} {d:ArakDeg A} {n:ℕ} (W:PairUpper d n)
/-- 取值为⌊W.t^(W.b+5)⌋₊ -/
def srMem7:ℕ := ⌊W.t^(W.b+5)⌋₊
/-- 取srMem2为3/√W.t -/
def srMem2:ℝ := 3 / √W.t
/-- 用积定义srCard2 -/
def srCard2:ℝ := 2*W.t^2*(W.t^(W.b+W.C)+2*W.c₀*W.t^(2*W.b+10))
/-- 用积定义srCard -/
def srCard:ℝ := 2*W.t^2*(3+2*W.t^(W.b-5))
/-- 用积定义srCard3 -/
def srCard3:ℝ := √(2*n)*srMem W.t*(lePrimes W.b W.t:ℝ)
/-- 用和定义srCard4 -/
def srCard4 (k:ℕ) (s:ℝ):ℝ := srMem W.t*(n*zilberHeights W.t W.Λ) +
  2*n*k*(2+2*n+n*s)*(W.Λ.card+1)^2*(lePrimes W.b W.t:ℝ)^2 / ⌈W.J^10⌉₊
end PairUpper
/-- 要求存在y满足有界条件 -/
def PrimesMonomial6:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (W:PairUpper d n) (j:Fin n) (z:ℝ),
  W.t^2 ≤ z → z ≤ 2*W.J → ∃ (y:A.M.F) (B:Finset Nat.Primes),
    A.IsFinGenerated y ∧ BinFm.IntStep y W.srMem7 ∧ d.D y ≤ (1+W.srMem2)*((j:ℕ)+1)*zilberHeights W.t W.Λ*z+W.srCard2 ∧
    (B.card:ℝ) ≤ 2*W.t⁻¹^3*idealNeZero W.J+2*W.J^4 ∧
    ∀ P ∈ ExpBd.primes5 W.J, P ∉ B → ∃ E, ExpBd.ZMod2 ((P:ℕ)^n) (fun _:Unit => ResGeo.sm60 z 0) E (W.J⁻¹^4) ∧
      dist (A.reduceFil P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.srCard
/-- 要求ErrPrimes→PrimesMonomial6 -/
def ErrH:Prop := ErrPrimes → PrimesMonomial6
/-- 要求W.srCard4的上下界 -/
def Primes3:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (W:PairUpper d n),
  (∀ P ∈ ExpBd.primes5 W.J, ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (α γ:σ) (a:σ × Fin n → ℝ≥0) (k:ℕ), α ≠ γ →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 2*k+8 ≤ ⌈W.J^10⌉₊ →
    Ar5 (W.ζ P) (zilberHeights W.t W.Λ) α γ a k (W.srCard4 k (∑ q, (a q:ℝ)))) ∧
  ∀ (k:ℕ) (s:ℝ), (k:ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.srCard4 k s ∧ W.srCard4 k s ≤ n*((lePrimes W.b W.t:ℕ):ℝ)^2/(2*W.t^2)
/-- 要求ExpBd.PrNeZero82→Primes3 -/
def PrimesH:Prop := ExpBd.PrNeZero82 → Primes3
/-- 要求核对W.ζ与W.ζ P E a相等 -/
def SrMemSm:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (W:PairUpper d n), ∀ P ∈ ExpBd.primes5 W.J,
  SmOnePt (W.ζ P) (zilberHeights W.t W.Λ) (srMem3 W.t W.Λ) (lePrimes W.b W.t) ∧
  PPM.ValMvP (W.ζ' P) (PPM.zetaA (srMem W.t) W.Λ) ∧
  (∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod ((P:ℕ)^n)) (a:σ × Fin n → ℝ≥0),
    LocU (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.srCard3 * ∑ q, (a q:ℝ)) ∧
  ∀ {σ:Type} [Fintype σ] [DecidableEq σ] (E:σ → MSS → ZMod ((P:ℕ)^n)) a (β:σ → (ZMod ((P:ℕ)^n))ˣ),
    LocU (fun ω α => E α ω) → W.ζ P (fun α ω => β α*E α ω) a = W.ζ P E a
/-- 要求CardSizesH要求存在见证 -/
def CardSizesH:Prop := ∀ {A:AGG} {d:ArakDeg A} {n:ℕ} (W:PairUpper d n) (𝔖:Finset ℝ),
  (∀ z ∈ 𝔖, W.t^2 ≤ z ∧ z ≤ 2*W.J) → 100*(n:ℝ)*𝔖.card ≤ W.t^3 →
  ∃ S:ExpBd.PrLog d n, ExpBd.CardSizes S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.rootAck = W.c₀ ∧ S.matNeZero = W.ζ ∧ S.hResE = W.ζ'
/-- 验证素数误差的CardSizesH -/
def Primes2:Prop := ExpBd.PrimesCard7 → PrimesMonomial6 → Primes3 → SrMemSm → SrMem → CardSizesH
end Arithmetic.E.LeIffPrimes
end
end

/- P.M15264 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.LeIffPrimes.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 选取y满足A.IsFinGenerated -/
theorem hzNonneg:ErrPrimes := by
  intro A d n W j z hz hz'
  have hB := W.containsSpecialLinearLog
  have memComplSingletonIff:(20:ℝ) ≤ W.t := by
    have := hB.hPowBd14.2.1
    have:(0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsq:W.t^2 = W.t*W.t := sq _
  have hCt := mul_le_mul_of_nonneg_right hB.hPowBd14.1 (by linarith:(0:ℝ) ≤ W.t)
  have hC:(W.C:ℝ)*W.t ≤ z := by linarith
  have hJ0Aux:(0:ℝ) ≤ W.J := by linarith [hB.hJBound]
  have hz0Aux:0 ≤ z := by nlinarith
  exact W.log11.exErrLog W.hA j hC hz' (ResGeo.sm83 hJ0Aux hz0Aux 0)
/-- 环化简证线性组合得16*t^k≤J -/
theorem powLeJ2 {t J:ℝ} {b:ℕ} (ht:20 ≤ t) (hpb:t^(10*(b+30)) ≤ J) (k:ℕ)
    (hk:k+4 ≤ 10*(b+30)):16*t^k ≤ J := by
  have exp148:(16:ℝ) ≤ t^4 := by
    have := pow_le_pow_left₀ (by norm_num:(0:ℝ) ≤ 20) ht 4
    norm_num at this
    linarith
  calc 16*t^k ≤ t^4*t^k := mul_le_mul_of_nonneg_right exp148 (by positivity)
    _ = t^(k+4) := by ring
    _ ≤ t^(10*(b+30)) := pow_le_pow_right₀ (by linarith) hk
    _ ≤ J := hpb
/-- 环化简证zilberHeights的上下界 -/
theorem powNonneg6 {t:ℝ} {b:ℕ} {Λ:Finset ℝ} (_ht:0 ≤ t) (hη:0 < srMem t ∧ srMem t < 1/4)
    (hmem: ∀ l ∈ Λ, 0 < l ∧ ResGeo.hiEnd (srMem t) l ≤ t^b) (hcard:(Λ.card:ℝ) ≤ 2*t^2) :
    0 ≤ zilberHeights t Λ ∧ zilberHeights t Λ ≤ 2*t^2*t^(2*b) := by
  obtain ⟨hValueNonneg_21, hOneBd22⟩ := hη
  have hlo: ∀ l ∈ Λ, 0 ≤ ResGeo.lo (srMem t) l ∧ ResGeo.lo (srMem t) l ≤ t^b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold ResGeo.hiEnd at h1
    unfold ResGeo.lo
    refine ⟨mul_nonneg h0.le (by linarith), le_trans ?_ h1⟩
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have hWLeD:0 ≤ ResGeo.winMass (srMem t) ∧ ResGeo.winMass (srMem t) ≤ 1 := by
    unfold ResGeo.winMass
    have hpos:0 < 1-srMem t/4 := by linarith
    have hr1:1 ≤ (1+srMem t/2)/(1-srMem t/4) := by
      rw [one_le_div hpos]; linarith
    have hr2Aux:(1+srMem t/2)/(1-srMem t/4) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨Real.log_nonneg hr1, ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith:(0:ℝ) < (1+srMem t/2)/(1-srMem t/4))
    linarith
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) hWLeD.1, ?_⟩
  calc zilberHeights t Λ ≤ Λ.card • (t^b)^2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) hWLeD.2).trans (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card:ℝ)*(t^b)^2 := nsmul_eq_mul _ _
    _ ≤ 2*t^2*(t^b)^2 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2*t^2*t^(2*b) := by ring
set_option maxRecDepth 4096 in
/-- 用J^2控制和 -/
theorem powBd451 {t J κ z c₀ x:ℝ} {b C:ℕ} (ht:20 ≤ t) (hb:20 ≤ b) (hJA:20 ≤ J) (hz0Aux:0 ≤ z)
    (hz:z ≤ 2*J) (hValueNonneg_22:0 ≤ κ) (hκ:κ ≤ 2*t^2*t^(2*b)) (hx0:0 ≤ x) (hx:x+1 ≤ t)
    (hc0:c₀ ≤ t^2) (hPowLeJ_6:t^C ≤ J) (hpb:t^(10*(b+30)) ≤ J) :
    (1+3 / √t)*(x+1)*κ*z+2*t^2*(t^b*t^C+2*c₀*(t^(b+5))^2) ≤ J^2 := by
  have h9Aux:(3:ℝ) ≤ √t := by
    have: √(9:ℝ) ≤ √t := Real.sqrt_le_sqrt (by linarith)
    rwa [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have h3:3 / √t ≤ 1 := by
    rw [div_le_one (by linarith)]; exact h9Aux
  have e1:(1+3 / √t)*(x+1) ≤ 2*t :=
    mul_le_mul (by linarith) hx (by positivity) (by norm_num)
  have e2 := mul_le_mul e1 hκ hValueNonneg_22 (by positivity)
  have e3A := mul_le_mul e2 hz hz0Aux (by positivity)
  have e4:t^b*t^C ≤ t^b*J := mul_le_mul_of_nonneg_left hPowLeJ_6 (by positivity)
  have e5:2*c₀*(t^(b+5))^2 ≤ 2*t^2*(t^(b+5))^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have e6:2*t^2*(t^b*t^C+2*c₀*(t^(b+5))^2) ≤
      2*t^2*(t^b*J+2*t^2*(t^(b+5))^2) :=
    mul_le_mul_of_nonneg_left (add_le_add e4 e5) (by positivity)
  have i1A:2*t*(2*t^2*t^(2*b))*(2*J) = 8*t^(2*b+3)*J := by ring
  have i2A:2*t^2*(t^b*J+2*t^2*(t^(b+5))^2) =
      2*t^(b+2)*J+4*t^(2*b+14) := by ring
  have hJ0Aux:(0:ℝ) ≤ J := by linarith
  have k1A := mul_le_mul_of_nonneg_right (powLeJ2 ht hpb (2*b+3) (by omega)) hJ0Aux
  have k2A := mul_le_mul_of_nonneg_right (powLeJ2 ht hpb (b+2) (by omega)) hJ0Aux
  have k3 := powLeJ2 ht hpb (2*b+14) (by omega)
  have hJJ:4*J ≤ J^2 := by nlinarith
  have hsq:J^2 = J*J := sq J
  linarith
/-- 用T控制积 -/
theorem filterLeT (S:Finset Nat.Primes) (f:Nat.Primes → ℝ) (hf: ∀ P, 0 ≤ f P) {T ε:ℝ}
    (h: ∑ P ∈ S, f P*Real.log ((P:ℕ):ℝ) ≤ T) :
    ((S.filter fun P => ε < f P).card:ℝ)*(ε*(1/2)) ≤ T := by
  classical
  calc _ = (S.filter fun P => ε < f P).card • (ε*(1/2)) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ P ∈ S.filter (fun P => ε < f P), f P*Real.log ((P:ℕ):ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (PrimesCard2.logBd26 P.2) (by norm_num) (hf P)
    _ ≤ ∑ P ∈ S, f P*Real.log ((P:ℕ):ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (hf P) (Real.log_natCast_nonneg _)
    _ ≤ T := h
/-- 环化简证清分母得c≤2*J^4 -/
theorem cLePow {c J:ℝ} (hJA:0 < J) (h:c*(J⁻¹^2*(1/2)) ≤ J^2):c ≤ 2*J^4 := by
  have e:c = c*(J⁻¹^2*(1/2))*(2*J^2) := by
    field_simp
  rw [e]
  calc _ ≤ J^2*(2*J^2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2*J^4 := by ring
/-- 清分母时用J⁻¹^4控制指数 -/
theorem expLePow7 {J t z:ℝ} {n p:ℕ} (hJA:20 ≤ J) (diffExp:Real.log J ≤ t) (ht:11*(n:ℝ)+20 ≤ t)
    (hz:t^2 ≤ z) (hp:(p:ℝ) ≤ 2*J^10) :
    2*(((p^n:ℕ)):ℝ)/Real.exp z ≤ J⁻¹^4 := by
  have hJ0Aux:0 < J := by linarith
  have hn0Aux:(0:ℝ) ≤ n := Nat.cast_nonneg n
  have hExpEqExpLog:Real.exp (Real.log J) = J := Real.exp_log hJ0Aux
  have hSumMemRange:(((p^n:ℕ)):ℝ) ≤ J^(11*n) := by
    push_cast
    have hZMod9:2*J^10 ≤ J^11 := by
      rw [show J^11 = J*J^10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (p:ℝ)^n ≤ (2*J^10)^n := pow_le_pow_left₀ (by positivity) hp n
      _ ≤ (J^11)^n := pow_le_pow_left₀ (by positivity) hZMod9 n
      _ = J^(11*n) := by rw [← pow_mul]
  have hX:2*(((p^n:ℕ)):ℝ)*J^4 ≤ Real.exp z := by
    calc 2*(((p^n:ℕ)):ℝ)*J^4 ≤ J*J^(11*n)*J^4 := by
          gcongr
          linarith
      _ = J^(11*n+5) := by ring
      _ = Real.exp (((11*n+5:ℕ):ℝ)*Real.log J) := by rw [Real.exp_nat_mul, hExpEqExpLog]
      _ ≤ Real.exp z := by
          rw [Real.exp_le_exp]
          push_cast
          have:(11*(n:ℝ)+5)*Real.log J ≤ t*t :=
            mul_le_mul (by linarith) diffExp (Real.log_nonneg (by linarith)) (by linarith)
          nlinarith
  rw [div_le_iff₀ (Real.exp_pos z)]
  calc 2*(((p^n:ℕ)):ℝ) = J⁻¹^4*(2*(((p^n:ℕ)):ℝ)*J^4) := by
        field_simp
    _ ≤ J⁻¹^4*Real.exp z := mul_le_mul_of_nonneg_left hX (by positivity)
set_option maxRecDepth 4096 in
/-- 清分母估计积的上界 -/
theorem powBd401 {t J e:ℝ} {b:ℕ} (ht:20 ≤ t) (hb:20 ≤ b) (hpb:t^(10*(b+30)) ≤ J)
    (he0:0 ≤ e) (he:e ≤ J⁻¹^2) :
    2*t^2*(2+t^b*(2*t⁻¹^5) + √(8*t^(b+5)*e)) ≤ 2*t^2*(3+2*t^(b-5)) := by
  have ht0Aux:0 < t := by linarith
  have hBernoulliEqBernoulli'EqZeroOfOdd:t^b*(2*t⁻¹^5) = 2*t^(b-5) := by
    have:t^b = t^(b-5)*t^5 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    field_simp
  have k4 := powLeJ2 ht hpb (b+5) (by omega)
  have hp1:(1:ℝ) ≤ t^(b+5) := one_le_pow₀ (by linarith)
  have hJA:1 ≤ J := by linarith
  have hJJ:J ≤ J^2 := by nlinarith
  have hJ2:8*t^(b+5) ≤ J^2 := by linarith
  have hs:8*t^(b+5)*e ≤ 1 := by
    calc 8*t^(b+5)*e ≤ J^2*J⁻¹^2 := mul_le_mul hJ2 he he0 (by positivity)
      _ = 1 := by field_simp
  have hsq1: √(8*t^(b+5)*e) ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  rw [hBernoulliEqBernoulli'EqZeroOfOdd]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
open Classical in
/-- 用h0推出PrimesMonomial6 -/
theorem hzErr:ErrH := by
  intro srMem2 A d n W j z hz hz'
  obtain ⟨y, suppLeLog, err, ⟨fin, lab⟩, sl⟩ := srMem2 W j z hz hz'
  have hB := W.containsSpecialLinearLog
  simp only [PairUpper.srMem2, PairUpper.srCard2, PairUpper.srCard, PairUpper.srMem7]
  have hn0Aux:(0:ℝ) ≤ n := Nat.cast_nonneg n
  have hLog12:(20:ℝ) ≤ W.t := by linarith [hB.hPowBd14.2.1]
  have hJ0Aux:0 < W.J := by linarith [hB.hJBound]
  have hz0Aux:0 ≤ z := by nlinarith
  have hκ:0 ≤ zilberHeights W.t W.Λ ∧ zilberHeights W.t W.Λ ≤ 2*W.t^2*W.t^(2*W.b) :=
    powNonneg6 (by linarith) (valNonneg19 W.log11.largeAux) W.log11.mem W.log11.card
  have hj:((j:ℕ):ℝ)+1 ≤ W.t := by
    have:((j:ℕ):ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [hB.hPowBd14.2.1]
  have hH := powBd451 hLog12 hB.hBBd2 hB.hJBound hz0Aux hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj hB.hPowBd14.2.2
    hB.hPowLeJ_4 hB.hPowLeJ_3
  have hD := d.valNonneg4 fin
  have hsum: ∑ P ∈ ExpBd.primes5 W.J, err P*Real.log ((P:ℕ):ℝ) ≤ W.J^2 := by
    linarith [sl.height (ExpBd.primes5 W.J)]
  have hM2 := cLePow hJ0Aux (filterLeT (ExpBd.primes5 W.J) err sl.valueNonneg_13 (ε := W.J⁻¹^2) hsum)
  have hB1:(((ExpBd.primes5 W.J).filter fun P:Nat.Primes => P.1 ∈ suppLeLog).card:ℝ) ≤ suppLeLog.card := by
    have hsub:((ExpBd.primes5 W.J).filter fun P:Nat.Primes => P.1 ∈ suppLeLog).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        suppLeLog := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hP).2
    exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
  refine ⟨y, (ExpBd.primes5 W.J).filter fun P => P.1 ∈ suppLeLog ∨ W.J⁻¹^2 < err P, fin, lab, ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    have q1A:W.t^W.b*W.t^W.C = W.t^(W.b+W.C) := by ring
    have q2A:(W.t^(W.b+5))^2 = W.t^(2*W.b+10) := by ring
    rw [q1A, q2A] at h0
    exact h0
  · have hsub:((ExpBd.primes5 W.J).filter fun P => P.1 ∈ suppLeLog ∨ W.J⁻¹^2 < err P) ⊆
        ((ExpBd.primes5 W.J).filter fun P:Nat.Primes => P.1 ∈ suppLeLog) ∪ ((ExpBd.primes5 W.J).filter fun P => W.J⁻¹^2 < err P) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hP.2 with h | h
      · exact Or.inl ⟨hP.1, h⟩
      · exact Or.inr ⟨hP.1, h⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc':(((ExpBd.primes5 W.J).filter fun P => P.1 ∈ suppLeLog ∨ W.J⁻¹^2 < err P).card:ℝ) ≤
        (((ExpBd.primes5 W.J).filter fun P:Nat.Primes => P.1 ∈ suppLeLog).card:ℝ) +
          (((ExpBd.primes5 W.J).filter fun P => W.J⁻¹^2 < err P).card:ℝ) := by exact_mod_cast hc
    linarith [sl.hCardLeLog]
  · intro P hP logHt8
    have hnot: ¬ (P.1 ∈ suppLeLog ∨ W.J⁻¹^2 < err P) := fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
    push Not at hnot
    have qParam5 := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
    have h1:W.J^10 ≤ ((P:ℕ):ℝ) := Nat.ceil_le.1 qParam5.1
    have h2:((P:ℕ):ℝ) ≤ 2*W.J^10 := (Nat.le_floor_iff (by positivity)).1 qParam5.2
    have:NeZero ((P:ℕ)^n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    obtain ⟨E, squarefree10, hMaxEqBy⟩ := zLeExp z ((P:ℕ)^n)
    have submoduleZMod_124 := (hMaxEqBy hz0Aux).trans (expLePow7 hB.hJBound hB.logBd7 hB.hPowBd14.2.1 hz h2)
    refine ⟨E, by unfold ExpBd.ZMod2; exact ⟨squarefree10, submoduleZMod_124⟩, ?_⟩
    exact (sl.red P h1 h2 hnot.1 E squarefree10 submoduleZMod_124).trans
      (powBd401 hLog12 hB.hBBd2 hB.hPowLeJ_3 (sl.valueNonneg_13 P) hnot.2)
end Arithmetic.E.LeIffPrimes.PairUpper
end
end

/- P.M68042 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.LeIffPrimes.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 用L^2*J/t^17控制乘2的积 -/
theorem powBd206 (t X Y J c L:ℝ) (t1:1 ≤ t) (hX:4*t^19 ≤ X) (hY0Aux:0 ≤ Y) (hY:Y ≤ J)
    (hJA:8*t^31 ≤ J) (_hc0:0 ≤ c) (hc:c ≤ t^2) (hL:X ≤ L) :
    2*t^2*(X*Y+2*c*(X*X*t^10)) ≤ L^2*J/t^17 := by
  have evalEqAbove:0 < t := by linarith
  have hPowEqPowPos_8:0 < t^17 := pow_pos evalEqAbove 17
  have xNeZeroIsHomogeneousXNotMem:0 ≤ X := le_trans (by positivity) hX
  have J0A:0 ≤ J := le_trans (by positivity) hJA
  rw [le_div_iff₀ hPowEqPowPos_8]
  have a1:2*t^19*X*Y ≤ X*X*J/2 := by
    have h1:2*t^19*Y ≤ X/2*J := mul_le_mul (by linarith) hY hY0Aux (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 xNeZeroIsHomogeneousXNotMem]
  have a2:4*c*t^29*X*X ≤ X*X*J/2 := by
    have h2:4*c*t^29 ≤ J/2 := by
      have:c*t^29 ≤ t^2*t^29 := mul_le_mul_of_nonneg_right hc (by positivity)
      have e:t^2*t^29 = t^31 := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg xNeZeroIsHomogeneousXNotMem xNeZeroIsHomogeneousXNotMem)]
  have a3:X*X ≤ L^2 := by rw [sq]; exact mul_le_mul hL hL xNeZeroIsHomogeneousXNotMem (xNeZeroIsHomogeneousXNotMem.trans hL)
  calc 2*t^2*(X*Y+2*c*(X*X*t^10))*t^17
        = 2*t^19*X*Y+4*c*t^29*X*X := by ring
    _ ≤ X*X*J := by linarith
    _ ≤ L^2*J := mul_le_mul_of_nonneg_right a3 J0A
/-- 以乘L的积约束乘2的积 -/
theorem powBd237 (t L:ℝ) (k:ℕ) (hTBd5:20 ≤ t) (hk:15 ≤ k) (hL:t^k*t^5 ≤ L) :
    2*t^2*(3+2*t^k) ≤ L*(4/t^3+1/t^5) := by
  have evalEqAbove:0 < t := by linarith
  have q:0 ≤ 4/t^3+1/t^5 := by positivity
  have e:t^k*t^5*(4/t^3+1/t^5) = 4*t^2*t^k+t^k := by
    field_simp
  have idealA2:6*t^2 ≤ t^k := by
    have h3:t^3 ≤ t^k := pow_le_pow_right₀ (by linarith) (by omega)
    have e3A:t^3 = t*t^2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hTBd5 (sq_nonneg t)]
  calc 2*t^2*(3+2*t^k) ≤ t^k*t^5*(4/t^3+1/t^5) := by rw [e]; nlinarith
    _ ≤ L*(4/t^3+1/t^5) := mul_le_mul_of_nonneg_right hL q
set_option maxRecDepth 4096 in
/-- 用sum_le_sum推出CardSizesH -/
theorem castNonnegLog:Primes2 := by
  intro sizes7 isInt182 sizes6 hZImpl hK A d n W 𝔖 h𝔖 hc
  have hB := W.containsSpecialLinearLog
  have hTBd5:(20:ℝ) ≤ W.t := by
    have h := hB.hPowBd14.2.1
    have:(0:ℝ) ≤ n := Nat.cast_nonneg n
    show (20:ℝ) ≤ W.t
    linarith
  have t0:0 ≤ W.t := by linarith
  have t1:1 ≤ W.t := by linarith
  have tpos:0 < W.t := by linarith
  have tb:W.t^(10*(W.b+30)) ≤ W.J := hB.hPowLeJ_3
  have fromRowsEqMul: ∀ i:ℕ, i ≤ 500 → W.t^i ≤ W.J := fun i hi =>
    (pow_le_pow_right₀ t1 (by have := hB.hBBd2; omega)).trans tb
  have hNameA:0 < W.J := by have := hB.hJBound; linarith
  have hJ1:1 ≤ W.J := by have := hB.hJBound; linarith
  have hPowEqBy_84:(361:ℝ)^2 ≤ W.J := by
    have h4:(20:ℝ)^4 ≤ W.t^4 := pow_le_pow_left₀ (by norm_num) hTBd5 4
    have := fromRowsEqMul 4 (by norm_num)
    norm_num at h4 ⊢
    linarith
  have hPow88:W.t^2 ≤ 2*W.J := by have := fromRowsEqMul 2 (by norm_num); linarith
  have hPow93:W.t^3 ≤ W.J := fromRowsEqMul 3 (by norm_num)
  have F: ∀ (z:ℝ) (j:Fin n), ∃ (y:A.M.F) (B:Finset Nat.Primes), W.t^2 ≤ z ∧ z ≤ 2*W.J →
      (A.IsFinGenerated y ∧ BinFm.IntStep y W.srMem7 ∧ d.D y ≤ (1+W.srMem2)*((j:ℕ)+1)*zilberHeights W.t W.Λ*z+W.srCard2 ∧
      (B.card:ℝ) ≤ 2*W.t⁻¹^3*idealNeZero W.J+2*W.J^4 ∧
      ∀ P ∈ ExpBd.primes5 W.J, P ∉ B → ∃ E, ExpBd.ZMod2 ((P:ℕ)^n) (fun _:Unit => ResGeo.sm60 z 0) E (W.J⁻¹^4) ∧
        dist (A.reduceFil P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.srCard) := by
    intro z j
    by_cases hz:W.t^2 ≤ z ∧ z ≤ 2*W.J
    · obtain ⟨y, B, h⟩ := isInt182 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := isInt182 W j (W.t^2) le_rfl hPow88
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B hyBAux using F
  set Ball:Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j:Fin n => B z j with padicNormA
  have hBallEqBy_2:(Ball.card:ℝ) ≤ (idealNeZero W.J:ℝ)/50+W.J^5 := by
    set X:ℝ := 2*W.t⁻¹^3*idealNeZero W.J+2*W.J^4 with hX
    have h1:Ball.card ≤ ∑ z ∈ 𝔖, ∑ j:Fin n, (B z j).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
    have h2:(((∑ z ∈ 𝔖, ∑ j:Fin n, (B z j).card:ℕ)):ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j:Fin n, X := by
      push_cast
      exact Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (hyBAux z j (h𝔖 z hz)).2.2.2.1
    have h3:(∑ z ∈ 𝔖, ∑ _j:Fin n, X) = (𝔖.card:ℝ)*n*X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have addBd7:W.t^3*W.t⁻¹^3 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ tpos.ne', one_pow]
    have hPowEqPowNonneg_3:0 ≤ W.t⁻¹^3 := pow_nonneg (inv_nonneg.2 t0) 3
    have e1:(n:ℝ)*𝔖.card*W.t⁻¹^3 ≤ 1/100 := by
      calc (n:ℝ)*𝔖.card*W.t⁻¹^3 ≤ (W.t^3/100)*W.t⁻¹^3 :=
            mul_le_mul_of_nonneg_right (by linarith) hPowEqPowNonneg_3
        _ = (W.t^3*W.t⁻¹^3)/100 := by ring
        _ = 1/100 := by rw [addBd7]
    have hIsEqIdeal:(n:ℝ)*𝔖.card ≤ W.J/100 := by linarith
    have e2:(n:ℝ)*𝔖.card*(2*W.J^4) ≤ W.J/100*(2*W.J^4) :=
      mul_le_mul_of_nonneg_right hIsEqIdeal (by positivity)
    have hP0:(0:ℝ) ≤ idealNeZero W.J := Nat.cast_nonneg _
    have e3A := mul_le_mul_of_nonneg_right e1 hP0
    have Gcd2:0 ≤ W.J^5 := by positivity
    calc (Ball.card:ℝ) ≤ (𝔖.card:ℝ)*n*X := by
          rw [← h3]; exact le_trans (by exact_mod_cast h1) h2
      _ = 2*((n:ℝ)*𝔖.card*W.t⁻¹^3*idealNeZero W.J)+(n:ℝ)*𝔖.card*(2*W.J^4) := by
          rw [hX]; ring
      _ ≤ (idealNeZero W.J:ℝ)/50+W.J^5 := by nlinarith
  obtain ⟨hcard, hIcoInclusion⟩ := sizes7 W.J hPowEqBy_84 Ball hBallEqBy_2
  have hsub: ∀ P ∈ ExpBd.primes5 W.J \ Ball, P ∈ ExpBd.primes5 W.J := fun P hP => (Finset.mem_sdiff.1 hP).1
  have hl:((lePrimes W.b W.t:ℝ≥0):ℝ) = ((lePrimes W.b W.t:ℕ):ℝ) := NNReal.coe_natCast _
  have hlam:W.t^W.b ≤ ((lePrimes W.b W.t:ℕ):ℝ) := Nat.le_ceil _
  have hKW := hK W
  have c0:0 ≤ W.c₀ := W.hA.nonneg
  refine ⟨{
    rootAck := W.c₀
    rkRkPos2 := W.hA
    idealNeZero := ExpBd.primes5 W.J \ Ball
    natural17 := ⌈W.J^10⌉₊
    real18 := 11*W.t
    hLogBd17 := fun P hP => ⟨(hIcoInclusion P (hsub P hP)).2.2.1, (hIcoInclusion P (hsub P hP)).2.2.2.trans (by linarith [hB.logBd7])⟩
    lam := (lePrimes W.b W.t:ℝ≥0)
    κ := zilberHeights W.t W.Λ
    κ₁ := srMem3 W.t W.Λ
    κ' := PPM.zetaA (srMem W.t) W.Λ
    hValueNonneg_3 := le_trans (by positivity) hKW.1
    srScale := W.srCard3
    matNeZero := W.ζ
    hResE := W.ζ'
    lam16 := fun P hP => (hZImpl W P (hsub P hP)).1
    carrier11 := by
      intro P hP
      exact (hZImpl W P (hsub P hP)).2.2.2
    isExact := fun P hP => (hZImpl W P (hsub P hP)).2.1
    carrier10 := by
      intro P hP
      exact (hZImpl W P (hsub P hP)).2.2.1
    srScale2 := W.srCard4
    range3 := by
      intro P hP
      exact (sizes6 W).1 P (hsub P hP)
    sizes := 𝔖
    hZNonneg := fun z hz => le_trans (pow_nonneg t0 2) (h𝔖 z hz).1
    hEvenA := W.srMem7
    logScale := W.srMem2
    logAck := W.srCard2
    logScale2 := W.srCard
    real26 := W.J⁻¹^4
    lift := y
    lift_spec := by
      intro z hz j
      obtain ⟨h1, h2, h3, -, h5⟩ := hyBAux z j (h𝔖 z hz)
      refine ⟨h1, h2, h3, fun P hP => h5 P (hsub P hP) fun logHt8 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, logHt8⟩⟩
    dimCond := ⌊W.J^(1/4:ℝ)⌋₊
    ackCondition := W.J^3
    η := W.J⁻¹^2
    hOneLeDim := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    hValuePos_2 := pow_pos (inv_pos.2 hNameA) 2 }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { hPowLeCard := hcard
      hPowBd41 := fun P hP => ⟨(hIcoInclusion P (hsub P hP)).1, (hIcoInclusion P (hsub P hP)).2.1⟩
      natural17 := Nat.le_ceil _
      real18 := rfl
      rootAck := hB.hPowBd14.2.2
      lam := ?_
      toFunToLex := ?_
      srScale := ?_
      srScale2 := ?_
      hEvenA := Nat.floor_le (pow_nonneg t0 _)
      logScale := rfl
      logAck := ?_
      logScale2 := ?_
      real26 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      dimCond := rfl
      ackCondition := rfl
      η := rfl }
  · show ((lePrimes W.b W.t:ℝ≥0):ℝ) = ((⌈W.t^W.b⌉₊ : ℕ):ℝ)
    rw [hl]
  · show ((lePrimes W.b W.t:ℝ≥0):ℝ)^2/3 ≤ zilberHeights W.t W.Λ ∧ zilberHeights W.t W.Λ ≤ PPM.zetaA (srMem W.t) W.Λ ∧
      PPM.zetaA (srMem W.t) W.Λ ≤ (1+3/W.t^2)*zilberHeights W.t W.Λ ∧
      PPM.zetaA (srMem W.t) W.Λ ≤ 2/5*((lePrimes W.b W.t:ℝ≥0):ℝ)^2
    rw [hl]
    exact hKW
  · show 0 ≤ W.srCard3 ∧ W.srCard3 ≤ √(2*n)*((lePrimes W.b W.t:ℝ≥0):ℝ)/W.t^2
    rw [hl]
    unfold PairUpper.srCard3 srMem
    refine ⟨by positivity, le_of_eq ?_⟩
    show √(2*n)*W.t⁻¹^2*((lePrimes W.b W.t:ℕ):ℝ) =
      √(2*n)*((lePrimes W.b W.t:ℕ):ℝ)/W.t^2
    ring
  · intro k s hk hs0 hs
    show 0 ≤ W.srCard4 k s ∧ W.srCard4 k s ≤ n*((lePrimes W.b W.t:ℝ≥0):ℝ)^2/(2*W.t^2)
    rw [hl]
    exact (sizes6 W).2 k s hk hs0 hs
  · show 0 ≤ W.srCard2 ∧ W.srCard2 ≤ ((lePrimes W.b W.t:ℝ≥0):ℝ)^2*W.J/W.t^17
    rw [hl]
    have eA:W.srCard2 = 2*W.t^2*(W.t^W.b*W.t^W.C+2*W.c₀*(W.t^W.b*W.t^W.b*W.t^10)) := by
      unfold PairUpper.srCard2
      ring
    rw [eA]
    refine ⟨by positivity, ?_⟩
    have hX:4*W.t^19 ≤ W.t^W.b := by
      have memComplSingletonIff:W.t^20 ≤ W.t^W.b := pow_le_pow_right₀ t1 (by have := hB.hBBd2; omega)
      have memComplSingletonIff_6 := pow_nonneg t0 19
      calc 4*W.t^19 ≤ 20*W.t^19 := by linarith
        _ ≤ W.t*W.t^19 := mul_le_mul_of_nonneg_right hTBd5 memComplSingletonIff_6
        _ = W.t^20 := by ring
        _ ≤ W.t^W.b := memComplSingletonIff
    have hPowEqLeSelfPow_3:8*W.t^31 ≤ W.J := by
      have h32 := fromRowsEqMul 32 (by norm_num)
      have h31 := pow_nonneg t0 31
      calc 8*W.t^31 ≤ 20*W.t^31 := by linarith
        _ ≤ W.t*W.t^31 := mul_le_mul_of_nonneg_right hTBd5 h31
        _ = W.t^32 := by ring
        _ ≤ W.J := h32
    exact powBd206 W.t (W.t^W.b) (W.t^W.C) W.J W.c₀ _ t1 hX (pow_nonneg t0 _) hB.hPowLeJ_4 hPowEqLeSelfPow_3 c0 hB.hPowBd14.2.2 hlam
  · show W.srCard ≤ ((lePrimes W.b W.t:ℝ≥0):ℝ)*(4/W.t^3+1/W.t^5)
    rw [hl]
    unfold PairUpper.srCard
    have hBernoulliEqBernoulli'EqZeroOfOdd:5 ≤ W.b := by have := hB.hBBd2; omega
    refine powBd237 W.t _ (W.b-5) hTBd5 (by have := hB.hBBd2; omega) ?_
    rw [← pow_add, Nat.sub_add_cancel hBernoulliEqBernoulli'EqZeroOfOdd]
    exact hlam
end Arithmetic.E.LeIffPrimes.PairUpper
end
end

/- P.M28769 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.LeIffPrimes.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 改写合并上取整与积的条件 -/
private theorem powBd376 {J:ℝ} (_hJA:0 ≤ J) {P:Nat.Primes} (hP:P ∈ ExpBd.primes5 J) :
    ⌈J^10⌉₊ ≤ (P:ℕ) ∧ J^10 ≤ ((P:ℕ):ℝ) ∧ ((P:ℕ):ℝ) ≤ 2*J^10 := by
  have hP':(P:ℕ) ∈ (Finset.Icc ⌈J^10⌉₊ ⌊2*J^10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩
/-- 清分母证和的上下界 -/
private theorem cardNonneg4 (n k t J lam L zilberHeights card s P:ℝ) (hn:0 ≤ n) (hnt:n ≤ t) (ht:20 ≤ t) (hJA:20 ≤ J)
    (hPowLeJ_8:t^7 ≤ J) (hL:0 ≤ L) (hLLeLam:L ≤ lam)
    (real51: |zilberHeights-(1-(1/2:ℝ)^2)/2*L^2| ≤ 3*(t⁻¹^2)*L^2)
    (hc0:0 ≤ card) (hc:card ≤ 2*t^2) (hk0Aux:0 ≤ k) (hk:k ≤ J) (hs0:0 ≤ s) (hs:s ≤ J)
    (hP:J^10 ≤ P) :
    0 ≤ t⁻¹^2*(n*zilberHeights)+2*n*k*(2+2*n+n*s)*(card+1)^2*lam^2/P ∧
    t⁻¹^2*(n*zilberHeights)+2*n*k*(2+2*n+n*s)*(card+1)^2*lam^2/P ≤ n*lam^2/(2*t^2) := by
  have t0:0 < t := by linarith
  have J0A:0 < J := by linarith
  have P0:0 < P := lt_of_lt_of_le (by positivity) hP
  have hValuePos_3:0 ≤ t⁻¹^2 := by positivity
  have hOneBd26:t⁻¹^2 ≤ 1/400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2:L^2 ≤ lam^2 := pow_le_pow_left₀ hL hLLeLam 2
  rw [abs_le] at real51
  have hLBd2:t⁻¹^2*L^2 ≤ 1/400*L^2 := mul_le_mul_of_nonneg_right hOneBd26 (sq_nonneg L)
  have row2:0 ≤ zilberHeights := by nlinarith [sq_nonneg L]
  have hLamEqSqNonneg:zilberHeights ≤ 2/5*lam^2 := by nlinarith [sq_nonneg L]
  have xNeZeroIsHomogeneousXNotMem:0 ≤ 2+2*n+n*s := by positivity
  have hX:2+2*n+n*s ≤ 3*t*J := by
    have:n*s ≤ t*J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have hcomapA:card+1 ≤ 3*t^2 := by nlinarith
  have hC:(card+1)^2 ≤ (3*t^2)^2 := pow_le_pow_left₀ (by linarith) hcomapA 2
  set Q := 2*k*(2+2*n+n*s)*(card+1)^2 with hQEqAdd
  have LatticeSubmoduleCondition:0 ≤ Q := by positivity
  have hQ:Q ≤ 2*J*(3*t*J)*(3*t^2)^2 := by
    have a1:2*k ≤ 2*J := by linarith
    have a2:2*k*(2+2*n+n*s) ≤ 2*J*(3*t*J) := mul_le_mul a1 hX xNeZeroIsHomogeneousXNotMem (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have hPowEqBy_15:(1080:ℝ) ≤ J^7 := by
    have:(20:ℝ)^7 ≤ J^7 := pow_le_pow_left₀ (by norm_num) hJA 7
    norm_num at this ⊢
    linarith
  have hQP:Q*(10*t^2) ≤ P := by
    have e1:Q*(10*t^2) ≤ 2*J*(3*t*J)*(3*t^2)^2*(10*t^2) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2:2*J*(3*t*J)*(3*t^2)^2*(10*t^2) = 540*t^7*J^2 := by ring
    have e3A:540*t^7*J^2 ≤ 540*J*J^2 := by
      have := mul_le_mul_of_nonneg_right hPowLeJ_8 (sq_nonneg J)
      nlinarith
    have e4:540*J*J^2 ≤ J^10 := by
      have:J^10 = J^7*J^3 := by ring
      rw [this]
      have h3:0 ≤ J^3 := by positivity
      nlinarith
    linarith
  have A0A:0 ≤ n*lam^2 := by positivity
  have hCardEqLam:2*n*k*(2+2*n+n*s)*(card+1)^2*lam^2/P = n*lam^2*(Q/P) := by
    rw [hQEqAdd]; ring
  have MvPolynomialIccCondition:Q/P ≤ 1/(10*t^2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have T2A:n*lam^2*(Q/P) ≤ n*lam^2*(1/(10*t^2)) := mul_le_mul_of_nonneg_left MvPolynomialIccCondition A0A
  have T1:t⁻¹^2*(n*zilberHeights) ≤ t⁻¹^2*(n*(2/5*lam^2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLamEqSqNonneg hn) hValuePos_3
  have hsum:t⁻¹^2*(n*(2/5*lam^2))+n*lam^2*(1/(10*t^2)) = n*lam^2/(2*t^2) := by
    field_simp
    ring
  have hLamEqMulNonneg_3:0 ≤ n*lam^2*(Q/P) := mul_nonneg A0A (div_nonneg LatticeSubmoduleCondition P0.le)
  rw [hCardEqLam]
  constructor
  · have:0 ≤ t⁻¹^2*(n*zilberHeights) := mul_nonneg hValuePos_3 (mul_nonneg hn row2)
    linarith
  · linarith
/-- 用trans_le推出Primes3 -/
theorem logPowBd:PrimesH := by
  intro evalEval14 A d n W
  have hB := W.containsSpecialLinearLog
  have hT := W.log11
  have hJA:(0:ℝ) ≤ W.J := by linarith [hB.hJBound]
  have hη := valNonneg19 hT.largeAux
  obtain ⟨𝒥, msSet35, -⟩ := hT.matNeZero
  have hl: ∀ x ∈ W.Λ, 0 < x ∧ ResGeo.hiEnd (srMem W.t) x ≤ ((lePrimes W.b W.t:ℕ):ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast logBd17)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k hNeA ha hk
    obtain ⟨hc, h1, h2⟩ := powBd376 hJA hP
    obtain ⟨hCNImpl, hζ⟩ := msSet35 P h1 h2
    have coreA:2*k+8 ≤ (P:ℕ) := hk.trans hc
    have key := evalEval14 hNeA a ha k (P:ℕ) (A.res P) (srMem W.t) W.Λ (𝒥 P h1 h2) ((lePrimes W.b W.t:ℕ):ℝ) hCNImpl hη.1 hη.2
      hl coreA
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos:(0:ℝ) < (⌈W.J^10⌉₊ : ℝ) := by
      have:(0:ℝ) < W.J^10 := by have := hB.hJBound; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum:0 ≤ 2*(n:ℝ)*k*(2+2*n+n * ∑ q, (a q:ℝ))*(W.Λ.card+1)^2 *
        ((lePrimes W.b W.t:ℕ):ℝ)^2 := by positivity
    have hdivAux:2*(n:ℝ)*k*(2+2*n+n * ∑ q, (a q:ℝ))*(W.Λ.card+1)^2 *
        ((lePrimes W.b W.t:ℕ):ℝ)^2/((P:ℕ):ℝ) ≤ 2*(n:ℝ)*k*(2+2*n+n * ∑ q, (a q:ℝ)) *
        (W.Λ.card+1)^2*((lePrimes W.b W.t:ℕ):ℝ)^2/(⌈W.J^10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e:W.srCard4 k (∑ q, (a q:ℝ)) = srMem W.t*(n*zilberHeights W.t W.Λ)+2*(n:ℝ)*k *
        (2+2*n+n * ∑ q, (a q:ℝ))*(W.Λ.card+1)^2*((lePrimes W.b W.t:ℕ):ℝ)^2/(⌈W.J^10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl hdivAux) _
  · intro k s hk hs0 hs
    have ht:11*(n:ℝ)+20 ≤ W.t := hB.hPowBd14.2.1
    have hn:(0:ℝ) ≤ n := Nat.cast_nonneg n
    have hLog12:(20:ℝ) ≤ W.t := by linarith
    have hPowLeJ_8:W.t^7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.hBBd2; omega)) hB.hPowLeJ_3
    have hL:0 < W.t^W.b := by positivity
    have hsq := rangeBdNonneg (θ := 1/2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard:(W.Λ.card:ℝ) ≤ 2*W.t^2 := hT.card
    have hP:W.J^10 ≤ (⌈W.J^10⌉₊ : ℝ) := Nat.le_ceil _
    have := cardNonneg4 n k W.t W.J ((lePrimes W.b W.t:ℕ):ℝ) (W.t^W.b) (zilberHeights W.t W.Λ) W.Λ.card s
      (⌈W.J^10⌉₊ : ℝ) hn (by linarith) hLog12 hB.hJBound hPowLeJ_8 hL.le logBd17 hsq (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this
end Arithmetic.E.LeIffPrimes.PairUpper
end
end

/- P.M78325 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.LeIffPrimes.PairUpper.ZetaCarrier
open APF APF.Ultralimits APF.Ultralimits.BddDeg
/-- 推出(1+η)^2*(3/8+3*η)≤2/5 -/
theorem powBd415 {η:ℝ} (h0:0 ≤ η) (h1:η ≤ 1/400):(1+η)^2*(3/8+3*η) ≤ 2/5 := by
  have e2:η*η ≤ η/400 := by nlinarith
  have e3A:η*η*η ≤ η/400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith
/-- 清分母合并商与积的条件 -/
theorem logTpos:SrMem := by
  intro A d n W
  have hB := W.containsSpecialLinearLog
  have hTBd5:(20:ℝ) ≤ W.t := by
    have h := hB.hPowBd14.2.1
    have:(0:ℝ) ≤ 11*(n:ℝ) := by positivity
    linarith
  have tpos:0 < W.t := by linarith
  have b1A:1 ≤ W.b := by have := hB.hBBd2; omega
  have hη:srMem W.t = (W.t^2)⁻¹ := by
    show W.t⁻¹^2 = _
    rw [inv_pow]
  have hSrMem3:0 < srMem W.t := by rw [hη]; positivity
  have hSrEqSimp:srMem W.t*W.t^2 = 1 := by rw [hη]; field_simp
  have hLog80:(400:ℝ) ≤ W.t^2 := by nlinarith
  have hSrEqLeMul:srMem W.t ≤ 1/400 := by nlinarith [mul_le_mul_of_nonneg_left hLog80 hSrMem3.le]
  have hSrMem2:srMem W.t < 1/4 := by linarith
  have hLogEqBy_66:(20:ℝ) ≤ W.t^W.b := by
    have := pow_le_pow_right₀ (by linarith:(1:ℝ) ≤ W.t) b1A
    rw [pow_one] at this
    linarith
  have hLog81:0 < W.t^W.b := by linarith
  have hs := rangeBdNonneg (θ := 1/2) (η := srMem W.t) (L := W.t^W.b) (by norm_num) (by norm_num)
    hSrMem3 hSrMem2 hLog81
  have hmem := memPosMem (θ := 1/2) (η := srMem W.t) (L := W.t^W.b) (by norm_num) (by norm_num)
    hSrMem3 hSrMem2 hLog81
  have hΛ: ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := PPM.SideWindows.sumBd18 hSrMem3 hSrMem2 hΛ
  have hk:zilberHeights W.t W.Λ = ∑ l ∈ cardLI (1/2) (srMem W.t) (W.t^W.b),
      ResGeo.lo (srMem W.t) l^2*ResGeo.winMass (srMem W.t) := rfl
  have real48:PPM.zetaA (srMem W.t) W.Λ = PPM.zetaA (srMem W.t)
      (cardLI (1/2) (srMem W.t) (W.t^W.b)) := rfl
  rw [← hk] at hs
  replace hX:zilberHeights W.t W.Λ ≤ PPM.zetaA (srMem W.t) W.Λ ∧
      PPM.zetaA (srMem W.t) W.Λ ≤ (1+srMem W.t)^2*zilberHeights W.t W.Λ := hX
  have hLogEqBd:W.t^W.b ≤ ((lePrimes W.b W.t:ℕ):ℝ) := logBd17
  have hLogEqCeilLtAddOne:((lePrimes W.b W.t:ℕ):ℝ) < W.t^W.b+1 := Nat.ceil_lt_add_one hLog81.le
  set L := W.t^W.b with hL
  set K := zilberHeights W.t W.Λ with hK
  set X := PPM.zetaA (srMem W.t) W.Λ with hAlgEqEval
  set η := srMem W.t with antidiagonalTuple5
  set lam := ((lePrimes W.b W.t:ℕ):ℝ) with hlam
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have hPowEqSqNonneg:η*L^2 ≤ L^2/400 := by nlinarith [sq_nonneg L]
  have hPow134:3/8*L^2-3*η*L^2 ≤ K := by nlinarith
  have hSideE:K ≤ (3/8+3*η)*L^2 := by nlinarith
  have valueNeZero_21:0 ≤ lam := by positivity
  have hLam18:lam^2 ≤ (L+1)^2 := by nlinarith
  have L1:(L+1)^2 ≤ 441/400*L^2 := by nlinarith
  have one:lam^2/3 ≤ K := by nlinarith
  have K0:0 ≤ K := le_trans (by positivity) one
  have powLeAck_5:(1+η)^2 ≤ 1+3*η := by nlinarith
  have three:X ≤ (1+3/W.t^2)*K := by
    have e:3/W.t^2 = 3*η := by
      show 3/W.t^2 = 3*η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right powLeAck_5 K0)
  have four:X ≤ 2/5*lam^2 := by
    have a := mul_le_mul_of_nonneg_left hSideE (sq_nonneg (1+η))
    have b := mul_le_mul_of_nonneg_right (powBd415 hSrMem3.le hSrEqLeMul) (sq_nonneg L)
    have c:L^2 ≤ lam^2 := by rw [sq, sq]; exact mul_le_mul hLogEqBd hLogEqBd hLog81.le valueNeZero_21
    have a':(1+η)^2*((3/8+3*η)*L^2) = (1+η)^2*(3/8+3*η)*L^2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩
end Arithmetic.E.LeIffPrimes.PairUpper.ZetaCarrier
end
end

/- P.M33051 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.LeIffPrimes.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 改写证(P:ℕ):ℝ的上下界 -/
private theorem powBd480 {J:ℝ} (_hJA:0 ≤ J) {P:Nat.Primes} (hP:P ∈ ExpBd.primes5 J) :
    J^10 ≤ ((P:ℕ):ℝ) ∧ ((P:ℕ):ℝ) ≤ 2*J^10 := by
  have hP':(P:ℕ) ∈ (Finset.Icc ⌈J^10⌉₊ ⌊2*J^10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩
/-- 环化简，将ζ值化为W.ζ P E a -/
theorem powLog:SrMemSm := by
  intro A d n W P hP
  have hJA:(0:ℝ) ≤ W.J := by linarith [W.containsSpecialLinearLog.hJBound]
  obtain ⟨h, h'⟩ := powBd480 hJA hP
  obtain ⟨𝒥, msSet35, -⟩ := W.log11.matNeZero
  have eq := (msSet35 P h h').2
  have B := W.comapSm3 P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact sumMem5 (𝒥 P h h') (lePrimes W.b W.t) (valNonneg19 W.log11.largeAux) fun x hx =>
      ⟨(W.log11.mem x hx).1, (W.log11.mem x hx).2.trans (by exact_mod_cast logBd17)⟩
  · refine (B.opTgt E a hE).trans (le_of_eq ?_)
    simp only [PairUpper.srCard3]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE
end Arithmetic.E.LeIffPrimes.PairUpper
end
end

/- P.M54950 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo RMA
open APF.ResGeo.TranscendentalEval (exMvIdeal lab)
open Arithmetic.Reg (srA sumEv srMem erA val5)
open Arithmetic.E.DnsEstimates (Coeff2)
/-- 用和定义max5 -/
def max5 (n:ℕ):ℕ := 84*n+94+ExpBd.max18 2000 n
/-- 验证剩余界的Reg.resLog -/
def MaxLog:Prop := ∀ {A:AGG} (d:ArakDeg A), d.NumMap 2000 → ∀ (n:ℕ) (J t:ℝ), 0 < n →
  10^6*((ExpBd.max18 2000 n:ℝ)+1)^3 ≤ t → t^(max5 n*530) ≤ J → 5*(2*Real.log J+4)^n ≤ √t →
  Reg.resLog d (fun p _ _ _ 𝒥 => PPM.LamSm (p := p) 𝒥) n 10 2 (max5 n) (max5 n*530) J t
/-- 取sum11为⌈t^7⌉₊ -/
def sum11 (t:ℝ):ℕ := ⌈t^7⌉₊
/-- 按条件分段定义ncardCard -/
def ncardCard {k:ℕ} (v:Fin k):ℝ≥0 := if (v:ℕ) < 2 then 1 else 1/2
/-- 取disjointUnionA为2+sum11 t/2 -/
def disjointUnionA (t:ℝ):ℝ≥0 := 2+sum11 t/2
/-- 用积定义sum22 -/
def sum22 (η l:ℝ):ℝ := lo η l*(hiEnd η l-lo η l)
/-- 用积定义sum16 -/
def sum16 (η l:ℝ) (j:ℕ):ℝ := lo η l * √((2*j+1)*winMass η)
/-- 用和定义sum36 -/
def sum36 (t η l ν e r:ℝ):ℝ := sum22 η l/(ν-1)+4*e+sum11 t*e^2/ν+r*(sum11 t+2)
/-- 取ar22为t⁻¹^5/√t -/
def ar22 (t:ℝ):ℝ := t⁻¹^5 / √t
/-- 要求ParTest含par及width -/
structure ParTest (p n:ℕ) (t η l:ℝ):Prop where
  par:ResGeo.WinOK p η l
  width:η = t⁻¹^2
  facBd:10^6 ≤ t
  order:(n:ℝ) ≤ t
  pow:t^20 ≤ l
section Prime
variable {p:ℕ} [Fact p.Prime] [NeZero p]
/-- 要求合并差与积的条件 -/
def SumDist (V:ResGG p) (t η l ν:ℝ) (q:ℤ → V.M.F):Prop := ∀ σ, radius (q σ) = ν ∧ (q σ).mom1 = 0 ∧
  ∀ g, g = hZImpl p (fun v:Fin ⌈l⌉₊ => ((v:ℕ):ℤ)+1) (fun v => q (((v:ℕ):ℤ)+1)) σ →
    (⌈l⌉₊ * ν)^2-2 * ⌈l⌉₊ * sum22 η l ≤ radius g^2 ∧ dist g ((⌈l⌉₊ : ℝ≥0) • q σ) ≤ 3*l/t
/-- 由lab构造evNIdl -/
def evNIdl {W:ResGG p} {n:ℕ} {l η:ℝ} (T:TowerConstsAux W n l η) (j:ℕ) (E₁ E₂:MSS → ZMod (p^n)) (σ:ℤ):W.M.F :=
  lab T j 1 (isHomMap E₁ E₂ σ) E₂
end Prime
/-- 用差控制radius y/2-e^2/c -/
def PrNeZero55:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {V:ResGG p} (x y:V.M.F) (e c:ℝ), dist y x ≤ e →
  0 < c → c/2+e ≤ radius x → radius y/2-e^2/c ≤ radius x-dist ((1/2:ℝ≥0) • y) x
/-- 要求存在γ满足有界条件 -/
def PrNeZero14:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {V:ResGG p} {n:ℕ} {t η l ν:ℝ} {q:ℤ → V.M.F},
  ParTest p n t η l → 2 ≤ ν → SumDist V t η l ν q → ∃ (γ:ℤ → V.M.F) (μ:ℝ), ∀ σ, radius (γ σ) = μ ∧
    dist (γ σ) (q σ) ≤ 3/t ∧ ∀ a:Fin (sum11 t+2) → V.M.F, (∀ v, (a v).mom1 = 0) →
      μ*(∑ v, (μ-dist (a v) (γ (exMvIdeal _ v)))-sum22 η l/(ν-1)) ≤ cPair (hZImpl p (exMvIdeal _) a σ) (γ σ)
/-- 用sum36控制求和 -/
def PrNeZero71:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {V:ResGG p} {n:ℕ} {t η l ν r e r₀:ℝ} {q:ℤ → V.M.F}
  (y a:Fin (sum11 t+2) → V.M.F) (σ:ℤ), ParTest p n t η l → 10 ≤ ν → SumDist V t η l ν q → e ≤ ν/5 →
  (∀ v, radius (y v) = r ∧ dist (y v) (q (exMvIdeal _ v)) ≤ e-1 ∧ (a v).mom1 = 0 ∧ dist (a v) (ncardCard v • y v) ≤ r₀) →
  ∑ v, radius (a v)-radius (hZImpl p (exMvIdeal _) a σ) ≤ sum36 t η l ν e (2*r₀)
/-- 用k*r控制距离 -/
def PrNeZero56:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {V:ResGG p} {k:ℕ} (z:Fin (k+2) → V.M.F) (r:ℝ)
  (σ:ℤ), k+2 ≤ p → (∀ v:Fin (k+2), 2 ≤ (v:ℕ) → radius (z v) ≤ r) → dist (hZImpl p (exMvIdeal _) z σ) (APF.RMA.box (z 0) (z 1)) ≤ k*r
/-- 验证剩余界的ParTest -/
def PrNeZero:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {sm29:ResGG p} {n j:ℕ} {t η l:ℝ} (S:DenseD sm29 n l η)
  {E₁ E₂:MSS → ZMod (p^n)}, ParTest p n t η l → j < n → LocU (pairV E₁ E₂) →
  SumDist S.W t η l (sum16 η l j) (evNIdl S.T j E₁ E₂) ∧
    SumDist sm29 t η l (sum16 η l j) fun σ => S.evalEqZero2 (evNIdl S.T j E₁ E₂ σ)
/-- 验证剩余界的ResGeo.WinOK -/
def PrNeZero48:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {sm29:ResGG p} {n j:ℕ} {η l:ℝ} (S:DenseD sm29 n l η),
  ResGeo.WinOK p η l → Coeff2 S → j < n → Le (S.T.G j) (S.T.G (j+1)) ∧
    (CtrEqv fun E => (APF.RMA.box (S.T.G (j+1) E) (S.T.G j E))) ∧
    Le (fun E => (APF.RMA.box (S.T.G (j+1) E) (S.T.G j E))) fun E => (APF.RMA.box (S.T.G (j+1) E) (S.T.G j E))
/-- 验证差满足cPair -/
def PrNeZero38:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {sm29:ResGG p} {n j:ℕ} {η l:ℝ} (S:DenseD sm29 n l η)
  {E₁ E₂:MSS → ZMod (p^n)} (σ:ℤ), ResGeo.WinOK p η l → Coeff2 S → j < n → LocU (pairV E₁ E₂) →
  cPair (evNIdl S.T j E₁ E₂ σ) (APF.RMA.box (evNIdl S.T j E₁ E₂ 0) (evNIdl S.T j E₁ E₂ (-1))) = 2*sum16 η l j^2-lo η l^2*winMass η ∧
    dist (APF.RMA.box (evNIdl S.T j E₁ E₂ 0) (evNIdl S.T j E₁ E₂ (-1))) ((2:ℝ≥0) • evNIdl S.T j E₁ E₂ σ)^2 = 2*lo η l^2*winMass η
/-- 用积控制距离 -/
def PrNeZero59:Prop := ∀ {p:ℕ} [Fact p.Prime] [NeZero p] {sm29:ResGG p} {n j:ℕ} {t η l:ℝ} (S:DenseD sm29 n l η)
  {E₁ E₂:MSS → ZMod (p^n)} (σ:ℤ), ParTest p n t η l → Coeff2 S → j < n → LocU (pairV E₁ E₂) →
  dist ((disjointUnionA t)⁻¹ • hZImpl p (exMvIdeal (sum11 t+2)) (fun v => ncardCard v • evNIdl S.T j E₁ E₂ (exMvIdeal _ v)) σ)
    (evNIdl S.T j E₁ E₂ σ) ≤ 3*lo η l*(ar22 t+t⁻¹^8)
/-- 定义SumH -/
def SumH:Prop := ∀ {p n j:ℕ} {t η l ε:ℝ}, ParTest p n t η l → j < n → 0 ≤ ε → ε ≤ 2*t⁻¹^5 →
  10 ≤ sum16 η l j ∧ lo η l*ε+6 ≤ sum16 η l j/5 ∧
    (sum16 η l j+lo η l*ε+14)*sum36 t η l (sum16 η l j) (lo η l*ε+6) 9 ≤
      (1+3 / √t)*lo η l^2*winMass η
/-- 要求SrTest含阶数及exponent -/
structure SrTest [K:srA] (n:ℕ) (s:Sc):Prop where
  order:1 ≤ n
  exponent:20 ≤ K.al
  ok:srA.SrLam s
/-- 验证剩余界的ParTest -/
def SrSm6:Prop := ∀ [srA.{0}] {n:ℕ} {s:Sc} [Reg.Bd (n:ℝ)] [Reg.Bd ((10:ℕ):ℝ)], SrTest n s →
  ∀ p:sm12 10 s.J, ParTest p.1 n (sumEv s) (srMem s) s.lam
/-- 验证和满足d.NumMap -/
def SrAr7:Prop := ∀ [srA.{0}] {A:AGG} {d:ArakDeg A} {C:ℝ} {n j:ℕ} {s:Sc} [Reg.Bd (n:ℝ)]
  [Reg.Bd ((10:ℕ):ℝ)] [Reg.Bd C] {𝒮:Arithmetic.Reg.FamA A n 10 s} {ε₁ ε₂ D₁ D₂:ℝ}
  (U:Arithmetic.Reg.IndepH d 𝒮 j (sum11 (sumEv s)+2) 1 ε₁ ε₂ D₁ D₂), d.NumMap C → SrTest n s → j < n →
  D₁ ≤ s.J^2/2 → D₂ ≤ s.J^2/2 → ∃ (y z:Fin (sum11 (sumEv s)+2) → A.M.F) (R:ℕ) (r:ℝ), (R:ℝ) ≤ s.lam^2 ∧
    (∀ v, A.IsFinGenerated (z v) ∧ BinFm.IntStep (z v) R ∧ |(z v).mom1| ≤ 2 ∧ radius (y v) = r ∧ dist (z v) (ncardCard v • y v) ≤ 2 ∧
      dist (z v).negShift (ncardCard v • y v) ≤ 2) ∧
    ∑ v, d.D (z v) ≤ disjointUnionA (sumEv s)*(lo (srMem s) s.lam*(D₁+D₂+s.lam^5)) ∧
    EvalGtNcard (ε₁+ε₂+s.tiA 1) fun p => ∀ v,
      dist (A.reduceFil p.1 (y v)) ((𝒮 p).evalEqZero2 (U.x p v)) ≤ lo (srMem s) s.lam*(ε₁+ε₂)+5
/-- 验证和满足d.NumMap -/
def SrMonomial:Prop := ∀ [srA.{0}] {A:AGG} {d:ArakDeg A} {C:ℝ} {s:Sc} [Reg.Bd ((10:ℕ):ℝ)] [Reg.Bd C]
  {k:ℕ} (z:Fin k → A.M.F) (R Q:ℕ) (hf: ∀ v, A.IsFinGenerated (z v)) (hz: ∀ v, BinFm.IntStep (z v) R), d.NumMap C →
  srA.SrLam s → 1 ≤ Q → (k:ℝ) ≤ s.lam → (R:ℝ) ≤ s.lam^2 → Real.log Q ≤ 2*s.J → ∑ v, d.D (z v) ≤ s.J^4 →
  EvalGtNcard (2*s.tiA 1) fun p:sm12 10 s.J => ∀ x:Fin k → (A.res p.1).M.F,
    dist (A.reduceFil p.1 ((TranscendentalEval.dExtIff z R hf hz).rHBd (atTopElim (Q, 1))))
      (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (exMvIdeal k) x Q) ≤ ∑ v, dist (A.reduceFil p.1 (z v)) (x v)+1
/-- 验证积满足d.NumMap -/
def SrAr13:Prop := ∀ [srA.{0}] {A:AGG} {d:ArakDeg A} {C:ℝ} {n j Q:ℕ} {s:Sc} [Reg.Bd (n:ℝ)]
  [Reg.Bd ((10:ℕ):ℝ)] [Reg.Bd C] {𝒮:Arithmetic.Reg.FamA A n 10 s} {ε₁ ε₂ D₁ D₂:ℝ}
  (U:Arithmetic.Reg.IndepH d 𝒮 j (sum11 (sumEv s)+2) 1 ε₁ ε₂ D₁ D₂), d.NumMap C → SrTest n s → j < n → 1 ≤ Q →
  Real.log Q ≤ 2*s.J → ε₁ ≤ erA s 5 → ε₂ ≤ erA s 5 → D₁ ≤ s.J^2/2 → D₂ ≤ s.J^2/2 → ∃ h,
    IsRat d h (s.lam^4) (disjointUnionA (sumEv s)*lo (srMem s) s.lam*(D₁+D₂+val5 s*Real.log Q+s.lam^21)) ∧
    EvalGtNcard (ε₁+ε₂+3*s.tiA 1) fun p => dist (A.reduceFil p.1 h)
      ((𝒮 p).evalEqZero2 (hZImpl p.1 (exMvIdeal _) (fun v => ncardCard v • U.x p v) Q)) ≤ disjointUnionA (sumEv s)*(lo (srMem s) s.lam*(ε₁+ε₂)+14)
/-- 验证和满足d.NumMap -/
def SrAr11:Prop := ∀ [srA.{0}] {A:AGG} {d:ArakDeg A} {C:ℝ} {n j Q:ℕ} {s:Sc} [Reg.Bd (n:ℝ)]
  [Reg.Bd ((10:ℕ):ℝ)] [Reg.Bd C] {𝒮:Arithmetic.Reg.FamA A n 10 s} {ε₁ ε₂ D₁ D₂:ℝ}
  (U:Arithmetic.Reg.IndepH d 𝒮 j (sum11 (sumEv s)+2) 1 ε₁ ε₂ D₁ D₂), d.NumMap C → SrTest n s →
  (∀ p, Coeff2 (𝒮 p)) → j < n → 1 ≤ Q → Real.log Q ≤ 2*s.J → ε₁ ≤ erA s 5 → ε₂ ≤ erA s 5 → D₁ ≤ s.J^2/2 →
  D₂ ≤ s.J^2/2 → ∃ w, IsRat d w (s.lam^4) (D₁+D₂+val5 s*Real.log Q+s.lam^21) ∧
    EvalGtNcard (ε₁+ε₂+3*s.tiA 1) fun p => dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2
      (APF.RMA.box ((𝒮 p).T.ValMvPH j 1 (isHomMap (U.E₁ p) (U.E₂ p) Q)) ((𝒮 p).T.G j (U.E₂ p)))) ≤ ε₁+ε₂+7/2*ar22 (sumEv s)
/-- 定义SrAr10 -/
def SrAr10:Prop := ∀ [srA.{0}] {A:AGG} {d:ArakDeg A} {C:ℝ} {n j:ℕ} {s:Sc} [Reg.Bd (n:ℝ)]
  [Reg.Bd ((10:ℕ):ℝ)] [Reg.Bd C] (𝒮:Arithmetic.Reg.FamA A n 10 s) (z ε₁ ε₂ D₁ D₂:ℝ), d.NumMap C →
  SrTest n s → (∀ p, Coeff2 (𝒮 p)) → j < n → 30*s.logSubIff n 10 ≤ z → z ≤ 2*s.J → ε₁ ≤ erA s 5 → ε₂ ≤ erA s 5 →
  D₁ ≤ s.J^2/2 → D₂ ≤ s.J^2/2 →
  Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.G (j+1)) (z/2+s.logSubIff n 10) ε₁ D₁ →
  Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) (z-Real.log (expSubIff z)) ε₂ D₂ →
  Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.G (j+1)) z (ε₁+ε₂+4*ar22 (sumEv s))
    (D₁+D₂+val5 s*Real.log (expSubIff z)+s.lam^219)
/-- 定义SrAr12 -/
def SrAr12:Prop := ∀ [_K:srA.{0}] {A:AGG} {d:ArakDeg A} {C:ℝ} {n:ℕ} {s:Sc} [Reg.Bd (n:ℝ)]
  [Reg.Bd ((10:ℕ):ℝ)] [Reg.Bd C] (𝒮:Arithmetic.Reg.FamA A n 10 s), d.NumMap C → DnsEstimates.NatAbsMin n 6 s →
  (∀ p, Coeff2 (𝒮 p)) → ∀ j ≤ n, ∀ z:ℝ, s.logSubIff n 10 ≤ z → z ≤ 30*s.logSubIff n 10 →
  Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z (2*erA s 6) (s.lam^256)
/-- 定义SrAr9 -/
def SrAr9:Prop := ∀ [_K:srA.{0}] {A:AGG} {d:ArakDeg A} {C:ℝ} {n:ℕ} {s:Sc} [Reg.Bd (n:ℝ)]
  [Reg.Bd ((10:ℕ):ℝ)] [Reg.Bd C] (𝒮:Arithmetic.Reg.FamA A n 10 s), d.NumMap C → DnsEstimates.NatAbsMin n 6 s →
  (∀ p, Coeff2 (𝒮 p)) → 5*(2*Real.log s.J+4)^n ≤ √(sumEv s) → ∀ j ≤ n, ∀ z:ℝ, 10*s.logSubIff n 10 ≤ z →
  z ≤ 2*s.J → Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z
    ((5*(2*Real.log s.J+4)^j-4)*ar22 (sumEv s))
    (val5 s*j*z+(2*(2*Real.log s.J+4)^j-1)*s.lam^256)
/-- 验证剩余界的PrNeZero71 -/
def Ar90:Prop := PrNeZero14 → PrNeZero55 → PrNeZero71
/-- 要求PrNeZero48→PrNeZero38 -/
def Ar77:Prop := PrNeZero48 → PrNeZero38
/-- 验证剩余界的PrNeZero59 -/
def Ar101:Prop := PrNeZero14 → PrNeZero55 → PrNeZero56 → PrNeZero → PrNeZero38 → PrNeZero59
/-- 验证剩余界的SrAr13 -/
def Ar98:Prop := SrSm6 → SrAr7 → SrMonomial → PrNeZero → PrNeZero71 → SumH → SrAr13
/-- 验证剩余界的SrAr11 -/
def Ar97:Prop := SrSm6 → SrAr13 → PrNeZero59 → SrAr11
/-- 要求SrAr11→SrAr10 -/
def Ar89:Prop := SrAr11 → SrAr10
/-- 验证剩余界的SrAr12 -/
def Ar91:Prop :=
  DnsEstimates.SrSm → DnsEstimates.SrAr → DnsEstimates.SrAr3 → DnsEstimates.SrAr2 → SrAr12
/-- 要求SrAr12→SrAr10→SrAr9 -/
def Ar76:Prop := SrAr12 → SrAr10 → SrAr9
/-- 要求SrAr9→MaxLog -/
def Ar72:Prop := SrAr9 → MaxLog
/-- 验证剩余界的Reg.resLog -/
theorem topSizes (num:DnsEstimates.SrSm) (zero:DnsEstimates.SrAr) (succ:DnsEstimates.SrAr3)
    (small:DnsEstimates.SrAr2) (mulReal:PrNeZero55) (test:PrNeZero14) (two:PrNeZero56) (lines:PrNeZero)
    (cons:PrNeZero48) (testA:SumH) (logBd:SrSm6) (oneInf:SrAr7) (red:SrMonomial)
    (polyMvP2:Ar90) (zMod_47:Ar77) (placeForm:Ar101) (evalEqMap:Ar98) (fibre:Ar97)
    (symNe:Ar89) (least:Ar91) (sizes:Ar76) (top:Ar72):MaxLog :=
  top (sizes (least num zero succ small) (symNe (fibre logBd (evalEqMap logBd oneInf red lines (polyMvP2 test mulReal) testA)
    (placeForm test mulReal two lines (zMod_47 cons)))))
end Arithmetic.E.WidthExpThry
end
end

/- P.M55760 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo RMA
namespace SrAr7
/-- 环化简，将有限和化为2+k/2 -/
theorem minEqQ (k:ℕ): ∑ v:Fin (k+2), (ncardCard v:ℝ) = 2+k/2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [ncardCard, Fin.val_succ]
  ring
end SrAr7
/-- 分类合并商与和的条件 -/
theorem arLeRfl4:SrAr7 := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj hPowBd73 hPowBd75
  have ok := hs.ok
  obtain ⟨C', rfl, prodMulDistribHprod⟩ := Arithmetic.Reg.isRatBd (C₀ := 10) hA le_rfl 1 (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  have prodMulDistribHprod := Arithmetic.Reg.iffIffSr.1 prodMulDistribHprod s ok
  have hw := Arithmetic.Reg.iffIffSr.1 Arithmetic.Reg.arSubIff2 s ok
  have h8Aux := Arithmetic.Reg.iffIffSr.1 (Arithmetic.Reg.evalE9 8 1 (Arithmetic.Reg.xLeSr (by norm_num))
    (Arithmetic.Reg.mvP3 (by intro _ _; omega))) s ok
  obtain ⟨ht, htlAux, hLamEqDivEqMulInv⟩ := Arithmetic.Reg.iffIffSr.1 Arithmetic.Reg.lamBd2 s ok
  rw [pow_one] at h8Aux
  have hlo:0 ≤ lo (Arithmetic.Reg.srMem s) s.lam := by linarith [hw.mulBd2]
  have e:(toNNRealSubm2 (Arithmetic.Reg.srMem s) s.lam:ℝ) = lo (Arithmetic.Reg.srMem s) s.lam := Real.coe_toNNReal _ hlo
  have hJA:1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, hred⟩ := prodMulDistribHprod U.y₁ U.y₂ _ _ _ _ U.isRat4 U.isRat5 (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := toNNRealSubm2 (Arithmetic.Reg.srMem s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c:ℝ)*(Arithmetic.Reg.sumEv s+1+(Arithmetic.Reg.sumEv s+1)+1)+2⌉₊
  have round: ∀ v:Fin (sum11 (Arithmetic.Reg.sumEv s)+2), ∃ u, A.IsFinGenerated u ∧ StepStep u 1 R ∧
      d.D u ≤ ncardCard v*(c*(D₁+D₂+s.lam^(3*1+2))) ∧ dist u (ncardCard v • c • w) ≤ 2 ∧ |u.mom1| ≤ 2 := by
    intro v
    have hvAux:(ncardCard v:ℝ) ≤ 1 := by unfold ncardCard; split_ifs <;> norm_num
    obtain ⟨u, fin, cellA, hD, opTgt, mean⟩ := (hz.smul hA (ncardCard v)).inlBd hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have:0 ≤ (c:ℝ)*(Arithmetic.Reg.sumEv s+1+(Arithmetic.Reg.sumEv s+1)+1) := by positivity
        nlinarith [(ncardCard v).2])
    exact ⟨u, fin, cellA, hD, by simpa using opTgt, by simpa using mean⟩
  choose u fin cellA hD opTgt mean using round
  have spanUniv_33: ∀ v, (ncardCard v • U.g v • c • w).mom1 = 0 := fun v => by
    rw [L2F.mul2, (actIndEq _ _).2, hz.mean, mul_zero]
  have valuationAlgebraMap_5: ∀ v, dist (U.g v • u v) (ncardCard v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (ncardCard v), dist_smul]
    exact opTgt v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, radius (c • w), ?_, fun v => ⟨(fin v).valStrictBd _,
    suppMonomialIff.1 ((stepH3 (U.g v)).2 (cellA v)), by rw [(actIndEq _ _).2]; exact mean v, by rw [radius, radius, ← dist_smul (U.g v) (c • w) 0, valEqZero4], valuationAlgebraMap_5 v,
    (distBd2 (subEqOne A) _ (spanUniv_33 v)).1.trans (valuationAlgebraMap_5 v)⟩, ?_, ?_⟩
  · have hc:(c:ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.actAbsEq _ (fin v)
      _ ≤ ∑ v, (ncardCard v:ℝ)*(c*(D₁+D₂+s.lam^(3*1+2))) := Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, SrAr7.minEqQ, e, disjointUnionA]
        push_cast
        ring
  · have hti:lo (Arithmetic.Reg.srMem s) s.lam*s.tiA 1 ≤ 1 := by
      rw [Sc.tiA, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.leRfl_3.depGt U.lift₂).depGt hred).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [res7]
    refine TranscendentalEval.distBd48 (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.locA12 U.locA4 (fun E E' hE hEImpl => ?_) _ (U.hat p v).1
      (U.hat p v).2
    rw [TranscendentalEval.lab, DenseD.isoEqEq, DenseD.coneMatEq, AGG.resE, RMA.distE, e]
    have h₄ := (dist_triangle _ _ _).trans (add_le_add h₃ (distBd _ _ ((𝒮 p).evalEqZero2 ((𝒮 p).T.ValMvPH j 1 E))
      ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' hEImpl]
end Arithmetic.E.WidthExpThry
end
end

/- P.M32704 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo RMA
open APF.ResGeo.TranscendentalEval (exMvIdeal)
namespace Ar101
section Cone
variable {X:Type*} [MetricSpace X] [RMA X]
/-- 展开得radius x≤radius y+dist x y -/
theorem distBd15 (x y:X):radius x ≤ radius y+dist x y := by
  unfold radius
  linarith [dist_triangle x y 0]
variable [CAT0 X]
/-- 用和控制幂 -/
theorem distBd78 (h q V:X) (W:ℝ≥0) :
    dist h (APF.RMA.box (W • q) V)^2 ≤ dist h V^2-2*W*cPair h q+W^2*radius q^2+2*W*cPair q V := by
  have h₁ := matBd h (W • q) V
  rw [matE2] at h₁
  have h₂ := powEqMat (W • q) V
  rw [val3, mat4, mul_pow] at h₂
  rw [intIoi, intIoi, h₂]
  linarith
/-- 推出radius (APF.RMA.box x y)≤2*ν -/
theorem spanLeCard (x y:X) {ν:ℝ} (hν:0 ≤ ν) (hx:radius x = ν) (hy:radius y = ν):radius (APF.RMA.box x y) ≤ 2*ν := by
  have h₁ := powEqMat x y
  have h₂ := (le_abs_self _).trans (matLeMul x y)
  rw [hx, hy] at h₁ h₂
  nlinarith [valNN (APF.RMA.box x y)]
end Cone
/-- 多项式估算得x≤y -/
theorem xLeSqrt {x y:ℝ} (hy:0 ≤ y) (h:x^2 ≤ y^2):x ≤ y := by
  nlinarith
/-- 多项式估算证明sqrtBd -/
theorem sqrtBd {t u L K:ℝ} (ht:10^6 ≤ t) (htu:t*u = 1) (hK:t^7 ≤ K) (hK':K ≤ t^7+1)
    (hL:t^20/2 ≤ L):0 < u ∧ u ≤ 1 ∧ 1 ≤ K*u^7 ∧ 10^6 ≤ K ∧ 44*K ≤ L*u^3 ∧ 44*K ≤ L*u := by
  have ht1Aux:(1:ℝ) ≤ t := by linarith
  have hu0:0 < u := by nlinarith
  have hu1:u ≤ 1 := by nlinarith
  have h7:t ≤ t^7 := by simpa using pow_le_pow_right₀ ht1Aux (show 1 ≤ 7 by norm_num)
  have h10Aux:t ≤ t^10 := by simpa using pow_le_pow_right₀ ht1Aux (show 1 ≤ 10 by norm_num)
  have hKu:1 ≤ K*u^7 := by
    have := mul_le_mul_of_nonneg_right hK (pow_nonneg hu0.le 7)
    rwa [← mul_pow, htu, one_pow] at this
  have hL3:44*K ≤ L*u^3 := by
    have e:t^20*u^3 = t^7*t^10 := by
      rw [show t^20 = t^7*t^10*t^3 by ring, mul_assoc, ← mul_pow, htu, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hL (pow_nonneg hu0.le 3)
    have dep132:88*t^7 ≤ t^7*t^10/2 := by nlinarith
    nlinarith
  have hu3:u^3 ≤ u := by nlinarith [pow_pos hu0 2]
  have hL0Aux:0 ≤ L := by nlinarith [pow_pos hu0 3]
  exact ⟨hu0, hu1, hKu, by linarith, hL3, hL3.trans (mul_le_mul_of_nonneg_left hu3 hL0Aux)⟩
/-- 推出(2+K/2)*ν^2-D-L^2*u^4≤sMon10 -/
theorem powLeSMon2 {u L K ν D μ S sMon37 sMon10 closedBallMembership:ℝ} (hu0:0 < u) (hu1:u ≤ 1) (hK:10^6 ≤ K)
    (hM3:44*K ≤ L*u^3) (hM:44*K ≤ L*u) (hMulBd55:L*u/2 ≤ ν) (hLBd5:ν ≤ L) (hD0:0 ≤ D)
    (hD:D ≤ 2*(L*u)^2) (hμ:ν-3*u ≤ μ) (hS:(2+K/2)*ν-(K+2)*(6*u) ≤ S)
    (hγ:μ*(S-D/(ν-1)) ≤ sMon37) (hq:sMon37-sMon10 ≤ closedBallMembership*(3*u)) (hAddBd20:closedBallMembership ≤ (2+K/2)*ν) :
    (2+K/2)*ν^2-D-L^2*u^4 ≤ sMon10 := by
  set M := L*u with hMdefA
  set δ := D/(ν-1) with hδ
  have onePoint_34:2 ≤ ν := by nlinarith
  have hMulEqAdd_9:ν*δ = D+δ := by
    rw [hδ]
    field_simp [show ν-1 ≠ 0 by linarith]
    ring
  have hValueNonneg:0 ≤ δ := div_nonneg hD0 (by linarith)
  have hDistEqBy_3:δ ≤ 8*M := by
    rw [hδ, div_le_iff₀ (by linarith)]
    nlinarith
  set k := 2+K/2 with hk
  set B := k*ν-(K+2)*(6*u)-δ with hB
  have hB0:0 ≤ B := by
    have h1:K*M/4 ≤ k*ν := by nlinarith
    have h2:(K+2)*(6*u) ≤ 18*K := by nlinarith
    nlinarith
  have top63:B ≤ k*ν := by nlinarith
  have hμ0:0 ≤ μ := by nlinarith
  have e1:μ*B ≤ sMon37 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hμ0) hγ
  have e2:(ν-3*u)*B ≤ μ*B := mul_le_mul_of_nonneg_right hμ hB0
  have e3A:3*u*B ≤ 3*u*(k*ν) := mul_le_mul_of_nonneg_left top63 (by linarith)
  have e4:closedBallMembership*(3*u) ≤ k*ν*(3*u) := mul_le_mul_of_nonneg_right hAddBd20 (by linarith)
  have e5:(K+2)*(6*u)*ν ≤ (K+2)*(6*u)*L := mul_le_mul_of_nonneg_left hLBd5 (by positivity)
  have e6:6*u*k*ν ≤ 6*u*k*L := mul_le_mul_of_nonneg_left hLBd5 (by positivity)
  have e7A:44*K*M ≤ L*u^3*M := mul_le_mul_of_nonneg_right hM3 (by linarith)
  have e8:L*u^3*M = L^2*u^4 := by rw [hMdefA]; ring
  have intermediateFieldIndepConditionMap:(K+2)*(6*u)*L+8*M+6*u*k*L ≤ 44*K*M := by
    rw [hk, hMdefA]
    nlinarith [mul_pos hu0 (show 0 < L by nlinarith)]
  have expand:(ν-3*u)*B = k*ν^2-(K+2)*(6*u)*ν-(D+δ)-3*u*B := by
    rw [← hMulEqAdd_9, hB]; ring
  nlinarith
/-- 以乘3的积约束积 -/
theorem expBd8 {t u L K A B:ℝ} (ht:0 < t) (hu:u = t⁻¹) (hKu:1 ≤ K*u^7) (hK:0 ≤ K)
    (hL:0 ≤ L) (hA:A^2 ≤ 2*(K/2)*(2*L^2*u^4))
    (hB:B^2 ≤ 2*L^2*u^2) :
    (2+K/2)⁻¹*(A+B) ≤ 3*L*(u^5 / √t+u^8) := by
  have hu0:0 < u := hu ▸ inv_pos.2 ht
  have hs:(u^5 / √t)^2 = u^11 := by
    rw [div_pow, Real.sq_sqrt ht.le, div_eq_mul_inv, ← hu]; ring
  have hs0:0 ≤ u^5 / √t := by positivity
  set W := K/2 with hW
  have hIsUnitEqBy:1/2 ≤ W*u^7 := by rw [hW]; linarith
  have hPolyGtMap:0 ≤ W := by positivity
  have hA':A ≤ (2+W)*(3*L*(u^5 / √t)) := by
    refine xLeSqrt (by positivity) (hA.trans ?_)
    rw [mul_pow, mul_pow, hs]
    have h1:W^2 ≤ (2+W)^2 := by nlinarith
    have h2:2*W*(2*L^2*u^4) ≤ 9*L^2*u^4*(W*(W*u^7)) := by
      have := mul_le_mul_of_nonneg_left hIsUnitEqBy (show 0 ≤ 9*L^2*u^4*W by positivity)
      nlinarith [sq_nonneg L, pow_pos hu0 4]
    have h3:9*L^2*u^4*(W*(W*u^7)) = W^2*(3*L)^2*u^11 := by ring
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (3*L)^2*u^11 by positivity)
    nlinarith
  have hB':B ≤ (2+W)*(3*L*u^8) := by
    refine xLeSqrt (by positivity) (hB.trans ?_)
    have h1:1/4 ≤ (W*u^7)^2 := by nlinarith
    have h2:W^2 ≤ (2+W)^2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 9*L^2*u^2 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 9*L^2*u^16 by positivity)
    nlinarith [sq_nonneg L, pow_pos hu0 2]
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith
/-- 合并逆元与和的条件 -/
theorem evalIff {p n j:ℕ} {t η l:ℝ} (hR:ParTest p n t η l) (hj:j < n) :
    0 < t⁻¹ ∧ t⁻¹ ≤ 1/2 ∧ 1 ≤ (sum11 t:ℝ)*t⁻¹^7 ∧ 10^6 ≤ (sum11 t:ℝ) ∧
    44*(sum11 t:ℝ) ≤ lo η l*t⁻¹^3 ∧ 44*(sum11 t:ℝ) ≤ lo η l*t⁻¹ ∧ 0 ≤ lo η l ∧
    lo η l*t⁻¹/2 ≤ sum16 η l j ∧ sum16 η l j ≤ lo η l ∧ 0 ≤ sum22 η l ∧
    sum22 η l ≤ lo η l^2*winMass η+lo η l^2*t⁻¹^4 ∧ sum22 η l ≤ 2*(lo η l*t⁻¹)^2 ∧
    winMass η ≤ t⁻¹^2 ∧ sum11 t+2 ≤ p := by
  have subA:TranscendentalEval.AMAlg η l := TranscendentalEval.subA hR.par.eta_pos hR.par.eta_lt (by linarith [hR.par.two_le_l])
  have htposA:(0:ℝ) < t := by linarith [hR.facBd]
  have htu:t*t⁻¹ = 1 := mul_inv_cancel₀ htposA.ne'
  have hSumEqLeCeil:t^7 ≤ (sum11 t:ℝ) := Nat.le_ceil _
  have hSumEqLtOne:(sum11 t:ℝ) ≤ t^7+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hLLeLam:t^20/2 ≤ lo η l := le_trans (by linarith [hR.pow]) subA.mulBd2
  obtain ⟨hu0, hu1, hKu, hK, hM3, hM⟩ := sqrtBd hR.facBd htu hSumEqLeCeil hSumEqLtOne hLLeLam
  have hu2:t⁻¹ ≤ 1/2 := by nlinarith [hR.facBd]
  have hw0:t⁻¹^2/2 ≤ winMass η := by
    calc t⁻¹^2/2 = η/2 := by rw [hR.width]
      _ ≤ winMass η := subA.hLe_7
  have hw1:winMass η ≤ t⁻¹^2 := by
    calc winMass η ≤ η := subA.expBd2
      _ = t⁻¹^2 := hR.width
  have hL0Aux:0 ≤ lo η l := by nlinarith [pow_pos hu0 3]
  have hAddEqLeSqrtOfSqLe:t⁻¹/2 ≤ √((2*j+1)*winMass η) := Real.le_sqrt_of_sq_le (by nlinarith [pow_pos hu0 2])
  have hAddEqBy_90: √((2*j+1)*winMass η) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    have hjn:(j:ℝ)+1 ≤ n := by exact_mod_cast hj
    have hjtAux:2*(j:ℝ)+1 ≤ 2*t := by linarith [hR.order]
    have := mul_le_mul hjtAux hw1 (by linarith) (by linarith)
    nlinarith
  have hMulBd55:lo η l*t⁻¹/2 ≤ sum16 η l j := by
    have := mul_le_mul_of_nonneg_left hAddEqLeSqrtOfSqLe hL0Aux
    rw [sum16]
    linarith
  have hLBd5:sum16 η l j ≤ lo η l := by
    have := mul_le_mul_of_nonneg_left hAddEqBy_90 hL0Aux
    rw [sum16]
    linarith
  have hD0:0 ≤ sum22 η l := by
    have:0 ≤ hiEnd η l-lo η l := by unfold hiEnd lo; nlinarith [hR.par.eta_pos, hR.par.two_le_l]
    exact mul_nonneg hL0Aux this
  have hDw:sum22 η l ≤ lo η l^2*winMass η+lo η l^2*t⁻¹^4 := by
    have h₁ := mul_le_mul_of_nonneg_left subA.len hL0Aux
    have h₂:η*winMass η ≤ t⁻¹^4 := by
      have e:η*winMass η = t⁻¹^2*winMass η := congrArg (· * winMass η) hR.width
      rw [e]
      nlinarith [pow_pos hu0 2]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (lo η l))
    rw [sum22]
    nlinarith
  have hD:sum22 η l ≤ 2*(lo η l*t⁻¹)^2 := by
    have:lo η l^2*winMass η ≤ lo η l^2*t⁻¹^2 := mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
    have:lo η l^2*t⁻¹^4 ≤ lo η l^2*t⁻¹^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hu0 2]) (sq_nonneg _)
    nlinarith
  have hKpAux:sum11 t+2 ≤ p := by
    have memComplSingletonIff:t^7 ≤ t^20 := pow_le_pow_right₀ (by linarith [hR.facBd]) (by norm_num)
    have h3:(3:ℝ) ≤ t^7 := by linarith
    have:(sum11 t:ℝ)+2 ≤ p := by linarith [hR.pow, hR.par.lp]
    exact_mod_cast this
  exact ⟨hu0, hu2, hKu, hK, hM3, hM, hL0Aux, hMulBd55, hLBd5, hD0, hDw, hD, hw1, hKpAux⟩
end Ar101
open Ar101 in
/-- 构造PrNeZero59所需见证 -/
theorem smEvalIff:Ar101 := by
  intro hT hH facAux9 factorialSubmodule sigma5 p _ _ sm29 n j t η l S E₁ E₂ σ hR hF hj hE
  obtain ⟨hu0, hu2, hKu, hK, hM3, hM, hL0Aux, hMulBd55, hLBd5, hD0, hDw, hD, hw1, hKpAux⟩ := evalIff hR hj
  have htposA:(0:ℝ) < t := by linarith [hR.facBd]
  have hu1:t⁻¹ ≤ 1 := by linarith
  set ν := sum16 η l j with hν
  have onePoint_34:2 ≤ ν := by nlinarith
  set q := evNIdl S.T j E₁ E₂ with hq
  have evalEqZero_3 := (factorialSubmodule S hR hj hE).1
  obtain ⟨γ, μ, hγ⟩ := hT hR onePoint_34 evalEqZero_3
  have hDivEqInv:3/t = 3*t⁻¹ := div_eq_mul_inv _ _
  have hμ:ν-3*t⁻¹ ≤ μ := by
    have := distBd15 (q σ) (γ σ)
    rw [(evalEqZero_3 σ).1, (hγ σ).1, dist_comm] at this
    linarith [(hγ σ).2.1]
  set a:Fin (sum11 t+2) → S.W.M.F := fun v => ncardCard v • q (exMvIdeal _ v) with ha
  have spanUniv_33: ∀ v, (a v).mom1 = 0 := fun v => by
    simp only [ha]
    rw [L2F.mul2, (evalEqZero_3 _).2.1, mul_zero]
  have htermA: ∀ v:Fin (sum11 t+2),
      (if (v:ℕ) < 2 then ν-6*t⁻¹ else ν/2-6*t⁻¹) ≤ μ-dist (a v) (γ (exMvIdeal _ v)) := by
    intro v
    have hDetEqNorm := hγ (exMvIdeal _ v)
    have hqv := (evalEqZero_3 (exMvIdeal _ v)).1
    simp only [ha, ncardCard]
    split_ifs with hvAux
    · rw [one_smul, dist_comm]
      linarith [hDetEqNorm.2.1]
    · have hh := hH (γ (exMvIdeal _ v)) (q (exMvIdeal _ v)) (3/t) ν (by rw [dist_comm]; exact hDetEqNorm.2.1) (by linarith)
        (by rw [hDetEqNorm.1]; linarith)
      rw [hqv, hDetEqNorm.1] at hh
      have:(3/t)^2/ν ≤ 6*t⁻¹ := by
        rw [div_le_iff₀ (by linarith), hDivEqInv]
        nlinarith
      linarith
  have hsum:(2+(sum11 t:ℝ)/2)*ν-((sum11 t:ℝ)+2)*(6*t⁻¹) ≤
      ∑ v, (μ-dist (a v) (γ (exMvIdeal _ v))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ => htermA v)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have two := facAux9 a (ν/2) σ hKpAux fun v hvAux => by
    simp only [ha, ncardCard, show ¬ (v:ℕ) < 2 by omega, ite_false]
    rw [val3, (evalEqZero_3 _).1]
    norm_num
    linarith
  have hV:(APF.RMA.box (a 0) (a 1)) = (APF.RMA.box (q 0) (q (-1))) := by simp [ha, ncardCard, exMvIdeal]
  rw [hV] at two
  set V := (APF.RMA.box (q 0) (q (-1))) with hVdef
  obtain ⟨hMidE, hCombEqSubMem⟩ := sigma5 S σ hR.par hF hj hE
  have hSupp3:radius V ≤ 2*ν := spanLeCard _ _ (by linarith) (evalEqZero_3 0).1 (evalEqZero_3 (-1)).1
  obtain ⟨h, hh⟩: ∃ h, h = hZImpl p (exMvIdeal (sum11 t+2)) a σ := ⟨_, rfl⟩
  rw [← hh] at two
  rw [← hh]
  have hAddBd20:radius h ≤ (2+(sum11 t:ℝ)/2)*ν := by
    have := distBd15 h V
    linarith
  have hIq:cPair h (γ σ)-cPair h (q σ) ≤ radius h*(3*t⁻¹) :=
    (matLeDist h (γ σ) (q σ)).trans (mul_le_mul_of_nonneg_left (hDivEqInv ▸ (hγ σ).2.1) (valNN h))
  have hAevalNeZero_3 := (hγ σ).2.2 a spanUniv_33
  rw [← hh] at hAevalNeZero_3
  have hip := powLeSMon2 hu0 hu1 hK hM3 hM hMulBd55 hLBd5 hD0 hD hμ hsum hAevalNeZero_3 hIq hAddBd20
  obtain ⟨W, hW⟩: ∃ W:ℝ≥0, W = (sum11 t:ℝ≥0)/2 := ⟨_, rfl⟩
  have hWr:(W:ℝ) = (sum11 t:ℝ)/2 := by rw [hW]; push_cast; ring
  have hTSubsetIcc:disjointUnionA t = W+2 := by rw [hW, disjointUnionA, add_comm]
  have hA := distBd78 h (q σ) V W
  rw [(evalEqZero_3 σ).1, hMidE, hWr] at hA
  have hA':dist h (APF.RMA.box (W • q σ) V)^2 ≤ 2*((sum11 t:ℝ)/2)*(2*lo η l^2*t⁻¹^4) := by
    have e1 := mul_le_mul_of_nonneg_left hip (show 0 ≤ (sum11 t:ℝ)/2 by positivity)
    have e2:dist h V^2 ≤ ((sum11 t:ℝ)/2*ν)^2 :=
      pow_le_pow_left₀ dist_nonneg (by linarith) 2
    have e3A := mul_le_mul_of_nonneg_left hDw (show 0 ≤ (sum11 t:ℝ)/2 by positivity)
    linarith
  have hB:dist V ((2:ℝ≥0) • q σ)^2 ≤ 2*lo η l^2*t⁻¹^2 := by
    rw [hCombEqSubMem]
    linarith [mul_le_mul_of_nonneg_left hw1 (sq_nonneg (lo η l))]
  have hT0Aux:(0:ℝ) < disjointUnionA t := by rw [hTSubsetIcc]; push_cast; positivity
  have isPreconnected12:((disjointUnionA t:ℝ≥0):ℝ) = 2+(sum11 t:ℝ)/2 := by rw [hTSubsetIcc]; push_cast; rw [hWr]; ring
  have hdist:dist h (disjointUnionA t • q σ) ≤ dist h (APF.RMA.box (W • q σ) V)+dist V ((2:ℝ≥0) • q σ) := by
    rw [hTSubsetIcc, ← add5]
    refine (dist_triangle _ (APF.RMA.box (W • q σ) V) _).trans (add_le_add le_rfl ?_)
    simpa using distBd (W • q σ) V (W • q σ) ((2:ℝ≥0) • q σ)
  calc dist ((disjointUnionA t)⁻¹ • h) (q σ) = ((disjointUnionA t)⁻¹:ℝ≥0)*dist h (disjointUnionA t • q σ) := by
        conv_lhs => rw [← inv_smul_smul₀ (NNReal.coe_pos.1 hT0Aux).ne' (q σ)]
        rw [RMA.distE]
    _ ≤ ((disjointUnionA t)⁻¹:ℝ≥0)*(dist h (APF.RMA.box (W • q σ) V)+dist V ((2:ℝ≥0) • q σ)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ 3*lo η l*(ar22 t+t⁻¹^8) := by
        rw [NNReal.coe_inv, isPreconnected12, ar22]
        exact expBd8 htposA rfl hKu (by positivity) hL0Aux hA' hB
end Arithmetic.E.WidthExpThry
end
end
