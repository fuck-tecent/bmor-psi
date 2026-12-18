import Conjectures.LogRank.SzQuarter.Part41
import Conjectures.LogRank.TangentScale
import Conjectures.LogRank.MuSimulate
import Mathlib.Analysis.Complex.ExponentialBounds

/- Variable-degree rectangles from Sarim Sarfraz and GPT-6.3 Astra,
   sarimsarfraz/log-rank, b237825eaf188a7d6307686c26705a9b7a9623ff (Apache-2.0),
   as verified in SzQuarter.Part41. The sign-rank argument follows SzQuarter.
   Following SpecAudit.TextbookProtocol, a node tests either a row or a column.
   The box restriction, representative reduction and binary tree compilation
   use MuSimulate in the Goldbach repository at 9bc781dad681b87468fa7bd5a5274ad27ec41ef2.
   Here the same rectangle cost applies uniformly to every submatrix. -/

open Real Matrix Module Finset LogRank LogRank.Entropy
open Conjectures.LogRank.MuSimulation

private lemma signRankBound {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ) :
    (Matrix.of fun i j => 2 * M i j - 1).rank ≤ M.rank + 1 := by
  classical
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
  let U := Submodule.span ℝ (Set.range M.col)
  let W := Submodule.span ℝ ({1} : Set (I → ℝ))
  have hw : finrank ℝ W ≤ 1 := by
    simpa using (finrank_span_le_card (R := ℝ) ({1} : Set (I → ℝ)))
  refine le_trans (Submodule.finrank_mono (show _ ≤ U ⊔ W from ?_)) ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hu : M.col j ∈ U := Submodule.subset_span (Set.mem_range_self j)
    have hv : (1 : I → ℝ) ∈ W := Submodule.subset_span (Set.mem_singleton _)
    exact (U ⊔ W).sub_mem ((U ⊔ W).smul_mem (2:ℝ) (Submodule.mem_sup_left hu))
      (Submodule.mem_sup_right hv)
  · have h := Submodule.finrank_sup_add_finrank_inf_eq U W
    change finrank ℝ (↥(U ⊔ W : Submodule ℝ (I → ℝ))) ≤ finrank ℝ U + 1
    omega

private theorem tangentChargeCost (C c r K : ℝ)
    (hC : 0 < C) (hr : 1 ≤ r) (hk : 2 ≤ K)
    (hub : K ≤ exp (C * Real.rpow (log (2+r)) (1-c))) :
    2 * (ScaleBalance.charge K (2*r) + 4) ≤
      exp ((C+6) * Real.rpow (log (2+r)) (1-min c (1/2))) := by
  let L := log (2+r)
  let v : ℝ := L ^ (1-min c (1/2))
  have hrp : 0 < 2+r := by linarith
  have hl : 1 ≤ L := (Real.le_log_iff_exp_le hrp).mpr (by linarith [Real.exp_one_lt_d9])
  have he : (1:ℝ)/2 ≤ 1-min c (1/2) := by linarith [min_le_right c ((1:ℝ)/2)]
  have hv : 1 ≤ v := Real.one_le_rpow hl (by linarith)
  have hL : L ≤ v^2 := by
    unfold v
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ L)]
    exact (Real.rpow_one L).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith))
  have hlog : log (2*r) ≤ 2*v^2 := by
    have h := Real.log_le_log (by linarith : 0 < 2*r)
      (show 2*r ≤ (2+r)*(2+r) by nlinarith)
    rw [Real.log_mul hrp.ne' hrp.ne'] at h
    exact h.trans (show L + L ≤ 2*v^2 by linarith)
  have hk' : K ≤ exp (C*v) := hub.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hl (sub_le_sub_left (min_le_left c (1/2)) 1)) hC.le))
  have hv' : v ≤ exp v := by linarith [Real.add_one_le_exp v]
  have ht : 16 ≤ exp (4*v) := by
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp v by linarith [Real.add_one_le_exp v]) 4
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, show (2:ℝ)^4 = 16 by norm_num] using h4
  calc
    2 * (ScaleBalance.charge K (2*r) + 4) ≤ 16 * K * v^2 := by
      unfold ScaleBalance.charge
      have hs : 1 ≤ v^2 := one_le_pow₀ hv
      nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ K)]
    _ ≤ exp (4*v) * exp (C*v) * exp v ^ 2 := by
      exact mul_le_mul (mul_le_mul ht hk' (by linarith) (exp_pos _).le)
        (pow_le_pow_left₀ (by linarith) hv' _) (sq_nonneg _) (by positivity)
    _ = exp ((C+6) * v) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring

private theorem protocolCost {r : ℕ} (hr : 1 ≤ r) (D a : ℝ)
    (hD : 0 < D) (ha : 1/2 ≤ a) :
    let L := log (2+(r:ℝ))
    let v := L ^ a
    let k := ⌈2 * exp (D*v)⌉₊
    let s := 1 + Nat.log 2 r
    (↑(4 + s*(2*(k+1)+2*(s+1)) : ℕ) : ℝ) ≤ exp ((D+11)*v) := by
  intro L v k s
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hl : 1 ≤ L := (Real.le_log_iff_exp_le (by linarith : 0 < 2+(r:ℝ))).mpr
    (by linarith [Real.exp_one_lt_d9])
  have hv : 1 ≤ v := Real.one_le_rpow hl (by linarith)
  have hL : L ≤ v^2 := by
    unfold v
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ L)]
    exact (Real.rpow_one L).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith))
  have hs : (s:ℝ) ≤ 3*v^2 := by
    have hpow : (2:ℝ) ^ Nat.log 2 r ≤ (r:ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show r ≠ 0 by omega)
    have hlog := Real.log_le_log (by positivity) (hpow.trans
      (show (r:ℝ) ≤ 2+r by linarith))
    rw [Real.log_pow] at hlog
    change (Nat.log 2 r : ℝ) * log 2 ≤ L at hlog
    unfold s
    push_cast
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 r)]
  let E := exp (D*v)
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hD.le (by linarith))
  have hk : (k:ℝ) ≤ 3 * E := by
    have hh : (k:ℝ) < 2*E+1 := Nat.ceil_lt_add_one (show 0 ≤ 2*E by linarith)
    linarith
  have hv2 : 1 ≤ v^2 := one_le_pow₀ hv
  have hp : 1 ≤ E*v^2 := by nlinarith
  have hk' : (k:ℝ)+1 ≤ 4*(E*v^2) := by nlinarith
  have hs' : (s:ℝ)+1 ≤ 4*(E*v^2) := by nlinarith
  have h128 : 128 ≤ exp (7*v) := by
    have h7 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp v by linarith [Real.add_one_le_exp v]) 7
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, show (2:ℝ)^7 = 128 by norm_num] using h7
  push_cast
  calc
    _ ≤ 4 + 3*v^2 * (16*(E*v^2)) := by
      exact add_le_add_right (mul_le_mul hs (by linarith) (by positivity) (by positivity)) _
    _ ≤ 128 * E * v^4 := by nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg v)]
    _ ≤ exp (7*v) * exp (D*v) * exp v ^ 4 := by
      exact mul_le_mul (mul_le_mul h128 le_rfl (exp_pos _).le (exp_pos _).le)
        (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp v]) _)
        (by positivity) (by positivity)
    _ = exp ((D+11)*v) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring

private theorem uniform_strip {I J : Type} [Fintype I] [Fintype J]
    {N d r : ℕ} {K E : ℝ} (hN : TangentBalance.Rectangles N)
    (hr : 1 ≤ r) (hk : 2 ≤ K) (hd : 2 ≤ d) (hl : (2+(d:ℝ))^N ≤ log K)
    (hcov : 2*(r:ℝ) ≤ K^d)
    (hcost : 2 * (ScaleBalance.charge K (2*r) + 4) ≤ E)
    (M : Matrix I J ℝ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hmr : M.rank ≤ r) (hi : 0 < Fintype.card I) (hj : 0 < Fintype.card J) :
    ∃ (A : Finset I) (B : Finset J),
      Fintype.card I * Fintype.card J ≤ A.card*B.card*2^⌈2*E⌉₊ ∧
      ((M.submatrix (fun i : A => i.val) id).rank ≤ M.rank / 2 + 1 ∨
       (M.submatrix id (fun j : B => j.val)).rank ≤ M.rank / 2 + 1) := by
  classical
  have hi' : 0 < (Fintype.card I : ℝ) := by exact_mod_cast hi
  have hj' : 0 < (Fintype.card J : ℝ) := by exact_mod_cast hj
  let p : Law I := ⟨fun _ => (Fintype.card I : ℝ)⁻¹, fun _ => by positivity, by
    simp [hi'.ne']⟩
  let q : Law J := ⟨fun _ => (Fintype.card J : ℝ)⁻¹, fun _ => by positivity, by
    simp [hj'.ne']⟩
  let S := Matrix.of fun i j => 2 * M i j - 1
  have hs : ∀ i j, (S i j)^2 = 1 := by
    intro i j
    rcases hM i j with h|h <;> norm_num [S,h]
  have hr' : (S.rank : ℝ) ≤ 2*(r:ℝ) := by
    exact_mod_cast (show S.rank ≤ 2*r from by have := signRankBound M; unfold S; omega)
  obtain ⟨P,Q,s,hs',ha,hb⟩ := hN hk hd hl hcov hs hr' p q
  let A := univ.filter P
  let B := univ.filter Q
  refine ⟨A,B,?_,?_⟩
  · have h := mul_le_mul ha hb (exp_pos _).le ((exp_pos _).le.trans ha)
    rw [← exp_add, ← neg_add, ← two_mul] at h
    have step : exp (-E) ≤ (A.card:ℝ) * (Fintype.card I : ℝ)⁻¹ *
        ((B.card:ℝ) * (Fintype.card J : ℝ)⁻¹) := by
      refine (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans ?_
      simpa only [A,B,Law.prob,p,q,← sum_filter,sum_const,nsmul_eq_mul] using h
    have hdiv : exp (-E) ≤ ((A.card:ℝ)*B.card) / ((Fintype.card I:ℝ)*Fintype.card J) := by
      exact step.trans (by rw [div_eq_mul_inv, mul_inv]; exact le_of_eq (by ring))
    have hpow : exp E ≤ (2:ℝ)^⌈2*E⌉₊ := by
      apply (Real.le_log_iff_exp_le (by positivity)).mp
      rw [Real.log_pow]
      nlinarith [Nat.le_ceil (2*E), Real.log_two_gt_d9,
        Nat.cast_nonneg (α := ℝ) ⌈2*E⌉₊]
    have hh := (le_div_iff₀ (mul_pos hi' hj')).mp hdiv
    rw [Real.exp_neg, inv_mul_eq_div] at hh
    exact_mod_cast ((div_le_iff₀ (exp_pos E)).mp hh).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (A.card:ℝ)*B.card))
  · have hmono : ∀ i ∈ A, ∀ j ∈ B, M i j = (s+1)/2 := by
      intro i hi j hj
      have hh := hs' i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
      change 2 * M i j - 1 = s at hh
      linarith
    have h := strip_rank_sum M A B _ hmono
    omega


theorem Conjectures.LogRank.TangentProtocol : (by
  classical
  exact
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    ∃ b : ℕ, (b : ℝ) ≤ Real.exp (C * Real.rpow (Real.log (2 + (M.rank : ℝ))) (1-c)) ∧ ∃ (owner : ℕ → Bool) (row : ℕ → Fin m → Bool) (col : ℕ → Fin n → Bool) (out : ℕ → ℝ),
    ∀ i j, let step := fun v : ℕ => 2*v + (if (if owner v then row v i else col v j) then 1 else 0)
    M i j = out ((step^[b]) 1)) := by
  classical
  obtain ⟨N,hN⟩ := TangentRun.rectangles TangentCoarse.search
  obtain ⟨C,c,hC,hc,hlt,hscale⟩ := Conjectures.LogRank.TangentScale N
  let a := 1-min c (1/2)
  refine ⟨C+6+11, min c (1/2), by linarith, lt_min hc (by norm_num),
    lt_of_le_of_lt (min_le_left _ _) hlt, ?_⟩
  intro m n M hm hn hM
  by_cases hzero : M.rank = 0
  · let i₀ : Fin m := ⟨0,hm⟩
    let j₀ : Fin n := ⟨0,hn⟩
    obtain ⟨p,hp⟩ := row_code M hM
    obtain ⟨q,hq⟩ := row_code M.transpose (fun j i => hM i j)
    refine ⟨0, by simpa only [Nat.cast_zero] using (Real.exp_pos _).le,
      fun _ => false, fun _ _ => false, fun _ _ => false, fun _ => M i₀ j₀, ?_⟩
    intro i j
    have ht : M.transpose.rank = 0 := by rwa [Matrix.rank_transpose]
    have h1 : M i j = M i₀ j := congrFun (hp i i₀ (by
      funext z
      have := z.isLt
      omega)) j
    have h2 : M i₀ j = M i₀ j₀ := congrFun (hq j j₀ (by
      funext z
      have := z.isLt
      omega)) i₀
    exact h1.trans h2
  have hrank : 1 ≤ M.rank := by omega
  have ha : 1/2 ≤ a := by unfold a; linarith [min_le_right c ((1:ℝ)/2)]
  obtain ⟨d,K,hd,hk,hl,hcov,hub⟩ := hscale M.rank (by exact_mod_cast hrank)
  have hcost := tangentChargeCost C c M.rank K hC (by exact_mod_cast hrank) hk hub
  let E := exp ((C+6) * (log (2+(M.rank:ℝ))) ^ a)
  let k := ⌈2*E⌉₊
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- Keep a representative for each row and column code to bound the initial area.
  obtain ⟨p, hp⟩ := row_code M hM
  obtain ⟨q, hq⟩ := row_code M.transpose (fun j i => hM i j)
  obtain ⟨A, f, hA, hf⟩ := representatives p
  obtain ⟨B, g, hB, hg⟩ := representatives q
  rw [Matrix.rank_transpose] at hB
  let R : Box (Fin m) (Fin n) := (A, B)
  let s := 1 + Nat.log 2 M.rank
  let L := s + 1
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hr : M.rank < 2^s := by
    simpa only [s, Nat.add_comm 1] using Nat.lt_pow_succ_log_self (b := 2) (by decide) M.rank
  have hArea : R.area < 2^(2^L) := by
    have h₁ : R.area ≤ 2^(M.rank+M.rank) := by
      rw [pow_add]
      exact Nat.mul_le_mul hA hB
    have h₂ : M.rank+M.rank < 2^L := by
      change _ < 2^(s+1)
      rw [pow_succ]
      omega
    exact h₁.trans_lt (Nat.pow_lt_pow_right (by decide) h₂)
  have hRank (X : Box (Fin m) (Fin n)) : X.rank M ≤ M.rank :=
    Matrix.rank_submatrix_le M Subtype.val Subtype.val
  have hStrip (X : Box (Fin m) (Fin n)) (_ : X.sub R) (hx : 0 < X.area) :
      ∃ (U : Finset (Fin m)) (V : Finset (Fin n)), U ⊆ X.1 ∧ V ⊆ X.2 ∧
        X.area ≤ U.card*V.card*2^k ∧
        (Box.rank M (U, X.2) ≤ X.rank M / 2 + 1 ∨
         Box.rank M (X.1, V) ≤ X.rank M / 2 + 1) := by
    classical
    have hi : 0 < X.1.card := pos_of_mul_pos_left hx (Nat.zero_le _)
    have hj : 0 < X.2.card := pos_of_mul_pos_right hx (Nat.zero_le _)
    obtain ⟨A, B, hsize, hr⟩ := uniform_strip (E := E) hN hrank hk hd hl hcov hcost
      (restrictMatrix M X.1 X.2) (fun i j => hM _ _) (hRank X)
      (by simpa using hi) (by simpa using hj)
    let eI : X.1 ↪ Fin m := ⟨Subtype.val, Subtype.val_injective⟩
    let eJ : X.2 ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨A.map eI, B.map eJ, ?_, ?_, ?_, ?_⟩
    · intro i h
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h
      exact a.property
    · intro j h
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp h
      exact b.property
    · simpa only [Box.area, Box.rank, Finset.card_map, Fintype.card_coe] using hsize
    · rcases hr with h | h
      · left
        have he := Matrix.rank_submatrix (restrictMatrix M (A.map eI) X.2)
          (Finset.equivMap eI A) (Equiv.refl ↥X.2)
        exact he.symm.trans_le h
      · right
        have he := Matrix.rank_submatrix (restrictMatrix M X.1 (B.map eJ))
          (Equiv.refl ↥X.1) (Finset.equivMap eJ B)
        exact he.symm.trans_le h
  obtain ⟨t, ht, he⟩ := solve_boxes hM hArea hStrip s R (Box.sub_refl R)
    ((hRank R).trans (by omega))
  let b := 4 + s*(2*(k+1)+2*L)
  have hBudget : (b:ℝ) ≤ exp ((C+6+11) * (log (2+(M.rank:ℝ))) ^ a) :=
    protocolCost hrank (C+6) a (by linarith) ha
  obtain ⟨owner, row, col, out, hout⟩ :=
    Tree.compile (t.pull f g) b ((Tree.height_pull f g t).trans_le ht)
  refine ⟨b,hBudget,owner,row,col,out,?_⟩
  intro i j
  have heval : Tree.eval i j (t.pull f g) = M i j := by
    rw [Tree.eval_pull, he (f i) (g j) ⟨(hf i).1, (hg j).1⟩]
    exact (congrFun (hp _ _ (hf i).2) (g j)).trans (congrFun (hq _ _ (hg j).2) i)
  simpa only [heval] using hout i j
