import Mathlib
import Conjectures.Goldbach.BwSphereMeanSquare
import Conjectures.Goldbach.BwBinaryMod3Equidist
import Conjectures.Goldbach.BinaryShiftOrderTail

section

open Finset
namespace LinnikProof

noncomputable def av {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i

lemma av_mono {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h : ∀ i ∈ s, f i ≤ g i) : av s f ≤ av s g :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

lemma av_abs {ι : Type*} {s : Finset ι} (f : ι → ℝ) :
    |av s f| ≤ av s (fun i => |f i|) := by
  unfold av
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s.card:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

lemma av_cs {ι : Type*} {s : Finset ι} (f g : ι → ℝ) :
    (av s (fun i => f i * g i)) ^ 2 ≤
      av s (fun i => f i^2) * av s (fun i => g i^2) := by
  unfold av
  rw [mul_pow]
  calc
    _ ≤ ((s.card:ℝ)⁻¹)^2 * ((∑ i ∈ s, f i ^ 2) * ∑ i ∈ s, g i ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq s f g) (sq_nonneg _)
    _ = _ := by ring

lemma vanishing {ι : Type*} [DecidableEq ι] {s : Finset ι} (G S : ι → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hS : ∀ i ∈ s, b ≤ S i)
    [DecidablePred (fun i => G i = 0)] :
    ((s.filter fun i => G i = 0).card : ℝ) / s.card * b^2 ≤
      av s (fun i => (G i - S i)^2) := by
  unfold av
  rw [div_eq_mul_inv, mul_comm ((s.filter fun i => G i = 0).card : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum (s := s.filter fun i => G i = 0) (fun i hi => by
    obtain ⟨his, hiz⟩ := mem_filter.mp hi
    rw [hiz, zero_sub, neg_sq]
    exact pow_le_pow_left₀ hb (hS i his) _)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg _))

end LinnikProof
end

section

open MeasureTheory Set
namespace LinnikProof

lemma J_bounds {N m H : ℝ} (hN : 16 ≤ N) (hH : 0 < H)
    (hHsmall : H ≤ N/4) (hmlo : N-H ≤ m) (hmhi : m ≤ N) :
    let J := ∫ t in {t : ℝ | 2 ≤ t ∧ t ≤ m-2 ∧ |2*t-m| ≤ H},
      1/(Real.log t*Real.log (m-t))
    H/(Real.log N)^2 ≤ J ∧ J ≤ H/(Real.log (N/4))^2 := by
  dsimp only
  let a := (m-H)/2
  let b := (m+H)/2
  have hset : {t : ℝ | 2 ≤ t ∧ t ≤ m-2 ∧ |2*t-m| ≤ H} = Icc a b := by
    ext t
    simp only [mem_setOf_eq, mem_Icc, abs_le]
    dsimp [a,b]
    constructor
    · rintro ⟨_,_,h₁,h₂⟩
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  rw [hset]
  have hw : b-a = H := by dsimp [a,b]; ring
  have hab : a ≤ b := by linarith
  have ht {t : ℝ} (he : t ∈ Icc a b) :
      N/4 ≤ t ∧ t ≤ N ∧ N/4 ≤ m-t ∧ m-t ≤ N := by
    have hl := he.1
    have hu := he.2
    dsimp [a,b] at hl hu
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have lpos : 0 < Real.log (N/4) := Real.log_pos (by linarith)
  have hlog₁ {t : ℝ} (he : t ∈ Icc a b) : 0 < Real.log t :=
    lpos.trans_le (Real.log_le_log (by linarith) (ht he).1)
  have hlog₂ {t : ℝ} (he : t ∈ Icc a b) : 0 < Real.log (m-t) :=
    lpos.trans_le (Real.log_le_log (by linarith) (ht he).2.2.1)
  have hc : ContinuousOn (fun t : ℝ => 1/(Real.log t*Real.log (m-t))) (Icc a b) := by
    apply continuousOn_const.div
    · exact (Real.continuousOn_log.mono fun t h => by
        simpa using (show t ≠ 0 by linarith [(ht h).1])).mul
        (Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
        fun t h => by simpa using (show m-t ≠ 0 by linarith [(ht h).2.2.1]))
    · exact fun t h => (mul_pos (hlog₁ h) (hlog₂ h)).ne'
  have cst (r : ℝ) : (∫ _t in Icc a b, 1/(Real.log r)^2) = H/(Real.log r)^2 := by
    rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul,hw,mul_one_div]
  constructor
  · rw [← cst]
    apply integral_mono_ae continuous_const.integrableOn_Icc hc.integrableOn_Icc
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t he
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos (hlog₁ he) (hlog₂ he))
    rw [pow_two]
    exact mul_le_mul (Real.log_le_log (by linarith [(ht he).1]) (ht he).2.1)
      (Real.log_le_log (by linarith [(ht he).2.2.1]) (ht he).2.2.2) (hlog₂ he).le
      (Real.log_pos (by linarith)).le
  · rw [← cst]
    apply integral_mono_ae hc.integrableOn_Icc continuous_const.integrableOn_Icc
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t he
    apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos lpos)
    rw [pow_two]
    exact mul_le_mul (Real.log_le_log (by linarith) (ht he).1)
      (Real.log_le_log (by linarith) (ht he).2.2.1) lpos.le (hlog₁ he).le

end LinnikProof
end

section

open Finset
namespace LinnikProof

lemma divisor_positions {p h : ℕ} (hp : p.Prime) (hp₂ : 2 < p) (x : ℤ)
    (T : Finset ℕ) (hT : T ⊆ Icc 1 h) :
    (T.filter (fun j => (p : ℤ) ∣ x - (2 : ℤ)^j)).card ≤
      h / orderOf (2 : ZMod p) + 1 := by
  let _inst : Fact p.Prime := ⟨hp⟩
  let q := orderOf (2 : ZMod p)
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp₂) (Nat.le_of_dvd (by decide) hd)
  have hq : 0 < q := Nat.pos_of_ne_zero (fun h => h2 (orderOf_eq_zero_iff_eq_zero.mp h))
  let U := T.filter (fun j => (p : ℤ) ∣ x - (2 : ℤ)^j)
  change U.card ≤ h/q+1
  have hexp {j : ℕ} (hj : j ∈ U) : (2 : ZMod p)^j = (x : ZMod p) := by
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (mem_filter.mp hj).2
    push_cast at hd
    exact (sub_eq_zero.mp hd).symm
  rw [← card_range (h/q+1)]
  apply card_le_card_of_injOn (fun j => j/q)
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (hT (mem_filter.mp hj).1)).2))
  · intro i hi j hj heq
    change i / q = j / q at heq
    suffices hanti : ∀ (a b : ℕ), a ∈ U → b ∈ U → a / q = b / q → a < b → False by
      exact le_antisymm (le_of_not_gt (hanti j i hj hi heq.symm)) (le_of_not_gt (hanti i j hi hj heq))
    intro a b ha hb hh hab
    have hpows : (2 : ZMod p)^b = (2 : ZMod p)^a := (hexp hb).trans (hexp ha).symm
    rw [← Nat.add_sub_of_le hab.le, pow_add] at hpows
    have hpows' : (2 : ZMod p)^(b-a) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero a h2)
      rw [mul_one]
      conv_rhs => rw [← hpows]
    have hdvd : q ∣ b-a := orderOf_dvd_of_pow_eq_one hpows'
    have ham := Nat.mod_add_div a q
    have hbm := Nat.mod_add_div b q
    rw [← hh] at hbm
    have hh₁ := Nat.mod_lt b hq
    have hh₂ : q ≤ b-a := Nat.le_of_dvd (by omega) hdvd
    omega

end LinnikProof
end

section

open Finset
namespace LinnikProof
noncomputable section

def mass (x : ℤ) (u : ℤ) (A : Finset ℕ) : ℤ := x + u * ∑ j ∈ A, (2 : ℤ)^j

lemma divisor_draw_small {p h k : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    (hk : k ≤ h) (hk₁ : 1 ≤ k) (hk₂ : 2*k ≤ h) (x u : ℤ) (hu : u = 1 ∨ u = -1) :
    av (Sphere.layer h k) (fun A => if (p : ℤ) ∣ mass x u A then 1 else 0) ≤
      (2 : ℝ) / (orderOf (2 : ZMod p) : ℝ) + 2 / h := by
  classical
  let q := orderOf (2 : ZMod p)
  have hq : 0 < q := by
    let _inst : Fact p.Prime := ⟨hp⟩
    refine Nat.pos_of_ne_zero fun h => ?_
    have he : (2 : ZMod p) = 0 := orderOf_eq_zero_iff_eq_zero.mp h
    exact (not_le_of_gt hp₂) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp he))
  obtain ⟨k',rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
  let K : ℝ := 2/q+2/h
  let f (A : Finset ℕ) : ℝ := if (p : ℤ) ∣ mass x u A then 1 else 0
  have hc : 0 < ((Sphere.layer h (k'+1)).card : ℝ) := by
    rw [Sphere.layer_card]; exact_mod_cast Nat.choose_pos hk
  change av (Sphere.layer h (k'+1)) f ≤ K
  apply (inv_mul_le_iff₀ hc).mpr
  apply Sphere.draw_le
  intro A ha
  let T := Sphere.spots h \ A
  have hs : T ⊆ Icc 1 h := sdiff_subset
  have hcards : T.card = h-k' := by
    dsimp [T]
    rw [card_sdiff_of_subset (mem_powersetCard.mp ha).1, Sphere.spots_card, (mem_powersetCard.mp ha).2]
  have hb : (h : ℝ) ≤ 2 * T.card := by
    exact_mod_cast (show h ≤ 2 * T.card by omega)
  have hzero : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hf (j : ℕ) (hj : j ∈ T) :
      f (insert j A) = if (p : ℤ) ∣ -u * mass x u A - (2 : ℤ)^j then 1 else 0 := by
    have hj' := (mem_sdiff.mp hj).2
    have he : mass x u (insert j A) = mass x u A + u*(2:ℤ)^j := by
      unfold mass
      rw [sum_insert hj']; ring
    unfold f
    rw [he]
    rcases hu with rfl|rfl
    · have e : -1 * mass x 1 A - (2:ℤ)^j = -(mass x 1 A + 1*(2:ℤ)^j) := by ring
      simp only [e,Int.dvd_neg]
    · simp only [neg_neg,one_mul,neg_mul,sub_eq_add_neg]
  change (∑ j ∈ T, f (insert j A)) ≤ _
  rw [sum_congr rfl hf, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  calc
    _ ≤ ((h/q + 1 : ℕ) : ℝ) := by exact_mod_cast divisor_positions hp hp₂ (-u * mass x u A) T hs
    _ ≤ (h : ℝ)/q + 1 := by
      push_cast
      gcongr
      apply (le_div_iff₀ (by exact_mod_cast hq : (0:ℝ) < q)).mpr
      exact_mod_cast Nat.div_mul_le_self h q
    _ = (h:ℝ)/2 * K := by dsimp [K]; field_simp
    _ ≤ (T.card:ℝ) * K := mul_le_mul_of_nonneg_right (by linarith) (by dsimp [K]; positivity)

lemma divisor_draw {p h k : ℕ} (hp : p.Prime) (hp₂ : 2 < p) (hk : k ≤ h)
    (hr : 1 ≤ min k (h-k)) (x u : ℤ) (hu : u = 1 ∨ u = -1) :
    av (Sphere.layer h k) (fun A => if (p : ℤ) ∣ mass x u A then 1 else 0) ≤
      (2 : ℝ) / (orderOf (2 : ZMod p) : ℝ) + 2 / h := by
  classical
  by_cases hh : 2*k ≤ h
  · exact divisor_draw_small hp hp₂ hk ((le_min_iff.mp hr).1) hh x u hu
  let s := Sphere.spots h
  let f (A : Finset ℕ) : ℝ :=
    if (p : ℤ) ∣ mass (x+u*∑ j ∈ s,(2:ℤ)^j) (-u) A then 1 else 0
  have hcomp (A : Finset ℕ) (ha : A ∈ Sphere.layer h k) :
      mass x u A = mass (x+u*∑ j ∈ s,(2:ℤ)^j) (-u) (s \ A) := by
    have hv := sum_sdiff (mem_powersetCard.mp ha).1 (f:=fun j => (2:ℤ)^j)
    unfold mass
    rw [← hv]
    ring
  have he : av (Sphere.layer h k) (fun A => if (p : ℤ) ∣ mass x u A then 1 else 0) =
      av (Sphere.layer h (h-k)) f := by
    unfold av
    rw [Sphere.layer_card,Sphere.layer_card,Nat.choose_symm hk]
    congr 1
    change (∑ A ∈ s.powersetCard k, _) = ∑ A ∈ s.powersetCard (h-k), f A
    have hs := Sphere.sum_compl s k (by simpa [s] using hk) f
    rw [show s.card = h from Sphere.spots_card h] at hs
    rw [← hs]
    apply sum_congr rfl
    intro A hA
    simp only [f, hcomp A hA]
  rw [he]
  apply divisor_draw_small hp hp₂ (by omega) (le_min_iff.mp hr).2 (by omega)
  rcases hu with rfl|rfl <;> simp


end
end LinnikProof
end

section

open Filter
open scoped Topology
namespace LinnikProof

lemma H_small {θ : ℝ} (hθ : θ < 1) :
    ∀ᶠ N : ℝ in atTop, N ^ θ ≤ N/4 := by
  have h := (tendsto_rpow_neg_atTop (show 0 < 1-θ by linarith)).eventually
    (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num))
  filter_upwards [h, eventually_gt_atTop (0:ℝ)] with N hs hN
  have he : -(1-θ) + 1 = θ := by ring
  rw [← he, Real.rpow_add hN, Real.rpow_one]
  nlinarith only [mul_le_mul_of_nonneg_right hs.le hN.le]

lemma log_h_bounds {H : ℝ} (hH : 2 ≤ H) :
    let h := Nat.floor (Real.log (H/2) / Real.log 2)
    H/4 ≤ (2:ℝ)^h ∧ (2:ℝ)^h ≤ H/2 := by
  intro h
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 ≤ Real.log (H/2) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) l2.le
  have hle := Nat.floor_le hq
  have hlt := Nat.lt_floor_add_one (Real.log (H/2) / Real.log 2)
  change (h : ℝ) ≤ _ at hle
  change _ < (h : ℝ) + 1 at hlt
  have hup := (le_div_iff₀ l2).mp hle
  have hdn := (div_lt_iff₀ l2).mp hlt
  have hpos : 0 < (2:ℝ)^h := by positivity
  constructor
  · apply (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    have q := (Real.log_lt_log_iff (by linarith : 0 < H/2) (by positivity : 0 < (2:ℝ)^h * 2)).mp
    rw [Real.log_mul hpos.ne' (by norm_num), Real.log_pow] at q
    exact (by linarith only [q (by linarith only [hdn])]: H ≤ 2^h*4)
  · apply (Real.log_le_log_iff hpos (by linarith : 0 < H/2)).mp
    simpa only [Real.log_pow] using hup

lemma omega_lower {θ N : ℝ} (hθ : 1/2 < θ) (hθ' : θ < 1) (hN : 16 ≤ N) :
    let H := N ^ θ
    let X := N/2
    let Δ := Real.log (H/Real.sqrt X) / Real.log X
    let ω := if Δ = 0 then 0 else Δ / Real.log (2/Δ)
    (θ-1/2) / Real.log (2/(θ-1/2)) ≤ ω := by
  intro H X Δ ω
  have hNp : 0 < N := by linarith
  have hXp : 0 < X := by dsimp [X]; positivity
  have hLX : 0 < Real.log X := Real.log_pos (by dsimp [X]; linarith)
  have hsub : 0 < θ-1/2 := by linarith
  have hlog : Real.log X = Real.log N - Real.log 2 := by
    dsimp [X]; rw [Real.log_div hNp.ne' (by norm_num)]
  have he : Δ = (θ * Real.log N - (Real.log X)/2) / Real.log X := by
    dsimp [Δ, H]
    rw [Real.log_div (Real.rpow_pos_of_pos hNp _).ne' (Real.sqrt_pos.2 hXp).ne',
      Real.log_rpow hNp, Real.log_sqrt hXp.le]
  have hd : θ-1/2 ≤ Δ := by
    rw [he, le_div_iff₀ hLX]
    have hl₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    simp only [hlog]; nlinarith only [mul_nonneg (show 0 ≤ θ by linarith) hl₂]
  have hd' : Δ < 2 := by
    rw [he, div_lt_iff₀ hLX]
    have hNlog : Real.log 2 * 4 ≤ Real.log N := by
      have q := Real.log_le_log (by norm_num : (0:ℝ) < 2^4) (by norm_num; exact hN)
      rw [Real.log_pow] at q
      push_cast at q; linarith
    have hNL : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    nlinarith only [hlog, hNlog, mul_nonneg (show 0 ≤ 1-θ by linarith) hNL, hLX]
  have hdp : 0 < Δ := hsub.trans_le hd
  have hLP : 0 < Real.log (2 / Δ) := Real.log_pos ((lt_div_iff₀ hdp).mpr (by linarith))
  have hLL : Real.log (2 / Δ) ≤ Real.log (2/(θ-1/2)) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hsub hd)
  change _ ≤ if Δ = 0 then 0 else _
  rw [if_neg hdp.ne']
  exact (div_le_div_of_nonneg_left hsub.le hLP hLL).trans
    (div_le_div_of_nonneg_right hd hLP.le)

end LinnikProof
end

section
open Finset
namespace LinnikProof

lemma expand_prod {α : Type*} [DecidableEq α] (P : Finset α) (w : α → ℝ) :
    ∏ p ∈ P, (1+w p) = ∑ Q ∈ P.powerset, ∏ p ∈ Q, w p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [prod_insert hp, ih, powerset_insert]
    have hdis : Disjoint P.powerset (P.powerset.image (insert p)) := by
      apply disjoint_left.mpr
      intro Q hQ hQi
      obtain ⟨R,_,rfl⟩ := mem_image.mp hQi
      exact hp ((mem_powerset.mp hQ) (mem_insert_self p R))
    rw [sum_union hdis, sum_image]
    · simp only [add_mul, one_mul, ← mul_sum]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun Q hQ => ((prod_insert (f := w) (fun h => hp ((mem_powerset.mp hQ) h)))).symm
    · intro A hA B hB h
      have ha := fun ha => hp (mem_powerset.mp hA ha)
      have hb := fun hb => hp (mem_powerset.mp hB hb)
      have rem (R : Finset α) (hr : p ∉ R) : (insert p R).erase p = R := by
        ext i
        simp only [mem_erase,mem_insert]
        by_cases hi : i=p
        · subst i; simp [hr]
        · simp [hi]
      simpa only [rem A ha,rem B hb] using congrArg (fun S : Finset α => S.erase p) h

lemma complement_prod_le {α : Type*} [DecidableEq α] (P : Finset α) (a : α → ℝ)
    (h0 : ∀ p ∈ P, 0 ≤ a p) (h1 : ∀ p ∈ P, a p ≤ 1) :
    1 - ∏ p ∈ P, a p ≤ ∑ p ∈ P, (1-a p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [prod_insert hp, sum_insert hp]
    have hQ := ih (fun p hp => h0 p (mem_insert_of_mem hp)) (fun p hp => h1 p (mem_insert_of_mem hp))
    have hpos : 0 ≤ ∏ p ∈ P, a p := prod_nonneg fun p hp => h0 p (mem_insert_of_mem hp)
    have hle : ∏ p ∈ P, a p ≤ 1 :=
      by
        simpa using (prod_le_prod₀ (s:=P) (f:=a) (g:=fun _ => (1:ℝ))
          (fun p hp => h0 p (mem_insert_of_mem hp)) (fun p hp => h1 p (mem_insert_of_mem hp)))
    have hh := mul_nonneg (sub_nonneg.mpr (h1 p (mem_insert_self p P))) (sub_nonneg.mpr hle)
    nlinarith only [hh,hQ]

lemma factor_tail {α : Type*} [DecidableEq α] (P : Finset α) (w : α → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) :
    0 ≤ 1-(∏ p ∈ P, (1+w p))⁻¹ ∧
    1-(∏ p ∈ P, (1+w p))⁻¹ ≤ min 1 (∑ p ∈ P, w p) := by
  have hp : 1 ≤ ∏ p ∈ P, (1+w p) := by
    simpa using (prod_le_prod₀ (s:=P) (f:=fun _ => (1:ℝ)) (g:=fun p => 1+w p)
      (fun _ _ => zero_le_one) (fun p hp => by linarith [hw p hp]))
  refine ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hp), le_min ?_ ?_⟩
  · have hi : 0 ≤ (∏ p ∈ P, (1+w p))⁻¹ := by positivity
    linarith
  · rw [← prod_inv_distrib]
    apply (complement_prod_le P _ (fun p h => inv_nonneg.mpr (by linarith [hw p h]))
      (fun p h => inv_le_one_of_one_le₀ (by linarith [hw p h]))).trans
    apply sum_le_sum
    intro p hp
    have hpos : 0 < 1+w p := by linarith [hw p hp]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    rw [← one_div]
    apply (le_div_iff₀ hpos).mpr
    nlinarith only [sq_nonneg (w p)]

lemma avg_truncation {ι : Type*} (s : Finset ι) (S V R : ι → ℝ)
    (hS : ∀ i ∈ s, 0 ≤ S i) (hR : ∀ i ∈ s, 0 ≤ R i)
    (hv0 : ∀ i ∈ s, 0 ≤ S i - V i)
    (hv1 : ∀ i ∈ s, S i - V i ≤ S i * min 1 (R i)) :
    0 ≤ av s S - av s V ∧ (av s S - av s V)^2 ≤
        av s (fun i => S i^2) * av s R := by
  have he : av s S - av s V = av s (fun i => S i - V i) := by
    unfold av; rw [sum_sub_distrib, mul_sub]
  rw [he]
  have ha0 : 0 ≤ av s (fun i => S i - V i) :=
    mul_nonneg (by positivity) (sum_nonneg hv0)
  have hR0 (i : ι) (hi : i ∈ s) : 0 ≤ min 1 (R i) := le_min zero_le_one (hR i hi)
  have hle : av s (fun i => (min 1 (R i))^2) ≤ av s R := av_mono fun i hi => by
    have hh := min_le_left (1:ℝ) (R i)
    have hh' := min_le_right (1:ℝ) (R i)
    nlinarith only [mul_nonneg (hR0 i hi) (sub_nonneg.mpr hh),hh']
  refine ⟨ha0,?_⟩
  calc
    _ ≤ (av s (fun i => S i * min 1 (R i)))^2 := pow_le_pow_left₀ ha0 (av_mono hv1) _
    _ ≤ av s (fun i => S i^2) * av s (fun i => (min 1 (R i))^2) := av_cs .. 
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))

end LinnikProof
end

section

open Finset
namespace LinnikProof
noncomputable section

def primeCut (Y : ℕ) := (Icc 3 Y).filter Nat.Prime
def wp (p : ℕ) : ℝ := 1 / ((p:ℝ)-2)

lemma prod_dvd {m : ℤ} {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    (↑(∏ p ∈ P, p) : ℤ) ∣ m ↔ ∀ p ∈ P, (p : ℤ) ∣ m := by
  -- Work on the natural absolute value of the target.
  simp only [Int.natCast_dvd]
  constructor
  · intro h p hp
    exact dvd_trans (dvd_prod_of_mem (f:=id) hp) h
  · induction P using Finset.induction_on with
    | empty => simp
    | @insert p P hp ih =>
      intro h
      rw [prod_insert hp]
      have pp := hP p (mem_insert_self ..)
      have hcop : Nat.Coprime p (∏ p ∈ P, p) := by
        apply Nat.Coprime.prod_right
        intro q hq
        apply pp.coprime_iff_not_dvd.mpr
        intro hdiv
        exact hp ((Nat.dvd_prime (hP q (mem_insert_of_mem hq))).mp hdiv |>.resolve_left pp.ne_one ▸ hq)
      exact hcop.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self ..))
        (ih (fun q hq => hP q (mem_insert_of_mem hq)) (fun q hq => h q (mem_insert_of_mem hq)))

lemma expected_trunc {ι : Type*} (s : Finset ι) (m : ι → ℤ) (Y : ℕ) :
    av s (fun i => ∏ p ∈ primeCut Y, (1 + if (p : ℤ) ∣ m i then wp p else 0)) =
      ∑ Q ∈ (primeCut Y).powerset, (∏ p ∈ Q, wp p) *
        av s (fun i => if (↑(∏ p ∈ Q, p) : ℤ) ∣ m i then 1 else 0) := by
  classical
  let P := primeCut Y
  have hh (Q : Finset ℕ) (hQ : Q ⊆ P) (i : ι) :
      (∏ p ∈ Q, (if (p : ℤ) ∣ m i then wp p else 0)) =
        (∏ p ∈ Q, wp p) * (if (↑(∏ p ∈ Q, p) : ℤ) ∣ m i then 1 else 0) := by
    split
    · next h =>
      simp only [mul_one]
      apply prod_congr rfl
      intro p hp
      have hpr := (prod_dvd (m:=m i) (P:=Q)
        (fun p hp => (mem_filter.mp (hQ hp)).2)).mp h p hp
      simp [hpr]
    · next h =>
      simp only [mul_zero]
      have hsome : ∃ p ∈ Q, ¬(p : ℤ) ∣ m i := by
        by_contra! hn
        exact h ((prod_dvd (P:=Q) (m:=m i) (fun p hp => (mem_filter.mp (hQ hp)).2)).mpr hn)
      obtain ⟨p,hp,hbad⟩ := hsome
      exact prod_eq_zero hp (if_neg hbad)
  change _ = ∑ Q ∈ P.powerset, _ 
  unfold av
  simp_rw [expand_prod]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun Q hQ => ?_
  simp only [hh Q (mem_powerset.mp hQ), ← mul_sum]
  ring

end
end LinnikProof
end

section

open Finset
namespace LinnikProof
noncomputable section

lemma reduce_e {d a : ℕ} (hd : 0 < d) (ha : 0 < a) (had : a < d) (ho : Odd d) :
    ∃ b t : ℕ, 3 ≤ t ∧ t ≤ d ∧ Odd t ∧ b.Coprime t ∧ BW.fiberE a d = BW.fiberE b t := by
  let g := a.gcd d
  let b := a/g
  let t := d/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hd
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have ht : t ∣ d := Nat.div_dvd_of_dvd hgd
  have hodd : Odd t := ho.of_dvd_nat ht
  have he : g*t = d := Nat.mul_div_cancel' hgd
  have ht3 : 3 ≤ t := by
    by_contra! h
    obtain ⟨r,hr⟩ := hodd
    have h1 : t = 1 := by omega
    rw [h1,mul_one] at he
    exact (not_le_of_gt had) (he ▸ Nat.le_of_dvd ha hga)
  refine ⟨b,t,ht3,Nat.le_of_dvd hd ht,hodd,Nat.coprime_div_gcd_div_gcd hg,?_⟩
  funext x
  have hb : g*b = a := Nat.mul_div_cancel' hga
  unfold BW.fiberE
  rw [← he,← hb]
  push_cast
  congr 1
  field_simp

lemma fourier_indicator {ι : Type*} (s : Finset ι) (f : ι → ℤ) {d : ℕ}
    (hd : 0 < d) (hs : 0 < s.card) :
    (↑(av s (fun i => if (d : ℤ) ∣ f i then 1 else 0) - 1/(d:ℝ)) : ℂ) =
      (d : ℂ)⁻¹ * ∑ a ∈ (range d).erase 0,
        (s.card : ℂ)⁻¹ * ∑ i ∈ s, BW.fiberE a d (f i) := by
  classical
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hsC : (s.card : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h0 : (s.card : ℂ)⁻¹ * ∑ i ∈ s, BW.fiberE 0 d (f i) = 1 := by
    simp [BW.fiberE,BW.e,hsC]
  push_cast
  apply sub_eq_iff_eq_add.mpr
  rw [one_div]
  conv_rhs => rhs; rw [← mul_one ((d:ℂ)⁻¹), ← h0]
  rw [← mul_add, sum_erase_add _ _ (mem_range.mpr hd)]
  simp only [← mul_sum]
  rw [sum_comm]
  simp only [BW.fiber_orth d hd]
  unfold av
  push_cast
  rw [mul_left_comm ((d:ℂ)⁻¹)]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  split <;> simp [hdC]

end
end LinnikProof
end

section

open Finset
namespace LinnikProof
noncomputable section

lemma equidist :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {d h k : ℕ}, 0 < d → Odd d →
      k ≤ h → 1 ≤ min k (h-k) → ∀ (x u : ℤ), (u = 1 ∨ u = -1) →
      |av (Sphere.layer h k) (fun A => if (d:ℤ) ∣ mass x u A then 1 else 0) - 1/(d:ℝ)| ≤
        C * Real.exp (-c * (min k (h-k) : ℝ) / Real.log (2 * (d:ℝ))) := by
  classical
  obtain ⟨C,c,hC,hc,hBW⟩ := BW.first_bound
  refine ⟨C,c,hC,hc,?_⟩
  intro d h k hd hod hk hr x u hu
  let s := Sphere.layer h k
  have hs : 0 < s.card := by change 0 < (Sphere.layer h k).card; rw [Sphere.layer_card]; exact Nat.choose_pos hk
  let B := C * Real.exp (-c * (min k (h-k) : ℝ) / Real.log (2 * (d:ℝ)))
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hu' : ∀ j ∈ Icc 1 h, (fun _ : ℕ => u) j = 1 ∨ (fun _ : ℕ => u) j = -1 := fun _ _ => hu
  have hsum (a : ℕ) (ha : a ∈ (range d).erase 0) :
      ‖(s.card:ℂ)⁻¹ * ∑ i ∈ s, BW.fiberE a d (mass x u i)‖ ≤ B := by
    obtain ⟨ha0,haD⟩ := mem_erase.mp ha
    obtain ⟨b,t,ht3,htD,hto,hcop,he⟩ := reduce_e hd (Nat.pos_of_ne_zero ha0) (mem_range.mp haD) hod
    rw [he]
    have hb := hBW h k x (fun _ => u) t (b:ℤ) hk hr hu' hto (by
      by_cases hh : 3 < t
      · exact Or.inl hh
      · refine Or.inr ⟨by omega,?_⟩
        rcases hu with rfl|rfl <;> simp) (by simpa using hcop)
    have heq (A : Finset ℕ) : (x+∑ j ∈ A, (fun _ : ℕ => u) j * (2:ℤ)^j) = mass x u A := by
      unfold mass
      rw [mul_sum]
    simp_rw [heq] at hb
    have hB' : ‖(s.card:ℂ)⁻¹ * ∑ i ∈ s, BW.fiberE b t (mass x u i)‖ ≤
        C * Real.exp (-c * (min k (h-k) : ℝ) / Real.log (2 * (t:ℝ))) := by
      simpa only [s,Sphere.layer_card,BW.fiberE,Int.cast_natCast] using hb
    refine hB'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
    have htR : 0 < Real.log (2*(t:ℝ)) := Real.log_pos (by exact_mod_cast (show 1 < 2*t by omega))
    have htpos : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hl : Real.log (2*(t:ℝ)) ≤ Real.log (2*(d:ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (Nat.mul_le_mul_left 2 htD))
    simpa only [neg_mul,neg_div] using
      (neg_le_neg (div_le_div_of_nonneg_left (mul_nonneg hc.le (show 0 ≤ (min k (h-k):ℝ) from le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hk)))) htR hl))
  change |av s _ - 1/(d:ℝ)| ≤ B
  rw [← Real.norm_eq_abs, ← Complex.norm_real, fourier_indicator s _ hd hs, norm_mul, norm_inv, Complex.norm_natCast]
  apply (inv_mul_le_iff₀ hdR).mpr
  calc
    _ ≤ ∑ a ∈ (range d).erase 0, ‖(s.card:ℂ)⁻¹ * ∑ i ∈ s, BW.fiberE a d (mass x u i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a ∈ (range d).erase 0, B := sum_le_sum hsum
    _ ≤ (d:ℝ) * B := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hB0
      exact_mod_cast ((card_erase_le (s := range d) (a := 0)).trans (by simp))

end
end LinnikProof
end

section

open Finset Filter
open scoped Topology
namespace LinnikProof
noncomputable section

def expectedCut (Y : ℕ) : ℝ := ∏ p ∈ primeCut Y, (1 + wp p / p)

lemma expectedCut_expand (Y : ℕ) :
    expectedCut Y = ∑ Q ∈ (primeCut Y).powerset, (∏ p ∈ Q, wp p) / (↑(∏ p ∈ Q,p):ℝ) := by
  unfold expectedCut
  rw [expand_prod]
  apply sum_congr rfl
  intro Q hQ
  rw [prod_div_distrib, Nat.cast_prod]

lemma expectedCut_inv (Y : ℕ) :
    expectedCut Y = (∏ p ∈ range (Y+1), Sphere.twin p)⁻¹ := by
  unfold expectedCut
  rw [← prod_inv_distrib, ← prod_filter_mul_prod_filter_not (s:=range (Y+1))
    (p:=fun p => Nat.Prime p ∧ 2 < p) (f:=fun p => (Sphere.twin p)⁻¹)]
  have he : (range (Y+1)).filter (fun p => p.Prime ∧ 2 < p) = primeCut Y := by
    ext p
    simp only [primeCut, mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨hh,hP,hlo⟩
      exact ⟨⟨by omega,by omega⟩,hP⟩
    · rintro ⟨⟨hl,hu⟩,hP⟩
      exact ⟨by omega,hP,by omega⟩
  rw [he]
  have h1 : ∏ p ∈ ((range (Y+1)).filter (fun p => ¬(Nat.Prime p ∧ 2 < p))), (Sphere.twin p)⁻¹ = 1 := by
    apply prod_eq_one
    intro p hp
    simp [Sphere.twin,(mem_filter.mp hp).2]
  rw [h1,mul_one]
  apply prod_congr rfl
  intro p hp
  obtain ⟨hpI,hpP⟩ := mem_filter.mp hp
  have hpr : 2 < p := by have h := (mem_Icc.mp hpI).1; omega
  have hprR : (2:ℝ) < p := by exact_mod_cast hpr
  have hpcond : Nat.Prime p ∧ 2 < p := ⟨hpP,hpr⟩
  have hl : Sphere.twin p = 1 - 1/((p:ℝ)-1)^2 := by simp [Sphere.twin,hpcond]
  rw [← one_div]
  apply (eq_div_iff (Sphere.twin_pos p).ne').mpr
  rw [hl,wp]
  field_simp [show (p:ℝ) ≠ 0 by linarith, show (p:ℝ)-2 ≠ 0 by linarith,
    show (p:ℝ)-1 ≠ 0 by linarith] <;> ring

lemma tendsto_expectedCut :
    Tendsto expectedCut atTop (𝓝 Sphere.C2⁻¹) := by
  have hP : HasProd Sphere.twin Sphere.C2 := Sphere.C2_eq_exp_tsum ▸ Sphere.hasProd_twin
  have hN : Tendsto (fun Y : ℕ => Y+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have ht := (hP.tendsto_prod_nat.comp hN).inv₀ Sphere.C2_pos.ne'
  convert ht using 1
  funext Y
  exact expectedCut_inv Y

end
end LinnikProof
end

section
open Finset Filter
open scoped Topology
namespace LinnikProof
noncomputable section

def trunc (Y : ℕ) (m : ℤ) : ℝ :=
  ∏ p ∈ primeCut Y, (1 + if (p:ℤ) ∣ m then wp p else 0)

lemma trunc_close (Y : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (h k : ℕ) (x u : ℤ),
      k ≤ h → K ≤ (min k (h-k):ℝ) → (u=1 ∨ u= -1) →
      |av (Sphere.layer h k) (fun A => trunc Y (mass x u A)) - expectedCut Y| ≤ ε := by
  classical
  obtain ⟨C,c,hC,hc,hE⟩ := equidist
  let P := primeCut Y
  let D := ∏ p ∈ P,p
  let W := ∏ p ∈ P, (1+wp p)
  have hWp (p : ℕ) (hp : p ∈ P) : 0 ≤ wp p := by
    have hp3 : 3 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
    have hh : (3:ℝ) ≤ p := by exact_mod_cast hp3
    unfold wp
    exact div_nonneg zero_le_one (by linarith)
  have hW : 0 < W := prod_pos (fun p hp => by linarith [hWp p hp])
  have hD : 0 < D := prod_pos (fun p hp => (mem_filter.mp hp).2.pos)
  have hlogD : 0 < Real.log (2*(D:ℝ)) := Real.log_pos (by exact_mod_cast (show 1 < 2*D by omega))
  have ht : Tendsto (fun r : ℝ => W*C*Real.exp (-(c/Real.log (2*(D:ℝ)))*r)) atTop (𝓝 0) := by
    have ht' := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_neg_of_pos (div_pos hc hlogD)))
    simpa using ht'.const_mul (W*C)
  obtain ⟨K,hK⟩ := (ht.eventually (eventually_lt_nhds he)).exists_forall_of_atTop
  refine ⟨max 1 K, le_max_left ..,?_⟩
  intro h k x u hk hr hu
  have hr0 : (0:ℝ) ≤ min k (h-k) := by positivity
  have hr1 : 1 ≤ min k (h-k) := by exact_mod_cast ((le_max_left _ _).trans hr)
  have hK' := hK _ ((le_max_right _ _).trans hr)
  let A := Sphere.layer h k
  let coeff (Q : Finset ℕ) := ∏ p ∈ Q,wp p
  let err (Q : Finset ℕ) :=
    av A (fun i => if (↑(∏ p ∈ Q,p):ℤ) ∣ mass x u i then 1 else 0) - 1/(↑(∏ p ∈ Q,p):ℝ)
  change |av A _ - expectedCut Y| ≤ _
  unfold trunc
  rw [expected_trunc,expectedCut_expand,← sum_sub_distrib]
  have heq : (∑ Q ∈ P.powerset, ((∏ p ∈ Q,wp p) *
      av A (fun i => if (↑(∏ p ∈ Q,p):ℤ) ∣ mass x u i then 1 else 0) -
      (∏ p ∈ Q,wp p)/(↑(∏ p ∈ Q,p):ℝ))) =
      ∑ Q ∈ P.powerset, coeff Q * err Q := by
    apply sum_congr rfl
    intro Q hQ
    unfold coeff err
    ring
  rw [heq]
  let v := C*Real.exp (-(c/Real.log (2*(D:ℝ)))*(min k (h-k):ℝ))
  calc
    _ ≤ ∑ Q ∈ P.powerset, |coeff Q * err Q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ Q ∈ P.powerset, coeff Q * v := by
      apply sum_le_sum
      intro Q hQ
      let d := ∏ p ∈ Q,p
      have hs := mem_powerset.mp hQ
      have h1 : 0 < d := prod_pos (fun p hp => (mem_filter.mp (hs hp)).2.pos)
      have hd : d ≤ D := Nat.le_of_dvd hD (prod_dvd_prod_of_subset Q P id hs)
      have ho : Odd d := by
        have aux (R : Finset ℕ) (hr : ∀ p ∈ R, Odd p) : Odd (∏ p ∈ R,p) := by
          induction R using Finset.induction_on with
          | empty => simp
          | @insert p R hp ih =>
            rw [prod_insert hp]
            exact (hr p (mem_insert_self ..)).mul (ih (fun q hq => hr q (mem_insert_of_mem hq)))
        apply aux
        intro p hp
        apply (mem_filter.mp (hs hp)).2.odd_of_ne_two
        have hz := (mem_Icc.mp (mem_filter.mp (hs hp)).1).1
        omega
      have hw : 0 ≤ coeff Q := prod_nonneg (fun p hp => hWp p (hs hp))
      rw [abs_mul,abs_of_nonneg hw]
      apply mul_le_mul_of_nonneg_left _ hw
      have hz := hE h1 ho hk hr1 x u hu
      apply hz.trans
      unfold v
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
      have hlog : 0 < Real.log (2*(d:ℝ)) := Real.log_pos (by exact_mod_cast (show 1 < 2*d by omega))
      have hh : Real.log (2*(d:ℝ)) ≤ Real.log (2*(D:ℝ)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (Nat.mul_le_mul_left 2 hd))
      rw [neg_mul,neg_div,neg_mul,← div_mul_eq_mul_div,neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc.le hlog hh) (le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hk)))
    _ = W*v := by rw [← sum_mul]; congr 1; exact (expand_prod P wp).symm
    _ ≤ ε := by dsimp [v]; simpa only [mul_assoc] using hK'.le

end
end LinnikProof
end

section

open Finset
namespace LinnikProof
noncomputable section

lemma order_big {p T : ℕ} (hp : p.Prime) (hp₂ : 2 < p) (h : 2^T < p) :
    T < orderOf (2 : ZMod p) := by
  let _inst : Fact p.Prime := ⟨hp⟩
  let q := orderOf (2 : ZMod p)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hzero
    exact (not_le_of_gt hp₂) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp hzero))
  have hqp : 0 < q := Nat.pos_of_ne_zero fun hz => htwo (orderOf_eq_zero_iff_eq_zero.mp hz)
  have hpow : 1 < 2^q := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hqp.ne'
  have he : ((2^q-1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_one]
    change (2 : ZMod p) ^ orderOf (2 : ZMod p) - 1 = 0
    rw [pow_orderOf_eq_one,sub_self]
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp he
  have hh := Nat.le_of_dvd (by omega : 0 < 2^q-1) hdiv
  by_contra! hn
  have hb : 2^q ≤ 2^T := Nat.pow_le_pow_right (by decide) hn
  omega

lemma local_w_le {p : ℕ} (hp : 3 ≤ p) : wp p ≤ 3/(p:ℝ) := by
  unfold wp
  have hh : (3 : ℝ) ≤ p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-2) (by linarith : 0 < (p:ℝ))]
  linarith

lemma reciprocal_le_log {P : Finset ℕ} (D : ℕ) (hP : P ⊆ Icc 1 D) :
    (∑ p ∈ P, 1/(p:ℝ)) ≤ 1 + Real.log D := by
  calc
    _ ≤ ∑ p ∈ Icc 1 D, 1/(p:ℝ) := sum_le_sum_of_subset_of_nonneg hP fun _ _ _ => by positivity
    _ = (harmonic D : ℝ) := by
      have he : Icc 1 D = Ico 1 (D+1) := by ext i; simp only [mem_Icc,mem_Ico]; omega
      rw [he,sum_Ico_eq_sum_range,harmonic]
      simp only [Nat.add_sub_cancel, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      exact sum_congr rfl fun j _ => by rw [Nat.add_comm]
    _ ≤ _ := harmonic_le_one_add_log D

lemma small_prime_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (h k T : ℕ) (x u : ℤ), 0 < h → k ≤ h → 1 ≤ min k (h-k) →
      2 ≤ T → (u = 1 ∨ u = -1) →
      (∑ p ∈ (Icc (2^T+1) (h^2)).filter Nat.Prime, wp p *
        av (Sphere.layer h k) (fun A => if (p:ℤ) ∣ mass x u A then 1 else 0)) ≤
        6 * C * Real.log (2*(T:ℝ))/T + 6 * (1+Real.log ((h^2 : ℕ):ℝ))/h := by
  obtain ⟨C,hC,hTail⟩ := Goldbach.OrderTail.tail
  refine ⟨C,hC,?_⟩
  intro h k T x u hh hk hr hT hu
  let P := (Icc (2^T+1) (h^2)).filter Nat.Prime
  let w (p : ℕ) : ℝ := 1/((p:ℝ)*(orderOf (2 : ZMod p):ℝ))
  have hpow : 4 ≤ (2:ℕ)^T := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hT
  have hP (p : ℕ) (hp : p ∈ P) : 2^T < p ∧ p ≤ h^2 ∧ p.Prime := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact ⟨by have hd := (mem_Icc.mp h1).1; omega,(mem_Icc.mp h1).2,h2⟩
  have hpS : P ⊆ (Icc 3 (h^2)).filter
      (fun p => Odd p ∧ (∀ q ∈ p.primeFactors, p.factorization q ≤ 1) ∧ T < orderOf (2 : ZMod p)) := by
    intro p hp
    obtain ⟨hp1,hp2,hp3⟩ := hP p hp
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hp2⟩, hp3.odd_of_ne_two (by omega),?_,order_big hp3 (by omega) hp1⟩
    intro q hq
    rw [hp3.primeFactors,mem_singleton] at hq
    rw [hq,hp3.factorization_self]
  have hpH : P ⊆ Icc 1 (h^2) := fun p hp => mem_Icc.mpr ⟨by have hd := (hP p hp).1; omega,(hP p hp).2.1⟩
  change (∑ p ∈ P, _) ≤ _
  calc
    _ ≤ ∑ p ∈ P, (6 * w p + (6/(h:ℝ)) * (1/(p:ℝ))) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp1,hp2,hp3⟩ := hP p hp
      have hwp : 0 ≤ wp p := by
        have hpR : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
        exact div_nonneg zero_le_one (by linarith [hpR])
      have hpr := divisor_draw hp3 (by omega : 2 < p) hk hr x u hu
      have hsum : 0 ≤ (2:ℝ)/(orderOf (2:ZMod p):ℝ) + 2/h := by positivity
      calc
        _ ≤ 3/(p:ℝ) * (2/(orderOf (2:ZMod p):ℝ)+2/h) :=
          (mul_le_mul_of_nonneg_left hpr hwp).trans
            (mul_le_mul_of_nonneg_right (local_w_le (by omega)) hsum)
        _ = _ := by unfold w; ring
    _ = (6 * ∑ p ∈ P, w p) + (6/(h:ℝ)) * ∑ p ∈ P, 1/(p:ℝ) := by simp only [sum_add_distrib,mul_sum]
    _ ≤ _ := by
      have hs : (∑ p ∈ P, w p) ≤ C * Real.log (2*(T:ℝ))/T :=
        (sum_le_sum_of_subset_of_nonneg hpS (fun _ _ _ => by unfold w; positivity)).trans (hTail T (h^2) hT)
      have ht := reciprocal_le_log (h^2) hpH
      have hl := mul_le_mul_of_nonneg_left hs (show 0 ≤ (6:ℝ) by norm_num)
      have hr' := mul_le_mul_of_nonneg_left ht (show 0 ≤ 6/(h:ℝ) by positivity)
      convert add_le_add hl hr' using 1 <;> ring

end
end LinnikProof
end

section

open Finset
namespace LinnikProof
noncomputable section

lemma large_prime_tail {m h : ℕ} {B : ℝ} (hm : 0 < m) (hh : 0 < h) (hh₂ : 2 ≤ h)
    (hB : Real.log (m:ℝ) ≤ B * h * Real.log 2) :
    (∑ p ∈ m.primeFactors.filter (fun p => h^2 < p), wp p) ≤ 3*B/h := by
  let P := m.primeFactors.filter (fun p => h^2 < p)
  have hpos : 0 < (h:ℝ) := by exact_mod_cast hh
  have hc : (P.card:ℝ) ≤ B*h := by
    apply (le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ)<2)))
    calc
      _ ≤ (m.primeFactors.card:ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (Real.log_nonneg (by norm_num))
      _ ≤ _ := (SpShift.size m hm).trans hB
  change (∑ p ∈ P,_) ≤ _
  calc
    _ ≤ ∑ p ∈ P, 3/(h:ℝ)^2 := by
      apply sum_le_sum
      intro p hp
      have hp0 := (mem_filter.mp hp).2
      have hhh : 4 ≤ h^2 := by
        simpa using (Nat.pow_le_pow_left hh₂ 2)
      refine (local_w_le (by omega)).trans ?_
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast hp0.le
    _ = (P.card:ℝ)*(3/(h:ℝ)^2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (B*h)*(3/(h:ℝ)^2) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp

end
end LinnikProof
end

section
open Finset
namespace LinnikProof

lemma sum_digits (h : ℕ) : ∑ j ∈ Icc 1 h, (2 : ℕ)^j + 2 = 2 * 2^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have he : Icc 1 (h+1) = insert (h+1) (Icc 1 h) := by
      ext x
      simp only [mem_Icc,mem_insert]
      omega
    rw [he, sum_insert (by simp), pow_succ]
    omega

lemma digits_bound {h : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 h) :
    Even (∑ j ∈ A, (2 : ℕ)^j) ∧ (∑ j ∈ A, (2 : ℕ)^j) ≤ 2*2^h := by
  constructor
  · induction A using Finset.induction_on with
    | empty => simp
    | @insert j A hj ih =>
      rw [sum_insert hj]
      have hj' := (mem_Icc.mp (hA (mem_insert_self ..))).1
      obtain ⟨d,hd⟩ : ∃ d, j=d+1 := ⟨j-1,by omega⟩
      exact (show Even ((2:ℕ)^j) from by rw [hd,pow_succ]; exact even_two.mul_left _).add
        (ih (fun j hj => hA (mem_insert_of_mem hj)))
  · have := sum_le_sum_of_subset_of_nonneg (f:=fun j => (2:ℕ)^j) hA (by intros; positivity)
    have hd := sum_digits h
    omega

lemma count_change {N m : ℕ} (hm : m ≤ N) (A : Finset ℕ)
    (hA : m + ∑ j ∈ A, (2:ℕ)^j = N) (H : ℝ) :
    ((Icc 2 N ×ˢ Icc 2 N).filter
      (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧
        pq.1 + pq.2 + ∑ j ∈ A, (2:ℕ)^j = N ∧ |(pq.1 : ℝ) - (pq.2 : ℝ)| ≤ H)).card =
    ((Icc 2 m ×ˢ Icc 2 m).filter
      (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧
        pq.1 + pq.2 = m ∧ |(pq.1 : ℝ) - (pq.2 : ℝ)| ≤ H)).card := by
  congr 1
  ext ⟨p,q⟩
  simp only [mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hp,hp'⟩,⟨hq,hq'⟩⟩,hpP,hqP,he,habs⟩
    exact ⟨⟨⟨hp,by omega⟩,⟨hq,by omega⟩⟩,hpP,hqP,by omega,habs⟩
  · rintro ⟨⟨⟨hp,hp'⟩,⟨hq,hq'⟩⟩,hpP,hqP,he,habs⟩
    exact ⟨⟨⟨hp,hp'.trans hm⟩,⟨hq,hq'.trans hm⟩⟩,hpP,hqP,by omega,habs⟩

end LinnikProof
end

section

open Finset
namespace LinnikProof
noncomputable section

def depth (H : ℝ) : ℕ := Nat.floor (Real.log (H/2) / Real.log 2)
def tnat (N : ℕ) (A : Finset ℕ) : ℕ := N - ∑ j ∈ A, (2:ℕ)^j

lemma natural_window {N h : ℕ} {A : Finset ℕ} {H : ℝ}
    (hA : A ⊆ Icc 1 h) (hN : Even N)
    (hsmall : H ≤ (N:ℝ)/4) (hpow : (2:ℝ)^h ≤ H/2) :
    (N:ℝ)-H ≤ (tnat N A:ℝ) ∧ tnat N A ≤ N ∧ Even (tnat N A) ∧
      (tnat N A : ℤ) = mass N (-1) A := by
  obtain ⟨hev,hS⟩ := digits_bound hA
  have hSR : (↑(∑ j ∈ A, (2:ℕ)^j) : ℝ) ≤ H := by
    have he : (↑(∑ j ∈ A, (2:ℕ)^j) : ℝ) ≤ 2*2^h := by exact_mod_cast hS
    linarith
  have hSN : (∑ j ∈ A, (2:ℕ)^j) ≤ N := by
    exact_mod_cast (show (↑(∑ j ∈ A, (2:ℕ)^j) : ℝ) ≤ N by linarith [Nat.cast_nonneg (α:=ℝ) N])
  refine ⟨?_,Nat.sub_le ..,?_,?_⟩
  · rw [tnat,Nat.cast_sub hSN]; linarith
  · obtain ⟨a,ha⟩ := hN
    obtain ⟨b,hb⟩ := hev
    exact ⟨a-b,by unfold tnat; omega⟩
  · unfold tnat mass
    rw [Int.natCast_sub hSN]
    push_cast
    ring

lemma pearson_logs {N : ℝ} (hN : 16 ≤ N) :
    let D := (Real.log N)^2/(Real.log (N/4))^2
    1 ≤ D ∧ D ≤ 4 := by
  intro D
  have h₀ : 0 < Real.log (N/4) := Real.log_pos (by linarith)
  have hl := Real.log_le_log (by linarith : 0 < N/4) (by linarith : N/4 ≤ N)
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have h₄ : Real.log 4 * 2 ≤ Real.log N := by
    have h := Real.log_le_log (show 0 < (4:ℝ)^2 by norm_num) (by norm_num; exact hN)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have he : Real.log (N/4) = Real.log N - Real.log 4 := by
    rw [Real.log_div (by linarith : N ≠ 0) (by norm_num : (4:ℝ) ≠ 0)]
  change 1 ≤ _ ∧ _ ≤ 4
  rw [le_div_iff₀ (sq_pos_of_pos h₀), div_le_iff₀ (sq_pos_of_pos h₀), one_mul]
  refine ⟨pow_le_pow_left₀ h₀.le hl 2,?_⟩
  have hh : Real.log N ≤ 2 * Real.log (N/4) := by linarith
  nlinarith only [pow_le_pow_left₀ hL hh 2]

end
end LinnikProof
end

section

open Finset Filter
open scoped Topology
namespace LinnikProof
noncomputable section

lemma params {N : ℕ} {θ H : ℝ} (hθ : 1/2 < θ) (hN : 512 ≤ N)
    (hH : H = (N:ℝ)^θ) (hsmall : H ≤ (N:ℝ)/4) :
    16 ≤ H ∧ Sphere.Scale 2 4 ((N:ℝ)/2) H ∧
      H/4 ≤ (2:ℝ)^(depth H) ∧ (2:ℝ)^(depth H) ≤ H/2 := by
  have hN' : (512:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 ≤ (N:ℝ)/2 := by positivity
  have hHp : √((N:ℝ)/2) ≤ H := by
    rw [Real.sqrt_eq_rpow,hH]
    exact (Real.rpow_le_rpow hN0 (by linarith) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hθ.le)
  have h16 : 16 ≤ H := (Real.le_sqrt_of_sq_le (by linarith)).trans hHp
  refine ⟨h16,⟨by decide,by norm_num,by linarith,by norm_num; linarith,hHp,by linarith⟩,?_⟩
  exact log_h_bounds (by linarith)

lemma log_height {N : ℕ} {θ H : ℝ} (hθ : 1/2 < θ) (hN : 512 ≤ N)
    (hH : H = (N:ℝ)^θ) (hsmall : H ≤ (N:ℝ)/4) :
    2 ≤ depth H ∧ Real.log (N:ℝ) ≤ 4 * depth H * Real.log 2 := by
  obtain ⟨h16,hScale,hhlo,hhhi⟩ := params hθ hN hH hsmall
  let h := depth H
  have hN' : (512:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N:ℝ) := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : 2 ≤ h := by
    have hh : (2:ℝ)^2 ≤ (2:ℝ)^h := by norm_num; linarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp hh
  have hHB : H ≤ (2:ℝ)^h*4 := by linarith
  have hlog := Real.log_le_log (by linarith : 0 < H) hHB
  rw [Real.log_mul (by positivity) (by norm_num),Real.log_pow,hH,Real.log_rpow hNp] at hlog
  have e4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  rw [e4] at hlog
  have hθ' : 0 ≤ θ-1/2 := sub_nonneg.mpr hθ.le
  have hH' : (2:ℝ) ≤ h := by exact_mod_cast h2
  have hlN : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by linarith)
  exact ⟨h2,by
    nlinarith only [hlog,mul_nonneg hθ' hlN,mul_nonneg (show 0 ≤ (h:ℝ)-2 by linarith) hl2.le]⟩

lemma target_eq {N : ℕ} {A : Finset ℕ} (h : (tnat N A : ℤ) = mass N (-1) A) :
    Sphere.target 2 N (fun _ => -1) A = (tnat N A : ℤ) := by
  unfold Sphere.target
  rw [h,mass,mul_sum]
  norm_num

lemma S_lower (m : ℕ) : 2*Sphere.C2 ≤ Sphere.S m := by
  rw [Sphere.S_eq_two_C2_singular]
  exact le_mul_of_one_le_right (by have := Sphere.C2_pos; positivity) (CentralSelberg.singular_one_le _)

end
end LinnikProof
end

section
open Finset
namespace LinnikProof
noncomputable section

lemma av_zero {ι : Type*} (s : Finset ι) : av s (fun _ => 0) = 0 := by simp [av]

lemma av_const {ι : Type*} {s : Finset ι} (hs : 0 < s.card) (c : ℝ) :
    av s (fun _ => c) = c := by
  have hh : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [av,sum_const,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hh,one_mul]

lemma av_add {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    av s (fun i => f i+g i) = av s f+av s g := by simp only [av,sum_add_distrib,mul_add]

lemma av_sub {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    av s (fun i => f i-g i) = av s f-av s g := by simp only [av,sum_sub_distrib,mul_sub]

lemma av_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    av s (fun i => c*f i) = c*av s f := by simp only [av,← mul_sum]; ac_rfl

lemma av_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → κ → ℝ) :
    av s (fun i => ∑ j ∈ t,f i j) = ∑ j ∈ t,av s (fun i => f i j) := by
  unfold av
  rw [sum_comm,mul_sum]

lemma av_l2 {ι : Type*} {s : Finset ι} (hs : 0 < s.card) (f : ι → ℝ) :
    (av s (fun i => |f i|))^2 ≤ av s (fun i => f i^2) := by
  have h := av_cs (s:=s) (fun i => |f i|) (fun _ => 1)
  simpa only [mul_one,one_pow,av_const hs, sq_abs] using h

lemma av_abs_le_of_l2 {ι : Type*} {s : Finset ι} (hs : 0 < s.card) {f : ι → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) (hf : av s (fun i => f i^2) ≤ ε^2) :
    av s (fun i => |f i|) ≤ ε := by
  have hnn : 0 ≤ av s (fun i => |f i|) := mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hε ((av_l2 hs f).trans hf)

end
end LinnikProof
end

section

open Finset Filter
open scoped Topology
namespace LinnikProof
noncomputable section

lemma log_ratio : Tendsto (fun N : ℝ => (Real.log N)^2/(Real.log (N/4))^2) atTop (𝓝 1) := by
  have hlog := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h : Tendsto (fun N : ℝ => 1 - Real.log 4 * (Real.log N)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hlog.const_mul (Real.log 4))
  have h' := (h.pow 2).inv₀ (by norm_num : (1:ℝ)^2 ≠ 0)
  rw [show ((1:ℝ)^2)⁻¹ = 1 by norm_num] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (4:ℝ)] with N hN
  have hp : 0 < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have hl' : 0 < Real.log (N/4) := Real.log_pos (by linarith)
  rw [Real.log_div hp.ne' (by norm_num)] at hl' ⊢
  field_simp [hl.ne', hl'.ne'] <;> ring

lemma remainder_h :
    Tendsto (fun h : ℝ => (1 + Real.log (h^2)) / h) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun h : ℝ => h⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h₂ : Tendsto (fun h : ℝ => Real.log h / h) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := h₁.add (h₂.const_mul (2:ℝ))
  refine (by simpa using h : Tendsto (fun h : ℝ => h⁻¹ + 2 * (Real.log h / h)) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Real.log_pow]
  ring

lemma remainder_T :
    Tendsto (fun T : ℝ => Real.log (2*T) / T) atTop (𝓝 0) := by
  have h₁ := tendsto_inv_atTop_zero.const_mul (Real.log 2)
  have h₂ : Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := h₁.add h₂
  refine (by simpa using h : Tendsto (fun T : ℝ => Real.log 2 * T⁻¹ + Real.log T/T) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Real.log_mul (by norm_num) hx.ne']
  ring

end
end LinnikProof
end

section

open Finset
namespace LinnikProof
noncomputable section

def smallPF (m Y : ℕ) := (m.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ Y)
def largePF (m Y : ℕ) := (m.primeFactors.filter (fun p => 2 < p)).filter (fun p => Y < p)
def rem (m Y : ℕ) := ∑ p ∈ largePF m Y, wp p

lemma trunc_eq {m Y : ℕ} (hm : 0 < m) :
    trunc Y (m:ℤ) = ∏ p ∈ smallPF m Y, (1+wp p) := by
  classical
  have hs : (primeCut Y).filter (fun p => p ∣ m) = smallPF m Y := by
    ext p
    simp only [primeCut,smallPF,mem_filter,mem_Icc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,hp⟩,h3⟩
      exact ⟨⟨⟨hp,h3,hm.ne'⟩,by omega⟩,h2⟩
    · rintro ⟨⟨⟨hp,h3,_⟩,h1⟩,h2⟩
      exact ⟨⟨⟨by omega,h2⟩,hp⟩,h3⟩
  rw [← hs, prod_filter]
  unfold trunc
  apply prod_congr rfl
  intro p hp
  simp only [Int.natCast_dvd_natCast]
  split <;> simp

lemma sing_error {m Y : ℕ} (hm : 0 < m) :
    let S := Sphere.S m
    let V := 2*Sphere.C2 * trunc Y (m:ℤ)
    0 ≤ S-V ∧ S-V ≤ S * min 1 (rem m Y) := by
  intro S V
  let U := ∏ p ∈ smallPF m Y, (1+wp p)
  let L := ∏ p ∈ largePF m Y, (1+wp p)
  have hpz (p : ℕ) (h : 2 < p) : 0 ≤ wp p := by
    have hh : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    unfold wp; exact div_nonneg zero_le_one (by linarith)
  have hL : 0 < L := prod_pos (fun p hp => by
    linarith [hpz p (mem_filter.mp (mem_filter.mp hp).1).2])
  have hsplit : (∏ p ∈ m.primeFactors.filter fun p => 2 < p, (1+wp p)) = U*L := by
    unfold U L smallPF largePF

    simpa only [not_le] using (prod_filter_mul_prod_filter_not (s:=m.primeFactors.filter fun p => 2 < p) (p:=fun p => p≤Y)
      (f:=fun p => 1+wp p)).symm
  have hS : S = 2*Sphere.C2*(U*L) := by
    unfold S Sphere.S
    congr 1
    rw [← hsplit]
    apply prod_congr rfl
    intro p hp
    have hpR : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    unfold wp
    field_simp
    ring
  have hV : V = S*L⁻¹ := by
    dsimp only [V]
    rw [trunc_eq hm,hS]
    change 2*Sphere.C2*U = _
    field_simp
  rw [hV, ← mul_one_sub]
  obtain ⟨h1,h2⟩ := factor_tail (largePF m Y) wp fun p hp => hpz p (mem_filter.mp (mem_filter.mp hp).1).2
  exact ⟨mul_nonneg (Sphere.S0 _) h1, mul_le_mul_of_nonneg_left h2 (Sphere.S0 _)⟩

end
end LinnikProof
end

section

open Finset Filter
open scoped Topology
namespace LinnikProof
noncomputable section

lemma tail_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ (h k T : ℕ), 2 ≤ h → k ≤ h → 1 ≤ min k (h-k) →
      2 ≤ T → ∀ (x u : ℤ), (u = 1 ∨ u = -1) →
      (∀ A ∈ Sphere.layer h k, 0 < mass x u A ∧
        Real.log ((mass x u A).natAbs:ℝ) ≤ 4*h*Real.log 2) →
      av (Sphere.layer h k) (fun A => rem (mass x u A).natAbs (2^T)) ≤
        6*C*(Real.log (2*(T:ℝ))/T) + 6*((1+Real.log ((h:ℝ)^2))/h) + 12/(h:ℝ) := by
  obtain ⟨C,hC,hTail⟩ := small_prime_tail
  refine ⟨C,hC,?_⟩
  intro h k T hh hk hr hT x u hu hMass
  let s := Sphere.layer h k
  let P := (Icc (2^T+1) (h^2)).filter Nat.Prime
  have hs : 0 < s.card := by unfold s; rw [Sphere.layer_card]; exact Nat.choose_pos hk
  let F (A : Finset ℕ) := ∑ p ∈ P, wp p * (if (p:ℤ) ∣ mass x u A then 1 else 0)
  have hpow : 4 ≤ (2:ℕ)^T := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hT
  have hpoint (A : Finset ℕ) (hA : A ∈ s) :
      rem (mass x u A).natAbs (2^T) ≤ F A + 12/(h:ℝ) := by
    obtain ⟨hp,hlog⟩ := hMass A hA
    let m := (mass x u A).natAbs
    have hm : 0 < m := Int.natAbs_pos.mpr (ne_of_gt hp)
    have hdvd (p : ℕ) : p ∣ m ↔ (p:ℤ) ∣ mass x u A := Int.natCast_dvd.symm
    let R := largePF m (2^T)
    rw [show rem m (2^T) = ∑ p ∈ R, wp p from rfl]
    rw [← sum_filter_add_sum_filter_not R (fun p => p ≤ h^2)]
    have hR : R.filter (fun p => p ≤ h^2) = P.filter (fun p : ℕ => (p:ℤ) ∣ mass x u A) := by
      ext p
      simp only [R,largePF,P,mem_filter,mem_Icc,Nat.mem_primeFactors,hdvd p,hm.ne',and_true]
      constructor
      · rintro ⟨⟨⟨⟨hp,hpd⟩,h2⟩,hT⟩,hh⟩
        exact ⟨⟨⟨by omega,hh⟩,hp⟩,hpd.1⟩
      · rintro ⟨⟨⟨hpT,hph⟩,hpP⟩,hpd⟩
        exact ⟨⟨⟨⟨hpP,⟨hpd,hm.ne'⟩⟩,by omega⟩,by omega⟩,hph⟩
    have hF : (∑ p ∈ R.filter (fun p => p ≤ h^2),wp p) = F A := by
      rw [hR,sum_filter]
      apply sum_congr rfl
      intro p hp
      by_cases hd : (p:ℤ) ∣ mass x u A <;> simp [hd]
    rw [hF]
    apply add_le_add_right
    calc
      _ ≤ ∑ p ∈ m.primeFactors.filter (fun p => h^2 < p), wp p := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          have h₁ := mem_filter.mp hp
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h₁.1).1).1,by have hv := h₁.2; omega⟩
        · intro p hp hn
          have hpR : (2:ℝ) < p := by
            have pp := (mem_filter.mp hp).2
            have hh2 : 4 ≤ h^2 := Nat.pow_le_pow_left hh 2
            exact_mod_cast (show 2 < p by omega)
          unfold wp; exact div_nonneg zero_le_one (by linarith)
      _ ≤ _ := by simpa only [show 3*(4:ℝ)=12 by norm_num] using large_prime_tail hm (by omega) hh hlog
  calc
    _ ≤ av s (fun A => F A + 12/(h:ℝ)) := av_mono hpoint
    _ = av s F + 12/(h:ℝ) := by rw [av_add,av_const hs]
    _ ≤ _ := by
      unfold F
      rw [av_sum]
      simp_rw [av_mul]
      apply add_le_add_left
      push_cast
      convert hTail h k T x u (by omega) hk hr hT hu using 1 <;> push_cast <;> ring

end
end LinnikProof
end

section

open Finset Filter
open scoped Topology
namespace LinnikProof
noncomputable section

lemma mean_sing {K ε : ℝ} (hK : 0 < K) (he : 0 < ε) :
    ∃ r₀ : ℝ, ∃ h₀ : ℕ, 1 ≤ r₀ ∧ 2 ≤ h₀ ∧
      ∀ (h k : ℕ) (x u : ℤ), h₀ ≤ h → k ≤ h → r₀ ≤ (min k (h-k):ℝ) →
      (u=1 ∨ u= -1) →
      (∀ A ∈ Sphere.layer h k, 0 < mass x u A ∧
        Real.log ((mass x u A).natAbs:ℝ) ≤ 4*h*Real.log 2) →
      av (Sphere.layer h k) (fun A => Sphere.S (mass x u A).natAbs ^ 2) ≤ K →
      |av (Sphere.layer h k) (fun A => Sphere.S (mass x u A).natAbs) - 2| ≤ ε := by
  obtain ⟨C,hC,hTail⟩ := tail_mean
  let η := (ε/3)^2/K
  let e := ε/(6*Sphere.C2)
  have hη : 0 < η := by dsimp [η]; positivity
  have he' : 0 < e := by dsimp [e]; have h := Sphere.C2_pos; positivity
  have hTp : Tendsto (fun T : ℕ => (2:ℕ)^T) atTop atTop :=
    tendsto_atTop_mono (fun T => (Nat.lt_two_pow_self (n:=T)).le) tendsto_id
  have hprod := (tendsto_expectedCut.comp hTp).eventually (Metric.ball_mem_nhds _ he')
  have hNat : Tendsto (fun T : ℕ => 6*C*(Real.log (2*(T:ℝ))/T)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((remainder_T.const_mul (6*C)).comp tendsto_natCast_atTop_atTop)
  have hlim := hNat.eventually (eventually_lt_nhds (show 0 < η/2 by positivity))
  obtain ⟨T,hT,hTprod,hTsmall⟩ : ∃ T : ℕ, 2 ≤ T ∧
      |expectedCut (2^T) - Sphere.C2⁻¹| < e ∧
      6*C*(Real.log (2*(T:ℝ))/T) < η/2 := by
    have h : ∀ᶠ T : ℕ in atTop, 2 ≤ T ∧
        |expectedCut (2^T) - Sphere.C2⁻¹| < e ∧
        6*C*(Real.log (2*(T:ℝ))/T) < η/2 := by
      filter_upwards [eventually_ge_atTop (2:ℕ),hprod,hlim] with T ht hpr hsm
      exact ⟨ht,by simpa only [Set.mem_preimage,Function.comp_apply,Metric.mem_ball,Real.dist_eq] using hpr,hsm⟩
    obtain ⟨T,hT⟩ := h.exists
    exact ⟨T,hT⟩ 
  have hhlim : Tendsto (fun h : ℝ => 6*((1+Real.log (h^2))/h)+12/h) atTop (𝓝 0) := by
    have hu := tendsto_inv_atTop_zero.const_mul (12:ℝ)
    have hs := (remainder_h.const_mul (6:ℝ)).add hu
    simpa only [mul_zero, add_zero, div_eq_mul_inv] using hs
  obtain ⟨h₁,hh₁⟩ := (((hhlim.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_lt_nhds (show 0 < η/2 by positivity))).exists_forall_of_atTop)
  obtain ⟨r₀,hr₀,hTr⟩ := trunc_close (2^T) he'
  refine ⟨r₀,max 2 h₁,hr₀,le_max_left ..,?_⟩
  intro h k x u hh hk hr hu hMass hS2
  let s := Sphere.layer h k
  let S (A : Finset ℕ) := Sphere.S (mass x u A).natAbs
  let V (A : Finset ℕ) := 2*Sphere.C2*trunc (2^T) (mass x u A)
  let R (A : Finset ℕ) := rem (mass x u A).natAbs (2^T)
  have hr1R : (1:ℝ) ≤ min (k:ℝ) ((h:ℝ)-k) := hr₀.trans hr
  rw [← Nat.cast_sub hk, ← Nat.cast_min] at hr1R
  have hr1 : 1 ≤ min k (h-k) := by exact_mod_cast hr1R
  have hRV : av s R ≤ η := by
    apply (hTail h k T ((le_max_left _ _).trans hh) hk hr1 hT x u hu hMass).trans
    have ht := hh₁ h ((le_max_right _ _).trans hh)
    change 6*((1+Real.log ((h:ℝ)^2))/h)+12/(h:ℝ) < η/2 at ht
    linarith
  have hSV (A : Finset ℕ) (hA : A ∈ s) :
      0 ≤ S A - V A ∧ S A - V A ≤ S A * min 1 (R A) := by
    have hm := (hMass A hA).1
    simpa only [S,V,R,Int.natAbs_of_nonneg (le_of_lt hm)] using
      (sing_error (Y:=2^T) (Int.natAbs_pos.mpr hm.ne'))
  have hR0 (A : Finset ℕ) (_hA : A ∈ s) : 0 ≤ R A := by
    unfold R rem
    apply sum_nonneg
    intro p hp
    have hp3 : 3 ≤ p := (mem_filter.mp (mem_filter.mp hp).1).2
    have hpR : (3:ℝ) ≤ p := by exact_mod_cast hp3
    unfold wp
    exact div_nonneg zero_le_one (by linarith)
  obtain ⟨hsub,hsub2⟩ := avg_truncation s S V R (fun A _ => Sphere.S0 _) hR0
    (fun A hA => (hSV A hA).1) (fun A hA => (hSV A hA).2)
  have hRav0 : 0 ≤ av s R := mul_nonneg (by positivity) (sum_nonneg hR0)
  have hsub' : |av s S - av s V| ≤ ε/3 := by
    rw [abs_of_nonneg hsub]
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity : 0 ≤ ε/3)
    apply hsub2.trans
    calc
      _ ≤ K*η := (mul_le_mul_of_nonneg_right hS2 hRav0).trans (mul_le_mul_of_nonneg_left hRV hK.le)
      _ = _ := by dsimp [η]; field_simp
  have hnorm : (2*Sphere.C2) * Sphere.C2⁻¹ = 2 := by field_simp [Sphere.C2_pos.ne']
  have hVe : |av s V - 2*Sphere.C2*expectedCut (2^T)| ≤ ε/3 := by
    unfold V
    rw [av_mul,← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ 2*Sphere.C2 by have := Sphere.C2_pos; positivity)]
    apply (mul_le_mul_of_nonneg_left (hTr h k x u hk hr hu) (by have := Sphere.C2_pos; positivity)).trans
    dsimp [e]
    field_simp [Sphere.C2_pos.ne']
    linarith
  have hprod' : |2*Sphere.C2*expectedCut (2^T)-2| ≤ ε/3 := by
    conv_lhs => arg 1; rhs; rw [← hnorm]
    rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ 2*Sphere.C2 by have := Sphere.C2_pos; positivity)]
    apply (mul_le_mul_of_nonneg_left hTprod.le (by have := Sphere.C2_pos; positivity)).trans
    dsimp [e]; field_simp [Sphere.C2_pos.ne']; linarith
  change |av s S - 2| ≤ ε
  have h := abs_sub_le (av s S) (av s V) 2
  have h' := abs_sub_le (av s V) (2*Sphere.C2*expectedCut (2^T)) 2
  linarith

end
end LinnikProof
end

section

open Finset
namespace LinnikProof
noncomputable section

lemma finish_mean {ι : Type*} {s : Finset ι} (hs : 0 < s.card) (G S w : ι → ℝ)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hG : ∀ i ∈ s, 0 ≤ G i) (hw : ∀ i ∈ s, 1 ≤ w i ∧ w i ≤ 1+η)
    (hE : |av s S-2| ≤ η) (hL : av s (fun i => (G i-S i)^2) ≤ η^2) :
    |av s (fun i => G i*w i)-2| ≤ 6*η := by
  have hMS : |av s G-av s S| ≤ η := by
    rw [← av_sub]
    exact (av_abs (s:=s) _).trans (av_abs_le_of_l2 hs hη0 hL)
  have hMG : |av s G-2| ≤ 2*η := by
    have h := abs_sub_le (av s G) (av s S) 2
    linarith
  have hlow : av s G ≤ av s (fun i => G i*w i) :=
    av_mono fun i hi => le_mul_of_one_le_right (hG i hi) (hw i hi).1
  have hup : av s (fun i => G i*w i) ≤ (1+η)*av s G := by
    rw [← av_mul]
    apply av_mono
    intro i hi
    rw [mul_comm (1+η)]
    exact mul_le_mul_of_nonneg_left (hw i hi).2 (hG i hi)
  obtain ⟨hGL,hGU⟩ := abs_le.mp hMG
  have hh := mul_nonneg hη0 (sub_nonneg.mpr hη1)
  have hh' := mul_le_mul_of_nonneg_left hGU (show 0 ≤ 1+η by linarith)
  apply abs_le.mpr
  constructor
  · linarith
  · nlinarith only [hup,hh',hh]

end
end LinnikProof
end

section

open Finset MeasureTheory
namespace LinnikProof
noncomputable section

def pairR (H : ℝ) (m : ℕ) : ℕ :=
  ((Icc 2 m ×ˢ Icc 2 m).filter
    (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1+pq.2=m ∧ |(pq.1:ℝ)-(pq.2:ℝ)| ≤ H)).card

def jf (H : ℝ) (m : ℕ) : ℝ :=
  ∫ t in {t : ℝ | 2 ≤ t ∧ t ≤ (m:ℝ)-2 ∧ |2*t-(m:ℝ)| ≤ H},
    1/(Real.log t * Real.log ((m:ℝ)-t))

def gf (H : ℝ) (m : ℕ) : ℝ := (pairR H m:ℝ)/jf H m

def omega0 (θ : ℝ) := (θ-1/2) / Real.log (2/(θ-1/2))

lemma omega0_pos {θ : ℝ} (hθ : 1/2 < θ) (hθ' : θ < 1) : 0 < omega0 θ := by
  have hpos : 0 < θ-1/2 := by linarith
  apply div_pos hpos
  apply Real.log_pos
  rw [lt_div_iff₀ hpos]
  linarith

def GeneralizedRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

lemma sphere_ready (grh : GeneralizedRH) {θ : ℝ} (hθ : 1/2 < θ) (hθ' : θ < 1) :
    ∃ K L c X₀ : ℝ, 0 < K ∧ 0 < L ∧ 0 < c ∧ 16 ≤ X₀ ∧
      ∀ (N k : ℕ) (H : ℝ), 512 ≤ N → X₀ ≤ (N:ℝ)/2 → Even N →
        H = (N:ℝ)^θ → H ≤ (N:ℝ)/4 →
        let h := depth H
        k ≤ h → 1 ≤ min k (h-k) →
        let s := Sphere.layer h k
        let G := fun A => gf H (tnat N A)
        let S := fun A => Sphere.S (tnat N A)
        av s (fun A => S A^2) ≤ K ∧
        av s (fun A => (G A-S A)^2) ≤ L*Real.exp (-c*(min k (h-k):ℝ)) := by
  classical
  obtain ⟨L,c,X₀,hL,hc,hX,hMS⟩ := Conjectures.Goldbach.BwSphereMeanSquare grh 2 (by decide) 4 (by norm_num)
  obtain ⟨K,hK,hM⟩ := Sphere.moment 2 (by decide) 4 (by norm_num)
  refine ⟨4*(K+1),L,c*omega0 θ,X₀,by positivity,hL,mul_pos hc (omega0_pos hθ hθ'),hX,?_⟩
  intro N k H hN hXN heN hH hsmall h hk hr s G S
  obtain ⟨h16,hScale,hlo,hhi⟩ := params hθ hN hH hsmall
  have hXhi : (2:ℝ)^h ≤ (N:ℝ)/2 := by change _ ≤ _ at hhi; linarith [hhi,hsmall]
  let u : ℕ → ℤ := fun _ => -1
  have hu : Sphere.digits 2 h u := by intro j hj; norm_num [u]
  have htarget (A : Finset ℕ) (hA : A ∈ s) :
      Sphere.target 2 N u A = (tnat N A : ℤ) :=
    target_eq (natural_window (mem_powersetCard.mp hA).1 heN hsmall hhi).2.2.2
  have hm (A : Finset ℕ) (hA : A ∈ s) : Sphere.Valid 4 ((N:ℝ)/2) (Sphere.target 2 N u A) := by
    rw [htarget A hA]
    obtain ⟨hl,hh,he,_⟩ := natural_window (mem_powersetCard.mp hA).1 heN hsmall hhi
    have hhR : (tnat N A:ℝ) ≤ N := by exact_mod_cast hh
    unfold Sphere.Valid
    push_cast
    exact ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) N],by exact_mod_cast he⟩
  have htAbs (A : Finset ℕ) (hA : A ∈ s) :
      (Sphere.target 2 N u A).natAbs = tnat N A := by rw [htarget A hA]; simp
  have hs : 0 < s.card := by change 0 < (Sphere.layer h k).card; rw [Sphere.layer_card]; exact Nat.choose_pos hk
  have hSR : 0 < (s.card:ℝ) := by exact_mod_cast hs
  constructor
  · have h1 := hM ((N:ℝ)/2) H hScale h k hlo hXhi hr (N:ℤ) u hu hm
    have h2 : ∑ A ∈ s, Sphere.D (tnat N A)^4 ≤ (s.card:ℝ)*K := by
      convert h1 using 1
      apply sum_congr rfl
      intro A hA
      rw [htAbs A hA]
    have hpoint (A : Finset ℕ) (_hA : A ∈ s) :
        S A^2 ≤ 4*(Sphere.D (tnat N A)^4+1) := by
      have h := Sphere.SD (tnat N A)
      have hd := Sphere.D0 (tnat N A)
      have hs0 := Sphere.S0 (tnat N A)
      have hsq := pow_le_pow_left₀ hs0 h 2
      change Sphere.S (tnat N A)^2 ≤ _
      nlinarith only [hsq,sq_nonneg (Sphere.D (tnat N A)^2-1)]
    apply (av_mono hpoint).trans
    rw [av_mul,av_add,av_const hs]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact add_le_add_left ((inv_mul_le_iff₀ hSR).mpr h2) 1
  · let Δ := Real.log (H / √((N:ℝ)/2)) / Real.log ((N:ℝ)/2)
    let ω := if Δ = 0 then 0 else Δ/Real.log (2/Δ)
    have hω : omega0 θ ≤ ω := by
      have hn : (16:ℝ) ≤ N := by exact_mod_cast (show 16 ≤ N by omega)
      simpa only [omega0,ω,Δ,hH] using omega_lower hθ hθ' hn
    have hvalid : ∀ A ∈ s, ((N:ℝ)/2 ≤ ((N:ℤ)+∑ j ∈ A,u j*(2:ℤ)^j : ℤ)
          ∧ (((N:ℤ)+∑ j ∈ A,u j*(2:ℤ)^j : ℤ) : ℝ) ≤ 4*((N:ℝ)/2) ∧
          Even ((N:ℤ)+∑ j ∈ A,u j*(2:ℤ)^j)) := by
      intro A hA; exact hm A hA
    have h2 := hMS ((N:ℝ)/2) H h k (N:ℤ) u hXN hScale.hH hScale.hHX hlo hXhi hk hr hu hvalid
    have h3 : av s (fun A => (G A-S A)^2) ≤ L*Real.exp (-c*(min k (h-k):ℝ)*ω) := by
      apply le_trans (le_of_eq ?_) h2
      unfold av
      rw [Sphere.layer_card]
      congr 1
      apply sum_congr rfl
      intro A hA
      have hh : (((N:ℤ)+∑ j ∈ A,u j*((2:ℕ):ℤ)^j):ℤ).natAbs = tnat N A := htAbs A hA
      dsimp only
      rw [hh]
      rfl
    refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hL.le)
    have hr' : 0 ≤ (min k (h-k):ℝ) :=
      le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hk))
    have hmul := mul_le_mul_of_nonneg_left hω (mul_nonneg hc.le hr')
    nlinarith only [hmul]

end
end LinnikProof
end

section

open Finset Filter
open scoped Topology
namespace LinnikProof
noncomputable section

lemma cancel_radius {N : ℕ} {θ : ℝ} (hθ : 1/2 < θ) (hN : 512 ≤ N)
    (hsmall : (N:ℝ)^θ ≤ (N:ℝ)/4) (h₀ : ℕ) (hh₀ : 2 ≤ h₀)
    (hlog : 4*(h₀:ℝ)*Real.log 2 ≤ Real.log (N:ℝ)) :
    h₀ ≤ depth ((N:ℝ)^θ) := by
  have ha := (log_height hθ hN rfl hsmall).2
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : (h₀:ℝ) ≤ depth ((N:ℝ)^θ) := by
    apply le_of_mul_le_mul_right _ hlog₂
    linarith
  exact_mod_cast hb

lemma choose_large {θ : ℝ} (hθ' : θ < 1) (X₀ H₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, 512 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      X₀ ≤ (N:ℝ)/2 ∧ (N:ℝ)^θ ≤ (N:ℝ)/4 ∧
      H₀ ≤ Real.log (N:ℝ) ∧ (Real.log (N:ℝ))^2/(Real.log ((N:ℝ)/4))^2 ≤ 1+η := by
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop H₀
  have hscale := H_small hθ'
  have hbig : ∀ᶠ N : ℝ in atTop, X₀ ≤ N/2 := by
    filter_upwards [eventually_ge_atTop (2*X₀)] with x hx
    linarith
  have hnorm := log_ratio.eventually (eventually_lt_nhds (show (1:ℝ)<1+η by linarith))
  have hall : ∀ᶠ N : ℝ in atTop, (512:ℝ) ≤ N ∧ X₀ ≤ N/2 ∧ N^θ ≤ N/4 ∧
      H₀ ≤ Real.log N ∧ (Real.log N)^2/(Real.log (N/4))^2 ≤ 1+η := by
    filter_upwards [eventually_ge_atTop (512:ℝ),hbig,hscale,hlog,hnorm] with x ha hb hc hd he
    exact ⟨ha,hb,hc,hd,he.le⟩
  obtain ⟨N₀,h⟩ := (tendsto_natCast_atTop_atTop.eventually hall).exists_forall_of_atTop
  exact ⟨N₀,by exact_mod_cast (h N₀ le_rfl).1,fun N hn => (h N hn).2⟩

lemma main (grh : GeneralizedRH) (θ ε : ℝ) (hθ : 1/2 < θ) (hθ' : θ < 1) (he : 0 < ε) :
      ∃ c C s₀ : ℝ, ∃ N₀ : ℕ, 0 < c ∧ 0 < C ∧ 0 < s₀ ∧ 16 ≤ N₀ ∧
        ∀ N k : ℕ, N₀ ≤ N → Even N →
          let H : ℝ := (N : ℝ) ^ θ
          let h : ℕ := Nat.floor (Real.log (H / 2) / Real.log 2)
          k ≤ h → s₀ ≤ (min k (h - k) : ℝ) →
          let S : Finset (Finset ℕ) := (Finset.Icc 1 h).powersetCard k
          let repCount : Finset ℕ → ℕ := fun A =>
            ((Finset.Icc 2 N ×ˢ Finset.Icc 2 N).filter
              (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧
                pq.1 + pq.2 + ∑ j ∈ A, 2 ^ j = N ∧ |(pq.1 : ℝ) - (pq.2 : ℝ)| ≤ H)).card
          let total : ℝ := ∑ A ∈ S, (repCount A : ℝ)
          let main : ℝ := 2 * (Nat.choose h k : ℝ) * H / (Real.log (N : ℝ)) ^ 2
          (|total - main| ≤ ε * main) ∧
          (((S.filter (fun A => repCount A = 0)).card : ℝ) / (Nat.choose h k : ℝ) ≤
            C * Real.exp (-c * (min k (h - k) : ℝ))) := by
  classical
  obtain ⟨K,L,c,X₀,hK,hL,hc,hX,hSphere⟩ := sphere_ready grh hθ hθ'
  let η := min 1 (ε/4)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨r₀,h₀,hr₀,hh₀,hMean⟩ := mean_sing hK hη
  have hlim : Tendsto (fun r : ℝ => L*Real.exp (-c*r)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
    simpa using h.const_mul L
  obtain ⟨r₁,hr₁⟩ := (hlim.eventually (eventually_lt_nhds (sq_pos_of_pos hη))).exists_forall_of_atTop
  obtain ⟨N₀,hN₀,hNlarge⟩ := choose_large hθ' X₀ (4*h₀*Real.log 2) hη
  let s₀ := max r₀ r₁
  let b := 2*Sphere.C2
  have hb : 0 < b := by dsimp [b]; exact mul_pos (by norm_num) Sphere.C2_pos
  refine ⟨c,L/b^2,s₀,N₀,hc,div_pos hL (sq_pos_of_pos hb),by linarith [le_max_left r₀ r₁],by omega,?_⟩
  intro N k hN heN H h hk hr s R total M
  obtain ⟨hXN,hsmall,hhlog,hLogRatio⟩ := hNlarge N hN
  have hBig : 512 ≤ N := hN₀.trans hN
  have hBigR : (512:ℝ) ≤ N := by exact_mod_cast hBig
  have hh : h₀ ≤ h := cancel_radius hθ hBig hsmall h₀ hh₀ hhlog
  have hr0 : r₀ ≤ min (k:ℝ) ((h:ℝ)-k) := (le_max_left _ _).trans hr
  have hr1 : r₁ ≤ min (k:ℝ) ((h:ℝ)-k) := (le_max_right _ _).trans hr
  have hrNat : 1 ≤ min k (h-k) := by
    have hq : (1:ℝ) ≤ min (k:ℝ) ((h:ℝ)-k) := hr₀.trans hr0
    rw [← Nat.cast_sub hk,← Nat.cast_min] at hq
    exact_mod_cast hq
  have hs : 0 < s.card := by change 0 < (Sphere.layer h k).card; rw [Sphere.layer_card]; exact Nat.choose_pos hk
  have hhChoose : s.card = h.choose k := Sphere.layer_card h k
  have hsc : 0 < (s.card:ℝ) := by exact_mod_cast hs
  obtain ⟨h16,hScale,hlo,hhi⟩ := params hθ hBig rfl hsmall
  obtain ⟨hMom,hSphereE⟩ := hSphere N k H hBig hXN heN rfl hsmall hk hrNat
  let m (A : Finset ℕ) := tnat N A
  let G (A : Finset ℕ) := gf H (m A)
  let S (A : Finset ℕ) := Sphere.S (m A)
  let J0 := H/(Real.log (N:ℝ))^2
  let W (A : Finset ℕ) := jf H (m A)/J0
  have hJ0 : 0 < J0 := by
    have hl : 0 < Real.log (N:ℝ) := Real.log_pos (by linarith)
    unfold J0; positivity
  have hm (A : Finset ℕ) (hA : A ∈ s) := natural_window (mem_powersetCard.mp hA).1 heN hsmall hhi
  have hmE (A : Finset ℕ) (hA : A ∈ s) :
      (mass N (-1) A).natAbs = m A := by rw [← (hm A hA).2.2.2]; simp [m]
  have hMpos (A : Finset ℕ) (hA : A ∈ s) : 0 < mass N (-1) A := by
    rw [← (hm A hA).2.2.2]
    have hhR : 0 < (m A:ℝ) := by linarith [(hm A hA).1]
    exact_mod_cast hhR
  have hMlog (A : Finset ℕ) (hA : A ∈ s) :
      Real.log ((mass N (-1) A).natAbs:ℝ) ≤ 4*h*Real.log 2 := by
    rw [hmE A hA]
    apply le_trans _ (log_height hθ hBig rfl hsmall).2
    exact Real.log_le_log (by linarith [(hm A hA).1]) (by exact_mod_cast (hm A hA).2.1)
  have havg : |av s S - 2| ≤ η := by
    have hS2 : av s (fun A => Sphere.S (mass N (-1) A).natAbs ^ 2) ≤ K := by
      apply le_trans (le_of_eq ?_) hMom
      unfold av; congr 1
      exact sum_congr rfl fun A hA => by
        dsimp only
        rw [hmE A hA]
    have hE := hMean h k N (-1) hh hk hr0 (Or.inr rfl)
      (fun A hA => ⟨hMpos A hA,hMlog A hA⟩) hS2
    have heq : av s S = av s (fun A => Sphere.S (mass N (-1) A).natAbs) := by
      unfold av
      apply congrArg ((s.card:ℝ)⁻¹ * ·)
      apply sum_congr rfl
      intro A hA
      dsimp only
      rw [hmE A hA]
    rw [heq]
    exact hE
  have hJbounds (A : Finset ℕ) (hA : A ∈ s) :
      J0 ≤ jf H (m A) ∧ jf H (m A) ≤ H/(Real.log ((N:ℝ)/4))^2 :=
    J_bounds (by linarith) (by linarith) hsmall (hm A hA).1 (by exact_mod_cast (hm A hA).2.1)
  have hW (A : Finset ℕ) (hA : A ∈ s) : 1 ≤ W A ∧ W A ≤ 1+η := by
    have hh := hJbounds A hA
    refine ⟨(one_le_div hJ0).2 hh.1,?_⟩
    have hrw : (H/(Real.log ((N:ℝ)/4))^2)/J0 =
        (Real.log (N:ℝ))^2/(Real.log ((N:ℝ)/4))^2 := by
      unfold J0
      have hl : 0 < Real.log (N:ℝ) := Real.log_pos (by linarith)
      have hq : 0 < Real.log ((N:ℝ)/4) := Real.log_pos (by linarith)
      field_simp [hl.ne',hq.ne',show H ≠ 0 by linarith]
    exact ((div_le_div_of_nonneg_right hh.2 hJ0.le).trans_eq hrw).trans hLogRatio
  have hcount (A : Finset ℕ) (hA : A ∈ s) : R A = pairR H (m A) := by
    apply count_change (hm A hA).2.1
    have htpos : 0 < tnat N A := by
      exact_mod_cast (show 0 < (tnat N A:ℝ) by linarith [(hm A hA).1])
    unfold m tnat at *
    omega
  have hGa (A : Finset ℕ) (hA : A ∈ s) : 0 ≤ G A :=
    div_nonneg (Nat.cast_nonneg _) (hJ0.le.trans (hJbounds A hA).1)
  have hExpo : av s (fun A => (G A-S A)^2) ≤ η^2 := hSphereE.trans (hr₁ _ hr1).le
  have hAns := finish_mean hs G S W hη.le (min_le_left ..) hGa hW havg hExpo
  constructor
  · have hT : total = (s.card:ℝ)*J0*av s (fun A => G A*W A) := by
      unfold total av
      have hne : (s.card:ℝ) ≠ 0 := hsc.ne'
      rw [show (s.card:ℝ)*J0*((s.card:ℝ)⁻¹*∑ A ∈ s,G A*W A) =
        J0*∑ A ∈ s,G A*W A by field_simp]
      rw [mul_sum]
      apply sum_congr rfl
      intro A hA
      rw [hcount A hA]
      unfold G W gf
      have hJ : 0 < jf H (m A) := hJ0.trans_le (hJbounds A hA).1
      field_simp [hJ.ne',hJ0.ne']
    have hMain : M = (s.card:ℝ)*J0*2 := by unfold M J0; rw [hhChoose]; ring
    rw [hT,hMain,← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hsc.le hJ0.le)]
    have hs6 : 6*η ≤ ε*2 := by linarith [min_le_right (1:ℝ) (ε/4)]
    exact (mul_le_mul_of_nonneg_left (hAns.trans hs6) (mul_nonneg hsc.le hJ0.le)).trans_eq (by ring)
  · have hcard : (s.filter fun A => R A = 0) = (s.filter fun A => G A = 0) := by
      ext A; simp only [mem_filter]; apply and_congr_right
      intro hA
      rw [hcount A hA]
      unfold G gf
      rw [div_eq_zero_iff]
      simp [(hJ0.trans_le (hJbounds A hA).1).ne']
    rw [hcard,← hhChoose]
    have hz := vanishing (s:=s) G S b hb.le (fun A _ => S_lower (m A))
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sq_pos_of_pos hb)).mpr (hz.trans hSphereE)

end
end LinnikProof
end

theorem Conjectures.Goldbach.BwLinnikDistinctPowers : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∀ θ ε : ℝ, 1 / 2 < θ → θ < 1 → 0 < ε →
      ∃ c C s₀ : ℝ, ∃ N₀ : ℕ, 0 < c ∧ 0 < C ∧ 0 < s₀ ∧ 16 ≤ N₀ ∧
        ∀ N k : ℕ, N₀ ≤ N → Even N →
          let H : ℝ := (N : ℝ) ^ θ
          let h : ℕ := Nat.floor (Real.log (H / 2) / Real.log 2)
          k ≤ h → s₀ ≤ (min k (h - k) : ℝ) →
          let S : Finset (Finset ℕ) := (Finset.Icc 1 h).powersetCard k
          let repCount : Finset ℕ → ℕ := fun A =>
            ((Finset.Icc 2 N ×ˢ Finset.Icc 2 N).filter
              (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧
                pq.1 + pq.2 + ∑ j ∈ A, 2 ^ j = N ∧ |(pq.1 : ℝ) - (pq.2 : ℝ)| ≤ H)).card
          let total : ℝ := ∑ A ∈ S, (repCount A : ℝ)
          let main : ℝ := 2 * (Nat.choose h k : ℝ) * H / (Real.log (N : ℝ)) ^ 2
          (|total - main| ≤ ε * main) ∧
          (((S.filter (fun A => repCount A = 0)).card : ℝ) / (Nat.choose h k : ℝ) ≤
            C * Real.exp (-c * (min k (h - k) : ℝ)))) := by
  exact LinnikProof.main
