import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Low066
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime067

-- Fixed-residue adaptation of LowWeighted, LowFinal.
section SourceLowWeighted

open Finset Filter Goldbach.Dyadic2k.HighModulus
open SingleSmoothHighModulus.Task3Boundary (L tau reciprocal_polylog sparse_moment one_le_L)
open scoped Classical

namespace Pascal.Low

noncomputable section

private theorem tau_dvd_le {d n : ℕ} (hn : 0 < n) (h : d ∣ n) : tau d ≤ tau n := by
  unfold tau
  exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hn.ne' h)

private theorem kernel_sum {a H n : ℕ} (hH : 1 ≤ H) (ha : a < n)
    (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 H) (J : ℕ) :
    ∑ q ∈ Q, tau q^J * |hbKernel a q n| ≤
      tau (n-a)^(J+1) + (J+1:ℝ)*L H^(2^(J+1)) := by
  have hn₀ := Nat.sub_pos_of_lt ha
  let V := Q.filter (fun q => n % q = a % q)
  have hV : V ⊆ (n-a).divisors := by
    intro q hq
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' ha.le).mp (mem_filter.mp hq).2.symm, hn₀.ne'⟩
  have hsum : ∑ q ∈ V, tau q^J ≤ tau (n-a)^(J+1) := by
    calc
      _ ≤ ∑ _q ∈ V, tau (n-a)^J := by
        exact sum_le_sum fun q hq => pow_le_pow_left₀ (by unfold tau; positivity)
          (tau_dvd_le hn₀ (Nat.dvd_of_mem_divisors (hV hq))) J
      _ = (V.card:ℝ) * tau (n-a)^J := by simp
      _ ≤ _ := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (by unfold tau; exact_mod_cast card_le_card hV) (by unfold tau; positivity)
  have hr := reciprocal_polylog H J hH Q (fun q => tau q^J) hQ (by
    intro q hq
    have hg : 0 ≤ tau q^J := by unfold tau; positivity
    rw [abs_of_nonneg hg]
    exact le_mul_of_one_le_left hg (by linarith [Nat.cast_nonneg (α:=ℝ) J]))
  have hτ (q : ℕ) : 0 ≤ tau q^J := by unfold tau; positivity
  simp only [abs_of_nonneg (hτ _)] at hr
  calc
    _ ≤ (∑ q ∈ Q, if n % q = a % q then tau q^J else 0) +
        ∑ q ∈ Q, tau q^J/q.totient := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro q _
      have ht : 0 ≤ tau q^J := by unfold tau; positivity
      have hi : 0 ≤ (q.totient:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      let u : ℝ := if n % q = a % q then 1 else 0
      let v : ℝ := if n.Coprime q then (q.totient:ℝ)⁻¹ else 0
      have hu : 0 ≤ u := by unfold u; split_ifs <;> positivity
      have hv : 0 ≤ v := by unfold v; split_ifs <;> positivity
      have hvl : v ≤ (q.totient:ℝ)⁻¹ := by unfold v; split_ifs <;> linarith
      change tau q^J * |u-v| ≤ _
      calc
        _ ≤ tau q^J * (u+v) := mul_le_mul_of_nonneg_left
          (by simpa only [abs_of_nonneg hu,abs_of_nonneg hv] using abs_sub u v) ht
        _ ≤ tau q^J * (u+(q.totient:ℝ)⁻¹) := mul_le_mul_of_nonneg_left (add_le_add_right hvl _) ht
        _ = _ := by unfold u; split_ifs <;> simp [div_eq_mul_inv, mul_add]
    _ ≤ _ := by
      rw [← sum_filter]
      exact add_le_add hsum hr

private theorem fibre_product {M N H : ℕ} (hMN : M*N ≤ H) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    (∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), g (m*n)) ≤
      ∑ n ∈ Icc 1 (4*H), tau n * g n := by
  let V := (Ioc M (2*M)) ×ˢ (Ioc N (2*N))
  let z (p : ℕ × ℕ) := p.1*p.2
  have hz : ∀ p ∈ V, z p ∈ Icc 1 (4*H) := by
    intro p hp
    obtain ⟨hm,hn⟩ := mem_product.mp hp
    refine mem_Icc.mpr ⟨Nat.mul_pos (hM.trans (mem_Ioc.mp hm).1.le)
      (hN.trans (mem_Ioc.mp hn).1.le), ?_⟩
    exact (Nat.mul_le_mul (mem_Ioc.mp hm).2 (mem_Ioc.mp hn).2).trans
      (by rw [show 2*M*(2*N) = 4*(M*N) by ring]; omega)
  have hc (n : ℕ) (hn : n ∈ Icc 1 (4*H)) :
      (V.filter (fun p => z p = n)).card ≤ n.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,(Nat.ne_of_gt (mem_Icc.mp hn).1)⟩
    · intro p hp p' hp' he
      have hm := mem_product.mp (mem_filter.mp hp).1
      have hpos : 0 < p.1 := hM.trans (mem_Ioc.mp hm.1).1.le
      have hmul : p.1*p.2 = p.1*p'.2 := by
        change p.1 = p'.1 at he
        have hz' := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
        change p.1*p.2 = p'.1*p'.2 at hz'
        rwa [← he] at hz' 
      exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hpos hmul)
  have he : (∑ p ∈ V, g (z p)) = ∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), g (m*n) := by
    dsimp only [V,z]
    rw [sum_product]
  rw [← he]
  rw [← sum_fiberwise_of_maps_to' hz g]
  apply sum_le_sum
  intro n hn
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by unfold tau; exact_mod_cast hc n hn) (hg n)

def coarseMoments (J : ℕ) : ℕ :=
  2^(2*26) + 2^(2*(2*(J+1))) + 2^(J+1) + 2^(2*13)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem weighted_rectangle_trivial {a H M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M*N ≤ H)
    (ha : a < M*N) (hl : 1 ≤ Real.log H) (Q : Finset ℕ) (hQ : Q ⊆ Icc 1 H)
    (J : ℕ) (B F : ℕ → ℝ)
    (hB : ∀ m ∈ Ioc M (2*M), |B m| ≤ (Real.log H*tau m)^6)
    (hF : ∀ n ∈ Ioc N (2*N), |F n| ≤ (Real.log H*tau n)^6) :
    ∑ q ∈ Q, tau q^J * |Pascal.Prime.rectangle a q M N B F| ≤
      (12*(J+1:ℝ))*H*(L (4*H))^(12 + coarseMoments J) := by
  let Y := 4*H
  let ℓ := Real.log H
  let C := (J+1:ℝ)*L Y^(2^(J+1))
  let T := (Icc 1 Y).filter (fun n => a < n)
  let E := coarseMoments J
  have hH : 1 ≤ H := (Nat.mul_pos hM hN).trans_le hMN
  have hY : 1 ≤ Y := by dsimp [Y]; omega
  have hL := one_le_L Y hY
  have hlog : ℓ ≤ L Y := by
    unfold L
    have hH₀ : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
    have h := Real.log_le_log hH₀ (show (H:ℝ) ≤ (Y:ℝ) by dsimp [Y]; push_cast; linarith)
    linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let g (n : ℕ) := if a < n then ℓ^12 * tau n^12 * (tau (n-a)^(J+1)+C) else 0
  have hgn (n : ℕ) : 0 ≤ g n := by unfold g tau; split_ifs <;> positivity
  have hpoint (m n : ℕ) (hm : m ∈ Ioc M (2*M)) (hn : n ∈ Ioc N (2*N)) :
      |B m| * |F n| * (∑ q ∈ Q, tau q^J * |hbKernel a q (m*n)|) ≤ g (m*n) := by
    have hmn : a < m*n := ha.trans_le (Nat.mul_le_mul (mem_Ioc.mp hm).1.le (mem_Ioc.mp hn).1.le)
    have hpos : 0 < m*n := (Nat.zero_le a).trans_lt hmn
    have hd₁ := tau_dvd_le hpos (dvd_mul_right m n)
    have hd₂ := tau_dvd_le hpos (dvd_mul_left n m)
    have hh : |B m| * |F n| ≤ ℓ^12 * tau (m*n)^12 := by
      calc
        _ ≤ (ℓ*tau (m*n))^6 * (ℓ*tau (m*n))^6 := by
          have h₁ := hB m hm
          have h₂ := hF n hn
          have htn (c : ℕ) : 0 ≤ tau c := by unfold tau; positivity
          have hℓ : 0 ≤ ℓ := zero_le_one.trans hl
          exact mul_le_mul (h₁.trans (pow_le_pow_left₀ (mul_nonneg hℓ (htn m))
            (mul_le_mul_of_nonneg_left hd₁ hℓ) 6))
            (h₂.trans (pow_le_pow_left₀ (mul_nonneg hℓ (htn n))
              (mul_le_mul_of_nonneg_left hd₂ hℓ) 6)) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have h := kernel_sum hY hmn Q (hQ.trans (Icc_subset_Icc le_rfl (by dsimp [Y]; omega))) J
    change _ ≤ _ at h
    simpa only [g, ite_eq_left hmn, C] using mul_le_mul hh h
      (sum_nonneg fun _ _ => mul_nonneg (by unfold tau; positivity) (abs_nonneg _))
      (by unfold tau; positivity)
  have hstart :
      (∑ q ∈ Q, tau q^J * |Pascal.Prime.rectangle a q M N B F|) ≤
        ∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N), g (m*n) := by
    unfold Pascal.Prime.rectangle
    calc
      _ ≤ ∑ q ∈ Q, tau q^J * (∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
          |B m| * |F n| * |hbKernel a q (m*n)|) := by
        apply sum_le_sum
        intro q _
        apply mul_le_mul_of_nonneg_left _ (by unfold tau; positivity)
        apply (abs_sum_le_sum_abs _ _).trans
        exact sum_le_sum fun m _ => (abs_sum_le_sum_abs _ _).trans_eq
          (sum_congr rfl fun _ _ => by rw [abs_mul,abs_mul])
      _ = ∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
          |B m| * |F n| * (∑ q ∈ Q, tau q^J* |hbKernel a q (m*n)|) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => by
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ _ := sum_le_sum fun m hm => sum_le_sum fun n hn => hpoint m n hm hn
  have hgeom := hstart.trans (fibre_product hMN hM hN g hgn)
  have hgroup : (∑ n ∈ Icc 1 Y, tau n*g n) =
      ℓ^12 * ∑ n ∈ T, (tau n^13 * tau (n-a)^(J+1) + C*tau n^13) := by
    rw [mul_sum,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : a < n <;> simp [g,h] <;> ring
  have hcard : (T.card:ℝ) ≤ Y := by
    exact_mod_cast (card_filter_le _ _).trans_eq (by simp)
  have hroot : Real.sqrt (T.card*(Y:ℝ)) ≤ Y := by
    apply (Real.sqrt_le_left (Nat.cast_nonneg Y)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α:=ℝ) Y)]
  have hself (e : ℕ) : ∑ n ∈ T, tau n^e ≤ (Y:ℝ)*L Y^(2^(2*e)) :=
    (sparse_moment Y e hY T id (fun _ hn => (mem_filter.mp hn).1) (Set.injOn_id _)).trans
      (mul_le_mul_of_nonneg_right hroot (by positivity))
  have href (e : ℕ) : ∑ n ∈ T, tau (n-a)^e ≤ (Y:ℝ)*L Y^(2^(2*e)) := by
    apply (sparse_moment Y e hY T (fun n => n-a) ?_ ?_).trans
      (mul_le_mul_of_nonneg_right hroot (by positivity))
    · intro n hn
      obtain ⟨hi,ha'⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨by omega,(Nat.sub_le _ _).trans (mem_Icc.mp hi).2⟩
    · intro m hm n hn he
      have h₁ := (mem_filter.mp hm).2
      have h₂ := (mem_filter.mp hn).2
      dsimp only at he
      omega
  have hmul : (∑ n ∈ T, tau n^13*tau (n-a)^(J+1)) ≤ 2*(Y:ℝ)*L Y^E := by
    calc
      _ ≤ ∑ n ∈ T, (tau n^26 + tau (n-a)^(2*(J+1))) := by
        apply sum_le_sum
        intro n _
        rw [show (26:ℕ)=13*2 by decide, mul_comm 2 (J+1),pow_mul,pow_mul]
        nlinarith only [sq_nonneg (tau n^13-tau (n-a)^(J+1))]
      _ ≤ _ := by
        rw [sum_add_distrib]
        have h₁ : 2^(2*26) ≤ E := by
          unfold E coarseMoments
          exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
        have h₂ : 2^(2*(2*(J+1))) ≤ E := by
          unfold E coarseMoments
          exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
        have hs₁ := (hself 26).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL h₁) (by positivity))
        have hs₂ := (href (2*(J+1))).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL h₂) (by positivity))
        exact (add_le_add hs₁ hs₂).trans_eq (by ring)
  have hbase : ∑ n ∈ T, C*tau n^13 ≤ (J+1:ℝ)*Y*L Y^E := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hself 13) hC).trans ?_
    calc
      _ = (J+1:ℝ)*Y*L Y^(2^(J+1)+2^(2*13)) := by dsimp [C]; rw [pow_add]; ring
      _ ≤ _ := by
        have hp : 2^(J+1)+2^(2*13) ≤ E := by
          unfold E coarseMoments
          apply Nat.add_le_add_right
          exact Nat.le_add_left _ _
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hp) (by positivity)
  calc
    _ ≤ ℓ^12 * ∑ n ∈ T, (tau n^13*tau (n-a)^(J+1) + C*tau n^13) := hgeom.trans_eq hgroup
    _ ≤ ℓ^12 * (2*(Y:ℝ)*L Y^E + (J+1:ℝ)*Y*L Y^E) := by
      rw [sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hmul hbase) (by positivity)
    _ ≤ (L Y)^12 * ((3*(J+1:ℝ))*Y*L Y^E) := by
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) hlog _) _ (by positivity) (by positivity)
      have hs : (2:ℝ)+(J+1) ≤ 3*(J+1) := by linarith [Nat.cast_nonneg (α:=ℝ) J]
      convert mul_le_mul_of_nonneg_right hs (show 0 ≤ (Y:ℝ)*L Y^E by positivity) using 1 <;> ring
    _ = _ := by
      change _ = (12*(J+1:ℝ))*H*(L Y)^(12+E)
      rw [pow_add]
      have he : (Y:ℝ) = 4*(H:ℝ) := by dsimp only [Y]; push_cast; rfl
      rw [he]
      ring

end

end Pascal.Low

end SourceLowWeighted

section SourceLowFinal

open Finset Filter
open SingleSmoothHighModulus.Task3Boundary (L tau)
open scoped Classical

namespace Pascal.Low

noncomputable section

private def coarsePower (D : ℕ) : ℕ :=
  12 + coarseMoments (2*D)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in

 
theorem eventually_rectangles (a A P D : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1/10000) :
    ∃ J : ℕ, ∀ᶠ H : ℕ in atTop, ∀ (M N : ℕ) (B F : ℕ → ℝ),
      1 ≤ M → 1 ≤ N → (H:ℝ)^(59/1000:ℝ) ≤ N → (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) →
      M*N ≤ H → (H:ℝ)/Real.log H ^ P ≤ (M:ℝ)*N →
      (∀ m ∈ Ioc M (2*M), |B m| ≤ (Real.log H*(m.divisors.card:ℝ))^6) →
      (∀ n ∈ Ioc N (2*N), |F n| ≤ (Real.log H*(n.divisors.card:ℝ))^6) →
      Pascal.Prime.SW H N J 2 J F →
      (∑ q ∈ moduli a H δ, (q.divisors.card:ℝ)^D *
        |Pascal.Prime.rectangle a q M N B F|) ≤ (H:ℝ)/Real.log H^A := by
  let W := coarsePower D
  let Alow := (W+1)+2*A
  let J := 2*conductorCut Alow
  refine ⟨J, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hpow := (tendsto_rpow_atTop (by norm_num : 0 < (59/1000:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ), hlog.eventually_ge_atTop 5,
    hlog.eventually_ge_atTop (12*(2*(D:ℝ)+1)*2^W),
    hpow.eventually_gt_atTop (a:ℝ), eventually_unweighted a Alow P hδ hδ₁]
    with H hH hlog hconst ha hun
  intro M N B F hM hN hNlo hNhi hMN hNM hB hF hSW
  let ℓ := Real.log H
  let Q := moduli a H δ
  let R (q : ℕ) := |Pascal.Prime.rectangle a q M N B F|
  change 5 ≤ ℓ at hlog
  have hℓ : 1 ≤ ℓ := by linarith
  have haN : a < N := by exact_mod_cast ha.trans_le hNlo
  have haMN : a < M*N := haN.trans_le (Nat.le_mul_of_pos_left _ hM)
  have hQ : Q ⊆ Icc 1 H := by
    intro q hq
    have hb := mem_Icc.mp (mem_filter.mp hq).1
    refine mem_Icc.mpr ⟨hb.1, ?_⟩
    have hx : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
    have hcap : (H:ℝ)^(1/2-δ) ≤ H := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show 1/2-δ ≤ 1 by linarith)
    exact hb.2.trans (Nat.floor_le_of_le hcap)
  have hA := hun M N B F hM hN hNlo hNhi hMN hNM hB hF hSW
  have hW := weighted_rectangle_trivial hM hN hMN haMN hℓ Q hQ (2*D) B F hB hF
  have hL : L (4*H) ≤ 2*ℓ := by
    unfold L
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity : (H:ℝ) ≠ 0)]
    have hfour := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    linarith
  have hmain : (∑ q ∈ Q, tau q^(2*D)*R q) ≤ (H:ℝ)*ℓ^(W+1) := by
    apply hW.trans
    change 12*(↑(2*D:ℕ)+1)*(H:ℝ)*(L (4*H))^W ≤ _
    calc
      _ ≤ 12*(↑(2*D:ℕ)+1)*(H:ℝ)*(2*ℓ)^W := by
        have hn : 0 ≤ L (4*H) := by
          unfold L
          linarith [Real.log_natCast_nonneg (4*H)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hL W) (by positivity)
      _ = (12*(2*(D:ℝ)+1)*2^W) * ((H:ℝ)*ℓ^W) := by
        push_cast
        rw [mul_pow]
        ring
      _ ≤ ℓ * ((H:ℝ)*ℓ^W) := mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hsquare : (∑ q ∈ Q, tau q^D*R q)^2 ≤
      (∑ q ∈ Q, R q) * (∑ q ∈ Q, tau q^(2*D)*R q) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro q _
      exact abs_nonneg _
    · intro q _
      exact mul_nonneg (by unfold tau; positivity) (abs_nonneg _)
    · intro q _
      rw [mul_comm 2 D, pow_mul]
      exact le_of_eq (by ring)
  apply le_of_sq_le_sq _ (by positivity)
  refine hsquare.trans ((mul_le_mul hA hmain (sum_nonneg fun q _ =>
    mul_nonneg (by unfold tau; positivity) (abs_nonneg _)) (by positivity)).trans_eq ?_)
  change (H:ℝ)/ℓ^Alow * ((H:ℝ)*ℓ^(W+1)) = ((H:ℝ)/ℓ^A)^2
  dsimp only [Alow]
  rw [pow_add, mul_comm 2 A, pow_mul]
  field_simp

theorem sw_mono {H N U G J U' G' J' : ℕ} {F : ℕ → ℝ}
    (hl : 1 ≤ Real.log H) (hH : 1 ≤ H)
    (hU : U ≤ U') (hG : G ≤ G') (hJ : J ≤ J')
    (hSW : Pascal.Prime.SW H N U' G' J' F) :
    Pascal.Prime.SW H N U G J F := by
  intro q inst χ hχ hq d A X hd hdH
  have hq' := hq.trans (pow_le_pow_right₀ hl hU)
  have hdH' := hdH.trans (pow_le_pow_right₀ (show (1:ℝ) ≤ H by exact_mod_cast hH) hG)
  exact (hSW q χ hχ hq' d A X hd hdH').trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (pow_le_pow_right₀ hl hJ))

end

end Pascal.Low

end SourceLowFinal
