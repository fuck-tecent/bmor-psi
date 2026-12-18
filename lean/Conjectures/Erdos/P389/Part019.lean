import Conjectures.Erdos.P389.Part018


                  
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V]
  {L : ℝ} [Fact (0 < L)] {P : Finset ℕ} {R K : ℕ} {M : ℕ → Matrix V U ℂ}
  {F : I × U → AddCircle L → ℂ} {b : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_slice (F : I × U → AddCircle L → ℂ) (i : I) (u : U) := F (i,u)

                                                                  
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_loss (P : Finset ℕ) (M : ℕ → Matrix V U ℂ)
    (F : I × U → AddCircle L → ℂ) (b : ℝ) : Prop :=
  (e396_mellin_contract P M ∧ (∑ i, 2 * (e396_mellin_energy (e396_mellin_slice F i) -
      e396_mellin_energy (e396_mellin_combined P M (e396_mellin_slice F i)) /
        (P.card:ℝ)^2)) ≤ b) ∨
  ((∀ p ∈ P, ∀ v, e396_mellin_vec ((M p).mulVec v) = e396_mellin_vec v) ∧
    (∑ i, e396_mellin_error P M (e396_mellin_slice F i) / (P.card:ℝ)^2) ≤ b)

omit [Fintype I] [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_slice_L2 (hF : e396_mellin_L2 F) (i : I) :
    e396_mellin_L2 (e396_mellin_slice F i) := fun u => hF (i,u)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_slice_energy (F : I × U → AddCircle L → ℂ) (S : Finset ℤ) :
    (∑ i, e396_mellin_energy (e396_mellin_slice F i -
      e396_mellin_truncate S (e396_mellin_slice F i))) =
      e396_mellin_energy (F - e396_mellin_truncate S F) := by
  unfold e396_mellin_energy
  rw [Fintype.sum_prod_type]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_loss.contract (hl : e396_mellin_loss P M F b) : e396_mellin_contract P M :=
  hl.elim And.left (fun h p hp v => (h.1 p hp v).le)

open scoped Classical

omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_slice_sparse (hp : P.Nonempty) (hf : e396_mellin_L2 F)
    (hc : e396_mellin_contract P M) (i : I) (j : ℕ) :
    e396_mellin_energy (e396_mellin_slice F i -
      e396_mellin_truncate (e396_mellin_gram_bad P M L K j) (e396_mellin_slice F i)) ≤
    e396_mellin_energy (e396_mellin_slice F i -
      e396_mellin_truncate (e396_mellin_grid K) (e396_mellin_slice F i)) +
    2 * (e396_mellin_energy (e396_mellin_slice F i) -
      e396_mellin_energy (e396_mellin_combined P M (e396_mellin_slice F i)) / (P.card:ℝ)^2) := by
  have hm : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  rw [mul_add,mul_left_comm ((P.card:ℝ)^2) 2,mul_sub,mul_div_cancel₀ _ (by positivity)]
  exact e396_mellin_matrix_sparse (e396_mellin_slice_L2 hf i) hc (e396_mellin_gram_gap P M L K j)

omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_slice_pairs (hp : P.Nonempty) (hf : e396_mellin_L2 F)
    (hi : ∀ p ∈ P, ∀ v, e396_mellin_vec ((M p).mulVec v) = e396_mellin_vec v) (i : I) (j : ℕ) :
    e396_mellin_energy (e396_mellin_slice F i -
      e396_mellin_truncate (e396_mellin_gram_bad P M L K j) (e396_mellin_slice F i)) ≤
    e396_mellin_energy (e396_mellin_slice F i -
      e396_mellin_truncate (e396_mellin_grid K) (e396_mellin_slice F i)) +
    e396_mellin_error P M (e396_mellin_slice F i) / (P.card:ℝ)^2 := by
  have hm : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  rw [mul_add,mul_div_cancel₀ _ (by positivity)]
  exact e396_mellin_matrix_pairs (e396_mellin_slice_L2 hf i)
    ((e396_mellin_gram_gap P M L K j).pair_gap hi)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_bundle (hP : ∀ p ∈ P, Nat.Prime p) (hp : P.Nonempty)
    (hR : ∀ p ∈ P, p ≤ 2*R) (hl : e396_mellin_loss P M F b)
    (hL : 1 ≤ L) (hK : 0 < K) (j : ℕ) (hF : e396_mellin_L2 F)
    {D : ℝ} (hD : 0 ≤ D)
    (ht : ∀ N ≥ K, e396_mellin_energy (e396_mellin_shift F (L / (4*N)) - F) ≤ D / N) :
    ∃ S ⊆ e396_mellin_grid K,
      (S.card:ℝ) ≤ (Fintype.card U:ℝ)^2 * (4^j * e396_mellin_moment_cost K R j L) /
        (P.card:ℝ)^j ∧ e396_mellin_energy (F - e396_mellin_truncate S F) ≤ 2 * D / K + b := by
  refine ⟨e396_mellin_gram_bad P M L K j, filter_subset _ _,
    e396_mellin_gram_card hP hp hR hl.contract hL K j, ?_⟩
  have he := e396_mellin_tail hF hK hD ht
  rcases hl with ⟨hc,hb⟩|⟨hi,hb⟩
  · have hs := sum_le_sum (s := univ) (fun i _ =>
      e396_mellin_slice_sparse (K := K) hp hF hc i j)
    rw [sum_add_distrib,e396_mellin_slice_energy,e396_mellin_slice_energy] at hs
    exact hs.trans (add_le_add he hb)
  · have hs := sum_le_sum (s := univ) (fun i _ =>
      e396_mellin_slice_pairs (K := K) hp hF hi i j)
    rw [sum_add_distrib,e396_mellin_slice_energy,e396_mellin_slice_energy] at hs
    exact hs.trans (add_le_add he hb)


                      
end
end

                  
section
open Finset Filter Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_cost_major {K N : ℕ} {D L : ℝ} (hD : 1 ≤ D)
    (hL : 1 ≤ L) (hn : 1 ≤ N) (hk : K ≤ N) (hlog : Real.log N ≤ D^2) :
    e396_mellin_cost K N L ≤ 7 * L * N * D^2 := by
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hk' : (K:ℝ) ≤ N := by exact_mod_cast hk
  have hd : 1 ≤ D^2 := one_le_pow₀ hD
  have he : (N:ℝ) ≤ L*N*D^2 :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hL).trans
      (le_mul_of_one_le_right (by positivity) hd)
  have he' := mul_le_mul_of_nonneg_left (show 1 + Real.log N ≤ 2*D^2 by linarith)
    (by positivity : 0 ≤ 2*L*N)
  unfold e396_mellin_cost
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_scale_major {D R M : ℝ} (hD : 21 ≤ D) (hR : 0 ≤ R) (_hM : 0 ≤ M)
    (hm : R ≤ M*D^10) {j : ℕ} (hj : 0 < j) {L : ℝ} (hL : 0 ≤ L) :
    4^j * (3*D^2 * ((7*L*(2*R)^j*D^2) * (D^2)^j)) ≤
      L * (D^18)^j * M^j := by
  have hd : 1 ≤ D := by linarith
  have he : 21*D^4 ≤ (D^5)^j := by
    refine le_trans ?_ (le_self_pow₀ (one_le_pow₀ hd) hj.ne')
    rw [show D^5 = D^4*D by ring,mul_comm 21]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have he' : 8*R*D^2 ≤ D^13*M := by
    calc
      _ ≤ D*(M*D^10)*D^2 := by gcongr; linarith
      _ = _ := by ring
  calc
    _ = 21*D^4 * L * (8*R*D^2)^j := by
      rw [show (8:ℝ) = 4*2 by norm_num]
      simp only [mul_pow]
      ring
    _ ≤ (D^5)^j * L * (D^13*M)^j := by gcongr
    _ = _ := by
      rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
      ring_nf

                                                                    
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_moment_major {K R j M D : ℕ} (hD : 21 ≤ D) (hR : 1 ≤ R)
    (hm : R ≤ M*D^10) (hj : 0 < j) (hj' : j ≤ D^2)
    (hk : K ≤ R^j) (hlog : Real.log (↑((2*R)^j:ℕ):ℝ) ≤ (D:ℝ)^2)
    {L : ℝ} (hL : 1 ≤ L) :
    (4:ℝ)^j * e396_mellin_moment_cost K R j L / (M:ℝ)^j ≤ L * ((D:ℝ)^18)^j := by
  have hM : 0 < M := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at hm
    omega
  have hn : 1 ≤ (2*R)^j := one_le_pow₀ (by omega)
  have hk' : K ≤ (2*R)^j := hk.trans (Nat.pow_le_pow_left (by omega) _)
  have hd : 21 ≤ (D:ℝ) := by exact_mod_cast hD
  have hc := e396_mellin_cost_major (by linarith : 1 ≤ (D:ℝ)) hL hn hk' hlog
  have hf : (j.factorial:ℝ) ≤ ((D:ℝ)^2)^j := by
    exact_mod_cast ((Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left hj' _))
  have he : 2 * Real.log (↑((2*R)^j:ℕ):ℝ) + 1 ≤ 3 * (D:ℝ)^2 := by nlinarith
  have hp := Real.log_natCast_nonneg ((2*R)^j)
  have hq : 0 ≤ e396_mellin_cost K ((2*R)^j) L := by
    unfold e396_mellin_cost
    positivity
  rw [div_le_iff₀ (by positivity : 0 < (M:ℝ)^j),e396_mellin_moment_cost]
  refine le_trans ?_ (e396_mellin_scale_major hd (Nat.cast_nonneg R) (Nat.cast_nonneg M)
    (by exact_mod_cast hm) hj (by linarith : 0 ≤ L))
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at hc
  gcongr

                                                                
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_order (X R m : ℕ) : ℕ := Nat.log R (X^m) + 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_order_bounds {X R : ℕ} (hR : 1 < R) (hu : R ≤ X) (m : ℕ) :
    let j := e396_mellin_order X R m
    X^m < R^j ∧ R^j ≤ X^(m+1) ∧ (2*R)^j ≤ X^((m+1)*2) := by
  intro j
  have hx : 0 < X := by omega
  have he : R^j ≤ X^(m+1) := by
    unfold j e396_mellin_order
    rw [pow_succ,pow_succ]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by positivity)) hu
  refine ⟨Nat.lt_pow_succ_log_self hR _,he,?_⟩
  have h2 : (2*R)^j ≤ (R^2)^j := Nat.pow_le_pow_left (by nlinarith) _
  rw [← pow_mul R 2 j,mul_comm 2 j,pow_mul R j 2] at h2
  rw [pow_mul]
  exact h2.trans (Nat.pow_le_pow_left he _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_order_log {X R m : ℕ} (hR : 1 < R) (hu : R ≤ X)
    (hD : 4*(m+1) ≤ Nat.log 2 X) :
    let j := e396_mellin_order X R m
    j ≤ (Nat.log 2 X)^2 ∧
      Real.log (↑((2*R)^j:ℕ):ℝ) ≤ (Nat.log 2 X:ℝ)^2 := by
  intro j
  obtain ⟨_,he,hb⟩ := e396_mellin_order_bounds hR hu m
  have hr : 2^j < 2^((Nat.log 2 X+1)*(m+1)) := by
    rw [pow_mul]
    exact ((Nat.pow_le_pow_left (show 2 ≤ R by omega) j).trans he).trans_lt
      (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) X)
        (by omega))
  have hj : j ≤ (Nat.log 2 X+1)*(m+1) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hr.le
  refine ⟨hj.trans (by nlinarith),?_⟩
  have hp : 0 < ((2*R)^j:ℕ) := by positivity
  have hlog := e396_log_pow_bound X ((m+1)*2)
  refine (Real.log_le_log (by exact_mod_cast hp : 0 < (↑((2*R)^j:ℕ):ℝ))
    ((by exact_mod_cast hb : (↑((2*R)^j:ℕ):ℝ) ≤ (↑(X^((m+1)*2):ℕ):ℝ)).trans
      (le_add_of_nonneg_right zero_le_one))).trans (hlog.trans ?_)
  have hD' : 4*((m:ℝ)+1) ≤ (Nat.log 2 X:ℝ) := by exact_mod_cast hD
  push_cast
  nlinarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_log_loss {X R D j m C : ℕ} (hX : 1 ≤ X) (hC : 1 ≤ C)
    (hD : D^(18*C) ≤ R) (hj : R^j ≤ X^(m+1))
    {δ : ℝ} (hδ : ((m:ℝ)+1) ≤ δ*C) :
    ((D:ℝ)^18)^j ≤ (X:ℝ)^δ := by
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hb : ((D^18)^j)^C ≤ X^(m+1) := by
    rw [← pow_mul (D^18),mul_comm j C,pow_mul (D^18) C j,← pow_mul D 18 C]
    exact (Nat.pow_le_pow_left hD j).trans hj
  apply le_of_pow_le_pow_left₀ (by omega : C ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hx hδ)
  rw [← Nat.cast_add_one,Real.rpow_natCast]
  exact_mod_cast hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_order_cost {X R M m C : ℕ} (hR : 1 < R) (hu : R ≤ X)
    (hC : 1 ≤ C) (hD : (Nat.log 2 X)^(18*C) ≤ R)
    (hm : R ≤ M*(Nat.log 2 X)^10) (hd : 21 ≤ Nat.log 2 X) (hd' : 4*(m+1) ≤ Nat.log 2 X)
    {A δ : ℝ} (hA : A ≤ m) (hδ : ((m:ℝ)+1) ≤ δ*C)
    {L : ℝ} (hL : 1 ≤ L) {K : ℕ} (hK : (K:ℝ) ≤ (X:ℝ)^A) :
    let j := e396_mellin_order X R m
    (4:ℝ)^j * e396_mellin_moment_cost K R j L / (M:ℝ)^j ≤ L * (X:ℝ)^δ := by
  intro j
  have hX : 1 ≤ X := by omega
  have hX' : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  obtain ⟨hl,hh,_⟩ := e396_mellin_order_bounds hR hu m
  obtain ⟨hj,hlog⟩ := e396_mellin_order_log hR hu hd'
  have hk : K ≤ R^j := by
    have hu' := hK.trans (Real.rpow_le_rpow_of_exponent_le hX' hA)
    rw [Real.rpow_natCast] at hu'
    exact (by exact_mod_cast hu' : K ≤ X^m).trans hl.le
  exact (e396_mellin_moment_major hd hR.le hm (Nat.succ_pos _) hj hk hlog hL).trans
    (mul_le_mul_of_nonneg_left (e396_mellin_log_loss hX hC hD hh hδ) (by linarith))


variable {w : E396Window} {d u : ℕ} {F : w.A} {H R : ℕ → ℕ} {Q : ℕ → Finset ℕ}

                                                                      
                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.mellin_order (hQ : w.StableBand F H R Q)
    (hF : w.SuperProjection d u H F) (A δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, A ≤ m ∧ ∀ᶠ X in w.base,
      1 < R X ∧ (Q X).Nonempty ∧ (∀ p ∈ Q X, p.Prime) ∧ (∀ p ∈ Q X, p ≤ 2*R X) ∧
      ∀ L : ℝ, 1 ≤ L → ∀ K : ℕ, (K:ℝ) ≤ (X:ℝ)^A →
        let j := e396_mellin_order X (R X) m
        (4:ℝ)^j * e396_mellin_moment_cost K (R X) j L / ((Q X).card:ℝ)^j ≤ L * (X:ℝ)^δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt A
  obtain ⟨C,hC⟩ := exists_nat_gt (((m:ℝ)+1)/δ)
  have hc : 0 < (C:ℝ) := lt_trans (by positivity) hC
  have hc' : 1 ≤ C := by exact_mod_cast (show 0 < C by exact_mod_cast hc)
  have he : (m:ℝ)+1 ≤ δ*C := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp hC).le
  obtain ⟨k,hk,hgood⟩ := hQ.good
  refine ⟨m,hm.le,?_⟩
  filter_upwards [hgood,hk.eventually_ge_atTop (18*C),hF.scale.2,
    w.cofinal (e396_tendsto_log.eventually_ge_atTop 21),
    w.cofinal (e396_tendsto_log.eventually_ge_atTop (4*(m+1)))] with X hX hkX hH hd hd'
  have hl : Nat.log 2 X ≤ R X := (Nat.le_self_pow (Nat.succ_ne_zero (k X)) _).trans hX.low
  have hu : R X ≤ X := ((Nat.le_self_pow (by omega : k X + 4 ≠ 0) _).trans hX.power).trans
    ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hH)
  have hr : 1 < R X := by omega
  have hD : (Nat.log 2 X)^(18*C) ≤ R X :=
    (Nat.pow_le_pow_right (by omega) (by omega : 18*C ≤ k X+1)).trans hX.low
  have hne : (Q X).Nonempty := by
    by_contra he
    have hh := hX.many
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,zero_mul] at hh
    omega
  refine ⟨hr,hne,hX.prime,?_,fun _ hL _ hK =>
    e396_mellin_order_cost hr hu hc' hD hX.many hd hd' hm.le he hL hK⟩
  intro p hp
  have hl' : 0 < (Nat.log 2 X)^4 := pow_pos (by omega) _
  apply Nat.le_of_mul_le_mul_right _ hl'
  refine (hX.close p hp).trans ?_
  rw [mul_comm 2 (R X),mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

                                                                     
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.mellin_cost (hQ : w.StableBand F H R Q)
    (hF : w.SuperProjection d u H F) (A ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in w.base,
      ∀ L ∈ Set.Icc (1:ℝ) ((X:ℝ)^η), ∀ K : ℕ, (K:ℝ) ≤ (X:ℝ)^A →
        ∃ j : ℕ, (4:ℝ)^j * e396_mellin_moment_cost K (R X) j L / ((Q X).card:ℝ)^j ≤
          (X:ℝ)^ε := by
  obtain ⟨m,_,he⟩ := hQ.mellin_order hF A (ε/2) (by positivity)
  refine ⟨ε/2, by positivity, ?_⟩
  filter_upwards [he,w.cofinal (eventually_gt_atTop 0)] with X hX hpos
  intro L hL K hK
  refine ⟨e396_mellin_order X (R X) m, (hX.2.2.2.2 L hL.1 K hK).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right hL.2 (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by positivity), add_halves]


                                                                      
                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.mellin_matrix_cost (hQ : w.StableBand F H R Q)
    (hF : w.SuperProjection d u H F) (A ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in w.base,
      (Q X).Nonempty ∧ (∀ p ∈ Q X, p.Prime) ∧ (∀ p ∈ Q X, p ≤ 2*R X) ∧
      ∃ j : ℕ, ∀ L ∈ Set.Icc (1:ℝ) ((X:ℝ)^η), ∀ K : ℕ, (K:ℝ) ≤ (X:ℝ)^A →
        ∀ D : ℕ, (D:ℝ) ≤ (X:ℝ)^η →
          (D:ℝ)^2 * (4^j * e396_mellin_moment_cost K (R X) j L) / ((Q X).card:ℝ)^j ≤
            (X:ℝ)^ε := by
  obtain ⟨m,_,he⟩ := hQ.mellin_order hF A (ε/4) (by positivity)
  refine ⟨ε/4,by positivity,?_⟩
  filter_upwards [he,w.cofinal (eventually_gt_atTop 0)] with X hX hpos
  obtain ⟨_,hne,hp,hR,ht⟩ := hX
  refine ⟨hne,hp,hR,e396_mellin_order X (R X) m,?_⟩
  intro L hL K hK D hD
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (ht L hL.1 K hK) (Erdos389Aux.rootSqNonnegative _)).trans ?_
  have hL' := hL.2
  have hx : 0 < (X:ℝ) := by exact_mod_cast hpos
  have hL0 : 0 < L := zero_lt_one.trans_le hL.1
  calc
    _ ≤ ((X:ℝ)^(ε/4))^2 * ((X:ℝ)^(ε/4) * (X:ℝ)^(ε/4)) := by gcongr
    _ = _ := by
      rw [sq,← Real.rpow_add hx,← Real.rpow_add hx]
      congr 1
      ring


                                                                      
                                                                    
                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.mellin_pairs (hQ : w.StableBand F H R Q)
    (hF : w.SuperProjection d u H F) (A ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in w.base,
      ∀ L ∈ Set.Icc (1:ℝ) ((X:ℝ)^η), ∀ [Fact (0 < L)],
      ∀ K : ℕ, 0 < K → (K:ℝ) ≤ (X:ℝ)^A →
      ∀ (U V : Type*) [Fintype U] [Fintype V], (Fintype.card U:ℝ) ≤ (X:ℝ)^η →
      ∀ M : ℕ → Matrix V U ℂ, (∀ p ∈ Q X, ∀ v, e396_mellin_vec ((M p).mulVec v) =
        e396_mellin_vec v) →
      ∃ S ⊆ e396_mellin_grid K, (S.card:ℝ) ≤ (X:ℝ)^ε ∧
        ∀ g : U → AddCircle L → ℂ, e396_mellin_L2 g →
        ∀ D : ℝ, 0 ≤ D →
        (∀ N ≥ K, e396_mellin_energy (e396_mellin_shift g (L / (4*N)) - g) ≤ D / N) →
        (∑ k ∈ S, e396_mellin_vec (e396_mellin_coeff g k)) ≤ e396_mellin_energy g ∧
        e396_mellin_energy (g - e396_mellin_truncate S g) ≤ 2 * D / K +
          e396_mellin_error (Q X) M g / ((Q X).card:ℝ)^2 := by
  obtain ⟨η,hη,he⟩ := hQ.mellin_matrix_cost hF A ε hε
  refine ⟨η,hη,?_⟩
  filter_upwards [he] with X hX
  obtain ⟨hne,hp,hR,j,hj⟩ := hX
  intro L hL hL' K hk hK U V _ _ hU M hM
  obtain ⟨S,hs,hcard,ht⟩ := e396_mellin_complete_pairs hp hne hR hM hL.1 hk j
  exact ⟨S,hs,hcard.trans (hj L hL K hK _ hU),ht⟩


                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.mellin_contractions (hQ : w.StableBand F H R Q)
    (hF : w.SuperProjection d u H F) (A ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in w.base,
      ∀ L ∈ Set.Icc (1:ℝ) ((X:ℝ)^η), ∀ [Fact (0 < L)],
      ∀ K : ℕ, 0 < K → (K:ℝ) ≤ (X:ℝ)^A →
      ∀ (U V : Type*) [Fintype U] [Fintype V], (Fintype.card U:ℝ) ≤ (X:ℝ)^η →
      ∀ M : ℕ → Matrix V U ℂ, e396_mellin_contract (Q X) M →
      ∃ S ⊆ e396_mellin_grid K, (S.card:ℝ) ≤ (X:ℝ)^ε ∧
        ∀ g : U → AddCircle L → ℂ, e396_mellin_L2 g →
        ∀ D : ℝ, 0 ≤ D →
        (∀ N ≥ K, e396_mellin_energy (e396_mellin_shift g (L / (4*N)) - g) ≤ D / N) →
        (∑ k ∈ S, e396_mellin_vec (e396_mellin_coeff g k)) ≤ e396_mellin_energy g ∧
        e396_mellin_energy (g - e396_mellin_truncate S g) ≤ 2 * D / K +
          2 * (e396_mellin_energy g -
            e396_mellin_energy (e396_mellin_combined (Q X) M g) / ((Q X).card:ℝ)^2) := by
  obtain ⟨η,hη,he⟩ := hQ.mellin_matrix_cost hF A ε hε
  refine ⟨η,hη,?_⟩
  filter_upwards [he] with X hX
  obtain ⟨hne,hp,hR,j,hj⟩ := hX
  intro L hL hL' K hk hK U V _ _ hU M hM
  obtain ⟨S,hs,hcard,ht⟩ := e396_mellin_complete hp hne hR hM hL.1 hk j
  exact ⟨S,hs,hcard.trans (hj L hL K hK _ hU),ht⟩
end

                
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

                                                                         
                                                                        
                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_lift (X : ℕ) (Q : Finset ℕ) (a δ ε : ℝ) (φ : ℕ → ℂ) : Prop :=
  ∃ (I U V : Type) (_ : Fintype I) (_ : Fintype U) (_ : Fintype V)
    (L : ℝ) (_ : Fact (0 < L)) (T η b C : ℝ) (K : ℕ)
    (F : I × U → AddCircle L → ℂ) (M : ℕ → Matrix V U ℂ)
    (D : I × U → ℕ) (W : ℝ → I × U → ℕ → ℂ),
    1 ≤ L ∧ L ≤ (X:ℝ)^δ ∧ (Fintype.card U:ℝ) ≤ (X:ℝ)^δ ∧
    (X:ℝ)⁻¹ ≤ T ∧ T ≤ L ∧ Real.log (e396_B X) + T ≤ Real.log X + L ∧
    0 < K ∧ 2*(K:ℝ) ≤ (X:ℝ)^a ∧
    e396_mellin_L2 F ∧ e396_mellin_energy F ≤ (X:ℝ)^δ ∧
    0 ≤ C ∧ (∀ N ≥ K, e396_mellin_energy (e396_mellin_shift F (L / (4*N)) - F) ≤ C / N) ∧
    e396_mellin_loss Q M F b ∧
    (∀ i, 0 < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ) ∧
    (∀ h ∈ Set.Ioc 0 T, ∀ i, ∀ r < D i, ‖W h i r‖ ≤ 1) ∧
    (∀ i, ∀ r < D i, IntegrableOn (fun h => W h i r) (Set.Ioc 0 T)) ∧
    0 < η ∧ lowDigitRAvg X (e396_B X) (fun n => ‖φ n - e396_mellin_profile T D W F n‖) +
      (2*L/lowDigitHarm X (e396_B X)) * (η * e396_mellin_energy F +
        (η⁻¹ + 1) * (2 * C / K + b)) ≤ ε

variable {X R : ℕ} {Q : Finset ℕ} {a δ ε θ : ℝ} {φ : ℕ → ℂ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_lift.approx (hf : e396_mellin_lift X Q a (min θ (δ/2)) ε φ)
    (hX : 0 < X) (hδ : 0 < δ)
    (hne : Q.Nonempty) (hp : ∀ p ∈ Q, p.Prime) (hR : ∀ p ∈ Q, p ≤ 2*R)
    (hj : ∃ j : ℕ, ∀ L ∈ Set.Icc (1:ℝ) ((X:ℝ)^θ), ∀ K : ℕ, (K:ℝ) ≤ (X:ℝ)^a →
        ∀ d : ℕ, (d:ℝ) ≤ (X:ℝ)^θ →
          (d:ℝ)^2 * (4^j * e396_mellin_moment_cost K R j L) / (Q.card:ℝ)^j ≤
            (X:ℝ)^(δ/2)) :
    ∃ Z, e396_MellinSmall X a δ Z ∧ lowDigitRAvg X (e396_B X) (fun n => ‖φ n-Z n‖) ≤ ε := by
  obtain ⟨I,U,V,hI,hU,hV,L,hl,T,η,b,C,K,F,M,D,W,hL,hLu,hd,hT,hu,hw,hk,hK,
    hF,hE,hC,hc,hb,hD,hW,hm,hη,he⟩ := hf
  obtain ⟨j,hj⟩ := hj
  obtain ⟨S,hS,hcard,hres⟩ := e396_mellin_bundle hp hne hR hb hL hk j hF hC hc
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have h1 := Real.rpow_le_rpow_of_exponent_le hx (min_le_left θ (δ/2))
  have h2 := Real.rpow_le_rpow_of_exponent_le hx (min_le_right θ (δ/2))
  have h3 := h2.trans (Real.rpow_le_rpow_of_exponent_le hx (half_le_self hδ.le))
  have h4 := hj L ⟨hL,hLu.trans h1⟩ K (by linarith only [hK,Nat.cast_nonneg (α := ℝ) K])
    _ (hd.trans h1)
  have he' : (S.card:ℝ) * e396_mellin_energy F ≤ (X:ℝ)^δ := by
    refine le_trans (mul_le_mul (hcard.trans h4) (hE.trans h2) ?_ (by positivity)) ?_
    · exact sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
    exact le_of_eq (by rw [← Real.rpow_add (by positivity), add_halves])
  obtain ⟨Z,hZ,hz⟩ := e396_mellin_return_mean hX hT hu hw hF hL hK hS he'
    D (fun i => ⟨(hD i).1,(hD i).2.trans h3⟩) W hW hm hη φ le_rfl
  have hh := lowDigitHarm_nonneg X (e396_B X)
  refine ⟨Z,hZ,hz.trans (le_trans ?_ he)⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hres (by positivity))) (by positivity))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.mellinLift (w : E396Window) (Q : ℕ → Finset ℕ) (B : w.A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ X in w.base,
    e396_mellin_lift X (Q X) a δ ε (fun n => (B.val X n:ℂ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.sparse_of_lift {w : E396Window} {d u : ℕ} {F B : w.A}
    {H R : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    (hQ : w.StableBand F H R Q) (hF : w.SuperProjection d u H F) (hb : w.mellinLift Q B) :
    w.mellinSparse B := by
  intro ε hε
  obtain ⟨a,ha⟩ := hb ε hε
  refine ⟨a,fun δ hδ => ?_⟩
  obtain ⟨θ,hθ,hm⟩ := hQ.mellin_matrix_cost hF a (δ/2) (half_pos hδ)
  filter_upwards [hm,ha (min θ (δ/2)) (lt_min hθ (half_pos hδ)),
    w.cofinal (eventually_gt_atTop 0)] with X he hl hX
  exact hl.approx hX hδ he.1 he.2.1 he.2.2.1 he.2.2.2


                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_input : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ u₀ : ℕ, ∃ u ≥ u₀,
  ∀ (w : E396Window), w.harmonic e396_B → ∀ (T : ℕ → ℕ) (F : w.A),
    w.SuperProjection (2^d+2) u T F →
    ∀ (R : ℕ → ℕ) (Q : ℕ → Finset ℕ), w.StableBand F T R Q →
    ∃ B ∈ w.tests (2^d+2) w.superScale, w.mellinLift Q B ∧
      w.E ((F - w.E (w.Y u) • (1:w.A))*B) ≠ 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryInput_of_lift (h : e396_lift_input) : carryInput := by
  apply carryInput_of_stationary
  intro d hd u₀
  obtain ⟨u,hu,hu'⟩ := h d hd u₀
  refine ⟨u,hu,?_⟩
  intro w hw T F hF R Q hQ
  obtain ⟨B,hB,hb,he⟩ := hu' w hw T F hF R Q hQ
  exact ⟨B,hB,hQ.sparse_of_lift hF hb,he⟩


                      
end
end

                
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_stride (M p : ℕ) (n r : ℤ) (F : ℤ → ℝ) : ℝ :=
  𝔼 b : Fin M, ((if (p:ℤ) ∣ n + b.val - r then (p:ℝ) else 0) - 1) * F (n+b.val)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_interval_diff (M p : ℕ) (n r : ℤ) (F : ℤ → ℝ) : ℝ :=
  (𝔼 b ∈ univ.filter (fun b : Fin M => (p:ℤ) ∣ n + b.val - r), F (n+b.val)) -
    𝔼 b : Fin M, F (n+b.val)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_stride_congr (p : ℕ) (n r : ℤ) (b : ℕ) :
    (b:ZMod p) = (r - n:ℤ) ↔ (p:ℤ) ∣ n + b - r := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,sub_eq_zero,eq_sub_iff_add_eq']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_stride_weight (p : ℕ) [NeZero p] (n r : ℤ) (b : ℕ) :
    e396_grid_weight ((r-n:ℤ):ZMod p) (b:ZMod p) =
      (if (p:ℤ) ∣ n + b - r then (p:ℝ) else 0) - 1 := by
  simp only [e396_grid_weight,ZMod.card,e396_grid_stride_congr]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_stride_weight_one (p : ℕ) [NeZero p] (n r : ℤ) (b : ℕ) :
    e396_grid_weight (fun _ : Unit => ((r-n:ℤ):ZMod p)) (fun _ => (b:ZMod p)) =
      (if (p:ℤ) ∣ n + b - r then (p:ℝ) else 0) - 1 := by
  have he : (fun _ : Unit => (b:ZMod p)) = (fun _ => ((r-n:ℤ):ZMod p)) ↔
      (b:ZMod p) = (r - n:ℤ) :=
    ⟨fun h => congrFun h (), fun h => funext (fun _ => h)⟩
  simp only [e396_grid_weight,he,Fintype.card_fun,ZMod.card,Fintype.card_unit,pow_one,
    e396_grid_stride_congr]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_interval_diff_le (M p : ℕ) [NeZero M] [NeZero p] (n r : ℤ)
    (F : ℤ → ℝ) (hF : ∀ b, |F b| ≤ 1) :
    |e396_grid_interval_diff M p n r F| ≤ |e396_grid_stride M p n r F| +
      |e396_grid_stride M p n r (fun _ => 1)| := by
  have he := e396_grid_normalize (fun b : Fin M => (b.val : ZMod p))
    ((r-n:ℤ):ZMod p) (f := fun b => F (n+b.val)) (fun b => hF _)
  simpa only [e396_grid_fiber,e396_grid_stride_weight,e396_grid_stride_congr,
    e396_grid_interval_diff,e396_grid_stride,mul_one] using he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_take_one : (Unit → ℤ) →+ ℤ where
  toFun x := x ()
  map_zero' := rfl
  map_add' _ _ := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_stride_eq (M p : ℕ) [NeZero p] (n r : ℤ) (F : ℤ → ℝ) :
    e396_grid_stride M p n r F =
      𝔼 z : Unit → Fin M, e396_grid_weight (fun _ : Unit => ((r-n:ℤ):ZMod p))
        (fun i => ((z i).val:ZMod p)) * F (n + e396_grid_take_one (e396_grid_vec z)) := by
  symm
  refine Fintype.expect_equiv (Equiv.funUnique Unit (Fin M)) _ _ ?_
  intro z
  have he : (fun i => ((z i).val:ZMod p)) = fun _ => ((z ()).val:ZMod p) :=
    funext fun _ => rfl
  rw [he,e396_grid_stride_weight_one]
  rfl

end

section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_stride_params {M L Q R k : ℕ} (hQ : 0 < Q) (hM : Q^(R+2) ≤ M)
    (hL : M ≤ L) {δ : ℝ} (hδ : 0 < δ) (hk : ((k+2:ℕ):ℝ) ≤ δ*Q) :
    ((Q^R:ℕ):ℝ) / M ≤ δ ∧ ((Q^R:ℕ):ℝ) / (Q^(R+1):ℕ) ≤ δ ∧
    ((k*Q^(R+1):ℕ):ℝ) ≤ δ*M ∧ ((2*Q^(R+1):ℕ):ℝ) ≤ δ*L := by
  have hp := pow_pos hQ (R+1)
  have he : Q^(R+1) ≤ M :=
    (Nat.pow_le_pow_right hQ (by omega : R+1 ≤ R+2)).trans hM
  have h : (1:ℝ) ≤ δ*Q := by push_cast at hk; linarith only [hk, Nat.cast_nonneg (α := ℝ) k]
  have hr : ((Q^R:ℕ):ℝ) ≤ δ*(Q^(R+1):ℕ) := by
    rw [pow_succ,Nat.cast_mul,mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) h
  have hM' := hp.trans_le he
  have hu : (( (k+2)*Q^(R+1):ℕ):ℝ) ≤ δ*M := by
    calc
      _ = ((k+2:ℕ):ℝ)*(Q^(R+1):ℕ) := by rw [Nat.cast_mul]
      _ ≤ δ*Q*(Q^(R+1):ℕ) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ ≤ δ*M := by
        rw [mul_assoc, mul_comm (Q:ℝ), ← Nat.cast_mul, ← pow_succ]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hM) hδ.le
  exact ⟨(div_le_iff₀ (by positivity : (0:ℝ)<M)).mpr (hr.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) hδ.le)),
    (div_le_iff₀ (by positivity : (0:ℝ)<(Q^(R+1):ℕ))).mpr hr,
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega))).trans hu,
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega))).trans (hu.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hL) hδ.le))⟩

end
end

                       
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_stride_product {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ {P : Finset ℕ} {M L : ℕ},
      N ≤ P.card → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p^(2^Fintype.card ι+2) ≤ M) → M ≤ L →
      ∀ (s : κ → Finset ι) (f : κ → Finset ι → ℤ → ℝ),
      (∀ j T n, |f j T n| ≤ 1) → ∀ (n : ℤ) (r : ℕ → ℤ),
      (𝔼 p ∈ P, |e396_grid_stride M p n (r p) (fun x =>
          ∏ j, e396_interval_dual (s j) L (f j) x)|) < ε := by
  obtain ⟨δ,hδ,T⟩ := e396_grid_product_uniform ι κ Unit hε
  obtain ⟨N,hN⟩ := exists_nat_gt (((Fintype.card ι + 2:ℕ):ℝ)/δ)
  have hn := (div_lt_iff₀' hδ).mp hN
  have hn₀ : 0 < N := by
    exact_mod_cast (show (0:ℝ) < N from lt_trans (by positivity) hN)
  refine ⟨N,hn₀,?_⟩
  intro P M L hP hp hM hL s f hf n r
  let Q := P.max' (card_pos.mp (hn₀.trans_le hP))
  have hQ : Q ∈ P := max'_mem _ _
  have hmax : ∀ p ∈ P, p ≤ Q := fun p h => le_max' _ _ h
  have hc : P.card ≤ Q := by
    have hu : P ⊆ Icc 1 Q := fun p h => mem_Icc.mpr ⟨(hp p h).pos,hmax p h⟩
    exact (card_le_card hu).trans (by rw [Nat.card_Icc]; omega)
  have hq := (hp Q hQ).pos
  have hm := (pow_pos hq _).trans_le (hM Q hQ)
  let : NeZero M := ⟨hm.ne'⟩
  let : NeZero L := ⟨(hm.trans_le hL).ne'⟩
  let : ∀ q : P, NeZero q.val := fun q => ⟨(hp q.val q.property).ne_zero⟩
  have hk := hn.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hP.trans hc)) hδ.le)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := e396_grid_stride_params hq (hM Q hQ) hL hδ hk
  let K := Q^(2^Fintype.card ι + 1)
  let : NeZero K := ⟨(by unfold K; positivity : 0 < K).ne'⟩
  let w (q : P) := (P.card:ℝ)⁻¹
  have hc' := hn₀.trans_le hP
  have hs : ∑ q, w q = 1 := by
    simp only [w,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hw (q : P) : w q ≤ δ := by
    unfold w
    rw [inv_le_iff_one_le_mul₀' (by positivity), mul_comm (P.card:ℝ)]
    exact le_trans (by exact_mod_cast (show 1 ≤ Fintype.card ι+2 by omega))
      (hn.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hP) hδ.le))
  have h := T (Q := ↥P) (d := Subtype.val) (L := fun _ => L) (C := fun _ => K)
    w (fun _ => by unfold w; positivity) hs hw
    (fun q _ => ((r q.val-n:ℤ):ZMod q.val)) (fun q => hp q.val q.property)
    Subtype.val_injective hq (fun q => hmax q.val q.property) h₁ h₂ h₃ (fun _ => h₄)
    s (fun _ => e396_grid_take_one) (fun _ => n) f (fun j t _ y => hf j t y)
    (fun j z => by
      change |((z ()).val:ℤ)| ≤ ((K:ℕ):ℤ)
      rw [Nat.abs_cast]
      exact_mod_cast (z ()).isLt.le)
  rw [Finset.expect_eq_sum_div_card,← Finset.sum_coe_sort P,div_eq_inv_mul,mul_sum]
  simp only [e396_grid_stride_eq]
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_interval_product {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ {P : Finset ℕ} {M L : ℕ},
      N ≤ P.card → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p^(2^Fintype.card ι+2) ≤ M) → M ≤ L →
      ∀ (s : κ → Finset ι) (f : κ → Finset ι → ℤ → ℝ),
      (∀ j T n, |f j T n| ≤ 1) → ∀ (n : ℤ) (r : ℕ → ℤ),
      (𝔼 p ∈ P, |e396_grid_interval_diff M p n (r p) (fun x =>
          ∏ j, e396_interval_dual (s j) L (f j) x)|) < ε := by
  obtain ⟨N,hn,T⟩ := e396_grid_stride_product ι κ (half_pos hε)
  refine ⟨N,hn,?_⟩
  intro P M L hP hp hM hL s f hf n r
  obtain ⟨q,hq⟩ := card_pos.mp (hn.trans_le hP)
  have hm := (pow_pos (hp q hq).pos _).trans_le (hM q hq)
  let : NeZero M := ⟨hm.ne'⟩
  have h₁ := T hP hp hM hL s f hf n r
  have h₂ := T hP hp hM hL (fun _ => ∅) (fun _ _ _ => 0) (by simp) n r
  simp only [e396_grid_empty_test (hm.trans_le hL), prod_const_one] at h₂
  refine lt_of_le_of_lt ?_ ((add_lt_add h₁ h₂).trans_eq (add_halves ε))
  rw [← expect_add_distrib]
  refine expect_le_expect fun p h => ?_
  let : NeZero p := ⟨(hp p h).ne_zero⟩
  refine e396_grid_interval_diff_le _ _ _ _ _ (fun b => ?_)
  rw [Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => e396_dual_le_one _ _ _ (hf j) b)

end
end

                      
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_gap (M p : ℕ) (n r : ℤ) (F : ℤ → ℝ) : ℝ :=
  |e396_grid_stride M p n r F| + |e396_grid_interval_diff M p n r F|

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_gap_linear {J : Type} [Fintype J] (M p : ℕ) (n r : ℤ)
    (a : J → ℝ) (F : J → ℤ → ℝ) :
    e396_grid_gap M p n r (fun x => ∑ j, a j * F j x) ≤
      ∑ j, |a j| * e396_grid_gap M p n r (F j) := by
  have he : e396_grid_stride M p n r (fun x => ∑ j, a j * F j x) =
      ∑ j, a j * e396_grid_stride M p n r (F j) := by
    unfold e396_grid_stride
    simp only [Finset.mul_sum, Finset.mul_expect]
    rw [expect_sum_comm]
    exact sum_congr rfl fun j _ => expect_congr rfl fun b _ => mul_left_comm _ _ _
  have he' : e396_grid_interval_diff M p n r (fun x => ∑ j, a j * F j x) =
      ∑ j, a j * e396_grid_interval_diff M p n r (F j) := by
    simp only [e396_grid_interval_diff,expect_sum_comm,← Finset.mul_expect,mul_sub,sum_sub_distrib]
  unfold e396_grid_gap
  rw [he,he']
  simp only [mul_add, sum_add_distrib,← abs_mul]
  exact add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)

variable {w : E396Window} {d : ℕ} [Nonempty (Fin d)] {L : ℕ → ℕ} {F : w.A}

                                                                     
                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.grid_stride_uniform (hF : F ∈ w.duals d (fun a => a=L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ (X M : ℕ) (P : Finset ℕ),
      N ≤ P.card → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p^(2^d+2) ≤ M) → M ≤ L X →
      ∀ (n : ℤ) (r : ℕ → ℤ),
      (𝔼 p ∈ P, e396_grid_gap M p n (r p) (F.val X)) < ε := by
  obtain ⟨J,κ,fJ,fκ,nκ,a,s,f,hf,he⟩ := E396Window.grid_represented hF
  let C := ∑ j, |a j|
  have hC : 0 ≤ C := by unfold C; positivity
  let η := ε/(2*(C+1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,hN,T⟩ := e396_grid_stride_product (Fin d) κ hη
  obtain ⟨N',hN',T'⟩ := e396_grid_interval_product (Fin d) κ hη
  refine ⟨N+N',by omega,?_⟩
  intro X M P hP hp hM hL n r
  have hn : N ≤ P.card := by omega
  have hn' : N' ≤ P.card := by omega
  obtain ⟨q,hq⟩ := card_pos.mp (hN.trans_le hn)
  have hl := ((pow_pos (hp q hq).pos _).trans_le (hM q hq)).trans_le hL
  let G (j : J) (y : ℤ) := ∏ k, e396_interval_dual (s j k) (L X) (f X j k) y
  have he' : F.val X = fun y => ∑ j, a j * G j y := funext (he X hl)
  have hu : ∀ p ∈ P, p^(2^Fintype.card (Fin d)+2) ≤ M := by simpa using hM
  have hg (j : J) : (𝔼 p ∈ P, e396_grid_gap M p n (r p) (G j)) ≤ 2*η := by
    unfold e396_grid_gap
    rw [expect_add_distrib,two_mul]
    exact add_le_add (T hn hp hu hL (s j) (f X j) (hf X j) n r).le
      (T' hn' hp hu hL (s j) (f X j) (hf X j) n r).le
  rw [he']
  refine lt_of_le_of_lt (expect_le_expect (fun p _ => e396_grid_gap_linear M p n (r p) a G)) ?_
  rw [expect_sum_comm]
  simp only [← Finset.mul_expect]
  refine lt_of_le_of_lt (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hg j) (abs_nonneg _))) ?_
  rw [← sum_mul]
  change C * (2*η) < ε
  calc
    _ < (C+1)*(2*η) := mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    _ = ε := by unfold η; field_simp

end
end

                   
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {w : E396Window} {d : ℕ} [Nonempty (Fin d)] {L : ℕ → ℕ} {F : w.A}

                                                                  
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.grid_stride_exceptions (hF : F ∈ w.duals d (fun a => a=L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (X M : ℕ), M ≤ L X → ∀ n : ℤ,
      ∃ E : Finset ℕ, E.card < N ∧ ∀ p : ℕ, p.Prime → p^(2^d+2) ≤ M → p ∉ E →
        ∀ r : ℤ, e396_grid_gap M p n r (F.val X) < ε := by
  obtain ⟨N,hN,T⟩ := E396Window.grid_stride_uniform hF hε
  refine ⟨N,?_⟩
  intro X M hL n
  let E := (Icc 1 M).filter (fun p => p.Prime ∧ p^(2^d+2) ≤ M ∧
    ∃ r : ℤ, ε ≤ e396_grid_gap M p n r (F.val X))
  have he (p : ℕ) (h : p ∈ E) := (mem_filter.mp h).2
  refine ⟨E,?_,?_⟩
  · by_contra! h
    choose! r hr using fun p h => (he p h).2.2
    have hu := T X M E h (fun p h => (he p h).1) (fun p h => (he p h).2.1) hL n r
    have hl := expect_le_expect (s := E) (f := fun _ => ε) (fun p h => hr p h)
    rw [expect_const (card_pos.mp (hN.trans_le h))] at hl
    exact hu.not_ge hl
  · intro p hp hM hn r
    by_contra! hr
    have hm := (Nat.le_self_pow (Nat.succ_ne_zero (2^d+1)) p).trans hM
    exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hm⟩,hp,hM,r,hr⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.grid_stride_limit (hF : F ∈ w.duals d (fun a => a=L))
    {P : ℕ → Finset ℕ} (hP : Tendsto (fun X => (P X).card) w.base atTop)
    (hp : ∀ᶠ X in w.base, ∀ p ∈ P X, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ M : ℕ, (∀ p ∈ P X, p^(2^d+2) ≤ M) → M ≤ L X →
      ∀ (n : ℤ) (r : ℕ → ℤ),
      (𝔼 p ∈ P X, e396_grid_gap M p n (r p) (F.val X)) < ε := by
  obtain ⟨N,_,T⟩ := E396Window.grid_stride_uniform hF hε
  filter_upwards [hP.eventually_ge_atTop N, hp] with X hn hq M hh hL
  exact T X M (P X) hn hq hh hL

end
end

             
section
open Finset

                                                              
                                                                     
inductive E396WPoly {ι : Type} (rat : Bool) (w : ι → ℕ) :
    ℕ → ((ι → ℝ) → ℝ) → Prop
  | const (a : ℝ) (ha : rat = true → ∃ q : ℚ, (q:ℝ) = a) : E396WPoly rat w 0 (fun _ => a)
  | var (i : ι) : E396WPoly rat w (w i) (fun x => x i)
  | add {d : ℕ} {f g : (ι → ℝ) → ℝ} (hf : E396WPoly rat w d f) (hg : E396WPoly rat w d g) :
      E396WPoly rat w d (fun x => f x + g x)
  | mul {d e : ℕ} {f g : (ι → ℝ) → ℝ} (hf : E396WPoly rat w d f) (hg : E396WPoly rat w e g) :
      E396WPoly rat w (d+e) (fun x => f x * g x)
  | mono {d e : ℕ} {f : (ι → ℝ) → ℝ} (hf : E396WPoly rat w d f) (hle : d ≤ e) :
      E396WPoly rat w e f

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396RPoly {ι : Type} (w : ι → ℕ) := E396WPoly true w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396APoly {ι : Type} (w : ι → ℕ) := E396WPoly false w

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_intPoint {ι : Type} (x : ι → ℝ) := ∀ i, ∃ n : ℤ, (n:ℝ) = x i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_ratPoint {ι : Type} (x : ι → ℝ) := ∀ i, ∃ n : ℚ, (n:ℝ) = x i

                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396WMap {ι κ : Type} (rat : Bool) (w : ι → ℕ) (v : κ → ℕ)
    (f : (ι → ℝ) → κ → ℝ) := ∀ i, E396WPoly rat w (v i) (fun x => f x i)

variable {ι κ μ : Type} {rat : Bool} {w : ι → ℕ} {v : κ → ℕ} {d e : ℕ}
    {f g : (ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.real (hf : E396WPoly rat w d f) : E396APoly w d f := by
  induction hf with
  | const a _ => exact .const _ (by simp)
  | var i => exact .var i
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | mul _ _ h₁ h₂ => exact .mul h₁ h₂
  | mono _ h h₁ => exact .mono h₁ h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.continuous (hf : E396WPoly rat w d f) : Continuous f := by
  induction hf with
  | const a _ => exact continuous_const
  | var i => exact continuous_apply _
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂
  | mono _ _ h₁ => exact h₁


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.comp (hf : E396WPoly rat w d f) {p : (κ → ℝ) → ι → ℝ}
    (hp : E396WMap rat v w p) : E396WPoly rat v d (fun x => f (p x)) := by
  induction hf with
  | const a h => exact .const _ h
  | var i => exact hp i
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | mul _ _ h₁ h₂ => exact .mul h₁ h₂
  | mono _ h h₁ => exact .mono h₁ h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.ratCast (q : ℚ) : E396WPoly rat w d (fun _ => (q:ℝ)) :=
  .mono (.const _ (fun _ => ⟨q,rfl⟩)) (Nat.zero_le _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.num (q : ℝ) : E396APoly w d (fun _ => q) :=
  .mono (.const _ (by simp)) (Nat.zero_le _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.zero : E396WPoly rat w d (fun _ => 0) := by
  simpa using E396WPoly.ratCast (rat:=rat) (w:=w) (d:=d) 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.one : E396WPoly rat w d (fun _ => 1) := by
  simpa using E396WPoly.ratCast (rat:=rat) (w:=w) (d:=d) 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.neg (hf : E396WPoly rat w d f) :
    E396WPoly rat w d (fun x => -f x) := by
  simpa using hf.mul (E396WPoly.ratCast (d:=0) (-1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.sub (hf : E396WPoly rat w d f) (hg : E396WPoly rat w d g) :
    E396WPoly rat w d (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.sum {α : Type*} (s : Finset α) (F : α → (ι → ℝ) → ℝ)
    (h : ∀ i ∈ s, E396WPoly rat w d (F i)) :
    E396WPoly rat w d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using E396WPoly.zero (rat:=rat) (w:=w) (d:=d)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact .add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.pow (hf : E396WPoly rat w d f) (n : ℕ) :
    E396WPoly rat w (d*n) (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [mul_zero,pow_zero]; exact .one
  | succ n ih => simp only [Nat.mul_succ,pow_succ]; exact ih.mul hf
end

              
section
                                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil (ι : Type) where
  w : ι → ℕ
  pos : ∀ i, 0 < w i
  mul : (ι → ℝ) → (ι → ℝ) → ι → ℝ
  inv : (ι → ℝ) → ι → ℝ
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  zero_mul : ∀ x, mul 0 x = x
  mul_zero : ∀ x, mul x 0 = x
  inv_mul : ∀ x, mul (inv x) x = 0
  mul_inv : ∀ x, mul x (inv x) = 0
  mul_poly : E396WMap true (Sum.elim w w) w (fun z => mul (z ∘ Sum.inl) (z ∘ Sum.inr))
  inv_poly : E396WMap true w w inv
  int_mul : ∀ {x y}, e396_intPoint x → e396_intPoint y → e396_intPoint (mul x y)
  int_inv : ∀ {x}, e396_intPoint x → e396_intPoint (inv x)

variable {ι κ : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.agree {w : ι → ℕ} {rat : Bool} {d : ℕ} {f : (ι → ℝ) → ℝ}
    (hf : E396WPoly rat w d f) (x y : ι → ℝ) (h : ∀ i, w i ≤ d → x i = y i) : f x = f y := by
  induction hf with
  | const _ _ => rfl
  | var i => exact h i le_rfl
  | add _ _ h₁ h₂ => exact congrArg₂ (· + ·) (h₁ h) (h₂ h)
  | mul _ _ h₁ h₂ =>
    exact congrArg₂ (· * ·) (h₁ fun i hi => h i (by omega))
      (h₂ fun i hi => h i (by omega))
  | mono _ h' h₁ => exact h₁ fun i hi => h i (hi.trans h')

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.top_add {w : ι → ℕ} {rat : Bool} {d : ℕ} {f : (ι → ℝ) → ℝ}
    (hf : E396WPoly rat w d f) (hw : ∀ i, 0 < w i)
    (x y : ι → ℝ) (hy : ∀ i, w i < d → y i = 0) : f (x+y) = f x + (f y - f 0) := by
  induction hf with
  | const _ _ => simp
  | var i => simp
  | add _ _ h₁ h₂ => dsimp only; rw [h₁ hy,h₂ hy]; ring
  | @mul d e f g h₁ h₂ ih₁ ih₂ =>
    dsimp only
    by_cases hd : d = 0
    · have h (z : ι → ℝ) := h₁.agree z 0 (fun i hi => by have := hw i; omega)
      rw [h (x+y),h x,h y,ih₂ (fun i hi => hy i (by omega))]
      ring
    by_cases he : e = 0
    · have h (z : ι → ℝ) := h₂.agree z 0 (fun i hi => by have := hw i; omega)
      rw [h (x+y),h x,h y,ih₁ (fun i hi => hy i (by omega))]
      ring
    rw [h₁.agree (x+y) x (fun i hi => by simp [hy i (by omega)]),
        h₂.agree (x+y) x (fun i hi => by simp [hy i (by omega)]),
        h₁.agree y 0 (fun i hi => hy i (by omega)),h₂.agree y 0 (fun i hi => hy i (by omega))]
    ring
  | mono _ h h₁ => exact h₁ fun i hi => hy i (hi.trans_le h)

variable (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.triangular (x y : ι → ℝ) (i : ι) (hy : ∀ j, G.w j < G.w i → y j = 0) :
    G.mul x y i = x i + y i := by
  have he := (G.mul_poly i).top_add (by rintro (j|j) <;> exact G.pos j)
    (Sum.elim x (0 : ι → ℝ)) (Sum.elim (0 : ι → ℝ) y)
    (by rintro (j|j) hj; rfl; exact hy j hj)
  change G.mul (x+0) (0+y) i = G.mul x 0 i + (G.mul 0 y i - G.mul 0 0 i) at he
  simpa [G.mul_zero,G.zero_mul] using he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.continuous_mul : Continuous (fun z : (ι → ℝ) × (ι → ℝ) => G.mul z.1 z.2) := by
  apply continuous_pi
  intro i
  exact (G.mul_poly i).continuous.comp
    (continuous_pi (f := fun z : (ι → ℝ) × (ι → ℝ) => Sum.elim z.1 z.2) (by
      rintro (j|j)
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_apply _).comp continuous_snd))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.continuous_inv : Continuous G.inv :=
  continuous_pi fun i => (G.inv_poly i).continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.inv_mul_cancel (x y : ι → ℝ) : G.mul (G.inv x) (G.mul x y) = y := by
  rw [← G.assoc,G.inv_mul,G.zero_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mul_inv_cancel (x y : ι → ℝ) : G.mul x (G.mul (G.inv x) y) = y := by
  rw [← G.assoc,G.mul_inv,G.zero_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mul_inv_right (x y : ι → ℝ) : G.mul (G.mul x y) (G.inv y) = x := by
  rw [G.assoc,G.mul_inv,G.mul_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.inv_inv (x : ι → ℝ) : G.inv (G.inv x) = x := by
  simpa only [G.inv_mul, G.mul_zero] using G.inv_mul_cancel (G.inv x) x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.inv_prod (x y : ι → ℝ) : G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
  conv => rhs; rw [← G.inv_mul_cancel (G.mul x y) (G.mul (G.inv y) (G.inv x))]
  rw [← G.assoc (G.mul x y),G.mul_inv_right,G.mul_inv,G.mul_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_intPoint_zero : e396_intPoint (0 : ι → ℝ) := by
  exact fun _ => ⟨0, by simp⟩
end

             
section
variable {ι κ μ : Type} {rat : Bool} {v : κ → ℕ} {w : ι → ℕ} {u : μ → ℕ} {t d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.comp {f : (ι → ℝ) → κ → ℝ} {a : (μ → ℝ) → ι → ℝ}
    (hf : E396WMap rat w v f) (ha : E396WMap rat u w a) :
    E396WMap rat u v (fun z => f (a z)) := fun i => (hf i).comp ha

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.real {f : (ι → ℝ) → κ → ℝ} (hf : E396WMap rat w v f) :
    E396WMap false w v f := fun i => (hf i).real

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.id : E396WMap rat w w (fun z => z) := fun i => .var i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.fst : E396WMap rat (Sum.elim w v) w (fun z => z ∘ Sum.inl) :=
  fun i => .var (w:=Sum.elim w v) (Sum.inl i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.snd : E396WMap rat (Sum.elim w v) v (fun z => z ∘ Sum.inr) :=
  fun i => .var (w:=Sum.elim w v) (Sum.inr i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.pair {f : (μ → ℝ) → ι → ℝ} {g : (μ → ℝ) → κ → ℝ}
    (hf : E396WMap rat u w f) (hg : E396WMap rat u v g) :
    E396WMap rat u (Sum.elim w v) (fun z => Sum.elim (f z) (g z)) := by
  rintro (i|i)
  · exact hf i
  · exact hg i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.zero : E396WMap rat v w (fun _ => 0) := fun _ => .zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.const (c : ι → ℝ) (hc : rat = true → e396_ratPoint c) :
    E396WMap rat v w (fun _ => c) :=
  fun i => .mono (.const _ (fun h => hc h i)) (Nat.zero_le _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_intPoint.toRat {c : ι → ℝ} (h : e396_intPoint c) : e396_ratPoint c := by
  intro i
  obtain ⟨n,hn⟩ := h i
  exact ⟨n, by simpa using hn⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.diff {a b : (κ → ℝ) → ι → ℝ} {f : (ι → ℝ) → ℝ}
    (hf : E396WPoly rat w d f) (ha : E396WMap rat v w a) (hb : E396WMap rat v w b)
    (hl : ∀ i, w i < t → ∀ x, a x i = b x i)
    (hm : ∀ i, t ≤ w i → E396WPoly rat v (w i - t) (fun z => a z i - b z i)) :
    E396WPoly rat v (d-t) (fun z => f (a z) - f (b z)) := by
  induction hf with
  | const _ _ => simpa using E396WPoly.zero (rat:=rat) (w:=v) (d:=0)
  | var i =>
    by_cases h : t ≤ w i
    · exact hm i h
    · simp only [hl i (by omega),sub_self]; exact .zero
  | add _ _ h₁ h₂ =>
    simpa only [add_sub_add_comm] using h₁.add h₂
  | @mul d e f g h₁ h₂ ih₁ ih₂ =>
    have hL : E396WPoly rat v (d+e-t) (fun z => (f (a z) - f (b z)) * g (a z)) := by
      by_cases h : d < t
      · have he (z) := h₁.agree (a z) (b z) fun i hi => hl i (hi.trans_lt h) z
        simp only [he,sub_self,zero_mul]
        exact .zero
      · exact .mono (ih₁.mul (h₂.comp ha)) (by omega)
    have hR : E396WPoly rat v (d+e-t) (fun z => f (b z) * (g (a z) - g (b z))) := by
      by_cases h : e < t
      · have he (z) := h₂.agree (a z) (b z) fun i hi => hl i (hi.trans_lt h) z
        simp only [he,sub_self,mul_zero]
        exact .zero
      · exact .mono ((h₁.comp hb).mul ih₂) (by omega)
    convert hL.add hR using 1
    ext z
    ring
  | mono _ h h₁ => exact .mono h₁ (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.ofBool {f : (ι → ℝ) → ℝ} (hf : E396RPoly w d f) :
    E396WPoly rat w d f := by
  cases rat
  · exact hf.real
  · exact hf

variable (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mprod {a b : (κ → ℝ) → ι → ℝ} (ha : E396WMap rat v G.w a)
    (hb : E396WMap rat v G.w b) : E396WMap rat v G.w (fun z => G.mul (a z) (b z)) :=
  fun i => (G.mul_poly i).ofBool.comp (ha.pair hb)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.minv {a : (κ → ℝ) → ι → ℝ} (ha : E396WMap rat v G.w a) :
    E396WMap rat v G.w (fun z => G.inv (a z)) :=
  fun i => (G.inv_poly i).ofBool.comp ha

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mtranslate (c : ι → ℝ) (hc : rat = true → e396_ratPoint c) :
    E396WMap rat G.w G.w (fun x => G.mul x c) := G.mprod .id (.const _ hc)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.diff_mul {c : ι → ℝ} (hc : rat = true → e396_ratPoint c)
    (hl : ∀ i, G.w i < t → c i = 0) {f : (ι → ℝ) → ℝ} (hf : E396WPoly rat G.w d f) :
    E396WPoly rat G.w (d-t) (fun z => f (G.mul z c) - f z) := by
  let a := fun x : ι → ℝ => Sum.elim x c
  let b := fun x : ι → ℝ => Sum.elim x (0 : ι → ℝ)
  have he := (hf.comp (show E396WMap rat (Sum.elim G.w G.w) G.w
      (fun z => G.mul (z ∘ Sum.inl) (z ∘ Sum.inr)) from fun i => (G.mul_poly i).ofBool)).diff
    (t:=t) (a:=a) (b:=b) (E396WMap.id.pair (.const _ hc)) (E396WMap.id.pair .zero)
    (by rintro (i|i) hi x; rfl; exact hl i hi)
    (by
      rintro (i|i) _
      · dsimp [a,b]
        simp only [sub_self]
        exact .zero
      · exact .sub (.mono (.const _ (fun h => hc h i)) (Nat.zero_le _)) .zero)
  change E396WPoly rat G.w (d-t) (fun z => f (G.mul z c) - f (G.mul z 0)) at he
  simpa only [G.mul_zero] using he
end

               
section
open Finset Function
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_ff (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => e396_ff t n * (t - n) / (n+1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_ff_succ (t : ℝ) (n : ℕ) :
    e396_ff (t+1) (n+1) = e396_ff t (n+1) + e396_ff t n := by
  induction n with
  | zero => simp [e396_ff]
  | succ n ih =>
    rw [e396_ff,ih, e396_ff.eq_2 t (n+1),e396_ff.eq_2 t n]
    push_cast
    field_simp
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_ff_zero (n : ℕ) : e396_ff 0 (n+1) = 0 := by
  induction n with
  | zero => simp [e396_ff]
  | succ n ih => rw [e396_ff,ih]; simp

variable {ι κ : Type} {v : κ → ℕ} {rat : Bool} {r d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.ff {t : (κ → ℝ) → ℝ} (ht : E396WPoly rat v r t) (n : ℕ) :
    E396WPoly rat v (r*n) (fun x => e396_ff (t x) n) := by
  induction n with
  | zero => simp only [e396_ff]; exact .one
  | succ n ih =>
    have hn : E396WPoly rat v r (fun _ => (n:ℝ)) := by
      simpa using E396WPoly.ratCast (w:=v) (rat:=rat) (d:=r) n
    have hc : E396WPoly rat v 0 (fun _ => ((n:ℝ)+1)⁻¹) := by
      simpa using E396WPoly.ratCast (w:=v) (rat:=rat) (d:=0) ((n+1:ℚ)⁻¹)
    simp only [e396_ff,Nat.mul_succ,div_eq_mul_inv]
    exact (ih.mul (ht.sub hn)).mul hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_ND {α : Type} (R : α → α) (f : α → ℝ) (x : α) := f (R x) - f x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_newton {α : Type} (R : α → α) (f : α → ℝ) (d l : ℕ) (x : α) (t : ℝ) :=
  ∑ i ∈ range (d+1), e396_ff t (i+l) * (e396_ND R)^[i] f x

variable {α : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_newton_zero (R : α → α) (f : α → ℝ) (d : ℕ) (x : α) :
    e396_newton R f d 0 x 0 = f x := by
  unfold e396_newton
  rw [sum_range_succ']
  simp [e396_ff_zero, show e396_ff 0 0 = 1 from rfl]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_newton_zero' (R : α → α) (f : α → ℝ) (d : ℕ) (x : α) :
    e396_newton R f d 1 x 0 = 0 := by
  simp [e396_newton,e396_ff_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_newton_antidiff (R : α → α) (f : α → ℝ) (d : ℕ) (x : α) (t : ℝ) :
    e396_newton R f d 1 x (t+1) = e396_newton R f d 1 x t + e396_newton R f d 0 x t := by
  simp only [e396_newton,e396_ff_succ,add_mul,sum_add_distrib,add_zero]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_newton_step {R : α → α} {f : α → ℝ} (h : ∀ x, (e396_ND R)^[d+1] f x = 0)
    (x : α) (t : ℝ) : e396_newton R f d 0 x (t+1) = e396_newton R f d 0 (R x) t := by
  have he : e396_newton R f d 0 (R x) t - e396_newton R f d 0 x t =
      ∑ i ∈ range d, e396_ff t i * (e396_ND R)^[i+1] f x := by
    simp only [e396_newton,add_zero,← sum_sub_distrib,← mul_sub]
    rw [sum_range_succ]
    have hd := h x
    rw [iterate_succ_apply',e396_ND] at hd
    rw [hd,mul_zero,add_zero]
    simp only [iterate_succ_apply',e396_ND]
  have hsum : e396_newton R f d 0 x (t+1) = e396_newton R f d 0 x t +
      ∑ i ∈ range d, e396_ff t i * (e396_ND R)^[i+1] f x := by
    unfold e396_newton
    rw [sum_range_succ',sum_range_succ']
    simp only [add_zero,e396_ff_succ,add_mul,sum_add_distrib,
      show e396_ff (t+1) 0 = 1 from rfl,show e396_ff t 0 = 1 from rfl]
    ring
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_newton_orbit {R : Equiv.Perm α} {f : α → ℝ}
    (h : ∀ x, (e396_ND R)^[d+1] f x = 0) (z : ℤ) (x : α) :
    e396_newton R f d 0 x z = f ((R^z) x) := by
  induction z using Int.induction_on generalizing x with
  | zero => simp [e396_newton_zero]
  | succ n ih =>
    rw [Int.cast_add,Int.cast_one,e396_newton_step h,ih,zpow_add,zpow_one,Equiv.Perm.mul_apply]
  | pred n ih =>
    have he := e396_newton_step h (R⁻¹ x) ((-↑n - 1 : ℤ) : ℝ)
    rw [show ((-↑n - 1 : ℤ) : ℝ)+1 = ((-↑n:ℤ):ℝ) by push_cast; ring, ih,
        show R (R⁻¹ x) = x from R.apply_symm_apply x] at he
    rw [← he,zpow_sub,zpow_one,Equiv.Perm.mul_apply]
end
end

              
section
open Finset Function

noncomputable section

variable {ι κ : Type} {v : κ → ℕ} {rat : Bool} {r d : ℕ} (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.rtrans (c : ι → ℝ) : Equiv.Perm (ι → ℝ) where
  toFun x := G.mul x c
  invFun x := G.mul x (G.inv c)
  left_inv x := G.mul_inv_right x c
  right_inv x := by dsimp only; rw [G.assoc,G.inv_mul,G.mul_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rtrans_apply (c x : ι → ℝ) : G.rtrans c x = G.mul x c := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rtrans_inv (c x : ι → ℝ) : (G.rtrans c)⁻¹ x = G.mul x (G.inv c) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rtrans_shift (c x : ι → ℝ) (z : ℤ) :
    (G.rtrans c ^ z) x = G.mul x ((G.rtrans c ^ z) 0) := by
  induction z using Int.induction_on with
  | zero => simp [G.mul_zero]
  | succ n ih =>
    rw [add_comm, zpow_add,zpow_one,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih,
        G.rtrans_apply,G.rtrans_apply,G.assoc]
  | pred n ih =>
    rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg,zpow_one,Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply,ih,G.rtrans_inv,G.rtrans_inv,G.assoc]

variable {c : ι → ℝ} {f : (ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.ND_poly (hc : rat = true → e396_ratPoint c)
    (hl : ∀ i, G.w i < r → c i = 0) (hf : E396WPoly rat G.w d f) (n : ℕ) :
    E396WPoly rat G.w (d-r*n) ((e396_ND (G.rtrans c))^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.sub_sub,iterate_succ_apply']
    exact G.diff_mul hc hl ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.ND_vanish (hc : rat = true → e396_ratPoint c)
    (hl : ∀ i, G.w i < r → c i = 0) (hf : E396WPoly rat G.w d f)
    {n : ℕ} (hn : d < r*n) (x : ι → ℝ) :
    (e396_ND (G.rtrans c))^[n] f x = 0 := by
  cases n with
  | zero => simp at hn
  | succ n =>
    rw [Nat.mul_succ] at hn
    rw [iterate_succ_apply',e396_ND,sub_eq_zero]
    apply (G.ND_poly hc hl hf n).agree
    intro i hi
    have := G.pos i
    rw [G.rtrans_apply,G.triangular x c i (fun j hj => hl j (by omega)), hl i (by omega), add_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.ND_bound (c : ι → ℝ) (hf : E396WPoly rat G.w d f) (x : ι → ℝ) :
    (e396_ND (G.rtrans c))^[d+1] f x = 0 :=
  G.ND_vanish (r:=1) (by simp) (fun i hi => by have := G.pos i; omega) hf.real (by omega) x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.newton_poly (hc : rat = true → e396_ratPoint c)
    (hl : ∀ i, G.w i < r → c i = 0) (hf : E396WPoly rat G.w d f)
    {t : (κ → ℝ) → ℝ} {b : (κ → ℝ) → ι → ℝ}
    (ht : E396WPoly rat v r t) (hb : E396WMap rat v G.w b) (l : ℕ) :
    E396WPoly rat v (d+r*l) (fun x => e396_newton (G.rtrans c) f d l (b x) (t x)) := by
  apply E396WPoly.sum (range (d+1)) (fun i x =>
    e396_ff (t x) (i+l) * (e396_ND (G.rtrans c))^[i] f (b x))
  intro i _
  by_cases h : d < r*i
  · simp [G.ND_vanish hc hl hf h]
    exact .zero
  · exact .mono ((ht.ff _).mul ((G.ND_poly hc hl hf i).comp hb)) (by rw [Nat.mul_add]; omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.epow (c : ι → ℝ) (t : ℝ) (i : ι) :=
  e396_newton (G.rtrans c) (fun x => x i) (G.w i) 0 0 t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.epow_poly (hc : rat = true → e396_ratPoint c) (hl : ∀ i, G.w i < r → c i = 0)
    {t : (κ → ℝ) → ℝ} (ht : E396WPoly rat v r t) : E396WMap rat v G.w (fun x => G.epow c (t x)) := by
  intro i
  simpa only [epow,Nat.mul_zero,add_zero] using G.newton_poly hc hl (.var i) ht .zero 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.epow_int (c : ι → ℝ) (z : ℤ) : G.epow c z = (G.rtrans c ^ z) 0 := by
  ext i
  exact e396_newton_orbit (R:=G.rtrans c) (G.ND_bound c (E396WPoly.var (rat:=false) i)) z 0



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.epow_succ (c : ι → ℝ) (z : ℤ) :
    G.epow c (z+1:ℤ) = G.mul (G.epow c z) c := by
  rw [G.epow_int,G.epow_int,add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply,G.rtrans_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.epow_zero (c : ι → ℝ) : G.epow c 0 = 0 := by
  simpa using G.epow_int c 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.epow_lattice (hc : e396_intPoint c) (z : ℤ) : e396_intPoint (G.epow c z) := by
  induction z using Int.induction_on with
  | zero => rw [Int.cast_zero,G.epow_zero]; exact e396_intPoint_zero
  | succ n ih => rw [G.epow_succ]; exact G.int_mul ih hc
  | pred n ih =>
    have he := G.epow_succ c (-↑n-1)
    rw [sub_add_cancel] at he
    rw [← G.mul_inv_right (G.epow c (-↑n-1:ℤ)) c,← he]
    exact G.int_mul ih (G.int_inv hc)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.epow_low (hl : ∀ i, G.w i < r → c i = 0) (z : ℤ)
    (i : ι) (hi : G.w i ≤ r) : G.epow c z i = z * c i := by
  have he (k : ℤ) : G.epow c (k+1:ℤ) i = G.epow c k i + c i := by
    rw [G.epow_succ,G.triangular _ _ i (fun j hj => hl j (by omega))]
  induction z using Int.induction_on with
  | zero => simp [G.epow_zero]
  | succ n ih => rw [he,ih]; push_cast; ring
  | pred n ih =>
    have h := he (-↑n-1)
    rw [sub_add_cancel,ih] at h
    rw [← sub_eq_iff_eq_add'.mpr (show (-↑n:ℤ) * c i = c i + G.epow c (-↑n-1:ℤ) i from h.trans (add_comm _ _))]
    push_cast
    ring
end
end

             
section
open Finset

variable {ι : Type} {rat : Bool} {w : ι → ℕ} {d e : ℕ}
    {f g : (ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.exists_mv (hf : E396WPoly rat w d f) :
    ∃ P : MvPolynomial ι ℝ, ∀ x : ι → ℝ, MvPolynomial.eval x P = f x := by
  induction hf with
  | const a _ => exact ⟨MvPolynomial.C a,fun _ => by simp⟩
  | var i => exact ⟨MvPolynomial.X i,fun _ => by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨P,hP⟩ := h₁
    obtain ⟨Q,hQ⟩ := h₂
    exact ⟨P+Q,fun x => by rw [map_add,hP,hQ]⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨P,hP⟩ := h₁
    obtain ⟨Q,hQ⟩ := h₂
    exact ⟨P*Q,fun x => by rw [map_mul,hP,hQ]⟩
  | mono _ _ h => exact h

                                                                 
                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.int_ext (hf : E396WPoly rat w d f) (hg : E396WPoly rat w d g)
    (h : ∀ x, e396_intPoint x → f x = g x) : f=g := by
  obtain ⟨P,hP⟩ := hf.exists_mv
  obtain ⟨Q,hQ⟩ := hg.exists_mv
  have he : P=Q := by
    refine MvPolynomial.funext_set (fun _ => Set.range (fun n : ℤ => (n:ℝ)))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective) ?_
    intro x hx
    rw [hP,hQ]
    exact h x (fun i => hx i trivial)
  funext x
  rw [← hP,← hQ,he]

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_ratproj : ∃ ρ : ℝ →ₗ[ℚ] ℚ, ρ 1 = 1 :=
  Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℝ) ≠ 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_ratproj_mul (ρ : ℝ →ₗ[ℚ] ℚ) (q : ℚ) (a : ℝ) :
    ρ ((q:ℝ)*a) = q * ρ a := by
  simpa only [Rat.smul_def,smul_eq_mul] using ρ.map_smul q a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_ratproj_cast {ρ : ℝ →ₗ[ℚ] ℚ} (hρ : ρ 1 = 1) (q : ℚ) : ρ (q:ℝ) = q := by
  simpa [hρ] using e396_ratproj_mul ρ q 1

                                                                       
                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_ratRepresent (w : ι → ℕ) (d : ℕ) (ρ : ℝ →ₗ[ℚ] ℚ) (g : (ι → ℝ) → ℝ) :=
  ∀ a : ℝ, ∃ q, E396RPoly w d q ∧ ∀ x, e396_ratPoint x → q x = (ρ (a*g x) : ℝ)

                                                                   
                                                              
                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.rationalize_mul (hf : E396APoly w d f) (ρ : ℝ →ₗ[ℚ] ℚ)
    (hg : e396_ratRepresent w e ρ g) :
    e396_ratRepresent w (d+e) ρ (fun x => f x * g x) := by
  induction hf generalizing e g with
  | const b _ =>
    intro a
    simpa only [zero_add,mul_assoc] using hg (a*b)
  | var i =>
    intro a
    obtain ⟨p,hp,h⟩ := hg a
    refine ⟨fun x => x i*p x, (E396WPoly.var i).mul hp, ?_⟩
    intro x hx
    obtain ⟨r,hr⟩ := hx i
    dsimp only
    rw [h x hx,← hr,mul_left_comm a,e396_ratproj_mul,Rat.cast_mul]
  | add _ _ h₁ h₂ =>
    intro a
    obtain ⟨p,hp,hp'⟩ := h₁ hg a
    obtain ⟨q,hq,hq'⟩ := h₂ hg a
    exact ⟨_,hp.add hq,fun x hx => by
      simp only [hp' x hx,hq' x hx,add_mul,mul_add,map_add,Rat.cast_add]⟩
  | mul _ _ h₁ h₂ =>
    simpa only [Nat.add_assoc,mul_assoc] using h₁ (h₂ hg)
  | mono _ h h₁ =>
    intro a
    obtain ⟨p,hp,hp'⟩ := h₁ hg a
    exact ⟨p,hp.mono (Nat.add_le_add_right h _),hp'⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.rationalize (hf : E396APoly w d f) (ρ : ℝ →ₗ[ℚ] ℚ) :
    ∃ q, E396RPoly w d q ∧ ∀ x, e396_ratPoint x → q x = (ρ (f x) : ℝ) := by
  have h : e396_ratRepresent w 0 ρ (fun _ => 1) := by
    intro a
    exact ⟨_, E396WPoly.ratCast (ρ a), fun _ _ => by rw [mul_one]⟩
  simpa only [Nat.add_zero,mul_one,one_mul] using hf.rationalize_mul ρ h 1
end

             
section
open Finset
noncomputable section

variable {ι κ : Type} {v : κ → ℕ} {rat : Bool} {r j d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396BiPoly (rat : Bool) (w : ι → ℕ) (d : ℕ) (P : (ι → ℝ) → (ι → ℝ) → ℝ) :=
  E396WPoly rat (Sum.elim w w) d (fun z => P (z ∘ Sum.inl) (z ∘ Sum.inr))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396BiPoly.comp {w : ι → ℕ} {P : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hP : E396BiPoly rat w d P) {a b : (κ → ℝ) → ι → ℝ}
    (ha : E396WMap rat v w a) (hb : E396WMap rat v w b) :
    E396WPoly rat v d (fun z => P (a z) (b z)) :=
  E396WPoly.comp hP (ha.pair hb)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396BiPoly.continuous {w : ι → ℕ} {P : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hP : E396BiPoly rat w d P) : Continuous (Function.uncurry P) := by
  exact (E396WPoly.continuous hP).comp
    (continuous_pi (f := fun z : (ι → ℝ) × (ι → ℝ) => Sum.elim z.1 z.2) (by
      rintro (i|i)
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_apply _).comp continuous_snd))

                                                                            
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.Deck (G : E396Nil ι) (j : ℕ) where
  bound : ∀ i, G.w i ≤ j
  shift : (ι → ℝ) → (ι → ℝ) → UnitAddCircle
  law : ∀ x {y z}, e396_intPoint y → e396_intPoint z →
    shift x y + shift (G.mul x y) z = shift x (G.mul y z)
  lift : ∀ i c, e396_intPoint c → (∀ a, G.w a < G.w i → c a = 0) →
    ∃ f, E396APoly G.w (j-G.w i) f ∧ ∀ x, (f x:UnitAddCircle) = shift x c

variable {G : E396Nil ι} (D : G.Deck j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Deck.shift_zero (x : ι → ℝ) : D.shift x 0 = 0 := by
  have he := D.law x e396_intPoint_zero e396_intPoint_zero
  rw [G.mul_zero,G.mul_zero] at he
  exact add_left_cancel (he.trans (add_zero _).symm)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Deck.power (i : ι) (c : ι → ℝ) (hc : e396_intPoint c)
    (hl : ∀ a, G.w a < G.w i → c a = 0) :
    ∃ H, E396BiPoly false G.w j H ∧
      ∀ x y, e396_intPoint y → (H x y:UnitAddCircle) = D.shift x (G.epow c (y i)) := by
  obtain ⟨f,hf,he⟩ := D.lift i c hc hl
  let R := G.rtrans c
  let d := j - G.w i
  let H := fun (x y : ι → ℝ) => e396_newton R f d 1 x (y i)
  refine ⟨H,?_,?_⟩
  · have hb := D.bound i
    unfold E396BiPoly
    have H₀ := G.newton_poly (rat:=false) (by simp) hl hf
      (E396WMap.snd (w:=G.w) (v:=G.w) (rat:=false) i) .fst 1
    rw [Nat.mul_one,Nat.sub_add_cancel hb] at H₀
    exact H₀
  intro x y hy
  obtain ⟨n,hn⟩ := hy i
  dsimp only [H]
  rw [← hn]
  have hstep (z : ℤ) :
      e396_newton R f d 1 x (z+1:ℤ) = e396_newton R f d 1 x z + f (G.mul x (G.epow c z)) := by
    rw [Int.cast_add,Int.cast_one,e396_newton_antidiff,
      e396_newton_orbit (R:=R) (G.ND_bound c hf),G.epow_int,G.rtrans_shift]
  have hp (z : ℤ) : D.shift x (G.epow c (z+1:ℤ)) =
      D.shift x (G.epow c z) + (f (G.mul x (G.epow c z)):UnitAddCircle) := by
    rw [G.epow_succ,← D.law x (G.epow_lattice hc z) hc,he]
  clear hn
  induction n using Int.induction_on with
  | zero => simp [e396_newton_zero',G.epow_zero,D.shift_zero]
  | succ n ih => rw [hstep,AddCircle.coe_add,ih,hp]
  | pred n ih =>
    have h := hstep (-↑n-1)
    have h' := hp (-↑n-1)
    rw [sub_add_cancel] at h h'
    rw [h,AddCircle.coe_add,h'] at ih
    exact add_right_cancel ih


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.low_diff (G : E396Nil ι) {x y : ι → ℝ} (i : ι)
    (hx : ∀ a, G.w a < G.w i → x a = 0) (hy : ∀ a, G.w a < G.w i → y a = 0) :
    G.mul (G.inv x) y i = y i - x i := by
  have he := G.triangular (G.inv x) x i hx
  rw [G.inv_mul,Pi.zero_apply] at he
  rw [G.triangular _ _ i hy]
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Deck.partialSum (S : Finset ι)
    (hS : ∀ a ∉ S, ∀ b ∈ S, G.w a ≤ G.w b) :
    ∃ P, E396BiPoly false G.w j P ∧ ∀ x y, e396_intPoint y → (∀ a ∉ S, y a = 0) →
      (P x y:UnitAddCircle) = D.shift x y := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  ·
    by_cases h : S.Nonempty
    · obtain ⟨i,hi,hmin⟩ := S.exists_min_image G.w h
      have hnext : ∀ a ∉ S.erase i, ∀ b ∈ S.erase i, G.w a ≤ G.w b := by
        intro a ha b hb
        by_cases he : a = i
        · exact he.symm ▸ hmin b (mem_of_mem_erase hb)
        exact hS a (fun h => ha (mem_erase.mpr ⟨he,h⟩)) b (mem_of_mem_erase hb)
      obtain ⟨P,hP,hval⟩ := ih (S.erase i) (erase_ssubset hi) hnext
      let c : ι → ℝ := fun a => if a=i then 1 else 0
      have hc : e396_intPoint c := by
        intro a
        by_cases he : a = i
        · exact ⟨1,by simp [c,he]⟩
        · exact ⟨0,by simp [c,he]⟩
      have hl (a : ι) (ha : G.w a < G.w i) : c a = 0 := by
        exact ite_eq_right (by intro h; rw [h] at ha; omega)
      obtain ⟨H,hH,hh⟩ := D.power i c hc hl
      let z := fun y : ι → ℝ => G.epow c (y i)
      let b := fun y : ι → ℝ => G.mul (G.inv (z y)) y
      have hz : E396WMap false G.w G.w z := G.epow_poly (by simp) hl (.var i)
      have hb : E396WMap false G.w G.w b := G.mprod (G.minv hz) .id
      refine ⟨fun x y => H x y + P (G.mul x (z y)) (b y),?_,?_⟩
      · exact E396WPoly.add hH (hP.comp (G.mprod .fst (hz.comp .snd)) (hb.comp .snd))
      intro x y hy hyS
      have hzI : e396_intPoint (z y) := by
        obtain ⟨n,hn⟩ := hy i
        unfold z
        rw [← hn]
        exact G.epow_lattice hc n
      have he (a) (ha : G.w a ≤ G.w i) : z y a = y i * c a := by
        obtain ⟨n,hn⟩ := hy i
        unfold z
        rw [← hn]
        exact G.epow_low hl n a ha
      have hbS (a) (ha : a ∉ S.erase i) : b y a = 0 := by
        have ha' : G.w a ≤ G.w i := by
          by_cases h : a = i
          · rw [h]
          exact hS a (fun h' => ha (mem_erase.mpr ⟨h,h'⟩)) i hi
        unfold b
        rw [G.low_diff a (fun l h => by rw [he l (by omega), hl l (by omega)];simp)
          (fun l h => hyS l (fun hn => by have := hmin l hn; omega)), he a ha']
        by_cases hae : a = i
        · simp [c,hae]
        simp [c,hae,hyS a (fun hn => ha (mem_erase.mpr ⟨hae,hn⟩))]
      have hbI := G.int_mul (G.int_inv hzI) hy
      dsimp only
      rw [AddCircle.coe_add,hh x y hy,hval _ _ hbI hbS]
      change D.shift x (z y) + D.shift _ (b y) = _
      rw [D.law x hzI hbI,G.mul_inv_cancel]
    · refine ⟨fun _ _ => 0,E396WPoly.zero,?_⟩
      intro x y _ hs
      have he : y = 0 := funext fun a => hs _ (fun h' => h ⟨a,h'⟩)
      simp [he,D.shift_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Deck.polynomial [Fintype ι] :
    ∃ P, E396BiPoly false G.w j P ∧ ∀ x y, e396_intPoint y →
      (P x y:UnitAddCircle) = D.shift x y := by
  obtain ⟨P,hP,h⟩ := D.partialSum univ (by simp)
  exact ⟨P,hP,fun x y hy => h x y hy (by simp)⟩
end
end

                
section
open Finset
noncomputable section

variable {ι : Type} {j : ℕ} {w : ι → ℕ} {G : E396Nil ι}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.integral_rat {f : (ι → ℝ) → ℝ} (hf : E396APoly w j f)
    (hi : ∀ x, e396_intPoint x → (f x:UnitAddCircle) = 0) : E396RPoly w j f := by
  obtain ⟨ρ,hρ⟩ := e396_ratproj
  obtain ⟨q,hq,he⟩ := hf.rationalize ρ
  suffices q = f by rwa [← this]
  apply hq.real.int_ext hf
  intro x hx
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp (hi _ hx)
  simp only [zsmul_eq_mul,mul_one] at hn
  rw [he x hx.toRat,← hn]
  have h := e396_ratproj_cast hρ n
  simpa using congrArg (fun r : ℚ => (r:ℝ)) h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.Central (G : E396Nil ι) (j : ℕ) where
  C : (ι → ℝ) → (ι → ℝ) → ℝ
  poly : E396BiPoly true G.w j C
  integer : ∀ {x y}, e396_intPoint x → e396_intPoint y → ∃ z : ℤ, (z:ℝ) = C x y
  left : ∀ x, C 0 x = 0
  right : ∀ x, C x 0 = 0
  cocycle : ∀ x y z, C x y + C (G.mul x y) z = C y z + C x (G.mul y z)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.central_identity {C : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hC : E396BiPoly false G.w j C)
    (hl : ∀ x, C 0 x = 0)
    (hh : ∀ x y z, e396_intPoint y → e396_intPoint z →
      ((C x y + C (G.mul x y) z - C x (G.mul y z) : ℝ):UnitAddCircle) = 0) :
    ∀ x y z, C x y + C (G.mul x y) z = C y z + C x (G.mul y z) := by
  intro x y z
  have he (a b) (ha : e396_intPoint a) (hb : e396_intPoint b) :
      C x a + C (G.mul x a) b = C a b + C x (G.mul a b) := by
    let f := fun t => C t a + C (G.mul t a) b - C t (G.mul a b)
    have h₁ : E396APoly G.w j f :=
      ((hC.comp .id (.const _ (by simp))).add
        (hC.comp (G.mtranslate a (by simp)) (.const _ (by simp)))).sub
        (hC.comp .id (.const _ (by simp)))
    have hh' : f = (fun _ => f 0) :=
      (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq h₁.continuous continuous_const
        (by funext t; exact (hh t a b ha hb).trans (hh 0 a b ha hb).symm) 0 rfl
    have h := congrFun hh' x
    simp only [f,G.zero_mul,hl] at h
    linarith
  let v := Sum.elim G.w G.w
  have hx : E396WMap false v G.w (fun _ => x) := .const _ (by simp)
  have hL := (hC.comp hx .fst).add (hC.comp (G.mprod hx .fst) .snd)
  have hR := (hC.comp (E396WMap.fst (v:=G.w) (w:=G.w)) .snd).add
    (hC.comp hx (G.mprod .fst .snd))
  exact congrFun (hL.int_ext hR (fun p hp => he (p ∘ Sum.inl) (p ∘ Sum.inr)
    (fun i => hp (.inl i)) (fun i => hp (.inr i)))) (Sum.elim y z)


                                                             
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Deck.central [Fintype ι] (D : G.Deck j) :
    ∃ U : G.Central j, ∃ b, E396APoly G.w j b ∧
      ∀ x y, e396_intPoint y → (U.C x y:UnitAddCircle) =
        D.shift x y + (b x:UnitAddCircle) - (b (G.mul x y):UnitAddCircle) := by
  obtain ⟨P,hP,hval⟩ := D.polynomial
  let b := P 0
  let C := fun x y => P x y + b x - b (G.mul x y) - P 0 0
  have hb : E396APoly G.w j b := hP.comp .zero .id
  have hC : E396BiPoly false G.w j C :=
    ((E396WPoly.add hP (hb.comp .fst)).sub (hb.comp (G.mprod .fst .snd))).sub (.num _)
  have hl (x) : C 0 x = 0 := by unfold C b; rw [G.zero_mul]; ring
  have hmod (x y) (hy : e396_intPoint y) :
      (C x y:UnitAddCircle) =
        D.shift x y + (b x:UnitAddCircle) - (b (G.mul x y):UnitAddCircle) := by
    simp only [C,AddCircle.coe_sub,AddCircle.coe_add,hval x y hy,hval _ 0 e396_intPoint_zero,
      D.shift_zero,sub_zero]
  have hi {x y} (hx : e396_intPoint x) (hy : e396_intPoint y) : (C x y:UnitAddCircle) = 0 := by
    rw [hmod x y hy]
    unfold b
    rw [hval _ x hx,hval _ _ (G.int_mul hx hy),← D.law 0 hx hy,G.zero_mul,add_comm,sub_self]
  have hrat : E396BiPoly true G.w j C :=
    E396WPoly.integral_rat hC fun _ hp => hi (fun i => hp (.inl i)) (fun i => hp (.inr i))


  have hcc : ∀ x y z, C x y + C (G.mul x y) z = C y z + C x (G.mul y z) := by
    apply E396Nil.central_identity hC hl
    intro x y z hy hz
    rw [AddCircle.coe_sub,AddCircle.coe_add,hmod _ y hy,hmod _ z hz,hmod _ _ (G.int_mul hy hz),
      G.assoc,← D.law x hy hz]
    abel
  have hr (x) : C x 0 = 0 := by
    have h := hcc x 0 0
    rw [G.mul_zero,G.mul_zero,hl] at h
    linarith
  have hh {x y} (hx : e396_intPoint x) (hy : e396_intPoint y) :
      ∃ z : ℤ, (z:ℝ) = C x y := by
    simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff 1).mp (hi hx hy)
  exact ⟨⟨C,hrat,hh,hl,hr,hcc⟩,b,hb,hmod⟩
end
end

              
section
open Function Topology

section

variable {ι : Type} (G : E396Nil ι)

                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.rel (x y : ι → ℝ) : Prop := e396_intPoint (G.mul (G.inv x) y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rel_iff (x y : ι → ℝ) :
    G.rel x y ↔ ∃ z, e396_intPoint z ∧ G.mul x z = y := by
  constructor
  · exact fun h => ⟨_,h,G.mul_inv_cancel _ _⟩
  · rintro ⟨z,hz,rfl⟩
    rwa [E396Nil.rel,G.inv_mul_cancel]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rel_refl (x : ι → ℝ) : G.rel x x := by
  rw [E396Nil.rel,G.inv_mul]
  exact e396_intPoint_zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rel_symm {x y : ι → ℝ} (h : G.rel x y) : G.rel y x := by
  obtain ⟨z,hz,rfl⟩ := (G.rel_iff x y).mp h
  exact (G.rel_iff _ _).mpr ⟨G.inv z,G.int_inv hz,G.mul_inv_right x z⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rel_trans {x y z : ι → ℝ} (h : G.rel x y) (k : G.rel y z) :
    G.rel x z := by
  obtain ⟨a,ha,rfl⟩ := (G.rel_iff x y).mp h
  obtain ⟨b,hb,rfl⟩ := (G.rel_iff _ z).mp k
  exact (G.rel_iff _ _).mpr ⟨_,G.int_mul ha hb,(G.assoc _ _ _).symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.setoid : Setoid (ι → ℝ) :=
  ⟨G.rel,G.rel_refl,fun {_ _} h => G.rel_symm h,fun {_ _ _} h k => G.rel_trans h k⟩

                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.Space := Quotient G.setoid

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.proj : (ι → ℝ) → G.Space := Quotient.mk G.setoid

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.instTopology : TopologicalSpace G.Space :=
  inferInstanceAs (TopologicalSpace (Quotient G.setoid))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.instInhabited : Inhabited G.Space := ⟨G.proj 0⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.proj_eq (x y : ι → ℝ) : G.proj x = G.proj y ↔ G.rel x y :=
  Quotient.eq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.proj_eq_iff (x y : ι → ℝ) :
    G.proj x = G.proj y ↔ e396_intPoint (G.mul (G.inv x) y) := G.proj_eq x y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.proj_eq_mul (x y : ι → ℝ) :
    G.proj x = G.proj y ↔ ∃ z, e396_intPoint z ∧ G.mul x z = y :=
  (G.proj_eq x y).trans (G.rel_iff x y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.proj_mul_int (x : ι → ℝ) {z : ι → ℝ} (hz : e396_intPoint z) :
    G.proj (G.mul x z) = G.proj x :=
  ((G.proj_eq_mul _ _).mpr ⟨z,hz,rfl⟩).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.quotient_proj : IsQuotientMap G.proj := isQuotientMap_quotient_mk'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.continuous_proj : Continuous G.proj := G.quotient_proj.continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.proj_surjective : Surjective G.proj := G.quotient_proj.surjective

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.open_proj : IsOpenMap G.proj := by
  intro s hs
  rw [← G.quotient_proj.isOpen_preimage]
  have he : G.proj ⁻¹' (G.proj '' s) =
      ⋃ z : {z : ι → ℝ // e396_intPoint z}, (fun x => G.mul x z.val) ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage,Set.mem_image,Set.mem_iUnion]
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨z,hz,hxy⟩ := (G.proj_eq_mul _ _).mp he.symm
      exact ⟨⟨z,hz⟩,hxy.symm ▸ hy⟩
    · rintro ⟨z,hz⟩
      exact ⟨_,hz,G.proj_mul_int x z.property⟩
  rw [he]
  exact isOpen_iUnion fun z => hs.preimage
    (G.continuous_mul.comp (continuous_id.prodMk continuous_const))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.openQuotient_proj : IsOpenQuotientMap G.proj :=
  IsOpenQuotientMap.of_isOpenMap_isQuotientMap G.open_proj G.quotient_proj

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_intPoint_closed : IsClosed {z : ι → ℝ | e396_intPoint z} := by
  have he : {z : ι → ℝ | e396_intPoint z} =
      ⋂ i : ι, (fun z : ι → ℝ => z i) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext x
    simp [e396_intPoint,Set.mem_range]
  rw [he]
  exact isClosed_iInter fun i => Real.isClosed_range_intCast.preimage (continuous_apply i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rel_closed : IsClosed {p : (ι → ℝ) × (ι → ℝ) | G.rel p.1 p.2} :=
  e396_intPoint_closed.preimage
    (G.continuous_mul.comp ((G.continuous_inv.comp continuous_fst).prodMk continuous_snd))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.instT2 : T2Space G.Space := by
  rw [t2Space_iff_of_isOpenQuotientMap G.openQuotient_proj]
  simp only [G.proj_eq]
  exact G.rel_closed

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.instSecondCountable [Countable ι] : SecondCountableTopology G.Space :=
  G.openQuotient_proj.secondCountableTopology

end
end

                
section
open Function Topology Finset

section

variable {ι : Type} (G : E396Nil ι)

                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.reduce_weight (x : ι → ℝ) (k : ℕ) :
    ∃ z, e396_intPoint z ∧ ∀ i, G.w i < k →
      0 ≤ G.mul x z i ∧ G.mul x z i < 1 := by
  induction k with
  | zero => exact ⟨0,e396_intPoint_zero,fun i h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨z,hz,h⟩ := ih
    let y (i : ι) := if G.w i = k then -((⌊G.mul x z i⌋:ℤ):ℝ) else 0
    have hy : e396_intPoint y := by
      intro i
      unfold y
      split
      · exact ⟨-⌊G.mul x z i⌋,by simp⟩
      · exact ⟨0,by simp⟩
    refine ⟨G.mul z y,G.int_mul hz hy,fun i hi => ?_⟩
    rw [← G.assoc,G.triangular _ _ i (fun j hj => ite_eq_right (by omega))]
    change 0 ≤ G.mul x z i + y i ∧ G.mul x z i + y i < 1
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|hl
    · simp only [y,he,ite_true]
      constructor <;> linarith [Int.floor_le (G.mul x z i),Int.lt_floor_add_one (G.mul x z i)]
    · simpa only [y,ite_eq_right hl.ne, add_zero] using h i hl

variable [Finite ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.lattice_cover (x : ι → ℝ) :
    ∃ z, e396_intPoint z ∧ ∀ i, 0 ≤ G.mul x z i ∧ G.mul x z i < 1 := by
  let := Fintype.ofFinite ι
  obtain ⟨z,hz,h⟩ := G.reduce_weight x (univ.sup G.w + 1)
  exact ⟨z,hz,fun i => h i (Nat.lt_succ_of_le (le_sup (mem_univ i)))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.exists_repr (q : G.Space) :
    ∃ x : ι → ℝ, G.proj x = q ∧ ∀ i, 0 ≤ x i ∧ x i < 1 := by
  obtain ⟨x,rfl⟩ := G.proj_surjective q
  obtain ⟨z,hz,h⟩ := G.lattice_cover x
  exact ⟨G.mul x z,G.proj_mul_int x hz,h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.compact_cover :
    G.proj '' Set.Icc (0 : ι → ℝ) 1 = Set.univ := by
  ext q
  refine ⟨fun _ => Set.mem_univ _,fun _ => ?_⟩
  obtain ⟨x,hx,h⟩ := G.exists_repr q
  exact ⟨x,⟨fun i => (h i).1,fun i => (h i).2.le⟩,hx⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.instCompact : CompactSpace G.Space := by
  constructor
  rw [← G.compact_cover]
  exact isCompact_Icc.image G.continuous_proj

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.metrizable : TopologicalSpace.MetrizableSpace G.Space := by
  have := G.instCompact
  have := G.instT2
  have := G.instSecondCountable
  infer_instance

end
end

            
section
open Finset

variable {ι κ : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Seq (G : E396Nil ι) (g : ℝ → ι → ℝ) : Prop :=
  ∀ i, ∃ p : Polynomial ℝ, p.natDegree ≤ G.w i ∧ ∀ t, g t i = p.eval t

variable {G : E396Nil ι} {g : ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.continuous (hg : G.Seq g) : Continuous g := by
  refine continuous_pi fun i => ?_
  obtain ⟨p,_,hp⟩ := hg i
  simp_rw [hp]
  exact p.continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.seq_const (G : E396Nil ι) (x : ι → ℝ) : G.Seq (fun _ => x) :=
  fun i => ⟨Polynomial.C (x i),by simp,fun _ => by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.reparam (hg : G.Seq g) (a b : ℝ) : G.Seq (fun t => g (a*t+b)) := by
  intro i
  obtain ⟨p,hp,he⟩ := hg i
  let q := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hq : q.natDegree ≤ 1 := by
    refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
    · exact (Polynomial.natDegree_mul_le).trans (by simp)
    simp
  refine ⟨p.comp q,?_,?_⟩
  · rw [Polynomial.natDegree_comp]
    exact (Nat.mul_le_mul hp hq).trans (by simp)
  intro t
  simp [he,Polynomial.eval_comp,q]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.poly (hg : G.Seq g) {v : κ → ℕ} {u : (κ → ℝ) → ℝ}
    (hu : E396APoly v 1 u) :
    E396WMap false v G.w (fun x => g (u x)) := by
  intro i
  obtain ⟨p,hp,he⟩ := hg i
  simp_rw [he,Polynomial.eval_eq_sum_range]
  refine E396WPoly.sum _ (fun j x => p.coeff j * u x ^ j) ?_
  intro j hj
  refine ((E396WPoly.num (w:=v) (d:=0) (p.coeff j)).mul (hu.pow j)).mono ?_
  rw [zero_add,one_mul]
  exact (Nat.le_of_lt_succ (mem_range.mp hj)).trans hp
end

               
section
noncomputable section

variable {ι : Type} {G : E396Nil ι} {j : ℕ} (U : G.Central j) (hj : 1 ≤ j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Central.inv_eq (x : ι → ℝ) : U.C x (G.inv x) = U.C (G.inv x) x := by
  simpa only [G.mul_inv,G.inv_mul,U.left,U.right,add_zero] using U.cocycle x (G.inv x) x

                                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Central.extend : E396Nil (Option ι) where
  w i := Option.elim i j G.w
  pos := by
    rintro (_|i)
    · exact hj
    · exact G.pos i
  mul x y i := Option.elim i (x none + y none + U.C (x ∘ some) (y ∘ some))
    (G.mul (x ∘ some) (y ∘ some))
  inv x i := Option.elim i (-x none - U.C (x ∘ some) (G.inv (x ∘ some)))
    (G.inv (x ∘ some))
  assoc := by
    intro x y z
    funext i
    cases i with
    | none =>
      change x none + y none + U.C (x ∘ some) (y ∘ some) + z none +
          U.C (G.mul (x ∘ some) (y ∘ some)) (z ∘ some) =
        x none + (y none + z none + U.C (y ∘ some) (z ∘ some)) +
          U.C (x ∘ some) (G.mul (y ∘ some) (z ∘ some))
      linarith only [U.cocycle (x ∘ some) (y ∘ some) (z ∘ some)]
    | some a => exact congrFun (G.assoc (x ∘ some) (y ∘ some) (z ∘ some)) a
  zero_mul := by
    intro x
    funext i
    cases i with
    | none =>
      change 0 + x none + U.C 0 (x ∘ some) = x none
      rw [U.left,zero_add,add_zero]
    | some a => exact congrFun (G.zero_mul (x ∘ some)) a
  mul_zero := by
    intro x
    funext i
    cases i with
    | none =>
      change x none + 0 + U.C (x ∘ some) 0 = x none
      rw [U.right,add_zero,add_zero]
    | some a => exact congrFun (G.mul_zero (x ∘ some)) a
  inv_mul := by
    intro x
    funext i
    cases i with
    | none =>
      change -x none - U.C (x ∘ some) (G.inv (x ∘ some)) + x none +
        U.C (G.inv (x ∘ some)) (x ∘ some) = 0
      rw [U.inv_eq]
      ring
    | some a => exact congrFun (G.inv_mul (x ∘ some)) a
  mul_inv := by
    intro x
    funext i
    cases i with
    | none =>
      change x none + (-x none - U.C (x ∘ some) (G.inv (x ∘ some))) +
        U.C (x ∘ some) (G.inv (x ∘ some)) = 0
      ring
    | some a => exact congrFun (G.mul_inv (x ∘ some)) a
  mul_poly := by
    let v := fun i : Option ι => Option.elim i j G.w
    let w := Sum.elim v v
    have hl : E396WMap true w G.w (fun z => z ∘ Sum.inl ∘ some) :=
      fun i => .var (w:=w) (.inl (some i))
    have hr : E396WMap true w G.w (fun z => z ∘ Sum.inr ∘ some) :=
      fun i => .var (w:=w) (.inr (some i))
    rintro (_|a)
    · exact ((E396WPoly.var (rat:=true) (w:=w) (.inl none)).add (.var (w:=w) (.inr none))).add
        (U.poly.comp hl hr)
    · exact G.mprod hl hr a
  inv_poly := by
    let v := fun i : Option ι => Option.elim i j G.w
    have h : E396WMap true v G.w (fun z => z ∘ some) :=
      fun i => .var (w:=v) (some i)
    rintro (_|a)
    · exact (E396WPoly.var (rat:=true) (w:=v) none).neg.sub (U.poly.comp h (G.minv h))
    · exact G.minv h a
  int_mul := by
    intro x y hx hy
    have h₁ : e396_intPoint (x ∘ some) := fun i => hx (some i)
    have h₂ : e396_intPoint (y ∘ some) := fun i => hy (some i)
    rintro (_|a)
    · obtain ⟨m,hm⟩ := hx none
      obtain ⟨n,hn⟩ := hy none
      obtain ⟨k,hk⟩ := U.integer h₁ h₂
      exact ⟨m+n+k,by rw [Int.cast_add,Int.cast_add,hm,hn,hk]; rfl⟩
    · exact G.int_mul h₁ h₂ a
  int_inv := by
    intro x hx
    have h₁ : e396_intPoint (x ∘ some) := fun i => hx (some i)
    rintro (_|a)
    · obtain ⟨m,hm⟩ := hx none
      obtain ⟨k,hk⟩ := U.integer h₁ (G.int_inv h₁)
      exact ⟨-m-k,by rw [Int.cast_sub,Int.cast_neg,hm,hk]; rfl⟩
    · exact G.int_inv h₁ a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Central.extend_w_none : (U.extend hj).w none = j := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Central.extend_w_some (i : ι) : (U.extend hj).w (some i) = G.w i := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Central.extend_mul (x y : ι → ℝ) (t s : ℝ) :
    (U.extend hj).mul (Option.elim · t x) (Option.elim · s y) =
      (Option.elim · (t+s+U.C x y) (G.mul x y)) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Central.extend_proj_eq (x y : ι → ℝ) (t s : ℝ) :
    (U.extend hj).proj (Option.elim · t x) = (U.extend hj).proj (Option.elim · s y) ↔
      ∃ z, e396_intPoint z ∧ G.mul x z = y ∧
        ((s-t-U.C x z:ℝ):UnitAddCircle) = 0 := by
  rw [(U.extend hj).proj_eq_mul]
  constructor
  · rintro ⟨a,ha,he⟩
    refine ⟨a ∘ some,fun i => ha (some i),funext fun i => congrFun he (some i),?_⟩
    obtain ⟨m,hm⟩ := ha none
    have h : t + a none + U.C x (a ∘ some) = s := congrFun he none
    apply (AddCircle.coe_eq_zero_iff 1).mpr
    exact ⟨m,by rw [zsmul_eq_mul,mul_one,hm]; linarith⟩
  · rintro ⟨z,hz,rfl,h⟩
    obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp h
    rw [zsmul_eq_mul,mul_one] at hm
    refine ⟨(Option.elim · (m:ℝ) z),?_,?_⟩
    · rintro (_|i)
      · exact ⟨m,rfl⟩
      · exact hz i
    rw [U.extend_mul hj,show t + m + U.C x z = s by linarith]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Central.extend_seq {g : ℝ → ι → ℝ} (hg : G.Seq g)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ j) :
    (U.extend hj).Seq (fun a => (Option.elim · (p.eval a) (g a))) := by
  rintro (_|i)
  · exact ⟨p,hp,fun _ => rfl⟩
  · exact hg i
end
end

               
section
open Finset Function

variable {A : Type*} [AddCommGroup A]

                                                                            
                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_cube_delta {k : ℕ} (f : ℤ → A) (x : ℤ) (h : Fin k → ℤ) : A :=
  ∑ S : Finset (Fin k), (-1:ℤ)^(k - S.card) • f (x + ∑ j ∈ S, h j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_delta_zero (f : ℤ → A) (x : ℤ) (h : Fin 0 → ℤ) :
    e396_cube_delta f x h = f x := by
  have he : (univ : Finset (Finset (Fin 0))) = {∅} := by
    ext S
    simp only [mem_univ,mem_singleton,true_iff]
    exact Subsingleton.elim _ _
  rw [e396_cube_delta,he]
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_delta_succ {k : ℕ} (f : ℤ → A) (x : ℤ) (h : Fin (k+1) → ℤ) :
    e396_cube_delta f x h =
      e396_cube_delta (fwdDiff (h 0) f) x (fun i => h i.succ) := by
  have he : (univ : Finset (Fin (k+1))) = insert 0 (univ.image Fin.succ) := by
    ext i
    simp
  have hn : ∀ T : Finset (Fin k), (0 : Fin (k+1)) ∉ T.image Fin.succ := by simp
  have hi := Fin.succ_injective k
  unfold e396_cube_delta
  rw [← powerset_univ (α := Fin (k+1)), he, sum_powerset_insert (hn univ),
    powerset_image, sum_image (Finset.image_injective hi).injOn,
    sum_image (Finset.image_injective hi).injOn, powerset_univ, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  have hS : S.card ≤ k := by simpa using card_le_univ S
  rw [card_insert_of_notMem (hn _), card_image_of_injective S hi, Nat.add_sub_add_right,
    show k+1-S.card=k-S.card+1 by omega, pow_succ, mul_neg_one, neg_smul,
    sum_insert (hn _),sum_image hi.injOn]
  simp only [fwdDiff,add_left_comm,add_comm,smul_sub]
  abel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_delta_cons {k : ℕ} (f : ℤ → A) (x v : ℤ) (h : Fin k → ℤ) :
    e396_cube_delta f x (Fin.cons v h) = e396_cube_delta (fwdDiff v f) x h := by
  rw [e396_cube_delta_succ]
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_delta_sub {k : ℕ} (f g : ℤ → A) (x : ℤ) (h : Fin k → ℤ) :
    e396_cube_delta (f-g) x h = e396_cube_delta f x h - e396_cube_delta g x h := by
  simp only [e396_cube_delta, Pi.sub_apply, smul_sub, sum_sub_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_delta_add {k : ℕ} (f g : ℤ → A) (x : ℤ) (h : Fin k → ℤ) :
    e396_cube_delta (f+g) x h = e396_cube_delta f x h + e396_cube_delta g x h := by
  simp only [e396_cube_delta, Pi.add_apply, smul_add, sum_add_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_periodic_shift {q : ℤ} {f : ℤ → A} (hf : Periodic f q) (v : ℤ) :
    Periodic (fwdDiff v f) q := by
  intro x
  simp only [fwdDiff,add_right_comm x q v,hf (x+v),hf x]

omit [AddCommGroup A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_integer_rigid {f : ℤ → A} (hf : ∀ n : ℤ, f (n+1)=f n) (n : ℤ) :
    f n = f 0 := by
  have hp : Periodic f 1 := hf
  simpa [zsmul_eq_mul] using hp.zsmul n 0

                                                                      
                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_delta_periodic_constant {q k : ℕ} {f : ℤ → A}
    (hq : ∀ a : A, q • a = 0 → a = 0) (hf : Periodic f (q:ℤ))
    (hd : ∀ x : ℤ, ∀ h : Fin k → ℤ, e396_cube_delta f x h = 0) (n : ℤ) :
    f n = f 0 := by
  induction k generalizing f n with
  | zero =>
    have h (x : ℤ) : f x = 0 := by
      simpa only [e396_cube_delta_zero] using hd x (fun _ => 0)
    rw [h n,h 0]
  | succ k ih =>
    have hh : ∀ i, fwdDiff 1 f i = fwdDiff 1 f 0 := by
      apply ih (e396_periodic_shift hf 1)
      intro x h
      rw [← e396_cube_delta_cons]
      exact hd x _
    have hz : fwdDiff 1 f 0 = 0 := by
      apply hq
      calc
        _ = ∑ _i ∈ range q, fwdDiff 1 f 0 := by simp
        _ = ∑ i ∈ range q, (f ((i+1:ℕ):ℤ)-f (i:ℤ)) := by
          refine sum_congr rfl fun i _ => ?_
          simpa [fwdDiff] using (hh i).symm
        _ = 0 := by
          rw [sum_range_sub (fun i : ℕ => f i)]
          simpa using sub_eq_zero.mpr (hf 0)
    exact e396_integer_rigid (fun i => sub_eq_zero.mp ((hh i).trans hz)) n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cube_delta_finite_constant {q m k : ℕ} {f : ℤ → A}
    (hqm : q.Coprime m) (hm : ∀ a : A, m • a = 0) (hf : Periodic f (q:ℤ))
    (hd : ∀ x : ℤ, ∀ h : Fin k → ℤ, e396_cube_delta f x h = 0) (n : ℤ) :
    f n = f 0 := by
  apply e396_cube_delta_periodic_constant _ hf hd n
  intro a ha
  have hg : (1:ℤ) = q*q.gcdA m + m*q.gcdB m := by
    simpa [hqm.gcd_eq_one] using Nat.gcd_eq_gcd_ab q m
  rw [← one_smul ℤ a,hg,add_smul,mul_comm (q:ℤ),mul_comm (m:ℤ),mul_smul,mul_smul]
  simp [ha,hm]
end

                    
section
open Polynomial Finset Function

variable {K : Type*} [Field K] [CharZero K]

                                                                    
                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_bernoulli_delta (x : K) (n : ℕ) :
    let B := (Polynomial.bernoulli (n+1)).map (algebraMap ℚ K)
    B.eval (x+1) - B.eval x = (n+1:K)*x^n := by
  intro B
  have he := congrArg (fun p : ℚ[X] => p.eval₂ (algebraMap ℚ K) x)
    (bernoulli_comp_one_add_X (n+1))
  simp only [nsmul_eq_mul,eval₂_comp,eval₂_add,eval₂_one,eval₂_X,eval₂_mul,
    eval₂_natCast,eval₂_pow,Nat.cast_succ,Nat.add_sub_cancel] at he
  unfold B
  rw [eval_map,eval_map,add_comm x,he]
  abel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_antidiff_monomial {q : K} (hq : q ≠ 0) (n : ℕ) :
    ∃ B : K[X], B.natDegree ≤ n+1 ∧ ∀ x : K, B.eval (x+q) - B.eval x = x^n := by
  let B := (Polynomial.bernoulli (n+1)).map (algebraMap ℚ K)
  refine ⟨C (q^n / (n+1:K)) * B.comp (C q⁻¹ * X),?_,?_⟩
  · have hB : B.natDegree ≤ n+1 := by
      refine natDegree_map_le.trans (natDegree_le_iff_coeff_eq_zero.mpr ?_)
      intro i hi
      rw [coeff_bernoulli, ite_eq_right (not_le.mpr hi)]
    refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    exact (Nat.mul_le_mul hB ((natDegree_C_mul_le _ _).trans_eq natDegree_X)).trans_eq (mul_one _)
  · intro x
    simp only [eval_mul, eval_C, eval_comp, eval_X]
    rw [← mul_sub,mul_add, inv_mul_cancel₀ hq,e396_bernoulli_delta]
    have hn : (n+1:K) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    rw [mul_pow, inv_pow]
    field_simp

                                                                      
                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_poly_antidiff {q : K} (hq : q ≠ 0) (A : K[X]) :
    ∃ B : K[X], B.natDegree ≤ A.natDegree+1 ∧
      ∀ x : K, B.eval (x+q) - B.eval x = A.eval x := by
  choose B hB h using e396_antidiff_monomial hq
  refine ⟨∑ i ∈ range (A.natDegree+1), C (A.coeff i) * B i, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ ?_
    intro i hi
    exact (natDegree_C_mul_le _ _).trans ((hB i).trans (mem_range.mp hi))
  · intro x
    rw [eval_finsetSum,eval_finsetSum,← sum_sub_distrib,eval_eq_sum_range (p := A)]
    exact sum_congr rfl fun i _ => by rw [eval_mul,eval_mul,eval_C,eval_C,← mul_sub,h i x]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_poly_antidiff_int {q : ℤ} (hq : q ≠ 0) (A : K[X]) :
    ∃ B : K[X], B.natDegree ≤ A.natDegree+1 ∧
      ∀ n : ℤ, B.eval ↑(n+q) - B.eval ↑n = A.eval ↑n := by
  obtain ⟨B,hB,h⟩ := e396_poly_antidiff (by exact_mod_cast hq : (q:K) ≠ 0) A
  exact ⟨B,hB,fun n => by rw [Int.cast_add,h]⟩

omit [CharZero K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_poly_delta_degree {A : K[X]} {n : ℕ} (h : A.natDegree ≤ n+1) (r : K) :
    (taylor r A - A).natDegree ≤ n := by
  by_cases he : taylor r A - A = 0
  · simp [he]
  have hA : A ≠ 0 := by rintro rfl; simp at he
  have ht := natDegree_lt_natDegree he
    (degree_sub_lt_right (degree_taylor A r) hA (leadingCoeff_taylor r A))
  omega

                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_torus_poly (P : ℝ[X]) (n : ℤ) : UnitAddCircle := ↑(P.eval ↑n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_poly_delta (P : ℝ[X]) (v : ℤ) :
    fwdDiff v (e396_torus_poly P) = e396_torus_poly (taylor (v:ℝ) P - P) := by
  funext n
  simp only [fwdDiff,e396_torus_poly,eval_sub,taylor_eval,AddCircle.coe_sub,Int.cast_add]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_poly_vanish {n : ℕ} {P : ℝ[X]} (hp : P.natDegree ≤ n)
    (x : ℤ) (h : Fin (n+1) → ℤ) : e396_cube_delta (e396_torus_poly P) x h = 0 := by
  induction n generalizing P with
  | zero =>
    rw [e396_cube_delta_succ,e396_cube_delta_zero,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]
    simp [e396_torus_poly,fwdDiff]
  | succ n ih =>
    rw [e396_cube_delta_succ,e396_torus_poly_delta]
    exact ih (e396_poly_delta_degree hp _) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_constant_lift {f : ℤ → UnitAddCircle}
    (h : ∀ n : ℤ, f (n+1) = f n) :
    ∃ c : ℝ, ∀ n, f n = (c:UnitAddCircle) := by
  obtain ⟨c,hc⟩ := QuotientAddGroup.mk_surjective (f 0)
  exact ⟨c,fun n => (e396_integer_rigid h n).trans hc.symm⟩

                                                                     
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_torus_exact {n : ℕ} {f : ℤ → UnitAddCircle}
    (h : ∀ x, ∀ v : Fin (n+1) → ℤ, e396_cube_delta f x v = 0) :
    ∃ P : ℝ[X], P.natDegree ≤ n ∧ f = e396_torus_poly P := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c,hc⟩ := e396_torus_constant_lift (f := f) (by
      intro x
      have hh := h x (fun _ => 1)
      rw [e396_cube_delta_succ,e396_cube_delta_zero] at hh
      exact sub_eq_zero.mp hh)
    exact ⟨C c,by simp,funext fun i => by simp [hc,e396_torus_poly]⟩
  | succ n ih =>
    obtain ⟨A,hA,hf⟩ := ih (f := fwdDiff 1 f) (by
      intro x v
      rw [← e396_cube_delta_cons]
      exact h x _)
    obtain ⟨B,hB,hb⟩ := e396_poly_antidiff_int (by decide : (1:ℤ) ≠ 0) A
    obtain ⟨c,hc⟩ := e396_torus_constant_lift (f := f - e396_torus_poly B) (by
      intro i
      have hh := congrFun hf i
      rw [e396_torus_poly,← hb i, AddCircle.coe_sub] at hh
      simp only [Pi.sub_apply,e396_torus_poly]
      rw [fwdDiff,sub_eq_sub_iff_add_eq_add] at hh
      rw [sub_eq_sub_iff_add_eq_add]
      simpa only [add_comm] using hh)
    refine ⟨B + C c, (natDegree_add_le _ _).trans (max_le (by omega) (by simp)), ?_⟩
    funext i
    have hh := hc i
    rw [Pi.sub_apply,sub_eq_iff_eq_add] at hh
    simpa [e396_torus_poly, add_comm] using hh
end
