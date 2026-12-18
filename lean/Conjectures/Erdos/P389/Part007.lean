import Conjectures.Erdos.P389.Part006


                
section
open Filter Topology Finset

section

variable {w : E396Window} {A U : ℕ → Finset ℕ} {B M : ℕ → ℕ}

                                                                         
                                                                        
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.erase_one_probe (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hU : 0 < w.E (hu.array hw h)) (t : ℕ)
    (d : ℕ) [NeZero d] [Nontrivial (Fin d)] (R : (ℕ → ℕ) → Prop)
    (hR : ∀ L, R L → Tendsto (fun X => L X / M X) w.base atTop)
    (p : ℕ → ℕ) (hp : ∀ᶠ X in w.base, p X ∈ U X ∧ p X ≤ M X)
    (z : w.A) (hz : z ∈ w.tests d R) (b : w.A) (hb : b ∈ w.duals d R) :
    ∃ v : w.A, (∀ᶠ X in w.base, ∀ n : ℤ,
        (hu.shiftNu hw h 1 t - 1).val X (p X*n) = v.val X n) ∧
      Tendsto (fun X => w.avg X (fun n => v.val X n *
        (z.val X n * b.val X (p X*n)))) w.base (𝓝 0) := by
  let V := hu.eraseBand p
  have he : w.E (V.array hw h) = w.E (hu.array hw h) := hu.E_eraseBand hw h p
  refine ⟨V.nu hw h t - 1,?_,?_⟩
  · filter_upwards [hp,hu.prime] with X hX hh
    intro n
    simp only [Subalgebra.coe_sub,Pi.sub_apply,Subalgebra.coe_one,Pi.one_apply,
      hu.shiftNu_mul hw h t X (p X) n hX.1 hh,V.nu_apply,he]
    rfl
  · have hc : ∀ᶠ X in w.base, 0 < p X ∧ p X ≤ M X :=
      (hp.and hu.prime).mono fun _ hX => ⟨(hX.2 _ hX.1.1).pos,hX.1.2⟩
    have hz' := w.tests_of_ratio hR hz
    have hb' := w.duals_vary_mem hR hc b hb
    have ha := V.nu_orth hw h (he.symm ▸ hU) t d (fun K => Tendsto K w.base atTop)
      (fun _ h => h) _ ((w.tests d _).mul_mem hz' hb')
    rw [← ha]
    exact w.limit _

                                                                        
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.erase_two_probe (hu : w.PrimeBand U) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hU : 0 < w.E (hu.array hw h)) (t : ℕ)
    (d : ℕ) [NeZero d] [Nontrivial (Fin d)] (R : (ℕ → ℕ) → Prop)
    (hR : ∀ L, R L → Tendsto (fun X => L X / M X) w.base atTop)
    (p q : ℕ → ℕ) (hp : ∀ᶠ X in w.base,
      p X ∈ U X ∧ q X ∈ U X ∧ p X ≠ q X ∧ p X ≤ M X ∧ q X ≤ M X)
    (z : w.A) (hz : z ∈ w.duals d R) (b : w.A) (hb : b ∈ w.duals d R) :
    ∃ v : w.A, (∀ᶠ X in w.base, ∀ n : ℤ,
        (hu.shiftNu hw h 2 t - 1).val X ((↑(p X*q X):ℤ)*n) = v.val X n) ∧
      Tendsto (fun X => w.avg X (fun n => v.val X n *
        (z.val X (q X*n) * b.val X (p X*n)))) w.base (𝓝 0) := by
  let V := (hu.eraseBand p).eraseBand q
  have he : w.E (V.array hw h) = w.E (hu.array hw h) :=
    ((hu.eraseBand p).E_eraseBand hw h q).trans (hu.E_eraseBand hw h p)
  refine ⟨V.nu hw h t - 1,?_,?_⟩
  · filter_upwards [hp,hu.prime] with X hX hh
    intro n
    simp only [Subalgebra.coe_sub,Pi.sub_apply,Subalgebra.coe_one,Pi.one_apply,Nat.cast_mul,
      hu.shiftNu_mul_mul hw h t X (p X) (q X) n hX.1 hX.2.1 hX.2.2.1 hh,V.nu_apply,he]
    rfl
  · have hc : ∀ᶠ X in w.base, 0 < p X ∧ p X ≤ M X :=
      (hp.and hu.prime).mono fun _ hX => ⟨(hX.2 _ hX.1.1).pos,hX.1.2.2.2.1⟩
    have hc' : ∀ᶠ X in w.base, 0 < q X ∧ q X ≤ M X :=
      (hp.and hu.prime).mono fun _ hX => ⟨(hX.2 _ hX.1.2.1).pos,hX.1.2.2.2.2⟩
    have hz' := w.duals_vary_mem hR hc' z hz
    have hb' := w.duals_vary_mem hR hc b hb
    have ha := V.nu_orth hw h (he.symm ▸ hU) t d (fun K => Tendsto K w.base atTop)
      (fun _ h => h) _ ((w.tests d _).mul_mem hz' hb')
    rw [← ha]
    exact w.limit _

                                                                      
                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.pair_mass (ha : w.PrimeBand A) :
    ∃ K : ℝ, ∀ᶠ X in w.base,
      (∑ pq ∈ (A X).offDiag, ((↑(pq.1*pq.2):ℝ))⁻¹) ≤ K := by
  obtain ⟨C,hC⟩ := ha.mass
  refine ⟨C^2,?_⟩
  filter_upwards [hC] with X hX
  have he : (A X).offDiag ⊆ A X ×ˢ A X := fun pq hpq =>
    let h := mem_offDiag.mp hpq
    mem_product.mpr ⟨h.1,h.2.1⟩
  refine (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)).trans ?_
  rw [sum_product]
  simp only [Nat.cast_mul,mul_inv,← mul_sum,← sum_mul]
  rw [← sq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hX 2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tag_raw_one (A : ℕ → Finset ℕ) (X : ℕ) (z b : ℕ → ℤ → ℝ)
    (n : ℤ) :
    e396_sampleRaw A z X n * b X n =
      ∑ p ∈ A X, if (p:ℤ) ∣ n then
        z X (n / (p:ℤ)) * b X (p * (n / (p:ℤ))) else 0 := by
  rw [e396_sampleRaw,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  by_cases hd : (p:ℤ) ∣ n
  · rw [ite_eq_left hd,ite_eq_left hd,Int.mul_ediv_cancel' hd]
  · rw [ite_eq_right hd,ite_eq_right hd,zero_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tag_pair (A : ℕ → Finset ℕ) (X : ℕ) (z b : ℕ → ℤ → ℝ)
    (hprime : ∀ p ∈ A X, p.Prime) (n : ℤ) :
    e396_sampleRaw A z X n * e396_sampleRaw A b X n - e396_sampleRaw A (z*b) X n =
      ∑ pq ∈ (A X).offDiag, if (↑(pq.1*pq.2):ℤ) ∣ n then
        z X (pq.2 * (n / (↑(pq.1*pq.2):ℤ))) * b X (pq.1 * (n / (↑(pq.1*pq.2):ℤ)))
        else 0 := by
  let f (z : ℕ → ℤ → ℝ) (p : ℕ) := if (p:ℤ) ∣ n then z X (n/(p:ℤ)) else 0
  change (∑ p ∈ A X, f z p) * (∑ p ∈ A X, f b p) - (∑ p ∈ A X, f (z*b) p) = _
  rw [sum_mul_sum,← sum_product',← diag_union_offDiag,sum_union (disjoint_diag_offDiag _),
    sum_diag]
  have hf (p : ℕ) : f z p * f b p = f (z*b) p := by
    unfold f
    split <;> simp
  simp_rw [hf,add_sub_cancel_left]
  refine sum_congr rfl ?_
  rintro ⟨p,q⟩ hpq
  obtain ⟨hp,hq,hne⟩ := mem_offDiag.mp hpq
  have hc : IsCoprime (p:ℤ) (q:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hne
  have hpn : (p:ℤ) ≠ 0 := by exact_mod_cast (hprime p hp).ne_zero
  have hqn : (q:ℤ) ≠ 0 := by exact_mod_cast (hprime q hq).ne_zero
  simp only [Nat.cast_mul]
  by_cases hd : (p:ℤ)*q ∣ n
  · rw [ite_eq_left hd]
    have hp' := dvd_of_mul_right_dvd hd
    have hq' := dvd_of_mul_left_dvd hd
    simp only [f,ite_eq_left hp',ite_eq_left hq']
    obtain ⟨m,rfl⟩ := hd
    rw [Int.mul_ediv_cancel_left m (mul_ne_zero hpn hqn),mul_assoc,
      Int.mul_ediv_cancel_left _ hpn,mul_left_comm (p:ℤ), Int.mul_ediv_cancel_left _ hqn]
  · rw [ite_eq_right hd]
    unfold f
    split
    · rename_i hpn'
      rw [ite_eq_right (fun hqn' => hd (hc.mul_dvd hpn' hqn')),mul_zero]
    · rw [zero_mul]

end
end

              
section
open Filter Topology Finset

variable {w : E396Window} {P : ℕ → Finset ℕ}
    {B H M : ℕ → ℕ} {F : w.A}

                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.shrink_quartic (hH : w.superScale H) :
    ∃ K : ℕ → ℕ, w.superScale K ∧
      ∀ᶠ X in w.base, ∀ p : ℕ, p^4 ≤ H X → K X * (p*K X + 1) ≤ H X := by
  let T (X : ℕ) := Nat.sqrt (Nat.sqrt (H X))
  have hs (X n : ℕ) : n ≤ T X ↔ n^4 ≤ H X := by
    unfold T
    rw [Nat.le_sqrt, Nat.le_sqrt]
    ring_nf
  have ht (X : ℕ) := (hs X (T X)).mp le_rfl
  have hT : w.superScale T := by
    constructor
    · intro k
      filter_upwards [hH.1 (k*4)] with X hX
      rw [hs, ← pow_mul]
      exact hX
    · filter_upwards [hH.2] with X hX
      exact (ht X).trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hX)
  refine ⟨T, hT, ?_⟩
  filter_upwards [hT.tendsto.eventually (eventually_ge_atTop 2)] with X hX p hp
  have hu : 0 < T X * T X := Nat.mul_pos (by omega) (by omega)
  have hv : T X * T X + 1 ≤ T X * T X * T X :=
    (show _ ≤ T X * T X * 2 by omega).trans (Nat.mul_le_mul_left _ hX)
  calc
    _ ≤ T X * (T X * T X + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ ((hs X p).mpr hp)) _)
    _ ≤ T X * (T X * T X * T X) := Nat.mul_le_mul_left _ hv
    _ = T X ^ 4 := by ring
    _ ≤ H X := ht X

                                                                        
                                                                        
                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.super_tag_zero
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (hH : w.superScale H) (hP : ∀ᶠ X in w.base, ∀ p ∈ P X, p^4 ≤ H X)
    (d : ℕ) (x : w.A) (hx : w.bounded x)
    (ho : ∀ v ∈ w.tests d w.superScale, w.E (x*v) = 0)
    (z : w.A) (hz : z ∈ w.tests d (fun L => L=H)) :
    w.E (hp.tagSum hw h x hx * z) = 0 := by
  apply w.orth d _ _ _ _ hz
  intro κ _ y hy
  let V := ∏ j, y j
  have hv : V ∈ w.duals d (fun L => L=H) :=
    (w.duals d _).prod_mem (fun j _ => Algebra.subset_adjoin (hy j))
  obtain ⟨C,hC⟩ := hx
  obtain ⟨D,hD⟩ := w.duals_bdd d _ _ hv
  obtain ⟨A,hA⟩ := hp.mass
  let F' (p X : ℕ) (n : ℤ) := x.val X n * V.val X (p*n)
  have hf (p X : ℕ) (n : ℤ) : |F' p X n| ≤ C * D := by
    unfold F'
    rw [abs_mul]
    exact mul_le_mul (hC X _) (hD X _) (abs_nonneg _) ((abs_nonneg _).trans (hC X 0))
  have hm : ∀ᶠ X in w.base, ∀ p ∈ P X, 0 < p ∧ p ≤ M X ^ 2 := by
    filter_upwards [hM,hp.prime] with X hm hp' p hpX
    exact ⟨(hp' p hpX).pos,(hm p hpX).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)⟩
  rw [← one_mul (hp.tagSum hw h x ⟨C,hC⟩ * ∏ j, y j)]
  refine hw.slot_exchange h P id F' hf hsize hm hA 1 _ ?_ ?_
  · exact Eventually.of_forall (fun X n => e396_tag_raw_one P X x.val V.val n)
  · intro p hp'
    refine ⟨1,Eventually.of_forall (fun _ _ => rfl),?_⟩
    obtain ⟨K,hK,hl⟩ := hH.shrink_quartic
    have hu : ∀ᶠ X in w.base, K X * (p X * K X + 1) ≤ H X := by
      filter_upwards [hp',hP,hl] with X hx hP' hl'
      exact hl' _ (hP' _ hx)
    have hV := w.duals_stretch_mem hK.tendsto hu V hv
    have ht := ho _ (w.tests_mono le_rfl (fun L hL => by subst L; exact hK) hV)
    simp only [Subalgebra.coe_one,Pi.one_apply,one_mul]
    rw [← ht]
    exact w.limit _



                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_tag_Y (hp : w.PrimeBand P)
    (hw : w.harmonic B) (h : lowDigitLong id B) (u : ℕ) (F : w.A) :
    w.E (hp.tagSum hw h (w.Y u) (w.unit_bdd _ (w.Y_unit u)) * F) =
      w.E (hp.array hw h * (w.Y u * F)) := by
  apply E396Window.E_ev_eq
  have hY := hp.Y_centered_mul u 0
  rw [zero_smul,sub_zero] at hY
  filter_upwards [hY] with X hX n
  change e396_sampleRaw P (w.Y u).val X n * F.val X n =
    (e396_pcount P X n:ℝ) * ((w.Y u).val X n * F.val X n)
  rw [← mul_assoc,e396_sampleRaw,← sum_filter]
  congr 1
  refine Eq.trans (sum_congr rfl (g := fun _ : ℕ => (w.Y u).val X n) ?_) ?_
  · intro p hpx
    have hu := hX p (mem_filter.mp hpx).1 (n/p)
    rw [Int.mul_ediv_cancel' (mem_filter.mp hpx).2] at hu
    exact hu.symm
  · rw [sum_const,nsmul_eq_mul]; rfl

                                                                        
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.super_raw_eq
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (hH : w.superScale H) (hP : ∀ᶠ X in w.base, ∀ p ∈ P X, p^4 ≤ H X)
    (d u : ℕ) (hF : 0 ≤ F ∧ F ≤ 1) (hT : F ∈ w.tests d (fun L => L=H))
    (ho : ∀ v ∈ w.tests d w.superScale, w.E ((w.Y u-F)*v) = 0) :
    w.E (F * hp.sampleRaw hw h F hF) = w.E (hp.array hw h * (w.Y u * F)) := by
  have hy := w.unit_bdd _ (w.Y_unit u)
  have hf := w.unit_bdd _ hF
  have hu := hp.super_tag_zero hw h hsize hM hH hP d _ (hy.minus hf) ho F hT
  rw [hp.tagSum_sub hw h hy hf,sub_mul,map_sub,sub_eq_zero,hp.E_tag_Y] at hu
  rw [mul_comm]
  exact hu.symm

                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.array_var
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B) :
    w.E ((hp.array hw h - w.E (hp.array hw h) • (1:w.A))^2) = w.E (hp.array hw h) := by
  have he (W : w.A) (m : ℝ) :
      (W - m • (1:w.A))^2 = W^2 - (2*m) • W + (m^2) • (1:w.A) := by
    simp only [Algebra.smul_def,map_mul,map_pow,map_ofNat]
    ring
  rw [he,map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,w.E_one,
      hp.array_sq hw h,map_add,hp.E_fall,hp.E_fall]
  ring



                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.super_raw_error
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hmass : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (hH : w.superScale H) (hP : ∀ᶠ X in w.base, ∀ p ∈ P X, p^4 ≤ H X)
    (d u : ℕ) (hF : 0 ≤ F ∧ F ≤ 1) (hT : F ∈ w.tests d (fun L => L=H))
    (ho : ∀ v ∈ w.tests d w.superScale, w.E ((w.Y u-F)*v) = 0) :
    |w.E (F * hp.sampleRaw hw h F hF) - w.E (hp.array hw h) * w.E (F^2)| ≤
      Real.sqrt (w.E (hp.array hw h)) := by
  have hy := w.Y_unit u
  have hlf := mul_nonneg hy.1 hF.1
  have huf : w.Y u * F ≤ 1 :=
    (mul_le_mul hy.2 hF.2 hF.1 zero_le_one).trans (one_mul _).le
  have hev : w.E ((w.Y u * F)^2) ≤ 1 :=
    (w.E_mono (pow_le_one₀ hlf huf)).trans w.E_one.le
  have hproj := ho F (w.tests_mono le_rfl (fun L hL => by subst L; exact hH) hT)
  rw [sub_mul,map_sub,sub_eq_zero,← sq] at hproj
  have hc := w.E_cs (hp.array hw h - w.E (hp.array hw h) • (1:w.A)) (w.Y u * F)
  rw [hp.array_var,sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul,hproj] at hc
  rw [hp.super_raw_eq hw h hsize hM hH hP d u hF hT ho,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hc.trans (mul_le_of_le_one_right hmass.le hev))

                                                                      
                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.super_sample_error
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hmass : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (hH : w.superScale H) (hP : ∀ᶠ X in w.base, ∀ p ∈ P X, p^4 ≤ H X)
    (d u : ℕ) (hF : 0 ≤ F ∧ F ≤ 1) (hT : F ∈ w.tests d (fun L => L=H))
    (ho : ∀ v ∈ w.tests d w.superScale, w.E ((w.Y u-F)*v) = 0) :
    |w.E (F * hp.sample hw h F hF) - w.E (F^2)| ≤
      1 / Real.sqrt (w.E (hp.array hw h)) := by
  let m := w.E (hp.array hw h)
  let a := w.E (F * hp.sampleRaw hw h F hF)
  let b := w.E (F^2)
  have he := hp.super_raw_error hw h hmass hsize hM hH hP d u hF hT ho
  have hm : 0 < m := hmass
  rw [sample,mul_smul_comm,map_smul,smul_eq_mul]
  change |m⁻¹ * a - b| ≤ 1 / Real.sqrt m
  rw [show m⁻¹ * a - b = (a - m*b)/m by field_simp,abs_div,abs_of_pos hm]
  refine (div_le_div_of_nonneg_right he hm.le).trans ?_
  have hsq := Real.sqrt_pos.mpr hm
  change Real.sqrt m / m ≤ 1 / Real.sqrt m
  rw [div_le_div_iff₀ hm hsq,one_mul,Real.mul_self_sqrt hm.le]
end

            
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_uniformly_positive (f : ℕ → ℝ)
    (h : ∀ (u : Ultrafilter ℕ), (u : Filter ℕ) ≤ atTop →
      ∃ c : ℝ, 0 < c ∧ Tendsto f u (𝓝 c)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ f n := by
  by_contra hn
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (n : ℕ) : ∃ k ≥ n, f k < e n := by
    by_contra! h'
    exact hn ⟨e n, by unfold e; positivity, eventually_atTop.2 ⟨n,h'⟩⟩
  choose k hk hf using hex
  have htk : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨c,hc,ht⟩ := h (l.map k) (htk.mono_left hl)
  have hh : Tendsto (f ∘ k) l (𝓝 c) := by
    rw [← tendsto_map'_iff]
    exact ht
  exact hc.not_ge (le_of_tendsto_of_tendsto hh (he.mono_left hl)
    (Eventually.of_forall (fun n => (hf n).le)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_markerTotal (K u b V : ℕ) (s : Finset ℕ) :=
  ∑ i ∈ range K, ∑ v ∈ Ico u V, carryMarkerErr s i v (v / b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_markerTotal_subadd (K u b V : ℕ) (s t : Finset ℕ) (h : Disjoint s t) :
    e396_markerTotal K u b V (s ∪ t) ≤ e396_markerTotal K u b V s +
      e396_markerTotal K u b V t := by
  simp only [e396_markerTotal,carryMarkerErr,Finset.sum_union h,← Finset.sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => norm_add_le _ _


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_tile (K u b V : ℕ) (α ε : ℝ) (X Y : ℕ) : Prop :=
  X ≤ Y ∧ ∃ s : Finset ℕ, (∀ n ∈ s, X ≤ n ∧ n < Y ∧ ∀ i ∈ range K, carrySmooth u (n+i)) ∧
    α * lowDigitHarm X Y ≤ ∑ n ∈ s, carryWt n ∧
    e396_markerTotal K u b V s ≤ ε * lowDigitHarm X Y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lowDigitHarm_join {X Y Z : ℕ} (h : X ≤ Y) (k : Y ≤ Z) :
    lowDigitHarm X Z = lowDigitHarm X Y + lowDigitHarm Y Z := by
  exact (Finset.sum_Ico_consecutive _ h k).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tile.join {K u b V : ℕ} {α ε : ℝ} {X Y Z : ℕ} (h : e396_tile K u b V α ε X Y)
    (k : e396_tile K u b V α ε Y Z) : e396_tile K u b V α ε X Z := by
  obtain ⟨h,s,hs,hs1,hs2⟩ := h
  obtain ⟨k,t,ht,ht1,ht2⟩ := k
  have hd : Disjoint s t := Finset.disjoint_left.mpr fun n hn hn' =>
    (hs _ hn).2.1.not_ge (ht _ hn').1
  refine ⟨h.trans k,s ∪ t,?_,?_,?_⟩
  · intro n hn
    rcases mem_union.mp hn with a|a
    · obtain ⟨h1,h2,h3⟩ := hs _ a
      exact ⟨h1,h2.trans_le k,h3⟩
    · obtain ⟨h1,h2,h3⟩ := ht _ a
      exact ⟨h.trans h1,h2,h3⟩
  · rw [lowDigitHarm_join h k,mul_add,Finset.sum_union hd]
    exact add_le_add hs1 ht1
  · rw [lowDigitHarm_join h k,mul_add]
    exact (e396_markerTotal_subadd _ _ _ _ s t hd).trans (add_le_add hs2 ht2)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryHarm_eq (N : ℕ) : carryHarm N = lowDigitHarm 1 (N+1) := by
  unfold carryHarm lowDigitHarm
  simpa [one_div] using Finset.sum_Ico_add' (fun n : ℕ => (n:ℝ)⁻¹) 0 N 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tile.harm {X Y : ℕ} (h : 1 ≤ X) (k : X ≤ Y) (K : ℕ) :
    lowDigitHarm X Y ≤ carryHarm (Y+K) ∧
      carryHarm (Y+K) ≤ lowDigitHarm X Y + (lowDigitHarm 1 X + K + 1) := by
  have hz : Y ≤ Y+K+1 := by omega
  rw [carryHarm_eq,lowDigitHarm_join h (k.trans hz),lowDigitHarm_join k hz]
  constructor
  · linarith [lowDigitHarm_nonneg 1 X, lowDigitHarm_nonneg Y (Y+K+1)]
  · have hh : lowDigitHarm Y (Y+K+1) ≤ (K:ℝ)+1 := by
      calc
        _ ≤ ∑ _n ∈ Ico Y (Y+K+1), (1:ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
          exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n by omega))
        _ = _ := by
          rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,show Y+K+1-Y = K+1 by omega]
          simp
    linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tile.long {K u b V : ℕ} {α ε : ℝ} {X : ℕ}
    (ht : ∀ i ≥ X, ∃ j, e396_tile K u b V α ε i j ∧ 1 ≤ lowDigitHarm i j) (n : ℕ) :
    ∃ Y, e396_tile K u b V α ε X Y ∧ n ≤ lowDigitHarm X Y := by
  induction n with
  | zero =>
    obtain ⟨j,h,_⟩ := ht X le_rfl
    exact ⟨j,h, by simpa using lowDigitHarm_nonneg X j⟩
  | succ n ih =>
    obtain ⟨Y,hY,hY'⟩ := ih
    obtain ⟨Z,hZ,hZ'⟩ := ht Y hY.1
    refine ⟨Z,hY.join hZ,?_⟩
    rw [lowDigitHarm_join hY.1 hZ.1,Nat.cast_succ]
    exact add_le_add hY' hZ'


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carrySampling_of_tiles {K u b : ℕ} {α : ℝ} (ha : 0 < α)
    (ht : ∀ V ≥ u, ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop,
      ∃ Y, e396_tile K u b V α ε X Y ∧ 1 ≤ lowDigitHarm X Y) :
    carrySampling K b u (α / 2) := by
  intro V hV Q _ ε hp
  obtain ⟨X,hX⟩ := eventually_atTop.1 (ht _ hV _ hp)
  let A := X+1+K+Q^V
  have hA : 1 ≤ A := by unfold A; omega
  obtain ⟨m,hm⟩ := exists_nat_gt (lowDigitHarm 1 A + K + 1)
  obtain ⟨Y,hY,hM⟩ := e396_tile.long (X := A) (fun i hi =>
    hX i (le_trans (show X ≤ A by unfold A; omega) hi)) m
  obtain ⟨hk,s,hs,h1,h2⟩ := hY
  obtain ⟨hl,hu⟩ := e396_tile.harm hA hk K
  refine ⟨Y+K,s, by omega, ?_, ?_, h2.trans (mul_le_mul_of_nonneg_left hl hp.le)⟩
  · intro n hn
    obtain ⟨h3,h4,h5⟩ := hs _ hn
    unfold A at h3
    exact ⟨by omega,by omega,by omega,by omega,h5⟩
  · refine le_trans ?_ h1
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) ha.le


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.blockLaw (w : E396Window) (B : ℕ → ℕ) (K b u : ℕ) : Prop :=
  0 < w.E (∏ i ∈ range K, w.T (i:ℤ) (w.Y u)) ∧
  ∀ i ∈ range K, ∀ v ≥ u, ∀ a ∈ lowDigitNonzero (v / b),
    Tendsto (fun X => lowDigitAvg X (B X) (fun n =>
      ((∏ j ∈ range K, w.T (j:ℤ) (w.Y u)).val X n : ℂ) * lowDigitMarker v (n+i) a))
      w.base (𝓝 0)

                                                                            
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tile_of_law {B : ℕ → ℕ} (h : lowDigitLong id B) {K u b : ℕ}
    (hl : ∀ (w : E396Window), w.harmonic B → w.blockLaw B K b u) :
    ∃ α : ℝ, 0 < α ∧ carrySampling K b u α := by
  let s := fun X => e396_blockSet K u X (B X)
  have he (f : Ultrafilter ℕ) (hf : (f : Filter ℕ) ≤ atTop) :
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun X => (∑ n ∈ s X, carryWt n) / lowDigitHarm X (B X))
        f (𝓝 c) := by
    have hw := e396_harmonic_h B f hf h
    exact ⟨_,(hl _ hw).1, hw.mass K u⟩
  obtain ⟨α,ha,hm⟩ := e396_uniformly_positive _ he
  refine ⟨α/2, by positivity, carrySampling_of_tiles ha ?_⟩
  intro V hV ε hp
  have ht : Tendsto (fun X => e396_markerTotal K u b V (s X) / lowDigitHarm X (B X))
      atTop (𝓝 0) := by
    simp only [e396_markerTotal,carryMarkerErr,Finset.sum_div]
    apply carry_tendsto_zero
    intro i hi
    apply carry_tendsto_zero
    intro v hv
    apply carry_tendsto_zero
    intro a ha'

    refine (tendsto_iff_ultrafilter _ _ _).mpr ?_
    intro f hf
    let w := e396_harmonic B f hf
    have hw : w.harmonic B := e396_harmonic_h B f hf h
    have hv' := ((hl w hw).2 i hi v (mem_Ico.mp hv).1 a ha').norm
    rw [norm_zero] at hv'
    apply hv'.congr'
    filter_upwards [hf (h.eventually (eventually_gt_atTop 0))] with X hX
    rw [w.block_marker,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < lowDigitHarm X (B X) from hX)]
  filter_upwards [h.eventually (eventually_ge_atTop 1),hm,h.le,ht.eventually (gt_mem_nhds hp)]
    with X hX hm' hle hsmall
  have hx : 0 < lowDigitHarm X (B X) := lt_of_lt_of_le zero_lt_one hX
  refine ⟨B X,⟨hle, s X, ?_, (le_div_iff₀ hx).mp hm', ((div_lt_iff₀ hx).mp hsmall).le⟩,hX⟩
  intro n hn
  obtain ⟨h1,h2,h3⟩ := (e396_blockSet_mem _ _ _ _ _).mp hn
  exact ⟨h1,h2,fun i hi p hs => (h3 i hi p hs).trans (h1.trans (Nat.le_add_right _ _))⟩



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryInput_of_blockLaw {B : ℕ → ℕ} (h : lowDigitLong id B)
    (hl : ∀ K : ℕ, 0 < K → ∃ b : ℕ, 0 < b ∧
      ∀ u₀ : ℕ, ∃ u ≥ u₀, ∀ w : E396Window, w.harmonic B → w.blockLaw B K b u) :
    carryInput := by
  intro K hk
  obtain ⟨b,hb,hl'⟩ := hl K hk
  refine ⟨b,hb,fun u₀ => ?_⟩
  obtain ⟨u,hu,hu'⟩ := hl' u₀
  exact ⟨u,hu,e396_tile_of_law h hu'⟩
end

            
section
open Filter Finset Topology

                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_B (X : ℕ) : ℕ := X * 2 ^ Nat.sqrt (Nat.log 2 X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_H (X : ℕ) : ℕ := Nat.log 2 (Nat.log 2 X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_L (D X : ℕ) : ℕ := 2 ^ (e396_H X / D)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tendsto_log : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (2^n : ℕ)] with X hX
  exact Nat.le_log_of_pow_le (by decide) hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tendsto_H : Tendsto e396_H atTop atTop :=
  e396_tendsto_log.comp e396_tendsto_log

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tendsto_H_div {D : ℕ} (hD : 0 < D) :
    Tendsto (fun X => e396_H X / D) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [e396_tendsto_H.eventually_ge_atTop (n*D)] with X hX
  exact (Nat.le_div_iff_mul_le hD).mpr hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tendsto_L {D : ℕ} (hD : 0 < D) : Tendsto (e396_L D) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp (e396_tendsto_H_div hD)

                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pow_le_two_pow (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, c * n ^ k ≤ 2 ^ n := by
  have ht : Tendsto (fun n : ℕ => (c:ℝ) * (n:ℝ)^k / 2^n) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc, mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).const_mul (c:ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have h : (c:ℝ) * (n:ℝ)^k / 2^n < 1 := hn
  exact_mod_cast ((div_lt_one (by positivity)).mp h).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_log_pow_le (c k : ℕ) :
    ∀ᶠ X in atTop, c * (Nat.log 2 X)^k ≤ X := by
  filter_upwards [e396_tendsto_log.eventually (e396_pow_le_two_pow c k),
    eventually_gt_atTop 0] with X h hX
  exact h.trans (Nat.pow_log_le_self _ hX.ne')

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_H_pow_le (c k : ℕ) :
    ∀ᶠ X in atTop, c * (e396_H X)^k ≤ Nat.log 2 X :=
  e396_tendsto_log.eventually (e396_log_pow_le c k)

                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_L_pow_bounds {D X : ℕ} (hD : 0 < D) (hX : D ≤ e396_H X / D) :
    e396_L D X ^ D ≤ Nat.log 2 X ∧ Nat.log 2 X < e396_L D X ^ (D+1) := by
  have hpos : 0 < e396_H X := (Nat.lt_of_lt_of_le hD hX).trans_le (Nat.div_le_self _ _)
  have hlog : 0 < Nat.log 2 X := hpos.trans_le (Nat.log_le_self _ _)
  unfold e396_L
  rw [← pow_mul, ← pow_mul, Nat.mul_add, Nat.mul_one]
  constructor
  · exact Nat.pow_le_of_le_log hlog.ne' (Nat.div_mul_le_self (e396_H X) D)
  · apply Nat.lt_pow_of_log_lt (by decide)
    exact (Nat.lt_div_mul_add hD).trans_le (Nat.add_le_add_left hX _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_L_pow_le {D : ℕ} (hD : 0 < D) :
    ∀ᶠ X in atTop, e396_L D X ^ D ≤ Nat.log 2 X := by
  filter_upwards [(e396_tendsto_H_div hD).eventually_ge_atTop D] with X hX
  exact (e396_L_pow_bounds hD hX).1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_log_le_L_pow {D : ℕ} (hD : 0 < D) :
    ∀ᶠ X in atTop, Nat.log 2 X ≤ e396_L D X ^ (D+1) := by
  filter_upwards [(e396_tendsto_H_div hD).eventually_ge_atTop D] with X hX
  exact (e396_L_pow_bounds hD hX).2.le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_H_pow_le_L {D : ℕ} (hD : 0 < D) (c k : ℕ) :
    ∀ᶠ X in atTop, c * e396_H X ^ k ≤ e396_L D X := by
  filter_upwards [e396_H_pow_le (c^(D+1)) (k*(D+1)), e396_log_le_L_pow hD] with X h hu
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero D) (Nat.zero_le _)
  rw [mul_pow, ← pow_mul]
  exact h.trans hu

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_L_le_log {D : ℕ} (hD : 0 < D) :
    ∀ᶠ X in atTop, e396_L D X ≤ Nat.log 2 X := by
  filter_upwards [e396_L_pow_le hD] with X hX
  exact (le_self_pow₀ (by change 0 < e396_L D X; unfold e396_L; positivity) hD.ne').trans hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_L_pow_le_X {D : ℕ} (hD : 0 < D) (c k : ℕ) :
    ∀ᶠ X in atTop, c * e396_L D X ^ k ≤ X := by
  filter_upwards [e396_L_le_log hD, e396_log_pow_le c k] with X h hX
  exact (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)).trans hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tendsto_sqrt_log :
    Tendsto (fun X => Nat.sqrt (Nat.log 2 X)) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [e396_tendsto_log.eventually_ge_atTop (n*n)] with X hX
  exact Nat.le_sqrt.mpr hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_B_ge (X : ℕ) : X ≤ e396_B X :=
  Nat.le_mul_of_pos_right _ (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_B_factor_pow_le (c k : ℕ) :
    ∀ᶠ X in atTop, c * (2 ^ Nat.sqrt (Nat.log 2 X)) ^ k ≤ X := by
  filter_upwards [e396_tendsto_sqrt_log.eventually_ge_atTop (c+k+1),
    eventually_gt_atTop 0] with X hs hX
  let s := Nat.sqrt (Nat.log 2 X)
  change c + k + 1 ≤ s at hs
  have he : c + s*k ≤ Nat.log 2 X := by
    calc
      _ ≤ s*c + s*k := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _
      _ = s * (c+k) := (Nat.mul_add _ _ _).symm
      _ ≤ s*s := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.sqrt_le _
  rw [← pow_mul]
  refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := c)).le).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_of_le_log hX.ne' he

                                                                     
                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_B_pow_le (c k : ℕ) :
    ∀ᶠ X in atTop, c * (e396_B X)^k ≤ X^(k+1) := by
  filter_upwards [e396_B_factor_pow_le c k] with X hX
  rw [e396_B, mul_pow, mul_left_comm, pow_succ]
  exact Nat.mul_le_mul_left _ hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_B_short : lowDigitShort e396_B := by
  intro c
  simpa only [pow_one] using e396_B_pow_le c 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_harm_double {X : ℕ} (hX : 0 < X) :
    1/2 ≤ lowDigitHarm X (X*2) ∧ lowDigitHarm X (X*2) ≤ 1 := by
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have hc : Finset.card (Ico X (X*2)) = X := by rw [Nat.card_Ico]; omega
  unfold lowDigitHarm
  constructor
  · refine le_trans ?_ (card_nsmul_le_sum _ _ (((X*2:ℕ):ℝ)⁻¹) ?_)
    · rw [hc, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      exact le_rfl
    · intro n hn
      obtain ⟨hl,hu⟩ := mem_Ico.mp hn
      exact inv_anti₀ (by exact_mod_cast hX.trans_le hl) (by exact_mod_cast hu.le)
  · refine (sum_le_card_nsmul _ _ ((X:ℝ)⁻¹) ?_).trans ?_
    · intro n hn
      exact inv_anti₀ hx (by exact_mod_cast (mem_Ico.mp hn).1)
    · rw [hc, nsmul_eq_mul, mul_inv_cancel₀ hx.ne']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_harm_dyadic {X : ℕ} (hX : 0 < X) (t : ℕ) :
    (t:ℝ)/2 ≤ lowDigitHarm X (X * 2^t) ∧ lowDigitHarm X (X * 2^t) ≤ t := by
  induction t with
  | zero => simp [lowDigitHarm]
  | succ t ih =>
    have hl : X ≤ X * 2 ^ t := Nat.le_mul_of_pos_right _ (by positivity)
    have hu : X * 2 ^ t ≤ X * 2 ^ t * 2 := Nat.le_mul_of_pos_right _ (by decide)
    have hh := e396_harm_double (X := X * 2 ^ t) (by positivity)
    rw [pow_succ, ← Nat.mul_assoc, lowDigitHarm_join hl hu, Nat.cast_succ]
    constructor <;> linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_B_long : lowDigitLong id e396_B := by
  have ht : Tendsto (fun X => (Nat.sqrt (Nat.log 2 X) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp e396_tendsto_sqrt_log
  refine tendsto_atTop_mono' atTop ?_ (ht.atTop_div_const (by norm_num : (0:ℝ) < 2))
  filter_upwards [eventually_gt_atTop 0] with X hX
  exact (e396_harm_dyadic hX _).1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_H_pow_div_harm (k : ℕ) :
    Tendsto (fun X => (e396_H X : ℝ)^k / lowDigitHarm X (e396_B X)) atTop (𝓝 0) := by
  have ht : Tendsto (fun X => (e396_H X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp e396_tendsto_H
  refine squeeze_zero' (Eventually.of_forall fun X =>
    div_nonneg (by positivity) (lowDigitHarm_nonneg _ _)) ?_ (ht.const_div_atTop 2)
  filter_upwards [e396_H_pow_le 1 ((k+1)*2), e396_tendsto_H.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with X h hH hX
  rw [one_mul, pow_mul] at h
  have hpos : (0:ℝ) < e396_H X := by exact_mod_cast hH
  have hl : (e396_H X:ℝ)^(k+1) / 2 ≤ lowDigitHarm X (e396_B X) := by
    refine le_trans ?_ (e396_harm_dyadic hX _).1
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_sqrt'.mpr h) (by norm_num)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hl).trans_eq ?_
  rw [pow_succ]
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_log_pow_bound (M k : ℕ) :
    Real.log (((M^k : ℕ):ℝ) + 1) ≤ (((Nat.log 2 M:ℝ)+1) * k + 1) := by
  let e := (Nat.log 2 M + 1)*k
  have hu : M^k ≤ 2^e := by
    unfold e
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le k
  have ha : M^k + 1 ≤ 2^(e+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^e := by positivity
    omega
  calc
    _ ≤ Real.log ((2:ℝ)^(e+1)) := Real.log_le_log (by positivity) (by exact_mod_cast ha)
    _ = ((e+1:ℕ):ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ ((e+1:ℕ):ℝ) := mul_le_of_le_one_right (by positivity)
      (le_trans (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) (by norm_num))
    _ = _ := by unfold e; push_cast; rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_log_pow_div_harm (k : ℕ) :
    Tendsto (fun X => Real.log ((((Nat.log 2 X)^k : ℕ):ℝ)+1) /
      lowDigitHarm X (e396_B X)) atTop (𝓝 0) := by
  have ht := (e396_H_pow_div_harm 1).const_mul (2*(k:ℝ)+1)
  simp only [pow_one, mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · exact Eventually.of_forall fun X =>
      div_nonneg (Real.log_nonneg (le_add_of_nonneg_left (by positivity))) (lowDigitHarm_nonneg _ _)
  filter_upwards [e396_tendsto_H.eventually_ge_atTop 1] with X hX
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((e396_log_pow_bound _ _).trans ?_) (lowDigitHarm_nonneg _ _)
  have h : (1:ℝ) ≤ e396_H X := by exact_mod_cast hX
  change ((e396_H X:ℝ) + 1) * k + 1 ≤ _
  linarith only [h, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) k)]
end

                     
section
                                            
open Finset Filter Topology
noncomputable section

variable {w : E396Window} {P : ℕ → Finset ℕ}
    {B H M : ℕ → ℕ} {d : ℕ} [NeZero d] [Nontrivial (Fin d)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.array_test
    (hp : w.PrimeBand P) (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hL : 0 < w.E (hp.array hw hB))
    (hH : Tendsto H w.base atTop)
    {G : w.A} (hG : G ∈ w.tests d (fun L => L = H)) :
    w.E (hp.array hw hB * G) = w.E (hp.array hw hB) * w.E G := by
  let W := hp.array hw hB
  have hh (i : Unit) : w.PrimeBand ((fun _ : Unit => P) i) := hp
  have hm : (w.E W)⁻¹ • W ∈ hw.primePoly hB (Q := fun _ : Unit => P) hh :=
    (hw.primePoly hB hh).smul_mem (hw.primePoly_mem hB hh ()) _
  have hn : w.E ((w.E W)⁻¹ • W) = 1 := by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hL.ne']
  have hu := hw.primePoly_centered hB hh (fun i j he => (he (Subsingleton.elim i j)).elim)
    d (fun L => L = H) (by rintro _ rfl; exact hH) _ hm hn G hG
  rw [sub_mul,one_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hu
  rw [← div_eq_inv_mul,div_eq_iff hL.ne',mul_comm (w.E G)] at hu
  exact hu

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Sample_square {P : ℕ → Finset ℕ} (X : ℕ) (g : ℤ → ℝ) (n : ℤ) :
    (e396_pcount P X n : ℝ) * (g n)^2 -
        2 * (g n * e396_sampleRaw P (fun _ => g) X n) +
        e396_sampleRaw P (fun _ i => (g i)^2) X n =
    ∑ p ∈ P X, if (p:ℤ) ∣ n then (g ((p:ℤ) * (n/p)) - g (n/p))^2 else 0 := by
  have he : (e396_pcount P X n : ℝ) = ∑ p ∈ P X, if (p:ℤ) ∣ n then (1:ℝ) else 0 :=
    (sum_boole _ _).symm
  rw [he,e396_sampleRaw,e396_sampleRaw,sum_mul,mul_sum,mul_sum,← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro p _
  split
  · rename_i h
    rw [Int.mul_ediv_cancel' h]
    ring
  · ring


                                                                       
                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.stationary_square
    (hp : w.PrimeBand P) (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hL : 0 < w.E (hp.array hw hB))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (hH : Tendsto H w.base atTop)
    {G : w.A} (hG : G ∈ w.tests d (fun L => L = H)) (hb : 0 ≤ G ∧ G ≤ 1)
    (he : w.E (G * hp.sample hw hB G hb) = w.E (G^2)) :
    Tendsto (fun X => ∑ p ∈ P X, (p:ℝ)⁻¹ *
      w.avg X (fun n => (G.val X (p*n) - G.val X n)^2)) w.base (𝓝 0) := by
  let W := hp.array hw hB
  have hb' : 0 ≤ G^2 ∧ G^2 ≤ 1 := ⟨pow_nonneg hb.1 _,pow_le_one₀ hb.1 hb.2⟩
  let U := hp.sampleRaw hw hB G hb
  let V := hp.sampleRaw hw hB (G^2) hb'
  have hu : w.E (G*U) = w.E W * w.E (G^2) := by
    rw [sample,mul_smul_comm,map_smul,smul_eq_mul,← div_eq_inv_mul,div_eq_iff hL.ne',
      mul_comm (w.E (G^2))] at he
    exact he
  have hu' (X : ℕ) (n : ℤ) : |(G^2).val X n| ≤ 1 := by
    have hl : 0 ≤ (G^2).val X n := hb'.1 X n
    rw [abs_of_nonneg hl]
    exact hb'.2 X n
  have hv : w.E V = w.E W * w.E (G^2) :=
    tendsto_nhds_unique (w.limit V) (hp.sample_const hw hB (G^2) ⟨1,hu'⟩ hL hsize hM)
  have hw' : w.E (W*G^2) = w.E W * w.E (G^2) :=
    hp.array_test hw hB hL hH ((w.tests d (fun L => L = H)).pow_mem hG _)
  let D := W*G^2 - (2:ℝ) • (G*U) + V
  have hD : w.E D = 0 := by
    unfold D
    rw [map_add,map_sub,map_smul,smul_eq_mul,hw',hu,hv]
    ring
  let T (p X : ℕ) (n : ℤ) := (G.val X (p*n) - G.val X n)^2
  have hT (X p : ℕ) (n : ℤ) : |T p X n| ≤ 1 := by
    have hu : G.val X n ≤ 1 := hb.2 X _
    have hl : 0 ≤ G.val X n := hb.1 X _
    have hu' : G.val X (p*n) ≤ 1 := hb.2 X _
    have hl' : 0 ≤ G.val X (p*n) := hb.1 X _
    unfold T
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hc := hp.sample_change hw hB T zero_le_one
    (Eventually.of_forall (fun X p _ => hT X p)) hsize hM
  have hl := (w.limit D).sub hc
  rw [hD,sub_zero] at hl
  refine hl.congr (fun X => ?_)
  have heX : D.val X = fun n => ∑ p ∈ P X, if (p:ℤ) ∣ n then T p X (n / (p:ℤ)) else 0 := by
    funext n
    exact e389Sample_square (P:=P) X (G.val X) n
  rw [heX, sub_sub_cancel]


                      
end
end

                     
section
open Filter Topology Finset

variable {w : E396Window} {P : ℕ → Finset ℕ}
    {B H M : ℕ → ℕ} {F : w.A}

                                                                     
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.dilation_square_limit
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hmass : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (hH : Tendsto H w.base atTop)
    {d : ℕ} [Nontrivial (Fin d)] (hF : 0 ≤ F ∧ F ≤ 1) (hT : F ∈ w.tests d (fun L => L=H)) :
    Tendsto (fun X => ∑ p ∈ P X, (p:ℝ)⁻¹ *
      w.avg X (fun n => (F.val X (p*n) - F.val X n)^2)) w.base
        (𝓝 (2 * (w.E (hp.array hw h) * w.E (F^2) - w.E (F * hp.sampleRaw hw h F hF)))) := by
  have : NeZero d := ⟨(Nat.zero_le _ |>.trans_lt (Classical.arbitrary (Fin d)).isLt).ne'⟩
  let W := hp.array hw h
  have hs : 0 ≤ F^2 ∧ F^2 ≤ 1 := ⟨pow_nonneg hF.1 _,pow_le_one₀ hF.1 hF.2⟩
  let U := hp.sampleRaw hw h F hF
  let V := hp.sampleRaw hw h (F^2) hs
  have hv : w.E V = w.E W * w.E (F^2) :=
    tendsto_nhds_unique (w.limit V)
      (hp.sample_const hw h (F^2) (w.unit_bdd _ hs) hmass hsize hM)
  have hw' : w.E (W*F^2) = w.E W * w.E (F^2) :=
    hp.array_test hw h hmass hH ((w.tests d (fun L => L=H)).pow_mem hT _)
  let D := W*F^2 - (2:ℝ) • (F*U) + V
  have hD : w.E D = 2 * (w.E W * w.E (F^2) - w.E (F * U)) := by
    unfold D
    rw [map_add,map_sub,map_smul,smul_eq_mul,hw',hv]
    ring
  let T (p X : ℕ) (n : ℤ) := (F.val X (p*n) - F.val X n)^2
  have hT' (X p : ℕ) (n : ℤ) : |T p X n| ≤ 1 := by
    have hu : F.val X n ≤ 1 := hF.2 X _
    have hl : 0 ≤ F.val X n := hF.1 X _
    have hu' : F.val X (p*n) ≤ 1 := hF.2 X _
    have hl' : 0 ≤ F.val X (p*n) := hF.1 X _
    unfold T
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hc := hp.sample_change hw h T zero_le_one
    (Eventually.of_forall (fun X p _ => hT' X p)) hsize hM
  have hl := (w.limit D).sub hc
  rw [hD,sub_zero] at hl
  refine hl.congr (fun X => ?_)
  have heX : D.val X = fun n => ∑ p ∈ P X, if (p:ℤ) ∣ n then T p X (n / (p:ℤ)) else 0 := by
    funext n
    exact e389Sample_square (P:=P) X (F.val X) n
  rw [heX, sub_sub_cancel]

                                                                   
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.super_stationary_limit
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hmass : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (hH : w.superScale H) (hP : ∀ᶠ X in w.base, ∀ p ∈ P X, p^4 ≤ H X)
    (d : ℕ) [Nontrivial (Fin d)] (u : ℕ) (hF : 0 ≤ F ∧ F ≤ 1) (hT : F ∈ w.tests d (fun L => L=H))
    (ho : ∀ v ∈ w.tests d w.superScale, w.E ((w.Y u-F)*v) = 0) :
    ∃ c : ℝ, c ≤ 2 * Real.sqrt (w.E (hp.array hw h)) ∧
      Tendsto (fun X => ∑ p ∈ P X, (p:ℝ)⁻¹ *
        w.avg X (fun n => (F.val X (p*n) - F.val X n)^2)) w.base (𝓝 c) := by
  refine ⟨_, ?_, hp.dilation_square_limit hw h hmass hsize hM hH.tendsto hF hT⟩
  have he := hp.super_raw_error hw h hmass hsize hM hH hP d u hF hT ho
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_sub_comm _ _).le.trans he))
    (by norm_num)

                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.super_stationary
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hmass : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (hH : w.superScale H) (hP : ∀ᶠ X in w.base, ∀ p ∈ P X, p^4 ≤ H X)
    (d : ℕ) [Nontrivial (Fin d)] (u : ℕ) (hF : 0 ≤ F ∧ F ≤ 1) (hT : F ∈ w.tests d (fun L => L=H))
    (ho : ∀ v ∈ w.tests d w.superScale, w.E ((w.Y u-F)*v) = 0) :
    ∀ᶠ X in w.base, ∑ p ∈ P X, (p:ℝ)⁻¹ *
      w.avg X (fun n => (F.val X (p*n) - F.val X n)^2) ≤ 3 * Real.sqrt (w.E (hp.array hw h)) := by
  obtain ⟨c,hc,ht⟩ := hp.super_stationary_limit hw h hmass hsize hM hH hP d u hF hT ho
  exact ht.eventually (ge_mem_nhds
    (hc.trans_lt (mul_lt_mul_of_pos_right (by norm_num) (Real.sqrt_pos.mpr hmass))))
end

          
section
open Filter Topology
open scoped Polynomial

variable {w : E396Window} {Z W : Subalgebra ℝ w.A} {x y : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.eval_in (hx : x ∈ Z) (p : ℝ[X]) :
    ∃ z ∈ Z, ∀ i n, z.val i n = p.eval (x.val i n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨z,hz,ez⟩ := hp
    obtain ⟨a,ha,ea⟩ := hq
    refine ⟨z+a, Z.add_mem hz ha, fun i n => ?_⟩
    rw [Polynomial.eval_add,← ez,← ea]
    rfl
  | monomial j a =>
    refine ⟨a • (x ^ j), Z.smul_mem (Z.pow_mem hx j) a, fun i n => ?_⟩
    simp only [Polynomial.eval_monomial,Subalgebra.coe_smul,Subalgebra.coe_pow,
      Pi.smul_apply,Pi.pow_apply,smul_eq_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_approx_point {δ z a u : ℝ} (hd : 0 < δ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hz : |z - max 0 (min 1 a)| < δ) :
    0 ≤ (1+2*δ)⁻¹ * (z+δ) ∧ (1+2*δ)⁻¹ * (z+δ) ≤ 1 ∧
    (u - (1+2*δ)⁻¹ * (z+δ))^2 ≤ 2*(u-a)^2+8*δ^2 := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hz
  have hc : 0 ≤ max 0 (min 1 a) := le_max_left _ _
  have ht : max 0 (min 1 a) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have he : 0 < 1+2*δ := by positivity
  let t := (1+2*δ)⁻¹ * (z+δ)
  have et : (1+2*δ)*t = z+δ := by unfold t; rw [mul_inv_cancel_left₀ he.ne']
  have hl : 0 ≤ t := mul_nonneg (inv_nonneg.mpr he.le) (by linarith)
  have hk : t ≤ 1 := by rw [← mul_le_mul_iff_right₀ he,et]; linarith
  refine ⟨hl,hk,?_⟩
  have ht' : |t - max 0 (min 1 a)| ≤ 2*δ := by
    rw [abs_le]
    constructor <;> nlinarith
  have hmid : |u - max 0 (min 1 a)| ≤ |u-a| := by
    rcases le_total a 0 with h|h
    · rw [min_eq_right (h.trans zero_le_one), max_eq_left h, sub_zero,abs_of_nonneg hu]
      exact le_trans (by linarith : u ≤ u-a) (le_abs_self _)
    rcases le_total a 1 with h'|h'
    · rw [min_eq_right h',max_eq_right h]
    rw [min_eq_left h',max_eq_right zero_le_one, abs_of_nonpos (by linarith : u-1 ≤ 0)]
    exact le_trans (by linarith : -(u-1) ≤ -(u-a)) (neg_le_abs _)
  have hr := abs_sub_le u (max 0 (min 1 a)) t
  rw [abs_sub_comm (max 0 (min 1 a)) t] at hr
  have hr' := hr.trans (add_le_add hmid ht')
  have hs := pow_le_pow_left₀ (abs_nonneg _) hr' 2
  rw [sq_abs] at hs
  exact hs.trans (by nlinarith only [sq_nonneg (|u-a|-2*δ), sq_abs (u-a)])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.approx.unit (hx : w.approx Z x)
    (hb : ∀ a ∈ Z, w.bounded a) (hu : 0 ≤ x ∧ x ≤ 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ a, w.isEstimator Z a ∧ w.E ((x-a)^2) < 10*δ^2 := by
  obtain ⟨y,hy,hxy⟩ := hx (δ^2) (by positivity)
  obtain ⟨M,hyM⟩ := hb y hy
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-M) M
    (fun z => max 0 (min 1 z)) (by fun_prop) δ hd
  obtain ⟨z,hz,ez⟩ := E396Window.eval_in hy p
  let a := (1+2*δ)⁻¹ • (z + δ • (1:w.A))
  have ha (i : ℕ) (n : ℤ) :
      0 ≤ a.val i n ∧ a.val i n ≤ 1 ∧
      (x.val i n - a.val i n)^2 ≤ 2*(x.val i n-y.val i n)^2+8*δ^2 := by
    simp only [a,Subalgebra.coe_smul,Subalgebra.coe_add,Subalgebra.coe_one,
      Pi.smul_apply,Pi.add_apply,Pi.one_apply,smul_eq_mul,mul_one,ez]
    exact e396_approx_point hd (hu.1 i n) (hu.2 i n) (hp _ (abs_le.mp (hyM i n)))
  refine ⟨a,⟨Z.smul_mem (Z.add_mem hz (Z.smul_mem Z.one_mem δ)) _,
    fun i n => (ha i n).1,fun i n => (ha i n).2.1⟩,?_⟩
  have hE : w.E ((x-a)^2) ≤ w.E ((2:ℝ) • (x-y)^2 + (8*δ^2) • (1:w.A)) := by
    apply w.E_mono
    intro i n
    simpa only [Subalgebra.coe_smul,Subalgebra.coe_add,Subalgebra.coe_sub,Subalgebra.coe_pow,
      Subalgebra.coe_one,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Pi.one_apply,
      smul_eq_mul,mul_one] using (ha i n).2.2
  rw [map_add,map_smul,map_smul,w.E_one,smul_eq_mul,smul_eq_mul] at hE
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.piece (w : E396Window) (a : ℕ → w.A)
    (hu : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (k : ℕ → ℕ) : w.A :=
  ⟨fun i => (a (k i)).val i, w.bdd 1 (fun i n => by
    have hu₀ : 0 ≤ (a (k i)).val i n := (hu (k i)).1 i n
    exact (abs_of_nonneg hu₀).le.trans ((hu (k i)).2 i n))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.piece_unit (w : E396Window) (a : ℕ → w.A)
    (hu : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (k : ℕ → ℕ) :
    0 ≤ w.piece a hu k ∧ w.piece a hu k ≤ 1 :=
  ⟨fun i n => (hu (k i)).1 i n,fun i n => (hu (k i)).2 i n⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.piece_eq (w : E396Window) (x : w.A) (a : ℕ → w.A)
    (hu : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (k : ℕ → ℕ) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (hk : Tendsto k w.base atTop)
    (h : ∀ᶠ i in w.base, w.avg i (((x-a (k i))^2 : w.A).val i) < e (k i)) :
    w.E ((x-w.piece a hu k)^2) = 0 :=
  (le_of_tendsto_of_tendsto (w.limit _) (he.comp hk)
    (h.mono fun _ hi => hi.le)).antisymm (w.E_sq _)

                                                                          
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.approx.pair (hx : w.approx Z x) (hy : w.approx W y)
    (hb : ∀ a ∈ Z, w.bounded a) (hc : ∀ a ∈ W, w.bounded a)
    (hu : 0 ≤ x ∧ x ≤ 1) (hv : 0 ≤ y ∧ y ≤ 1)
    (D : ℕ → (ℤ → ℝ) → (ℤ → ℝ) → ℝ)
    (hD : ∀ a ∈ Z, ∀ b ∈ W, Tendsto (fun i => D i (a.val i) (b.val i)) w.base (𝓝 0)) :
    ∃ a b : w.A, (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1) ∧
      w.E ((x-a)^2) = 0 ∧ w.E ((y-b)^2) = 0 ∧
      Tendsto (fun i => D i (a.val i) (b.val i)) w.base (𝓝 0) := by
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (j : ℕ) : 0 < e j := by unfold e; positivity
  choose a ha ha' using fun j => hx.unit hb hu (hp j)
  choose b hb₁ hb' using fun j => hy.unit hc hv (hp j)
  let r (j : ℕ) := 10 * (e j)^2
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa using (he.pow 2).const_mul 10
  let R (j i : ℕ) :=
    w.avg i (((x-a j)^2 : w.A).val i) < r j ∧
    w.avg i (((y-b j)^2 : w.A).val i) < r j ∧
    dist (D i ((a j).val i) ((b j).val i)) 0 < e j
  have hR (j : ℕ) : ∀ᶠ i in w.base, R j i :=
    ((w.limit _).eventually (gt_mem_nhds (ha' j))).and
      (((w.limit _).eventually (gt_mem_nhds (hb' j))).and
        (Metric.tendsto_nhds.mp (hD _ (ha j).1 _ (hb₁ j).1) _ (hp j)))
  obtain ⟨k,hk,hkR⟩ := w.diagonal R hR
  let ha₀ (j : ℕ) := (ha j).2
  let hb₀ (j : ℕ) := (hb₁ j).2
  refine ⟨_,_,w.piece_unit a ha₀ k,w.piece_unit b hb₀ k,
    w.piece_eq x a ha₀ k r hr hk (hkR.mono fun _ h => h.1),
    w.piece_eq y b hb₀ k r hr hk (hkR.mono fun _ h => h.2.1),?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hkR,(he.comp hk).eventually (gt_mem_nhds hε)] with i hi hi'
  exact hi.2.2.trans hi'
end

         
section
open Filter Topology Finset

variable {w : E396Window} {B : ℕ → ℕ} {A U : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.unit_sq (w : E396Window) (z : w.A) (hz : 0 ≤ z ∧ z ≤ 1) :
    0 ≤ z^2 ∧ z^2 ≤ 1 :=
  ⟨w.sq_nonneg _,by rw [sq]; exact (mul_le_mul hz.2 hz.2 hz.1 zero_le_one).trans (one_mul _).le⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.PrimeBand.off (ha : w.PrimeBand A) (hw : w.harmonic B)
    (h : lowDigitLong id B) (z : w.A) (hz : 0 ≤ z ∧ z ≤ 1) : w.A :=
  (ha.sample hw h z hz)^2 - (w.E (ha.array hw h))⁻¹ • ha.sample hw h (z^2) (w.unit_sq z hz)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.off_apply (ha : w.PrimeBand A) (hw : w.harmonic B)
    (h : lowDigitLong id B) (z : w.A) (hz : 0 ≤ z ∧ z ≤ 1) (X : ℕ) (n : ℤ) :
    (ha.off hw h z hz).val X n =
      (ha.sample hw h z hz).val X n ^ 2 -
      (w.E (ha.array hw h))⁻¹ * (ha.sample hw h (z^2) (w.unit_sq z hz)).val X n := rfl


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_off_sum (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ s, f p)^2 - ∑ p ∈ s, f p ^ 2 = ∑ p ∈ s, ∑ q ∈ s.erase p, f p * f q := by
  rw [sq,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum,sq,sub_eq_iff_eq_add,(sum_erase_add _ _ hp).symm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.off_sum (ha : w.PrimeBand A) (hw : w.harmonic B)
    (h : lowDigitLong id B) (z : w.A) (hz : 0 ≤ z ∧ z ≤ 1) (X : ℕ) (n : ℤ)
    (hprime : ∀ p ∈ A X, p.Prime) :
    (ha.off hw h z hz).val X n = (w.E (ha.array hw h))⁻¹ ^ 2 *
      ∑ p ∈ A X, ∑ q ∈ (A X).erase p,
        if (p:ℤ)*q ∣ n then z.val X (n/p)*z.val X (n/q) else 0 := by
  let f (p : ℕ) := if (p:ℤ) ∣ n then z.val X (n/p) else 0
  have he : (ha.off hw h z hz).val X n = (w.E (ha.array hw h))⁻¹ ^ 2 *
      ((∑ p ∈ A X, f p)^2 - ∑ p ∈ A X, f p ^ 2) := by
    rw [ha.off_apply,ha.sample_apply,ha.sample_apply,mul_pow,←mul_assoc,mul_sub]
    simp only [f,ite_pow,zero_pow (by decide : 2 ≠ 0),Subalgebra.coe_mul,Pi.mul_apply,sq]
  rw [he,e396_off_sum]
  congr 1
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  obtain ⟨hne,hq'⟩ := mem_erase.mp hq
  have hc : IsCoprime (p:ℤ) (q:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.coprime_primes (hprime p hp) (hprime q hq')).mpr (Ne.symm hne)
  have hd : (p:ℤ)*q ∣ n ↔ (p:ℤ) ∣ n ∧ (q:ℤ) ∣ n :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
      fun h => hc.mul_dvd h.1 h.2⟩
  by_cases h₁ : (p:ℤ) ∣ n <;> by_cases h₂ : (q:ℤ) ∣ n <;> simp [f,hd,h₁,h₂]
end

                
section
open Finset Function
open scoped BigOperators Classical

section

variable {ι α β A Q : Type}

                                                                      
                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_error (B ρ ε : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => ε
  | k+1, a => Real.sqrt (e396_grid_error B ρ ε k (a+a) + (a:ℝ)^2 * ρ * B)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_error_zero (B : ℝ) (k a : ℕ) :
    e396_grid_error B 0 0 k a = 0 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [e396_grid_error, ih]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_error_continuous (B : ℝ) (k a : ℕ) :
    Continuous (fun z : ℝ × ℝ => e396_grid_error B z.1 z.2 k a) := by
  induction k generalizing a with
  | zero => exact continuous_snd
  | succ k ih =>
    simp only [e396_grid_error]
    exact ((ih (a+a)).add (continuous_const.mul continuous_fst |>.mul continuous_const)).sqrt

                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_two (σ : A → Q) : Prop :=
  ∀ a b c, σ a = σ b → σ a = σ c → a = b ∨ a = c ∨ b = c

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_two_pair {σ τ : A → Q} (hσ : Injective σ) (hτ : Injective τ) :
    e396_grid_two (Sum.elim σ τ) := by
  rintro (a|a) (b|b) (c|c) h₁ h₂ <;> simp only [Sum.elim_inl, Sum.elim_inr] at h₁ h₂ <;>
    first
    | exact Or.inl (congrArg Sum.inl (hσ h₁))
    | exact Or.inl (congrArg Sum.inr (hτ h₁))
    | exact Or.inr (Or.inl (congrArg Sum.inl (hσ h₂)))
    | exact Or.inr (Or.inl (congrArg Sum.inr (hτ h₂)))
    | exact Or.inr (Or.inr (congrArg Sum.inl (hσ (h₁.symm.trans h₂))))
    | exact Or.inr (Or.inr (congrArg Sum.inr (hτ (h₁.symm.trans h₂))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_collision {σ τ : A → Q} (hσ : Injective σ) (hτ : Injective τ)
    (h : ¬ Injective (Sum.elim σ τ)) : ∃ a b, σ a = τ b := by
  by_contra! hne
  apply h
  rintro (a | a) (b | b) he
  · exact congrArg Sum.inl (hσ he)
  · exact (hne a b he).elim
  · exact (hne b a he.symm).elim
  · exact congrArg Sum.inr (hτ he)

variable [Fintype A] [DecidableEq A] [Fintype Q]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_mass (w : Q → ℝ) (σ : A → Q) : ℝ := ∏ a, w (σ a)

omit [Fintype Q] [DecidableEq A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mass_nonneg {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (σ : A → Q) :
    0 ≤ e396_grid_mass w σ := prod_nonneg (fun _ _ => hw _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mass_sum {w : Q → ℝ} (hw : ∑ q, w q = 1) :
    ∑ σ : A → Q, e396_grid_mass w σ = 1 := by
  simpa only [e396_grid_mass, hw, prod_const_one] using
    (Fintype.prod_sum (κ := fun _ : A => Q) (fun _ q => w q)).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mass_slot {w : Q → ℝ} (hw : ∑ q, w q = 1) (a : A) (q : Q) :
    ∑ σ : A → Q, (e396_grid_mass w σ * (if σ a = q then 1 else 0)) = w q := by
  let f (i : A) (p : Q) := w p * (if i = a then (if p = q then 1 else 0) else 1)
  have he : ∀ σ : A → Q, ∏ i, f i (σ i) =
      e396_grid_mass w σ * (if σ a = q then 1 else 0) := by
    intro σ
    simp only [f, prod_mul_distrib, Fintype.prod_ite_eq', e396_grid_mass]
  have hs : ∀ i, ∑ p, f i p = if i = a then w q else 1 := by
    intro i
    by_cases h : i = a <;> simp [h, f, hw]
  rw [← Fintype.prod_ite_eq' a (fun _ => w q)]
  simpa only [he, hs] using (Fintype.prod_sum f).symm

                                                                           
                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_one_collision {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q)
    (hs : ∑ q, w q = 1) {ρ : ℝ} (hρ : ∀ q, w q ≤ ρ) (a b : A) :
    ∑ σ : A → Q, ∑ τ : A → Q, e396_grid_mass w σ * e396_grid_mass w τ *
      (if τ b = σ a then 1 else 0) ≤ ρ := by
  simp only [mul_assoc, ← Finset.mul_sum, e396_grid_mass_slot hs]
  calc
    _ ≤ ∑ σ : A → Q, e396_grid_mass w σ * ρ := by
      exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hρ _) (e396_grid_mass_nonneg hw _)
    _ = ρ := by rw [← sum_mul, e396_grid_mass_sum hs, one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_many_collision {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q)
    (hs : ∑ q, w q = 1) {ρ : ℝ} (hρ : ∀ q, w q ≤ ρ) :
    ∑ σ : A → Q, ∑ τ : A → Q, e396_grid_mass w σ * e396_grid_mass w τ *
      (∑ a, ∑ b, (if τ b = σ a then 1 else 0 : ℝ)) ≤ (Fintype.card A:ℝ)^2 * ρ := by
  simp only [Finset.mul_sum]
  calc
    _ = ∑ a : A, ∑ b : A, ∑ σ : A → Q, ∑ τ : A → Q,
        e396_grid_mass w σ * e396_grid_mass w τ * (if τ b = σ a then 1 else 0) := by
      rw [show (∑ σ : A → Q, ∑ τ : A → Q, ∑ a, ∑ b,
        e396_grid_mass w σ * e396_grid_mass w τ * (if τ b = σ a then 1 else 0)) =
        ∑ p : (A → Q) × (A → Q), ∑ t : A × A,
          e396_grid_mass w p.1 * e396_grid_mass w p.2 *
            (if p.2 t.2 = p.1 t.1 then 1 else 0) by simp only [Fintype.sum_prod_type]]
      rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type]
    _ ≤ ∑ _ : A, ∑ _ : A, ρ :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => e396_grid_one_collision hw hs hρ _ _
    _ = _ := by simp [sq, mul_assoc]

end

section

variable {ι α β A Q : Type}

                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_tag : A ⊕ A → A := Sum.elim id id

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_face [DecidableEq ι] (i : ι) (a : A ⊕ A) (v : Finset ι) : Finset ι :=
  Sum.elim (fun _ => v) (fun _ => insert i v) a

variable [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_tag_inj {S : Finset ι} {i : ι} (hi : i ∉ S)
    {a b : A ⊕ A} {u v : Finset ι} (hu : u ⊆ S) (hv : v ⊆ S)
    (ht : e396_grid_tag a = e396_grid_tag b)
    (hf : e396_grid_face i a u = e396_grid_face i b v) :
    a = b ∧ u = v := by
  have hui : i ∉ u := fun h => hi (hu h)
  have hvi : i ∉ v := fun h => hi (hv h)
  cases a <;> cases b <;> simp only [e396_grid_tag, e396_grid_face,
    Sum.elim_inl, Sum.elim_inr, id_eq] at ht hf
  · exact ⟨congrArg Sum.inl ht, hf⟩
  · exact (hui (hf ▸ mem_insert_self _ _)).elim
  · exact (hvi (hf ▸ mem_insert_self _ _)).elim
  · exact ⟨congrArg Sum.inr ht, by simpa [hui, hvi] using congrArg (fun t => t.erase i) hf⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_double (i : ι) (F : A → Q → β → (ι → α) → ℝ) :
    A ⊕ A → Q → (β × (ι → α)) → (ι → α) → ℝ :=
  fun a q bz x => Sum.elim (fun a => F a q bz.1 x)
    (fun a => F a q bz.1 (update x i (bz.2 i))) a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_double_corner (i : ι) (F : A → Q → β → (ι → α) → ℝ)
    (a : A ⊕ A) (q : Q) (b : β) (x y z : ι → α) {v : Finset ι} (hi : i ∉ v) :
    e396_grid_double i F a q (b,z) (e396_box_corner x y v) =
      F (e396_grid_tag a) q b
        (e396_box_corner x (update y i (z i)) (e396_grid_face i a v)) := by
  cases a <;> simp only [e396_grid_double, e396_grid_tag, e396_grid_face, Sum.elim_inl,
    Sum.elim_inr, id_eq]
  · congr 1
    funext j
    by_cases hj : j = i <;> simp [e396_box_corner, hj, hi]
  · congr 1
    funext j
    by_cases hj : j = i <;> simp [e396_box_corner, hj, hi]

variable [Fintype ι] [Fintype α] [Nonempty α] [Fintype β]

                                                                      
                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_eval {U : Type} [Fintype U] (F : A → Q → β → (ι → α) → ℝ)
    (a : U → A) (v : U → Finset ι) (σ : U → Q) (φ : ℝ → ℝ) : ℝ :=
  𝔼 b, 𝔼 x, 𝔼 y, φ (∏ r, F (a r) (σ r) b (e396_box_corner x y (v r)))

                                                                           
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_regular (S : Finset ι) (F : A → Q → β → (ι → α) → ℝ) (ε B : ℝ) : Prop :=
  ∀ (U : Type) [Fintype U] [Nonempty U] (a : U → A) (v : U → Finset ι)
    (_ : ∀ r, v r ⊆ S) (_ : Injective (fun r => (a r,v r))) (σ : U → Q),
    (Injective σ → |e396_grid_eval F a v σ id| ≤ ε) ∧
    (e396_grid_two σ → e396_grid_eval F a v σ abs ≤ B)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_double_eval {U : Type} [Fintype U] (i : ι)
    (F : A → Q → β → (ι → α) → ℝ) (a : U → A ⊕ A) (v : U → Finset ι)
    (hv : ∀ r, i ∉ v r) (σ : U → Q) (φ : ℝ → ℝ) :
    e396_grid_eval (e396_grid_double i F) a v σ φ =
      e396_grid_eval F (fun r => e396_grid_tag (a r))
        (fun r => e396_grid_face i (a r) (v r)) σ φ := by
  unfold e396_grid_eval
  rw [← univ_product_univ, Finset.expect_product]
  apply Finset.expect_congr rfl
  intro b _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  rw [Finset.expect_comm]
  simp only [e396_grid_double_corner i F _ _ _ _ _ _ (hv _)]
  exact e396_update_avg i (fun y =>
    φ (∏ r, F (e396_grid_tag (a r)) (σ r) b
      (e396_box_corner x y (e396_grid_face i (a r) (v r)))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_double_regular {i : ι} {S : Finset ι} (hi : i ∉ S)
    {F : A → Q → β → (ι → α) → ℝ} {ε B : ℝ}
    (h : e396_grid_regular (insert i S) F ε B) :
    e396_grid_regular S (e396_grid_double i F) ε B := by
  intro U _ _ a v hv ha σ
  have hv' : ∀ r, i ∉ v r := fun r hri => hi (hv r hri)
  have hs : ∀ r, e396_grid_face i (a r) (v r) ⊆ insert i S := by
    intro r
    cases a r with
    | inl a => exact (hv r).trans (subset_insert _ _)
    | inr a => exact insert_subset_insert i (hv r)
  have hinj : Injective (fun r => (e396_grid_tag (a r), e396_grid_face i (a r) (v r))) := by
    intro r s hrs
    obtain ⟨h₁,h₂⟩ := e396_grid_tag_inj hi (hv r) (hv s)
      (congrArg Prod.fst hrs) (congrArg Prod.snd hrs)
    exact ha (Prod.ext h₁ h₂)
  rw [e396_grid_double_eval i F a v hv', e396_grid_double_eval i F a v hv']
  exact h U _ _ hs hinj σ

end

section

variable {ι α β A Q : Type} [Fintype A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_good (w : Q → ℝ) (σ : A → Q) : ℝ :=
  if Injective σ then e396_grid_mass w σ else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_good_nonneg {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (σ : A → Q) :
    0 ≤ e396_grid_good w σ := by
  unfold e396_grid_good
  split
  · exact e396_grid_mass_nonneg hw σ
  · exact le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pair_cost {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) {B L : ℝ} (hB : 0 ≤ B)
    (σ τ : A → Q) (hL : Injective σ → Injective τ → L ≤ B) :
    |e396_grid_good w σ * e396_grid_good w τ - e396_grid_good w (Sum.elim σ τ)| * L ≤
      e396_grid_mass w σ * e396_grid_mass w τ *
        (∑ a, ∑ b, (if τ b = σ a then 1 else 0 : ℝ)) * B := by
  have hm := mul_nonneg (e396_grid_mass_nonneg hw σ) (e396_grid_mass_nonneg hw τ)
  have hc : 0 ≤ ∑ a, ∑ b, (if τ b = σ a then 1 else 0 : ℝ) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  have hnn := mul_nonneg (mul_nonneg hm hc) hB
  have hpair : Injective (Sum.elim σ τ) → Injective σ ∧ Injective τ :=
    fun h => ⟨fun _ _ he => Sum.inl.inj (h (show Sum.elim σ τ (Sum.inl _) =
      Sum.elim σ τ (Sum.inl _) from he)), fun _ _ he => Sum.inr.inj
        (h (show Sum.elim σ τ (Sum.inr _) = Sum.elim σ τ (Sum.inr _) from he))⟩
  have he : e396_grid_mass w (Sum.elim σ τ) = e396_grid_mass w σ * e396_grid_mass w τ := by
    simp [e396_grid_mass, Fintype.prod_sum_type]
  by_cases h : Injective (Sum.elim σ τ)
  · simpa only [e396_grid_good, ite_eq_left h, ite_eq_left (hpair h).1, ite_eq_left (hpair h).2,
      he, sub_self, abs_zero, zero_mul] using hnn
  simp only [e396_grid_good, ite_eq_right h, sub_zero]
  by_cases hσ : Injective σ
  · by_cases hτ : Injective τ
    · obtain ⟨a,b,hab⟩ := e396_grid_collision hσ hτ h
      have hp : (1:ℝ) ≤ ∑ a, ∑ b, (if τ b = σ a then 1 else 0 : ℝ) := by
        have hnn' : ∀ i j, (0:ℝ) ≤ (if τ j = σ i then 1 else 0) := by
          intro i j
          split <;> norm_num
        exact (show (1:ℝ) = (if τ b = σ a then 1 else 0) by simp [hab]).le.trans
          ((single_le_sum (f := fun j => if τ j = σ a then (1:ℝ) else 0)
            (fun j _ => hnn' a j) (mem_univ b)).trans
            (single_le_sum (f := fun i => ∑ j, if τ j = σ i then (1:ℝ) else 0)
              (fun i _ => sum_nonneg (fun j _ => hnn' i j)) (mem_univ a)))
      rw [ite_eq_left hσ, ite_eq_left hτ, abs_of_nonneg hm]
      exact (mul_le_mul_of_nonneg_left (hL hσ hτ) hm).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hm hp) hB)
    · simpa only [e396_grid_good, ite_eq_right hτ, mul_zero, abs_zero, zero_mul] using hnn
  · simpa only [e396_grid_good, ite_eq_right hσ, zero_mul, abs_zero] using hnn

end

section

variable {ι α β A Q : Type} [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype Q]

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_lift (w : Q → ℝ) (F : A → Q → β → (ι → α) → ℝ)
    (b : β) (x : ι → α) : ℝ :=
  ∑ σ : A → Q, e396_grid_good w σ * ∏ a, F a (σ a) b x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_double_lift (w : Q → ℝ) (i : ι) (F : A → Q → β → (ι → α) → ℝ)
    (b : β) (x z : ι → α) :
    e396_grid_lift w (e396_grid_double i F) (b,z) x =
      ∑ σ : A → Q, ∑ τ : A → Q, e396_grid_good w (Sum.elim σ τ) *
        ∏ a : A ⊕ A, e396_grid_double i F a (Sum.elim σ τ a) (b,z) x := by
  let G (p : (A → Q) × (A → Q)) := e396_grid_good w (Sum.elim p.1 p.2) *
    ∏ a : A ⊕ A, e396_grid_double i F a (Sum.elim p.1 p.2 a) (b,z) x
  rw [← show ∑ p, G p = _ from Fintype.sum_prod_type G]
  unfold e396_grid_lift
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A A Q)
  intro σ
  have he : Sum.elim (fun a => σ (.inl a)) (fun a => σ (.inr a)) = σ := by
    funext a
    cases a <;> rfl
  change _ = e396_grid_good w (Sum.elim (fun a => σ (.inl a)) (fun a => σ (.inr a))) *
    ∏ a, e396_grid_double i F a
      (Sum.elim (fun a => σ (.inl a)) (fun a => σ (.inr a)) a) (b,z) x
  rw [he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_double_diff (w : Q → ℝ) (i : ι) (F : A → Q → β → (ι → α) → ℝ)
    (b : β) (x z : ι → α) :
    e396_grid_lift w F b x * e396_grid_lift w F b (update x i (z i)) -
      e396_grid_lift w (e396_grid_double i F) (b,z) x =
    ∑ σ : A → Q, ∑ τ : A → Q,
      (e396_grid_good w σ * e396_grid_good w τ - e396_grid_good w (Sum.elim σ τ)) *
        ∏ a : A ⊕ A, e396_grid_double i F a (Sum.elim σ τ a) (b,z) x := by
  rw [e396_grid_double_lift]
  unfold e396_grid_lift
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  rw [sub_mul, Fintype.prod_sum_type]
  simp only [e396_grid_double, Sum.elim_inl, Sum.elim_inr]
  ring

variable [Fintype ι] [Fintype α] [Nonempty α] [Fintype β]

omit [DecidableEq A] [Fintype Q] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_one_eval {F : A → Q → β → (ι → α) → ℝ} (σ : A → Q)
    (φ : ℝ → ℝ) :
    e396_grid_eval F id (fun _ => ∅) σ φ =
      𝔼 b, 𝔼 x, φ (∏ a, F a (σ a) b x) := by
  have he : ∀ x y : ι → α, e396_box_corner x y ∅ = x := by
    intro x y
    funext j
    simp [e396_box_corner]
  simp only [e396_grid_eval, he, id_eq, Fintype.expect_const]
end

section

variable {ι α β A Q : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
  [Fintype β] [Fintype A] [Nonempty A] [DecidableEq A] [Fintype Q]

omit [DecidableEq A] [Fintype Q] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_regular_root {S : Finset ι}
    {F : A → Q → β → (ι → α) → ℝ} {ε B : ℝ} (h : e396_grid_regular S F ε B)
    (σ : A → Q) :
    (Injective σ → |𝔼 b, 𝔼 x, ∏ a, F a (σ a) b x| ≤ ε) ∧
    (e396_grid_two σ → (𝔼 b, 𝔼 x, |∏ a, F a (σ a) b x|) ≤ B) := by
  have hh := h A id (fun _ => ∅) (fun _ => empty_subset _)
    (fun _ _ he => congrArg Prod.fst he) σ
  simpa only [e396_grid_one_eval, id_eq] using hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_lift_mean {S : Finset ι} {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q)
    (hs : ∑ q, w q = 1) {F : A → Q → β → (ι → α) → ℝ}
    {ε B : ℝ} (hε : 0 ≤ ε) (h : e396_grid_regular S F ε B) :
    |𝔼 b, 𝔼 x, e396_grid_lift w F b x| ≤ ε := by
  simp only [e396_grid_lift, expect_sum_comm, ← Finset.mul_expect]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ σ : A → Q, e396_grid_mass w σ * ε := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, abs_of_nonneg (e396_grid_good_nonneg hw _)]
      unfold e396_grid_good
      split
      · exact mul_le_mul_of_nonneg_left ((e396_grid_regular_root h σ).1 ‹_›)
          (e396_grid_mass_nonneg hw σ)
      · rw [zero_mul]
        exact mul_nonneg (e396_grid_mass_nonneg hw σ) hε
    _ = ε := by rw [← sum_mul, e396_grid_mass_sum hs, one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_double_bound {i : ι} {S : Finset ι} (hi : i ∉ S)
    {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (hs : ∑ q, w q = 1)
    {ρ : ℝ} (hρ : ∀ q, w q ≤ ρ) {F : A → Q → β → (ι → α) → ℝ}
    {ε B : ℝ} (hB : 0 ≤ B) (h : e396_grid_regular (insert i S) F ε B) :
    (𝔼 p : β × (ι → α), 𝔼 x, |e396_grid_lift w F p.1 x *
        e396_grid_lift w F p.1 (update x i (p.2 i)) -
        e396_grid_lift w (e396_grid_double i F) p x|) ≤
      (Fintype.card A:ℝ)^2 * ρ * B := by
  let T (σ τ : A → Q) (p : β × (ι → α)) (x : ι → α) :=
    (e396_grid_good w σ * e396_grid_good w τ - e396_grid_good w (Sum.elim σ τ)) *
      ∏ a : A ⊕ A, e396_grid_double i F a (Sum.elim σ τ a) p x
  calc
    _ ≤ 𝔼 p, 𝔼 x, ∑ σ, ∑ τ, |T σ τ p x| := by
      apply Finset.expect_le_expect
      rintro ⟨b,z⟩ _
      apply Finset.expect_le_expect
      intro x _
      rw [e396_grid_double_diff]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ (∑ σ : A → Q, ∑ τ : A → Q, e396_grid_mass w σ * e396_grid_mass w τ *
        (∑ a, ∑ b, (if τ b = σ a then 1 else 0 : ℝ))) * B := by
      simp only [expect_sum_comm, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro σ _
      apply Finset.sum_le_sum
      intro τ _
      simp only [T, abs_mul, ← Finset.mul_expect]
      apply e396_grid_pair_cost hw hB
      exact fun hσ hτ =>
        (e396_grid_regular_root (e396_grid_double_regular hi h) _).2
          (e396_grid_two_pair hσ hτ)
    _ ≤ _ := mul_le_mul_of_nonneg_right (e396_grid_many_collision hw hs hρ) hB

end

section

variable {ι α β A Q : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
  [Fintype β] [Nonempty β]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_nuisance (i : ι) (G : β → ι → (ι → α) → ℝ)
    (p : β × (ι → α)) (j : ι) (x : ι → α) : ℝ :=
  G p.1 j x * G p.1 j (update x i (p.2 i))

omit [Fintype ι] [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_nuisance_bound {i : ι} {S : Finset ι}
    {G : β → ι → (ι → α) → ℝ}
    (hb : ∀ b j, j ∈ insert i S → ∀ x, |G b j x| ≤ 1) :
    ∀ p j, j ∈ S → ∀ x, |e396_grid_nuisance i G p j x| ≤ 1 := by
  intro p j hj x
  have h := hb p.1 j (mem_insert_of_mem hj)
  rw [e396_grid_nuisance, abs_mul]
  simpa only [one_mul] using mul_le_mul (h x) (h (update x i (p.2 i)))
    (abs_nonneg _) zero_le_one

omit [Fintype ι] [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_nuisance_omit {i : ι} {S : Finset ι} (hi : i ∉ S)
    {G : β → ι → (ι → α) → ℝ}
    (ho : ∀ b j, j ∈ insert i S → ∀ x t, G b j (update x j t) = G b j x) :
    ∀ p j, j ∈ S → ∀ x t, e396_grid_nuisance i G p j (update x j t) =
        e396_grid_nuisance i G p j x := by
  intro p j hj x t
  have hji : j ≠ i := fun e => hi (e ▸ hj)
  have h := ho p.1 j (mem_insert_of_mem hj)
  simp only [e396_grid_nuisance, update_comm hji t (p.2 i) x, h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_square {i : ι} {S : Finset ι} (hi : i ∉ S)
    (f : β → (ι → α) → ℝ) (G : β → ι → (ι → α) → ℝ)
    (hb : ∀ b j, j ∈ insert i S → ∀ x, |G b j x| ≤ 1)
    (ho : ∀ b j, j ∈ insert i S → ∀ x t, G b j (update x j t) = G b j x) :
    |𝔼 b, 𝔼 x, f b x * ∏ j ∈ insert i S, G b j x|^2 ≤
      𝔼 p : β × (ι → α), 𝔼 x, f p.1 x * f p.1 (update x i (p.2 i)) *
        ∏ j ∈ S, e396_grid_nuisance i G p j x := by
  rw [sq_abs, ← univ_product_univ, Finset.expect_product]
  have h : (𝔼 b, 𝔼 x, f b x * ∏ j ∈ insert i S, G b j x)^2 ≤
      𝔼 b, (𝔼 x, f b x * ∏ j ∈ insert i S, G b j x)^2 := by
    simpa only [pow_one] using e396_expect_pow_two
      (fun b => 𝔼 x, f b x * ∏ j ∈ insert i S, G b j x) 1
  refine h.trans (Finset.expect_le_expect fun b _ => ?_)
  have h₀ := e396_box_square i (fun x => f b x * ∏ j ∈ S, G b j x) (G b i)
    (ho b i (mem_insert_self _ _)) (hb b i (mem_insert_self _ _))
  simpa only [e396_grid_nuisance, prod_insert hi, Finset.prod_mul_distrib,
    mul_comm, mul_assoc, mul_left_comm] using h₀

end

section

variable {ι α β A Q : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
  [Fintype β] [Nonempty β] [Fintype A] [Nonempty A] [DecidableEq A] [Fintype Q]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_step {i : ι} {S : Finset ι} (hi : i ∉ S)
    {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (hs : ∑ q, w q = 1)
    {ρ : ℝ} (hρ : ∀ q, w q ≤ ρ) {F : A → Q → β → (ι → α) → ℝ}
    {ε B : ℝ} (hB : 0 ≤ B) (h : e396_grid_regular (insert i S) F ε B)
    {G : β → ι → (ι → α) → ℝ}
    (hb : ∀ b j, j ∈ insert i S → ∀ x, |G b j x| ≤ 1)
    (ho : ∀ b j, j ∈ insert i S → ∀ x t, G b j (update x j t) = G b j x) :
    |𝔼 b, 𝔼 x, e396_grid_lift w F b x * ∏ j ∈ insert i S, G b j x|^2 ≤
      |𝔼 p, 𝔼 x, e396_grid_lift w (e396_grid_double i F) p x *
          ∏ j ∈ S, e396_grid_nuisance i G p j x| + (Fintype.card A:ℝ)^2 * ρ * B := by
  refine (e396_grid_square hi (e396_grid_lift w F) G hb ho).trans ?_
  refine le_trans ?_ (add_le_add (le_abs_self _) (e396_grid_double_bound hi hw hs hρ hB h))
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro p _
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro x _
  have hn : |∏ j ∈ S, e396_grid_nuisance i G p j x| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun j hj => e396_grid_nuisance_bound hb p j hj x)
  rw [← sub_le_iff_le_add', ← sub_mul]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hn)

                                                                               
                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_sparse_cs {S : Finset ι}
    {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (hs : ∑ q, w q = 1)
    {ρ : ℝ} (hρ : ∀ q, w q ≤ ρ) {F : A → Q → β → (ι → α) → ℝ}
    {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B) (h : e396_grid_regular S F ε B)
    {G : β → ι → (ι → α) → ℝ}
    (hb : ∀ b j, j ∈ S → ∀ x, |G b j x| ≤ 1)
    (ho : ∀ b j, j ∈ S → ∀ x t, G b j (update x j t) = G b j x) :
    |𝔼 b, 𝔼 x, e396_grid_lift w F b x * ∏ j ∈ S, G b j x| ≤
      e396_grid_error B ρ ε S.card (Fintype.card A) := by
  induction S using Finset.induction_on generalizing A β with
  | empty => simpa [e396_grid_error] using e396_grid_lift_mean hw hs hε h
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, e396_grid_error]
    apply Real.le_sqrt_of_sq_le
    refine (e396_grid_step hi hw hs hρ hB h hb ho).trans (add_le_add_left ?_ _)
    simpa only [Fintype.card_sum] using ih (e396_grid_double_regular hi h)
      (e396_grid_nuisance_bound hb) (e396_grid_nuisance_omit hi ho)

end

section

variable {ι α β A Q : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
  [Fintype β] [Nonempty β] [Fintype Q]

omit [Nonempty α] [Nonempty β] [Fintype Q] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_regular_scale {S : Finset ι}
    {F : A → Q → β → (ι → α) → ℝ} {ε B : ℝ} (h : e396_grid_regular S F ε B)
    (c : Q → ℝ) (hc : ∀ q, |c q| ≤ 1) :
    e396_grid_regular S (fun a q b x => c q * F a q b x) ε B := by
  intro U _ _ a v hv ha σ
  have hh := h U a v hv ha σ
  have hc' : |∏ r, c (σ r)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun r _ => hc _)
  constructor
  · intro hσ
    have hh := hh.1 hσ
    simp only [e396_grid_eval, Finset.prod_mul_distrib, id_eq, ← Finset.mul_expect] at *
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc').trans hh
  · intro hσ
    have hh := hh.2 hσ
    simp only [e396_grid_eval, Finset.prod_mul_distrib, abs_mul, ← Finset.mul_expect] at *
    exact (mul_le_of_le_one_left (by positivity) hc').trans hh

omit [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_lift_single (w : Q → ℝ) (F : Q → β → (ι → α) → ℝ)
    (b : β) (x : ι → α) :
    e396_grid_lift w (fun _ : Unit => F) b x = ∑ q, w q * F q b x := by
  unfold e396_grid_lift
  apply Fintype.sum_equiv (Equiv.funUnique Unit Q)
  intro σ
  have h : Injective σ := fun _ _ _ => Subsingleton.elim _ _
  simp [e396_grid_good, h, e396_grid_mass, Equiv.funUnique]

                                                                                 
                                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_abs_cs {S : Finset ι} {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q)
    (hs : ∑ q, w q = 1) {ρ : ℝ} (hρ : ∀ q, w q ≤ ρ)
    {F : Q → β → (ι → α) → ℝ} {ε B : ℝ}
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (h : e396_grid_regular S (fun _ : Unit => F) ε B)
    {G : β → ι → (ι → α) → ℝ}
    (hb : ∀ b j, j ∈ S → ∀ x, |G b j x| ≤ 1)
    (ho : ∀ b j, j ∈ S → ∀ x t, G b j (update x j t) = G b j x) :
    ∑ q, w q * |𝔼 b, 𝔼 x, F q b x * ∏ j ∈ S, G b j x| ≤
      e396_grid_error B ρ ε S.card 1 := by
  let T (q : Q) := 𝔼 b, 𝔼 x, F q b x * ∏ j ∈ S, G b j x
  let c (q : Q) := if 0 ≤ T q then (1:ℝ) else -1
  have hc : ∀ q, |c q| ≤ 1 := by
    intro q
    unfold c
    split <;> norm_num
  have hc' : ∀ q, c q * T q = |T q| := by
    intro q
    unfold c
    split
    · exact (one_mul _).trans (abs_of_nonneg ‹_›).symm
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge ‹_›)]
  have he := e396_grid_sparse_cs hw hs hρ hε hB (e396_grid_regular_scale h c hc) hb ho
  have hl : ∀ b x,
      e396_grid_lift w (fun (_ : Unit) q b x => c q * F q b x) b x *
          (∏ j ∈ S, G b j x) =
        ∑ q, w q * (c q * (F q b x * ∏ j ∈ S, G b j x)) := by
    intro b x
    rw [e396_grid_lift_single, Finset.sum_mul]
    simp only [mul_assoc]
  simp only [hl, expect_sum_comm, ← Finset.mul_expect, Fintype.card_unit] at he
  change |∑ q, w q * (c q * T q)| ≤ _ at he
  simp only [hc'] at he
  exact (le_abs_self _).trans he

                                                                              
                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_abs_cs_family {δ : Type} {S : Finset ι} (hS : S.Nonempty)
    {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q) (hs : ∑ q, w q = 1)
    {ρ : ℝ} (hρ : ∀ q, w q ≤ ρ) {F : Q → β → (ι → α) → ℝ}
    {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B) (h : e396_grid_regular S (fun _ : Unit => F) ε B)
    (D : Finset δ) (G : β → δ → (ι → α) → ℝ)
    (hb : ∀ b j, j ∈ D → ∀ x, |G b j x| ≤ 1)
    (ho : ∀ b j, j ∈ D → ∃ i ∈ S, ∀ x t, G b j (update x i t) = G b j x) :
    ∑ q, w q * |𝔼 b, 𝔼 x, F q b x * ∏ j ∈ D, G b j x| ≤
      e396_grid_error B ρ ε S.card 1 := by
  have : Nonempty ι := hS.to_type
  choose! σ hσ ho' using ho
  let G' (b : β) (i : ι) (x : ι → α) := ∏ j ∈ D with σ b j = i, G b j x
  have h₀ : ∀ b i, i ∈ S → ∀ x, |G' b i x| ≤ 1 := by
    intro b i _ x
    dsimp only [G']
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun j hj => hb b j (mem_filter.mp hj).1 x)
  have h₁ : ∀ b i, i ∈ S → ∀ x t, G' b i (update x i t) = G' b i x := by
    intro b i _ x t
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨hj', rfl⟩ := mem_filter.mp hj
    exact ho' b j hj' x t
  have h₂ : ∀ b x, (∏ i ∈ S, G' b i x) = ∏ j ∈ D, G b j x :=
    fun b x => Finset.prod_fiberwise_of_maps_to (hσ b) (fun j => G b j x)
  simpa only [h₂] using e396_grid_abs_cs hw hs hρ hε hB h h₀ h₁

end
end

             
section
open Finset Function
open scoped BigOperators Classical

section

variable {ι U Q τ : Type}

                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_modulus [Fintype U] (d : Q → ℕ) (σ : U → Q) : ℕ :=
  ∏ q ∈ univ.image σ, d q

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_modulus_pos [Fintype U] {d : Q → ℕ} (hd : ∀ q, (d q).Prime) (σ : U → Q) :
    0 < e396_grid_modulus d σ :=
  Finset.prod_pos fun q _ => (hd q).pos

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_modulus_dvd [Fintype U] (d : Q → ℕ) (σ : U → Q) (u : U) :
    d (σ u) ∣ e396_grid_modulus d σ :=
  dvd_prod_of_mem d (mem_image_of_mem σ (mem_univ u))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_modulus_le [Fintype U] {d : Q → ℕ} {P R : ℕ} (hP : 0 < P)
    (hd : ∀ q, d q ≤ P) (σ : U → Q) (hR : Fintype.card U ≤ R) :
    e396_grid_modulus d σ ≤ P ^ R := by
  refine (Finset.prod_le_pow_card (univ.image σ) d P (fun q _ => hd q)).trans ?_
  exact Nat.pow_le_pow_right hP (card_image_le.trans (card_univ.le.trans hR))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_two_of_injective {σ : U → Q} (hσ : Injective σ) :
    e396_grid_two σ :=
  fun _ _ _ h _ => Or.inl (hσ h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_slots_le [Fintype U] {S : Finset ι}
    {v : U → Finset ι} (hv : ∀ u, v u ⊆ S) (hi : Injective v) :
    Fintype.card U ≤ 2 ^ S.card := by
  let f (u : U) : S.powerset := ⟨v u, mem_powerset.mpr (hv u)⟩
  have hh : Injective f := fun _ _ he => hi (congrArg Subtype.val he)
  simpa only [Fintype.card_coe, Finset.card_powerset] using Fintype.card_le_of_injective f hh

variable [Fintype U] [Fintype ι] [DecidableEq ι] {D : ℕ}

                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_map (τ : Type) (v : U → Finset ι) (d : Q → ℕ)
    (σ : U → Q) (hm : ∀ u, d (σ u) ∣ D) :
    ((τ → ZMod D) × (ι → τ → ZMod D) × (ι → τ → ZMod D)) →+
      ((u : U) → τ → ZMod (d (σ u))) where
  toFun z u t := ZMod.castHom (hm u) _ (z.1 t + ∑ j, e396_box_corner z.2.1 z.2.2 (v u) j t)
  map_zero' := by
    funext u t
    simp [e396_box_corner]
  map_add' x y := by
    funext u t
    have hc : ∀ j, e396_box_corner (x.2.1 + y.2.1) (x.2.2 + y.2.2) (v u) j t =
        e396_box_corner x.2.1 x.2.2 (v u) j t + e396_box_corner y.2.1 y.2.2 (v u) j t := by
      intro j
      by_cases hj : j ∈ v u <;> simp [e396_box_corner, hj]
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, hc, sum_add_distrib, map_add]
    abel

omit [Fintype ι] [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_crt_one {d : Q → ℕ} (hd : ∀ q, (d q).Prime) (hi : Injective d)
    {σ : U → Q} (hm : ∀ u, d (σ u) ∣ D) (u : U)
    (Y : (u : U) → τ → ZMod (d (σ u))) :
    ∃ b : τ → ZMod D, (∀ t, ZMod.castHom (hm u) _ (b t) = Y u t) ∧
      (∀ r, σ r ≠ σ u → ∀ t, ZMod.castHom (hm r) (ZMod (d (σ r))) (b t) = 0) := by
  let a (t : τ) (q : Q) := if q = σ u then (Y u t).val else 0
  let z (t : τ) := Nat.chineseRemainderOfFinset (a t) d (univ.image σ)
    (fun q _ => (hd q).ne_zero)
    (fun q _ r _ hne => (Nat.coprime_primes (hd q) (hd r)).mpr (hi.ne hne))
  let : NeZero (d (σ u)) := ⟨(hd _).ne_zero⟩
  refine ⟨fun t => ((z t).1 : ZMod D), ?_, ?_⟩
  · intro t
    rw [map_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((z t).2 (σ u) (mem_image_of_mem σ (mem_univ u)))]
    simp [a]
  · intro r hr t
    rw [map_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((z t).2 (σ r) (mem_image_of_mem σ (mem_univ r)))]
    simp [a, hr]

omit [DecidableEq ι] [Fintype U] [Fintype ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_isolate {σ : U → Q} (hσ : e396_grid_two σ)
    {v : U → Finset ι} (hv : Injective v) (u : U) :
    (∀ r, σ r = σ u → r = u) ∨
      ∃ j, ∀ r, σ r = σ u → ((j ∈ v r ↔ j ∈ v u) ↔ r = u) := by
  by_cases hu : ∀ r, σ r = σ u → r = u
  · exact Or.inl hu
  right
  push Not at hu
  obtain ⟨s,hs,hne⟩ := hu
  have hn : ∃ j, ¬(j ∈ v s ↔ j ∈ v u) := by
    by_contra! h
    exact hne (hv (Finset.ext h))
  obtain ⟨j,hj⟩ := hn
  refine ⟨j, fun r hr => ?_⟩
  rcases hσ r s u (hr.trans hs.symm) hr with h | h | h
  · subst r
    simp only [hj, hne]
  · subst r
    simp
  · exact (hne h).elim

end

section

variable {ι U Q τ : Type} [Fintype U] [Fintype ι] [DecidableEq ι] {D : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_map_hit {v : U → Finset ι} (hv : Injective v)
    {d : Q → ℕ} (hd : ∀ q, (d q).Prime) (hi : Injective d) {σ : U → Q}
    (hσ : e396_grid_two σ) (hm : ∀ u, d (σ u) ∣ D) (u : U)
    (Y : (u : U) → τ → ZMod (d (σ u))) :
    ∃ z, ∀ r t, e396_grid_map τ v d σ hm z r t = if r = u then Y r t else 0 := by
  obtain ⟨b,hb,hb'⟩ := e396_grid_crt_one hd hi hm u Y
  rcases e396_grid_isolate hσ hv u with hu | ⟨j,hj⟩
  · refine ⟨(b,0,0), fun r t => ?_⟩
    by_cases h : r = u
    · subst r
      simpa [e396_grid_map, e396_box_corner] using hb t
    · simpa [e396_grid_map, e396_box_corner, h] using hb' r (mt (hu r) h) t
  · let x (i : ι) := if i = j then (if j ∈ v u then 0 else b) else 0
    let y (i : ι) := if i = j then (if j ∈ v u then b else 0) else 0
    refine ⟨(0,x,y), fun r t => ?_⟩
    have hc : ∀ i, e396_box_corner x y (v r) i t =
        if i = j then (if (j ∈ v r ↔ j ∈ v u) then b t else 0) else 0 := by
      intro i
      by_cases h : i = j
      · subst i
        by_cases hr : j ∈ v r <;> by_cases hu : j ∈ v u <;>
          simp [e396_box_corner, x, y, hr, hu]
      · simp [e396_box_corner, x, y, h]
    simp only [e396_grid_map, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply, hc,
      Fintype.sum_ite_eq', zero_add]
    by_cases hr : σ r = σ u
    · simp only [hj r hr]
      by_cases h : r = u
      · subst r
        simp [hb]
      · simp [h]
    · have h : r ≠ u := fun h => hr (congrArg σ h)
      rw [ite_eq_right h]
      split
      · exact hb' r hr t
      · exact map_zero _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_map_surjective {v : U → Finset ι} (hv : Injective v)
    {d : Q → ℕ} (hd : ∀ q, (d q).Prime) (hi : Injective d) {σ : U → Q}
    (hσ : e396_grid_two σ) (hm : ∀ u, d (σ u) ∣ D) :
    Surjective (e396_grid_map τ v d σ hm) := by
  intro Y
  choose z hz using fun u => e396_grid_map_hit hv hd hi hσ hm u Y
  refine ⟨∑ u, z u, ?_⟩
  rw [map_sum]
  funext r t
  simp only [Finset.sum_apply, hz, Fintype.sum_ite_eq]

end

section

variable {ι U Q τ : Type}

                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_weight {X : Type} [Fintype X] (r x : X) : ℝ :=
  (if x = r then (Fintype.card X:ℝ) else 0) - 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_weight_mean {X : Type} [Fintype X] [Nonempty X] (r : X) :
    (𝔼 x, e396_grid_weight r x) = 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [e396_grid_weight, sum_sub_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_weight_abs {X : Type} [Fintype X] [Nonempty X] (r : X) :
    (𝔼 x, |e396_grid_weight r x|) ≤ 2 := by
  refine le_trans (b := 𝔼 x, ((if x = r then (Fintype.card X:ℝ) else 0) + 1)) ?_ ?_
  · apply Finset.expect_le_expect
    intro x _
    rw [e396_grid_weight]
    refine (abs_sub _ _).trans ?_
    have hn : (0:ℝ) ≤ (if x = r then (Fintype.card X:ℝ) else 0) := by
      split <;> positivity
    rw [abs_of_nonneg hn, abs_one]
  rw [Finset.expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card]
  have h : (Fintype.card X:ℝ) ≠ 0 := by positivity
  norm_num [h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pi_expect [Fintype U] [DecidableEq U] {X : U → Type}
    [∀ u, Fintype (X u)] (f : ∀ u, X u → ℝ) :
    (𝔼 z : ∀ u, X u, ∏ u, f u (z u)) = ∏ u, 𝔼 x, f u x := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, Fintype.card_pi,
    Nat.cast_prod, Fintype.prod_sum]

variable [Fintype U] [Fintype ι] [DecidableEq ι] {D : ℕ} [NeZero D]
  [Fintype τ] [DecidableEq τ] {d : Q → ℕ} [∀ q, NeZero (d q)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_exact {v : U → Finset ι} (hv : Injective v)
    (hd : ∀ q, (d q).Prime) (hi : Injective d) {σ : U → Q}
    (hσ : e396_grid_two σ) (hm : ∀ u, d (σ u) ∣ D)
    (f : ∀ u, (τ → ZMod (d (σ u))) → ℝ) :
    (𝔼 z, ∏ u, f u (e396_grid_map τ v d σ hm z u)) = ∏ u, 𝔼 x, f u x := by
  exact (e396_expect_hom (e396_grid_map τ v d σ hm)
    (e396_grid_map_surjective hv hd hi hσ hm) (fun y => ∏ u, f u (y u))).trans
      (e396_grid_pi_expect f)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_exact_weight [Nonempty U] {v : U → Finset ι} (hv : Injective v)
    (hd : ∀ q, (d q).Prime) (hi : Injective d) {σ : U → Q}
    (hσ : e396_grid_two σ) (hm : ∀ u, d (σ u) ∣ D)
    (r : ∀ q, τ → ZMod (d q)) :
    (𝔼 z, ∏ u, e396_grid_weight (r (σ u)) (e396_grid_map τ v d σ hm z u)) = 0 := by
  rw [e396_grid_exact hv hd hi hσ hm (fun u => e396_grid_weight (r (σ u)))]
  simp [e396_grid_weight_mean]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_exact_weight_abs {v : U → Finset ι} (hv : Injective v)
    (hd : ∀ q, (d q).Prime) (hi : Injective d) {σ : U → Q}
    (hσ : e396_grid_two σ) (hm : ∀ u, d (σ u) ∣ D)
    (r : ∀ q, τ → ZMod (d q)) :
    (𝔼 z, |∏ u, e396_grid_weight (r (σ u)) (e396_grid_map τ v d σ hm z u)|) ≤
      (2:ℝ) ^ Fintype.card U := by
  simp only [Finset.abs_prod]
  rw [e396_grid_exact hv hd hi hσ hm (fun u x => |e396_grid_weight (r (σ u)) x|)]
  rw [← card_univ (α := U), ← prod_const]
  exact prod_le_prod₀ (fun _ _ => expect_nonneg (fun _ _ => abs_nonneg _))
    (fun _ _ => e396_grid_weight_abs _)

end
end

                 
section
open Finset Function
open scoped BigOperators Classical

section

variable {X Y X' Y' T : Type}

                                                                        
                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_grid_density [Fintype X] [Fintype Y] (f : X → Y) (y : Y) : ℝ :=
  (Nat.card {x // f x = y} : ℝ) * Fintype.card Y / Fintype.card X

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_density_expect [Fintype X] [Fintype Y] [Nonempty Y]
    (f : X → Y) (G : Y → ℝ) :
    (𝔼 x, G (f x)) = 𝔼 y, e396_grid_density f y * G y := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    ← Fintype.sum_fiberwise f (fun x => G (f x))]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  rw [show (∑ x : {x // f x = y}, G (f x.1) / (Fintype.card X:ℝ)) =
      ∑ _ : {x // f x = y}, G y / (Fintype.card X:ℝ) from
        Finset.sum_congr rfl (fun x _ => by rw [x.2])]
  rw [Finset.sum_const, card_univ, nsmul_eq_mul, e396_grid_density]
  rw [Nat.card_eq_fintype_card]
  have h : (Fintype.card Y:ℝ) ≠ 0 := by positivity
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_fiber_prod (f : X → Y) (g : X' → Y') (y : Y) (y' : Y') :
    {z : X × X' // Prod.map f g z = (y,y')} ≃ {x // f x = y} × {x' // g x' = y'} where
  toFun z := (⟨z.1.1, congrArg Prod.fst z.2⟩, ⟨z.1.2, congrArg Prod.snd z.2⟩)
  invFun z := ⟨(z.1.1,z.2.1), Prod.ext z.1.2 z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_density_prod [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (f : X → Y) (g : X' → Y') (y : Y) (y' : Y') :
    e396_grid_density (Prod.map f g) (y,y') = e396_grid_density f y * e396_grid_density g y' := by
  simp only [e396_grid_density, Nat.card_congr (e396_grid_fiber_prod f g y y'),
    Nat.card_prod, Fintype.card_prod, Nat.cast_mul]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_fiber_pi (f : X → Y) (v : T → Y) :
    {z : T → X // f ∘ z = v} ≃ ((t : T) → {x // f x = v t}) where
  toFun z t := ⟨z.1 t, congrFun z.2 t⟩
  invFun z := ⟨(fun t => (z t).1), funext (fun t => (z t).2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_density_pi [Fintype X] [Fintype Y] [Fintype T] [DecidableEq T]
    (f : X → Y) (v : T → Y) :
    e396_grid_density (fun z : T → X => f ∘ z) v = ∏ t, e396_grid_density f (v t) := by
  simp only [e396_grid_density, Nat.card_congr (e396_grid_fiber_pi f v),
    Nat.card_pi, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_mul_distrib]

                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_density_test [Fintype X] [Fintype Y] [Nonempty Y]
    {f : X → Y} {δ : ℝ} (hd : ∀ y, |e396_grid_density f y - 1| ≤ δ) (G : Y → ℝ) :
    |(𝔼 x, G (f x)) - 𝔼 y, G y| ≤ δ * 𝔼 y, |G y| := by
  rw [e396_grid_density_expect, ← Finset.expect_sub_distrib, Finset.mul_expect]
  refine (abs_expect_le _ _).trans (expect_le_expect fun y _ => ?_)
  rw [← sub_one_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hd y) (abs_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_density_mul_error {x y δ : ℝ} {a b : ℕ}
    (hx : |x - 1| ≤ (1+δ)^a - 1) (hy : |y - 1| ≤ (1+δ)^b - 1) :
    |x*y - 1| ≤ (1+δ)^(a+b) - 1 := by
  have hx' : |x| ≤ (1+δ)^a := by
    have hh := abs_add_le (x-1) (1:ℝ)
    rw [sub_add_cancel, abs_one] at hh
    linarith
  calc
    _ = |x*(y-1) + (x-1)| := by congr 1; ring
    _ ≤ |x| * |y-1| + |x-1| := by simpa only [abs_mul] using abs_add_le (x*(y-1)) (x-1)
    _ ≤ (1+δ)^a * ((1+δ)^b - 1) + ((1+δ)^a - 1) :=
      (add_le_add) (mul_le_mul hx' hy (abs_nonneg _) ((abs_nonneg _).trans hx')) hx
    _ = _ := by rw [pow_add]; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_density_pi_error [Fintype X] [Fintype Y] [Fintype T] [DecidableEq T]
    {f : X → Y} {δ : ℝ} {a : ℕ} (h : ∀ y, |e396_grid_density f y - 1| ≤ (1+δ)^a - 1)
    (v : T → Y) :
    |e396_grid_density (fun z : T → X => f ∘ z) v - 1| ≤
      (1+δ)^(Fintype.card T * a) - 1 := by
  rw [e396_grid_density_pi, ← card_univ]
  generalize (univ : Finset T) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.add_mul, one_mul, Nat.add_comm]
    exact e396_grid_density_mul_error (h _) ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_density_prod_error [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    {f : X → Y} {g : X' → Y'} {δ : ℝ} {a b : ℕ}
    (hf : ∀ y, |e396_grid_density f y - 1| ≤ (1+δ)^a - 1)
    (hg : ∀ y, |e396_grid_density g y - 1| ≤ (1+δ)^b - 1)
    (p : Y × Y') :
    |e396_grid_density (Prod.map f g) p - 1| ≤ (1+δ)^(a+b) - 1 := by
  rcases p with ⟨x,y⟩
  rw [e396_grid_density_prod]
  exact e396_grid_density_mul_error (hf x) (hg y)

end

section

variable {N D : ℕ} [NeZero D]

                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_fiber_bounds (y : ZMod D) :
    N / D ≤ Nat.card {x : Fin N // (x.val : ZMod D) = y} ∧
    Nat.card {x : Fin N // (x.val : ZMod D) = y} ≤ N / D + 1 := by
  let X := {x : Fin N // (x.val : ZMod D) = y}
  have hd : 0 < D := NeZero.pos _
  have hx : ∀ i : Fin (N/D), y.val + D*i.val < N := by
    intro i
    calc
      _ < D + D*i.val := Nat.add_lt_add_right (ZMod.val_lt y) _
      _ = D*(i.val+1) := by ring
      _ ≤ D*(N/D) := Nat.mul_le_mul_left D i.isLt
      _ ≤ N := Nat.mul_div_le N D
  let f (i : Fin (N/D)) : X := ⟨⟨y.val+D*i.val, hx i⟩, by
    simp [Nat.cast_add, Nat.cast_mul]⟩
  have hf : Injective f := by
    intro i j h
    have he : y.val + D*i.val = y.val + D*j.val := congrArg (fun x : X => x.1.val) h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he))
  let g (x : X) : Fin (N/D+1) := ⟨x.1.val/D,
    Nat.lt_succ_of_le (Nat.div_le_div_right x.1.isLt.le)⟩
  have hg : Injective g := by
    intro i j h
    have he : i.1.val / D = j.1.val / D := congrArg Fin.val h
    have hm : i.1.val % D = j.1.val % D := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val (i.2.trans j.2.symm)
    apply Subtype.ext
    apply Fin.ext
    calc
      _ = i.1.val % D + D * (i.1.val / D) := (Nat.mod_add_div _ _).symm
      _ = j.1.val % D + D * (j.1.val / D) := by rw [he, hm]
      _ = _ := Nat.mod_add_div _ _
  constructor
  · simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hf
  · simpa only [Nat.card_fin] using Nat.card_le_card_of_injective g hg

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_reduction_error [NeZero N] (y : ZMod D) :
    |e396_grid_density (fun x : Fin N => (x.val : ZMod D)) y - 1| ≤ (D:ℝ) / N := by
  let c := Nat.card {x : Fin N // (x.val : ZMod D) = y}
  obtain ⟨hl,hu⟩ := e396_grid_fiber_bounds (N := N) y
  have h₀ : N ≤ c * D + D := by
    have h := Nat.mul_le_mul_left D hl
    have h' := Nat.mod_add_div N D
    have h'' := Nat.mod_lt N (NeZero.pos D)
    change D * (N / D) ≤ D * c at h
    rw [mul_comm c]
    omega
  have h₁ : c * D ≤ N + D := by
    calc
      _ ≤ (N / D + 1) * D := Nat.mul_le_mul_right D hu
      _ = D * (N / D) + D := by ring
      _ ≤ N + D := Nat.add_le_add_right (Nat.mul_div_le N D) D
  have h₀' : (N:ℝ) ≤ c * (D:ℝ) + D := by exact_mod_cast h₀
  have h₁' : (c:ℝ) * D ≤ (N:ℝ) + D := by exact_mod_cast h₁
  rw [e396_grid_density, ZMod.card, Fintype.card_fin]
  change |(c:ℝ)*D / N - 1| ≤ (D:ℝ)/N
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [abs_le]
  constructor <;> field_simp <;> linarith

end
end
