import Conjectures.Erdos.P389.Part008


               
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_fejer_ratio_small (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q > Q, ∀ H : ℕ, q^2 ≤ H →
      1 ≤ e396_grid_fejer_ratio k H q ∧ e396_grid_fejer_ratio k H q ≤ 1 + ε := by
  have ht : Tendsto (fun q : ℕ => (1+(q:ℝ)⁻¹)^k) atTop (𝓝 1) := by
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_add 1).pow k
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (ht.eventually_le_const
    (show (1:ℝ) < 1+ε by linarith))
  refine ⟨Q,?_⟩
  intro q hq H hH
  have hq₀ : 0 < q := by omega
  have hH₀ : 0 < H := lt_of_lt_of_le (by positivity) hH
  obtain ⟨hu,hv⟩ := e396_grid_length_bounds hH₀ hq₀
  unfold e396_grid_fejer_ratio
  constructor
  · apply one_le_pow₀
    rw [one_le_div (by positivity)]
    exact_mod_cast hu
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) (hQ q hq.le)
  calc
    _ ≤ ((H:ℝ)+q) / H := div_le_div_of_nonneg_right (by exact_mod_cast hv.le) (by positivity)
    _ ≤ _ := by
      rw [add_div,div_self (by positivity : (H:ℝ) ≠ 0),← one_div]
      apply add_le_add le_rfl
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← sq]
      exact_mod_cast hH

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_ratio_apply {A B R K ε : ℝ} (hK : 0 < K) (_hε : 0 < ε)
    (hB : |B| ≤ K) (hr : 1 ≤ R) (hr' : R ≤ 1 + min 1 (ε/2/K))
    (h : |A-B| ≤ ε/4) : |R*A-B| ≤ ε := by
  have hr₂ : R ≤ 2 := by linarith [min_le_left (1:ℝ) (ε/2/K)]
  have he : (R-1)*K ≤ ε/2 := (le_div_iff₀ hK).mp
    (by linarith [min_le_right (1:ℝ) (ε/2/K)])
  rw [show R*A-B = R*(A-B) + (R-1)*B by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ R),abs_of_nonneg (by linarith : 0 ≤ R-1)]
  have hi := mul_le_mul hr₂ h (abs_nonneg _) (by norm_num)
  have hj := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hr)
  linarith

variable {w : E396Window} {P : ℕ → Finset ℕ} {B H M : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.grid_basic_size (hp : w.PrimeBand P) {d : ℕ}
    (hH : ∀ᶠ X in w.base, ∀ p ∈ P X, p^(10*2^d) ≤ H X)
    (hsmall : ∀ᶠ X in w.base, H X ^ 4 ≤ X) :
    ∀ᶠ X in w.base, ∀ q ∈ P X, 0 < q ∧ 0 < H X ∧ q^2 ≤ H X ∧ H X * q ≤ X := by
  filter_upwards [hp.prime,hH,hsmall] with X hpX hh hs
  intro q hq
  have hq' := (hpX q hq).pos
  have he : q^2 ≤ H X := (Nat.pow_le_pow_right hq' (show 2 ≤ 10*2^d by
    have := Nat.one_le_two_pow (n := d)
    omega)).trans (hh q hq)
  have hqH : q ≤ H X := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans he
  have hH' := hq'.trans_le hqH
  refine ⟨hq',hH',he,?_⟩
  exact (Nat.mul_le_mul_left _ hqH).trans (by rw [← sq]; exact
    (Nat.pow_le_pow_right hH' (by decide : 2 ≤ 4)).trans hs)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.grid_shift_small (hp : w.PrimeBand P) (hw : w.harmonic B)
    (hB : lowDigitLong id B) {d : ℕ}
    (hH : ∀ᶠ X in w.base, ∀ p ∈ P X, p^(10*2^d) ≤ H X)
    (hsmall : ∀ᶠ X in w.base, H X ^ 4 ≤ X)
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ q ∈ P X, ∀ F : ℤ → ℝ, (∀ n, |F n| ≤ K) →
      |e396_grid_fejer_ratio (2*d) (H X) q *
        w.avg X (e396_grid_shiftAvg (H X) (e396_grid_pull q F)) - w.avg X F| ≤ ε ∧
      |w.avg X (e396_grid_shiftAvg (H X) F) - w.avg X F| ≤ ε := by
  obtain ⟨Q,hQ⟩ := e396_grid_fejer_ratio_small (2*d) (show 0 < min 1 (ε/2/K) by positivity)
  have he : Tendsto (fun X => lowDigitHarm X (B X)) w.base atTop := hB.mono_left w.cofinal
  have he₁ := he.const_div_atTop (2*K)
  have he₂ := he₁.add (((he.const_div_atTop 1).add hsize).const_mul (2*K))
  simp only [add_zero,mul_zero,← add_div] at he₂
  filter_upwards [hp.grow Q,hp.grid_basic_size hH hsmall,hw,hM,w.cofinal hB.le,
    w.cofinal (eventually_gt_atTop 0), he₁.eventually_le_const hε,
    he₂.eventually_le_const (show 0 < ε/4 by positivity)] with X hg hs ha hm hb hx h₁ h₂
  intro q hq F hf
  obtain ⟨hq',hh,hq₂,hqH⟩ := hs q hq
  obtain ⟨hr,hr'⟩ := hQ q (hg q hq) _ hq₂
  have hF : |w.avg X F| ≤ K := (e396_linear_abs _ (w.mono X) F).trans
    ((w.mono X (fun n => hf n)).trans (w.const_avg X K).le)
  constructor
  · exact e396_grid_ratio_apply hK hε hF hr hr'
      ((e396_grid_pull_finite hx hb hh hq' hqH (hm q hq) _ ha hK F hf).trans h₂)
  · refine (e396_grid_shift_finite hx hb hh hq' hqH _ ha hK F ?_).trans h₁
    intro n
    exact (hf n).trans (le_mul_of_one_le_left hK.le (by exact_mod_cast hq'))
end
end

                    
section
open Finset Function
open scoped BigOperators

                                                                           
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_corner_avg {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] (T : Finset ι) (g : (ι → α) → ℝ) :
    (𝔼 x, 𝔼 y, g (e396_box_corner x y T)) = 𝔼 x, g x := by
  let σ : ((ι → α) × (ι → α)) → ((ι → α) × (ι → α)) :=
    fun p => (e396_box_corner p.1 p.2 T, e396_box_corner p.2 p.1 T)
  have hs : Involutive σ := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ T <;> simp [σ,e396_box_corner,hi]
  have h := Fintype.expect_bijective σ hs.bijective
    (fun p => g (e396_box_corner p.1 p.2 T)) (fun p => g p.1) (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at h
  simpa only [Fintype.expect_const] using h

                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_shift_avg (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {L : ℕ} (hL : 0 < L) (g : ℤ → ℝ) (K : ℝ)
    (hg : ∀ n : ℤ, (𝔼 b : Fin L, g (n + (b.val:ℤ))) ≤ K) (m : ℤ) :
    (𝔼 x : ι → Fin L, g (m + ∑ i, ((x i).val:ℤ))) ≤ K := by
  have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  obtain ⟨j⟩ := ‹Nonempty ι›
  rw [← e396_update_avg_scalar j]
  refine Finset.expect_le univ_nonempty ?_
  intro x _
  refine le_trans (le_of_eq ?_) (hg (m + ∑ i ∈ univ.erase j, ((x i).val:ℤ)))
  apply Finset.expect_congr rfl
  intro b _
  rw [← sum_erase_add _ (fun i => ((update x j b i).val:ℤ)) (mem_univ j),
    update_self, ← add_assoc]
  congr 3
  apply Finset.sum_congr rfl
  intro i hi
  rw [update_of_ne (mem_erase.mp hi).1]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_uniform_bound (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {L : ℕ} (hL : 0 < L) (f : ℤ → ℝ) (K : ℝ)
    (hf : ∀ n : ℤ, (𝔼 b : Fin L, |f (n + (b.val:ℤ))|^(2^Fintype.card ι)) ≤ K)
    (m : ℤ) : |e396_fejer ι L (fun _ => f) m| ≤ (2:ℝ)^Fintype.card ι * K := by
  have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let R := 2 ^ Fintype.card ι
  let g (x : ι → Fin L) := |f (m + ∑ i, ((x i).val:ℤ))|
  have hprod (x y : ι → Fin L) :
      (∏ T, g (e396_box_corner x y T)) ≤ ∑ T, g (e396_box_corner x y T) ^ R := by
    let a (T : Finset ι) := g (e396_box_corner x y T)
    obtain ⟨T,hT,hmax⟩ := exists_max_image univ a univ_nonempty
    calc
      _ ≤ ∏ _ : Finset ι, a T := prod_le_prod₀ (fun _ _ => abs_nonneg _) hmax
      _ = a T ^ R := by rw [prod_const, card_univ, Fintype.card_finset]
      _ ≤ _ := single_le_sum (f := fun S => a S ^ R)
        (fun _ _ => pow_nonneg (abs_nonneg _) _) hT
  rw [e396_fejer_fin]
  calc
    _ ≤ 𝔼 x : ι → Fin L, 𝔼 y : ι → Fin L, ∑ T, g (e396_box_corner x y T) ^ R := by
      refine (abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
      intro x _
      refine (abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
      intro y _
      rw [Finset.abs_prod]
      exact hprod x y
    _ = ∑ T : Finset ι, 𝔼 x : ι → Fin L, 𝔼 y : ι → Fin L, g (e396_box_corner x y T) ^ R := by
      simp only [Finset.expect_sum_comm]
    _ ≤ ∑ _ : Finset ι, K := by
      apply Finset.sum_le_sum
      intro T _
      rw [e396_grid_corner_avg T (fun x => g x ^ R)]
      exact e396_grid_shift_avg ι hL (fun n => |f n| ^ R) K hf m
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat]
end

                
section
open Finset Function
open scoped BigOperators Classical

section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_local_fiber {D L : ℕ} (hD : 0 < D) (hDL : D ≤ L) (r : ZMod D) :
    (𝔼 b : Fin L, if (b.val : ZMod D) = r then (1:ℝ) else 0) ≤ 2 * (D:ℝ)⁻¹ := by
  have : NeZero D := ⟨hD.ne'⟩
  have : NeZero L := ⟨(hD.trans_le hDL).ne'⟩
  let f (z : Fin L) := (z.val : ZMod D)
  have he := e396_grid_density_expect f (fun t => if t = r then (1:ℝ) else 0)
  rw [Fintype.expect_eq_sum_div_card (f := fun t => e396_grid_density f t *
    (if t = r then (1:ℝ) else 0))] at he
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, ZMod.card] at he
  have hh : e396_grid_density f r ≤ 2 := by
    have hu := (abs_le.mp (e396_grid_reduction_error (N := L) r)).2
    have hr : (D:ℝ) / L ≤ 1 :=
      (div_le_one (by exact_mod_cast hD.trans_le hDL : (0:ℝ) < L)).mpr (by exact_mod_cast hDL)
    unfold f
    linarith
  rw [he, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_local_test {ι : Type} [Fintype ι] {L : ℕ} (q : ι → ℕ)
    (hp : ∀ i, (q i).Prime) (hq : Injective q) (hL : (∏ i, q i) ≤ L) (n : ℤ) :
    (𝔼 b : Fin L, e396_count_test q (fun _ => n) (b.val:ℤ)) ≤ 2 * e396_count_mass q := by
  let D := ∏ i, q i
  have hD : 0 < D := prod_pos fun i _ => (hp i).pos
  have hc : (↑(univ : Finset ι) : Set ι).Pairwise (onFun IsCoprime (fun i => (q i : ℤ))) := by
    intro i _ j _ hij
    change IsCoprime (q i : ℤ) (q j : ℤ)
    simpa only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] using
      (Nat.coprime_primes (hp i) (hp j)).mpr (hq.ne hij)
  rw [show e396_count_mass q = (D:ℝ)⁻¹ by
    simp only [D, e396_count_mass, Nat.cast_prod, prod_inv_distrib]]
  refine le_trans (expect_le_expect ?_) (e396_grid_local_fiber hD hL (-(n:ZMod D)))
  intro b _
  unfold e396_count_test
  split
  · rename_i h
    have hh : (D:ℤ) ∣ (b.val:ℤ) + n := by
      unfold D
      rw [Nat.cast_prod]
      exact prod_dvd_of_coprime hc (fun i _ => h i)
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
    rw [Int.cast_add, Int.cast_natCast] at hz
    rw [ite_eq_left (eq_neg_of_add_eq_zero_left hz)]
  · split <;> norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_local_fall {k Q L X : ℕ} (P : ℕ → Finset ℕ)
    (hp : ∀ p ∈ P X, p.Prime ∧ p ≤ Q) (hL : Q^k ≤ L) (n : ℤ) :
    (𝔼 b : Fin L, ((e396_pcount P X (n+(b.val:ℤ))).descFactorial k:ℝ)) ≤
      2 * (e396_pmass P X)^k := by
  let I := Σ _ : Unit, Fin k
  let S : I → Finset ℕ := fun _ => P X
  have hc : Fintype.card I = k := by simp [I]
  have he (b : Fin L) : ((e396_pcount P X (n+(b.val:ℤ))).descFactorial k:ℝ) =
      ∑ q ∈ e396_count_tuples S, e396_count_test q (fun _ => n) (b.val:ℤ) := by
    simpa only [Fintype.prod_unique, add_comm n] using
      e396_count_factorial_expand (fun _ : Unit => P) (fun _ => k) X (fun _ => n)
        (b.val:ℤ) (fun _ _ _ _ _ _ _ => Subsingleton.elim _ _)
  simp_rw [he]
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ q ∈ e396_count_tuples S, 2 * e396_count_mass q := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hb,hi⟩ := e396_count_mem.mp hq
      refine e396_grid_local_test q (fun i => (hp _ (hb i)).1) hi ?_ n
      calc
        _ ≤ ∏ _i : I, Q := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
          (fun i _ => (hp _ (hb i)).2)
        _ = Q^k := by rw [prod_const, card_univ, hc]
        _ ≤ L := hL
    _ ≤ 2 * ∑ q ∈ Fintype.piFinset S, e396_count_mass q := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun _ _ _ => e396_count_mass_nn _)) (by norm_num)
    _ = _ := by
      rw [show (∑ q ∈ Fintype.piFinset S, e396_count_mass q) =
        ∏ i, ∑ p ∈ S i, (p:ℝ)⁻¹ from (Finset.prod_univ_sum S (fun _ p => (p:ℝ)⁻¹)).symm]
      simp only [S, prod_const, card_univ, hc, e396_pmass]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_local_moment (k : ℕ) (C : ℝ) :
    ∃ K : ℝ, 0<K ∧ ∀ (P : ℕ → Finset ℕ) (X Q L : ℕ),
      (∀ p ∈ P X, p.Prime ∧ p ≤ Q) → e396_pmass P X ≤ C → 0 < L → Q^k ≤ L →
      ∀ n : ℤ, (𝔼 b : Fin L, (e396_pcount P X (n+(b.val:ℤ)):ℝ)^k) ≤ K := by
  refine ⟨2^(k-1) * (2 * |C|^k + (k:ℝ)^k) + 1, by positivity, ?_⟩
  intro P X Q L hp hC hL hq n
  have : NeZero L := ⟨hL.ne'⟩
  refine le_add_of_le_of_nonneg ?_ zero_le_one
  refine (expect_le_expect (fun _ _ => e396_count_power _ k)).trans ?_
  rw [← Finset.mul_expect, Finset.expect_add_distrib, Fintype.expect_const]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
  have hn : 0 ≤ e396_pmass P X := sum_nonneg fun _ _ => by positivity
  exact (e396_grid_local_fall P hp hq n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (hC.trans (le_abs_self C)) k)
      (by norm_num))

end
end

                 
section
open Finset Filter Topology
open scoped BigOperators

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_diff_bound (P : ℕ → Finset ℕ) (X : ℕ)
    (A : ℝ) (z b : ℤ → ℝ) {Z D : ℝ} (hz : ∀ n, |z n| ≤ Z) (hb : ∀ n, |b n| ≤ D)
    (n : ℤ) :
    |e396_grid_difference (P X) A z b n| ≤ |A| * Z * (e396_pcount P X n:ℝ) + D := by
  rw [e396_grid_difference, ← sum_filter]
  refine (abs_sub _ _).trans (add_le_add ?_ (hb _))
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
  calc
    _ ≤ ∑ _p ∈ (P X).filter (fun p : ℕ => (p:ℤ) ∣ n), Z := sum_le_sum (fun _ _ => hz _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm,e396_pcount]

                                                                       
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_fejer_local (d : ℕ) [Nonempty (Fin d)] (C D E : ℝ)
    (hD : 0 ≤ D) (hE : 0 ≤ E) :
    ∃ K : ℝ, 0<K ∧ ∀ (P : ℕ → Finset ℕ) (X Q L : ℕ),
      (∀ p ∈ P X, p.Prime ∧ p ≤ Q) → e396_pmass P X ≤ C → 0 < L → Q^(2^d) ≤ L →
      ∀ f : ℤ → ℝ, (∀ n, |f n| ≤ D * (e396_pcount P X n:ℝ) + E) →
      ∀ n : ℤ, |e396_fejer (Fin d) L (fun _ => f) n| ≤ K := by
  let k := 2 ^ d
  obtain ⟨M,hM,hbound⟩ := e396_grid_local_moment k C
  let T := 2^(k-1) * (D^k * M + E^k)
  have ht : 0 ≤ T := by unfold T; positivity
  refine ⟨2^d * T + 1, by positivity, ?_⟩
  intro P X Q L hp hC hL hq f hf n
  have : NeZero L := ⟨hL.ne'⟩
  refine le_add_of_le_of_nonneg ?_ zero_le_one
  have hh (m : ℤ) : (𝔼 b : Fin L, |f (m+(b.val:ℤ))|^(2^Fintype.card (Fin d))) ≤ T := by
    rw [Fintype.card_fin]
    calc
      _ ≤ 𝔼 b : Fin L, 2^(k-1) * (D^k * (e396_pcount P X (m+(b.val:ℤ)):ℝ)^k + E^k) := by
        refine Finset.expect_le_expect ?_
        intro b _
        rw [← mul_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hf _) k).trans (add_pow_le (by positivity) hE k)
      _ ≤ T := by
        rw [← Finset.mul_expect, Finset.expect_add_distrib, ← Finset.mul_expect,
          Fintype.expect_const]
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
          (hbound P X Q L hp hC hL hq m) (by positivity)) le_rfl) (by positivity)
  simpa only [Fintype.card_fin] using e396_fejer_uniform_bound (Fin d) hL f T hh n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.grid_fejer_bdd {w : E396Window} {P : ℕ → Finset ℕ}
    (hp : w.PrimeBand P) {d : ℕ} [Nonempty (Fin d)] {H : ℕ → ℕ}
    (hH : ∀ᶠ X in w.base, ∀ p ∈ P X, p^(10*2^d) ≤ H X) (A : ℝ)
    {z b : w.A} (hz : w.bounded z) (hb : w.bounded b) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ X in w.base, ∀ q ∈ P X, ∀ n : ℤ,
      |e396_fejer (Fin d) (e396_grid_length (H X) q)
        (fun _ m => e396_grid_difference_drop (P X) A (z.val X) (b.val X) q ((q:ℤ)*m)) n| ≤ K ∧
      |e396_fejer (Fin d) (H X)
        (fun _ => e396_grid_difference (P X) A (z.val X) (b.val X)) n| ≤ K := by
  obtain ⟨Z,hZ⟩ := hz
  obtain ⟨D,hD⟩ := hb
  obtain ⟨C,hC⟩ := hp.mass
  obtain ⟨K,hK,hbound⟩ := e396_grid_fejer_local d C (|A| * Z) D
    (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hZ 0 0))) ((abs_nonneg _).trans (hD 0 0))
  refine ⟨K,hK,?_⟩
  filter_upwards [hp.prime,hC,hH] with X hprime hmass hX q hq n
  let he : (P X).Nonempty := ⟨q,hq⟩
  let Q := (P X).max' he
  have hm : Q ∈ P X := max'_mem _ _
  have hQ : 0 < Q := (hprime Q hm).pos
  have hq0 : 0 < q := (hprime q hq).pos
  have hs : ∀ p ∈ P X, p.Prime ∧ p ≤ Q := fun p hp => ⟨hprime p hp, le_max' _ _ hp⟩
  have hr : 0 < (2:ℕ)^d := by positivity
  have hQH : Q^(2^d) ≤ H X := (Nat.pow_le_pow_right hQ (by omega)).trans (hX Q hm)
  have hH0 : 0 < H X := (pow_pos hQ _).trans_le hQH
  have hQL : Q^(2^d) ≤ e396_grid_length (H X) q := by
    apply Nat.le_of_mul_le_mul_left _ hq0
    calc
      q * Q^(2^d) ≤ Q * Q^(2^d) := Nat.mul_le_mul_right _ (hs q hq).2
      _ = Q^(2^d+1) := (pow_succ' Q _).symm
      _ ≤ Q^(10*2^d) := Nat.pow_le_pow_right hQ (by omega)
      _ ≤ H X := hX Q hm
      _ ≤ _ := (e396_grid_length_bounds hH0 hq0).1
  exact ⟨hbound P X Q _ hs hmass (e396_grid_length_pos _ _) hQL _
      (e396_grid_diff_drop_bound P X hprime A _ _ (hZ X) (hD X) q hq) n,
    hbound P X Q _ hs hmass hH0 hQH _ (e396_grid_diff_bound P X A _ _ (hZ X) (hD X)) n⟩
end

                  
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.grid_compare (w : E396Window) (X : ℕ) (P : Finset ℕ)
    (F f : ℕ → ℤ → ℝ) (G g : ℤ → ℝ) (δ : ℝ)
    (hF : ∀ q ∈ P, |w.avg X (f q) - w.avg X (F q)| ≤ δ)
    (hG : ∀ q ∈ P, |w.avg X g - w.avg X G| ≤ δ)
    (he : ∀ n : ℤ, ∑ q ∈ P, (q:ℝ)⁻¹ * |f q n - g n| ≤ δ) :
    ∑ q ∈ P, (q:ℝ)⁻¹ * |w.avg X (F q) - w.avg X G| ≤
      (∑ q ∈ P, (q:ℝ)⁻¹) * (2*δ) + δ := by
  let T (q : ℕ) := (q:ℝ)⁻¹ • (fun n => |f q n - g n|)
  have ht : w.avg X (∑ q ∈ P, T q) ≤ δ := by
    refine le_trans (w.mono X ?_) (w.const_avg X δ).le
    intro n
    simpa only [Finset.sum_apply,T,Pi.smul_apply,smul_eq_mul] using he n
  refine le_trans ?_ (add_le_add (le_refl _) ht)
  rw [map_sum,sum_mul,← sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  unfold T
  rw [map_smul,smul_eq_mul,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₀ := e396_linear_abs _ (w.mono X) (f q - g)
  simp only [map_sub,Pi.sub_apply] at h₀
  refine (abs_sub_le _ (w.avg X (f q)) _).trans ?_
  have hi := abs_sub_le (w.avg X (f q)) (w.avg X g) (w.avg X G)
  rw [abs_sub_comm (w.avg X (F q))]
  exact le_trans (add_le_add (hF q hq) (hi.trans (add_le_add h₀ (hG q hq)))) (by linarith)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_sample_cond (d H q : ℕ) (f : ℤ → ℝ) (n : ℤ) :=
  if hq : q ≠ 0 then
    letI : NeZero q := ⟨hq⟩
    e396_grid_sampled (Option (Fin d ⊕ Fin d)) H (e396_grid_residue (Fin d) q n)
      (e396_grid_cube (Fin d) f n)
  else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_sample_cond_eq (d : ℕ) {H q : ℕ} (hH : 0 < H) (hq : 0 < q)
    (f : ℤ → ℝ) :
    e396_grid_sample_cond d H q f = e396_grid_fejer_ratio (2*d) H q •
      e396_grid_shiftAvg H (e396_grid_pull q
        (e396_fejer (Fin d) (e396_grid_length H q) (fun _ z => f (q*z)))) := by
  let : NeZero q := ⟨hq.ne'⟩
  funext n
  rw [e396_grid_sample_cond,dite_eq_left hq.ne',Pi.smul_apply,smul_eq_mul]
  simpa only [Fintype.card_fin,e396_grid_shiftAvg] using e396_grid_sample_identity (Fin d) (q := q) hH f n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.grid_fejer_change {w : E396Window} {P : ℕ → Finset ℕ}
    (hp : w.PrimeBand P) {B M : ℕ → ℕ} (hw : w.harmonic B) (hB : lowDigitLong id B)
    {d : ℕ} [Nonempty (Fin d)] {H : ℕ → ℕ}
    (_hP : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in w.base, c ≤ e396_pmass P X)
    (hH : ∀ᶠ X in w.base, ∀ p ∈ P X, p^(10*2^d) ≤ H X)
    (hsmall : ∀ᶠ X in w.base, H X ^ 4 ≤ X)
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    {z b : w.A} (hz : w.bounded z) (hb : w.bounded b) (A : ℝ)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ X in w.base, ∀ n : ℤ,
      e396_grid_cube_error d (H X) (P X) A (z.val X) (b.val X) n ≤ ε) :
    Tendsto (fun X => ∑ q ∈ P X, (q:ℝ)⁻¹ *
      |w.avg X (e396_fejer (Fin d) (e396_grid_length (H X) q)
        (fun _ n => e396_grid_difference_drop (P X) A (z.val X) (b.val X) q ((q:ℤ)*n))) -
       w.avg X (e396_fejer (Fin d) (H X)
        (fun _ => e396_grid_difference (P X) A (z.val X) (b.val X)))|) w.base (𝓝 0) := by
  obtain ⟨K,hK,hbnd⟩ := hp.grid_fejer_bdd hH A hz hb
  obtain ⟨C,hC⟩ := hp.mass
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (2*|C|+2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : |C| * (2*δ) + δ < ε := by
    have hh : δ * (2*|C|+2) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [hp.grid_basic_size hH hsmall, hbnd, hC, he δ hδ,
    hp.grid_shift_small hw hB hH hsmall hsize hM hK hδ] with X hs hKX hc heX ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))]
  let u := e396_grid_difference (P X) A (z.val X) (b.val X)
  let v := e396_grid_difference_drop (P X) A (z.val X) (b.val X)
  let F (q : ℕ) := e396_fejer (Fin d) (e396_grid_length (H X) q)
    (fun _ n => v q ((q:ℤ)*n))
  let G := e396_fejer (Fin d) (H X) (fun _ => u)
  let f (q : ℕ) := e396_grid_sample_cond d (H X) q (v q)
  let g (n : ℤ) := 𝔼 b : Option (Fin d ⊕ Fin d) → Fin (H X),
    e396_grid_cube (Fin d) u n (e396_grid_vec b)
  refine lt_of_le_of_lt (w.grid_compare X (P X) F f G g δ ?_ ?_ heX) ?_
  · intro q hq
    obtain ⟨hq',hh,_⟩ := hs q hq
    unfold f
    rw [e396_grid_sample_cond_eq d hh hq',map_smul,smul_eq_mul]
    exact (ht q hq (F q) (fun n => (hKX q hq n).1)).1
  · intro q hq
    have hg : g = e396_grid_shiftAvg (H X) G :=
      funext (fun n => e396_grid_ordinary (Fin d) (H X) u n)
    rw [hg]
    exact (ht q hq G (fun n => (hKX q hq n).2)).2
  · exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right
      (hc.trans (le_abs_self C)) (by positivity)) le_rfl) hd


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_sub_shortMoments {w : E396Window} {P : ℕ → Finset ℕ}
    (hp : w.PrimeBand P) {B : ℕ → ℕ} (hw : w.harmonic B) (hB : lowDigitLong id B)
    {z b : w.A} (hz : 0 ≤ z ∧ z ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (T : ℕ → ℕ) :
    w.shortMoments T (hp.sample hw hB z hz - b) := by
  let A := (w.E (hp.array hw hB))⁻¹
  obtain ⟨Z,hZ⟩ := w.unit_bdd z hz
  obtain ⟨D,hD⟩ := w.unit_bdd b hb
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (hZ 0 0)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 0)
  intro k
  obtain ⟨M,hM⟩ := hp.grid_harm_power hw hB k
  refine ⟨2^(k-1) * ((|A| * Z)^k * M + D^k), ?_⟩
  filter_upwards [hM] with X hm t _
  let a := fun n => (e396_pcount P X (n+t):ℝ)^k
  let d := fun _ : ℤ => D^k
  calc
    _ ≤ w.avg X (((2:ℝ)^(k-1)) • (((|A| * Z)^k) • a + d)) := by
      apply w.mono
      intro n
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, a, d, ← mul_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _)
        (e396_grid_diff_bound P X A _ _ (hZ X) (hD X) (n+t)) k).trans
        (add_pow_le (by positivity) hD0 k)
    _ ≤ _ := by
      rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,
        show w.avg X d = D^k from w.const_avg _ _]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hm t) (by positivity)) le_rfl) (by positivity)
end
end

                
section
open Filter Topology Finset Function

                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_linearize {u E K η : ℝ} {d : ℕ} (hK : 0 < K) (hη : 0 < η)
    (h : K * (max 0 u)^(2^d) ≤ E) :
    u ≤ η + (K * η^(2^d-1))⁻¹ * E := by
  have he : 0 ≤ E := le_trans (by positivity) h
  by_cases hu : u ≤ η
  · exact hu.trans (le_add_of_nonneg_right (by positivity))
  have hp := lt_of_not_ge hu
  have hu' : 0 < u := hη.trans hp
  rw [max_eq_right hu'.le] at h
  refine le_trans ?_ (le_add_of_nonneg_left hη.le)
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_left_comm, mul_comm u]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη.le hp.le _) hu'.le) hK.le) ?_
  rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : (0:ℕ) < 2^d))]
  exact h

section

variable {d H R r : ℕ} [Nontrivial (Fin d)] {κ : Type*} [Fintype κ]

                                                                     
                                                                   
                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_local (hr : 0 < r) (hdr : 2*d ≤ r) (hR : r ≤ R) (hRH : R ≤ 2*H)
    (s : κ → Finset (Fin d)) (f : ℤ → ℝ) (g : κ → Finset (Fin d) → ℤ → ℝ)
    (hg : ∀ j T z, |g j T z| ≤ 1) (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A)
    (h1 : A 1 = 1) (η M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ t ∈ Ico (0:ℤ) H, A (fun n => |f (n+t)|^2) ≤ M)
    (hs : ∀ t ∈ Ico (0:ℤ) H, ∀ F : ℤ → ℝ, A (fun n => |F n|^2) ≤ M →
      A (fun n => |F (n+t)|^2) ≤ M → |A F - A (fun n => F (n+t))| ≤ η) :
    ((1:ℝ)/(2*r)) ^ (2*d) *
      (max 0 (|A (fun n => f n * ∏ j, e396_interval_dual (s j) H (g j) n)| - η -
        (Fintype.card κ:ℝ) * (d * (8/(r:ℝ))) * (1+M))) ^ (2 ^ d) ≤
          A (e396_fejer (Fin d) R (fun _ => f)) := by
  obtain ⟨hl,hle,hratio,_⟩ := e396_fejer_ratio hr hR
  have hH : 0 < H := by omega
  have hcost : 2 * (((R/r:ℕ):ℝ)+1) / H ≤ 8 / (r:ℝ) := by
    have hu := Nat.div_mul_le_self R r
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show 2 * (R/r+1) * r ≤ 8*H by nlinarith)
  have hlH : d * (R/r) ≤ H := by
    have hk : (2*d)*(R/r) ≤ 2*H :=
      (Nat.mul_le_mul_right _ hdr).trans (by rw [mul_comm]; exact (Nat.div_mul_le_self R r).trans hRH)
    rw [mul_assoc] at hk
    omega
  have hi {t : ℤ} (ht : t ∈ Ico (0:ℤ) (Fintype.card (Fin d) * (R/r:ℕ))) :
      t ∈ Ico (0:ℤ) H := by
    apply Ico_subset_Ico le_rfl _ ht
    rw [Fintype.card_fin]
    exact_mod_cast hlH

  let G (n : ℤ) := f n * ∏ j, e396_interval_dual (s j) H (g j) n
  have hG (t : ℤ) (ht : t ∈ Ico (0:ℤ) H) : A (fun n => |G (n+t)|^2) ≤ M := by
    refine le_trans (hA ?_) (hf t ht)
    intro n
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold G
    rw [abs_mul,Finset.abs_prod]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => e396_dual_le_one _ _ _ (hg j) _)
  have hf' (t : ℤ) (ht : t ∈ Ico (0:ℤ) H) : A (fun n => |f (n+t)|) ≤ 1+M := by
    calc
      _ ≤ A (1 + (fun n => |f (n+t)|^2) : ℤ → ℝ) := by
        apply hA
        intro n
        simp only [Pi.add_apply, Pi.one_apply]
        nlinarith only [sq_nonneg (|f (n+t)| - 1), sq_nonneg |f (n+t)|]
      _ ≤ _ := by rw [map_add,h1]; exact add_le_add le_rfl (hf t ht)
  have ht := e396_fejer_dual_estimate hl s (fun _ => H) (fun _ => 1)
    (fun _ => hH) f g (fun j T _ => hg j T) A hA h1 η (1+M)
    (fun _ h => hf' _ (hi h)) (fun t h => by
      have h₀ : A (fun n => |G n|^2) ≤ M := by
        simpa only [add_zero] using hG 0 (by simp [hH])
      rw [abs_sub_comm]
      simpa only [Nat.cast_one,one_mul] using hs t (hi h) G h₀ (hG t (hi h)))
  simp only [Fintype.card_fin,Nat.cast_one,one_mul,sum_const,card_univ,nsmul_eq_mul] at ht
  have hres := e396_fejer_restrict (Fin d) hl hle A hA f
  rw [Fintype.card_fin] at hres
  refine le_trans ?_ hres
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) hratio _) ?_ (by positivity) (by positivity)
  refine le_trans ?_ ht
  apply pow_le_pow_left₀ (le_max_left 0 _)
  apply max_le_max le_rfl
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost (by positivity))
      (by positivity)) (by positivity))

end
end

               
section
open Filter Topology Finset Function

                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.energyBound (w : E396Window) (P : ℕ → Finset ℕ)
    (f : ℕ → ℕ → ℤ → ℝ) (E : ℕ → ℕ → ℝ) (z : w.A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ X in w.base, ∀ q ∈ P X,
    |w.avg X (fun n => f X q n * z.val X n)| ≤ ε + C * E X q

variable {w : E396Window} {P : ℕ → Finset ℕ}
    {f : ℕ → ℕ → ℤ → ℝ} {E : ℕ → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.energyBound.add {a b : w.A}
    (ha : w.energyBound P f E a) (hb : w.energyBound P f E b) : w.energyBound P f E (a+b) := by
  intro ε hε
  obtain ⟨C,hC⟩ := ha (ε/2) (half_pos hε)
  obtain ⟨D,hD⟩ := hb (ε/2) (half_pos hε)
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with X hc hd q hq
  have he : (fun n => f X q n * (a+b).val X n) =
      (fun n => f X q n * a.val X n) + (fun n => f X q n * b.val X n) := by
    funext n
    exact mul_add _ _ _
  rw [he,map_add]
  refine (abs_add_le _ _).trans ((add_le_add (hc q hq) (hd q hq)).trans_eq ?_)
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.energyBound.smul {a : w.A} (ha : w.energyBound P f E a) (c : ℝ) :
    w.energyBound P f E (c • a) := by
  intro ε hε
  obtain ⟨C,hC⟩ := ha (ε/(|c|+1)) (by positivity)
  refine ⟨|c| * C,?_⟩
  filter_upwards [hC] with X hc q hq
  have he : (fun n => f X q n * (c • a).val X n) = c • (fun n => f X q n * a.val X n) := by
    funext n
    exact mul_left_comm _ _ _
  rw [he,map_smul,smul_eq_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left (hc q hq) (abs_nonneg c)).trans ?_
  rw [mul_add, ← mul_assoc |c| C]
  exact add_le_add (by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith) le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.energyBound.approx {z : w.A} {d : ℕ} {R : (ℕ → ℕ) → Prop}
    (hz : z ∈ w.tests d R)
    (hm : ∃ M : ℝ, ∀ᶠ X in w.base, ∀ q ∈ P X, w.avg X (fun n => |f X q n|^2) ≤ M)
    (hd : ∀ a ∈ w.duals d R, w.energyBound P f E a) :
    w.energyBound P f E z := by
  obtain ⟨M,hM⟩ := hm
  intro ε hε
  let η := ε/2
  have hη : 0 < η := half_pos hε
  obtain ⟨a,ha,ha'⟩ := hz.2 (η^2/(|M|+1)) (by positivity)
  obtain ⟨C,hC⟩ := hd a ha η hη
  refine ⟨C,?_⟩
  filter_upwards [hM,hC,(w.limit ((z-a)^2)).eventually (gt_mem_nhds ha')]
    with X hMX hc hlim q hq
  let g (n : ℤ) := z.val X n - a.val X n
  have hpos : ∀ y, 0 ≤ w.avg X (y^2) := by
    intro y
    rw [← map_zero (w.avg X)]
    exact w.mono X (fun n => Erdos389Aux.rootSqNonnegative _)
  have he : w.avg X (f X q ^ 2) ≤ |M|+1 := by
    have hu := hMX q hq
    simp only [sq_abs] at hu
    exact hu.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hg : w.avg X (g^2) ≤ η^2/(|M|+1) := hlim.le
  have hb : (w.avg X (f X q * g))^2 ≤ η^2 := by
    refine (erdos389_entropy_cauchy _ hpos _ _).trans
      ((mul_le_mul he hg (hpos _) (by positivity)).trans_eq ?_)
    field_simp
  have hb' : |w.avg X (f X q * g)| ≤ η := by
    rw [← sq_abs] at hb
    exact le_of_sq_le_sq hb hη.le
  have hid : (fun n => f X q n * z.val X n) =
      (f X q * g) + (fun n => f X q n * a.val X n) := by
    funext n
    simp only [Pi.mul_apply, Pi.add_apply, g, mul_sub, sub_add_cancel]
  rw [hid,map_add]
  refine (abs_add_le _ _).trans ((add_le_add hb' (hc q hq)).trans_eq ?_)
  rw [← add_assoc, show η + η = ε from add_halves ε]



                                                                        
                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.energyBound.sum {z : w.A} (hz : w.energyBound P f E z)
    (hmass : ∃ C : ℝ, ∀ᶠ X in w.base, ∑ q ∈ P X, (q:ℝ)⁻¹ ≤ C)
    (hc : Tendsto (fun X => ∑ q ∈ P X, (q:ℝ)⁻¹ * E X q) w.base (𝓝 0)) :
    Tendsto (fun X => ∑ q ∈ P X, (q:ℝ)⁻¹ * |w.avg X (fun n => f X q n * z.val X n)|)
      w.base (𝓝 0) := by
  obtain ⟨D,hD⟩ := hmass
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/2/(|D|+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC⟩ := hz η hη
  have ht := hc.const_mul C
  rw [mul_zero] at ht
  filter_upwards [hD,hC,ht.eventually (gt_mem_nhds (half_pos hε))] with X hm hu ht'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sum_nonneg fun _ _ => by positivity)]
  calc
    _ ≤ ∑ q ∈ P X, (q:ℝ)⁻¹ * (η + C * E X q) := by
      exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hu q hq) (by positivity)
    _ = (∑ q ∈ P X, (q:ℝ)⁻¹) * η + C * (∑ q ∈ P X, (q:ℝ)⁻¹ * E X q) := by
      rw [sum_mul,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun q _ => by ring
    _ < ε/2 + ε/2 := by
      refine add_lt_add_of_le_of_lt ?_ ht'
      refine (mul_le_mul_of_nonneg_right
        (hm.trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))) hη.le).trans_eq ?_
      unfold η
      field_simp
    _ = ε := add_halves ε
end

                   
section
open Filter Topology Finset Function

variable {w : E396Window} {B : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.fejer_bound_word (d : ℕ) [Nontrivial (Fin d)]
    (P : ℕ → Finset ℕ) (H : ℕ → ℕ) (hs : w.shortStable H)
    (R : ℕ → ℕ → ℕ) (hR : ∀ a : ℕ, ∀ᶠ X in w.base, ∀ q ∈ P X, a ≤ R X q)
    (hRH : ∀ᶠ X in w.base, ∀ q ∈ P X, R X q ≤ 2*H X)
    (f : ℕ → ℕ → ℤ → ℝ) (hf : ∃ M : ℝ, ∀ᶠ X in w.base, ∀ q ∈ P X,
      ∀ t ∈ Ico (0:ℤ) (H X), w.avg X (fun n => |f X q (n+t)|^2) ≤ M)
    {κ : Type} [Fintype κ] (z : κ → w.A) (hz : ∀ j, w.Dual d (fun L => L = H) (z j)) :
    w.energyBound P f (fun X q => w.avg X (e396_fejer (Fin d) (R X q) (fun _ => f X q)))
      (∏ j, z j) := by
  obtain ⟨M,hM⟩ := hf
  unfold E396Window.Dual at hz
  choose s L g hL hg he using hz
  intro ε hε
  let η := ε/3
  have hη : 0 < η := by unfold η; positivity
  have ht : Tendsto (fun r : ℕ =>
      (Fintype.card κ:ℝ) * (d * (8/(r:ℝ))) * (1+|M|)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      ((((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 8).const_mul
        (d:ℝ)).const_mul (Fintype.card κ:ℝ)).mul_const (1+|M|)
  obtain ⟨r, hr, hdr, hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((eventually_ge_atTop (2*d)).and (ht.eventually (gt_mem_nhds hη)))).exists
  let K := ((1:ℝ)/(2*r)) ^ (2*d)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨(K * η^(2^d-1))⁻¹,?_⟩
  filter_upwards [hR r,hRH,hM,hs.pair |M| η hη] with X hrX hRX hm hshift q hq
  have hL' (j : κ) : L j X = H X := congrFun (hL j) X
  have he' (j : κ) (n : ℤ) :
      (z j).val X n = e396_interval_dual (s j) (H X) (g j X) n := by rw [he,hL']
  have hb := e396_fejer_local hr hdr (hrX q hq) (hRX q hq) s (f X q)
    (fun j => g j X) (fun j => hg j X) (w.avg X) (w.mono X) (w.norm X) η |M|
    (abs_nonneg _) (fun t ht => (hm q hq t ht).trans (le_abs_self M)) hshift
  have hu := e396_fejer_linearize hK hη hb
  simp only [w.eval_prod,he']
  have heps : ε = η + η + η := by unfold η; ring
  linarith only [heps, hsmall, hu]



                                                                         
                                                                        
                                                                      
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.fejer_marginal (hw : w.harmonic B) (h : lowDigitLong id B)
    (d : ℕ) [Nontrivial (Fin d)] (P : ℕ → Finset ℕ)
    (hmass : ∃ C : ℝ, ∀ᶠ X in w.base, ∑ q ∈ P X, (q:ℝ)⁻¹ ≤ C)
    (H : ℕ → ℕ) (hH : ∀ᶠ X in w.base, H X ≤ X)
    (R : ℕ → ℕ → ℕ) (hR : ∀ a : ℕ, ∀ᶠ X in w.base, ∀ q ∈ P X, a ≤ R X q)
    (hRH : ∀ᶠ X in w.base, ∀ q ∈ P X, R X q ≤ 2*H X)
    (f : ℕ → ℕ → ℤ → ℝ) (hf : ∃ M : ℝ, ∀ᶠ X in w.base, ∀ q ∈ P X,
      ∀ t ∈ Ico (0:ℤ) (H X), w.avg X (fun n => |f X q (n+t)|^2) ≤ M)
    (hc : Tendsto (fun X => ∑ q ∈ P X, (q:ℝ)⁻¹ * w.avg X
      (e396_fejer (Fin d) (R X q) (fun _ => f X q))) w.base (𝓝 0))
    (z : w.A) (hz : z ∈ w.tests d (fun L => L = H)) :
    Tendsto (fun X => ∑ q ∈ P X, (q:ℝ)⁻¹ * |w.avg X (fun n => f X q n * z.val X n)|)
      w.base (𝓝 0) := by
  let E (X q : ℕ) := w.avg X (e396_fejer (Fin d) (R X q) (fun _ => f X q))
  have hm : ∃ M : ℝ, ∀ᶠ X in w.base, ∀ q ∈ P X, w.avg X (fun n => |f X q n|^2) ≤ M := by
    obtain ⟨M,hM⟩ := hf
    refine ⟨M,?_⟩
    filter_upwards [hR 1, hRH, hM] with X hr hr' hm q hq
    have hh : 0 < H X := by have := (hr q hq).trans (hr' q hq); omega
    simpa only [add_zero] using hm q hq 0 (by simp [hh])
  refine E396Window.energyBound.sum (E := E) (E396Window.energyBound.approx hz hm ?_)
    hmass hc
  intro a ha
  refine w.expand d (fun L => L = H) (w.energyBound P f E)
    (fun _ _ => E396Window.fejer_bound_word d P H (hw.shortStable h H hH) R hR hRH f hf)
    ?_ (fun _ _ => E396Window.energyBound.add) (fun c _ hu => hu.smul c) a ha
  intro ε hε
  refine ⟨0,Eventually.of_forall fun X q _ => ?_⟩
  have he : (fun n => f X q n * (0:w.A).val X n) = 0 := by
    funext n
    exact mul_zero _
  rw [he,map_zero,abs_zero,zero_mul,add_zero]
  exact hε.le
end

                  
section
open Filter Topology Finset Function
open scoped BigOperators

section

variable (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : ℕ}

omit [Nonempty ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_dual (H : ℕ) (f : Finset ι → ℤ → ℝ) (n : ℤ) :
    e396_fejer ι H f n = 𝔼 x : ι → Ico (0:ℤ) H, f ∅ (n + ∑ i, (x i).val) *
      e396_interval_dual univ H (fun T z => f T (z - ∑ i ∈ T, (x i).val))
        (n + ∑ i, (x i).val) := by
  unfold e396_fejer e396_interval_dual
  simp only [Finset.mul_expect,powerset_univ]
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  rw [← Finset.mul_prod_erase _ _ (mem_univ (∅ : Finset ι))]
  have he (T : Finset ι) := e396_corner_sum
    (fun _ (z : Ico (0:ℤ) H) => z.val) x y T
  simp only [he,sum_empty,sub_zero,add_zero,sum_sub_distrib,add_assoc,add_sub_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_cut (hH : 0 < H) (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A)
    (f : ℤ → ℝ) (M C : ℝ) (hC : 0 < C)
    (hm : ∀ t ∈ Ico (0:ℤ) (Fintype.card ι * H),
      A (fun n => |f (n+t)| ^ (2 ^ Fintype.card ι + 1)) ≤ M) :
    A (e396_fejer ι H (fun _ => f)) ≤ C ^ (2 ^ Fintype.card ι - 1) *
      A (e396_fejer ι H (fun T z => if T = ∅ then f z else e396_cut01 C (f z))) +
        2 ^ Fintype.card ι * M / C := by
  have : Nonempty (Ico (0:ℤ) H) := ⟨⟨0,by simp [hH]⟩⟩
  let R := 2 ^ Fintype.card ι
  have hc : (univ.erase (∅ : Finset ι)).card = R-1 := by
    simp [R,card_erase_of_mem]
  have hk (x y : ι → Ico (0:ℤ) H) := e396_linear_cut_product A hA univ ∅ (mem_univ _)
    (fun T n => f (n + ∑ i, (e396_box_corner x y T i).val)) C M hC
    (fun T _ => by rw [card_univ,Fintype.card_finset]; exact hm _ (e396_fejer_shift_mem _))
  simp only [hc,card_univ,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat] at hk
  have hu := Finset.expect_le_expect (s := univ) (fun x _ =>
    Finset.expect_le_expect (s := univ) (fun y _ => hk x y))
  simp only [Finset.expect_add_distrib,← Finset.mul_expect,Fintype.expect_const] at hu
  unfold e396_fejer
  simp only [e396_map_expect]
  exact hu

end

section

variable {w : E396Window} {d : ℕ} [NeZero d] {H : ℕ → ℕ} {R : (ℕ → ℕ) → Prop}

                                                                         
                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.fejer_mixed_of_orth (hH : R H) (hp : ∀ᶠ i in w.base, 0 < H i)
    (hs : w.shortStable (fun i => d * H i)) (x : w.A)
    (hx : w.shortMoments (fun i => d * H i) x)
    (horth : ∀ z ∈ w.tests d R, w.E (x*z) = 0)
    (g : ℕ → Finset (Fin d) → ℤ → ℝ) (hg : ∀ i T n, |g i T n| ≤ 1) :
    Tendsto (fun i => w.avg i (e396_fejer (Fin d) (H i)
      (fun T n => if T = ∅ then x.val i n else g i T n))) w.base (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/3
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hp,hs.test x hx η hη,w.uniform_dual d R H hH x horth η hη]
    with i hi ht hu
  have : Nonempty (Ico (0:ℤ) (H i)) := ⟨⟨0,by simp [hi]⟩⟩
  let F (T : Finset (Fin d)) (n : ℤ) := if T = ∅ then x.val i n else g i T n
  let D (u : Fin d → Ico (0:ℤ) (H i)) (T : Finset (Fin d)) (z : ℤ) :=
    g i T (z - ∑ j ∈ T, (u j).val)
  let t (u : Fin d → Ico (0:ℤ) (H i)) := ∑ j, (u j).val
  have he : e396_fejer (Fin d) (H i) F = fun n =>
      𝔼 u, x.val i (n + t u) * e396_interval_dual univ (H i) (D u) (n+t u) := by
    funext n
    rw [e396_fejer_dual]
    apply Finset.expect_congr rfl
    intro u _
    have h₀ (z : ℤ) : F ∅ z = x.val i z := by simp [F]
    rw [h₀]
    congr 1
    unfold e396_interval_dual
    apply Finset.expect_congr rfl
    intro v _
    apply Finset.prod_congr rfl
    intro T hT
    exact ite_eq_right (mem_erase.mp hT).1
  change dist (w.avg i (e396_fejer (Fin d) (H i) F)) 0 < ε
  rw [Real.dist_eq,sub_zero,he,e396_map_expect]
  refine ((Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty
    (a := η+η) ?_)).trans_lt (by unfold η; linarith)
  intro u _
  have hb (T z) : |D u T z| ≤ 1 := hg i T _
  have hm : t u ∈ Ico (0:ℤ) ((d * H i:ℕ):ℤ) := by
    simpa only [Fintype.card_fin,Nat.cast_mul] using e396_fejer_shift_mem u
  have ht' := ht (t u) hm (e396_interval_dual univ (H i) (D u))
    (e396_dual_le_one _ _ _ hb)
  have htri := abs_sub_le
    (w.avg i (fun n => x.val i (n+t u) * e396_interval_dual univ (H i) (D u) (n+t u)))
    (w.avg i (fun n => x.val i n * e396_interval_dual univ (H i) (D u) n)) 0
  rw [sub_zero,sub_zero] at htri
  exact htri.trans (add_le_add ht' (hu (D u) hb))

                                                                           
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.fejer_of_orth (hH : R H) (hp : ∀ᶠ i in w.base, 0 < H i)
    (hs : w.shortStable (fun i => d * H i)) (x : w.A)
    (hx : w.shortMoments (fun i => d * H i) x)
    (horth : ∀ z ∈ w.tests d R, w.E (x*z) = 0) :
    Tendsto (fun i => w.avg i (e396_fejer (Fin d) (H i) (fun _ => x.val i)))
      w.base (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hm⟩ := hx (2^d+1)
  let C := (2:ℝ) ^ d * (|M| + 1) * 2 / ε
  have hC : 0 < C := by unfold C; positivity
  have hsmall : (2:ℝ)^d * M / C ≤ ε/2 := by
    rw [div_le_iff₀ hC,show ε/2 * C = 2^d * (|M|+1) by unfold C; field_simp]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one)) (by positivity)
  have hzero := E396Window.fejer_mixed_of_orth hH hp hs x hx horth
    (fun i _ z => e396_cut01 C (x.val i z)) (fun _ _ _ => e396_cut01_bound hC _)
  have hzero' := hzero.const_mul (C ^ (2^d-1))
  rw [mul_zero] at hzero'
  filter_upwards [hp,hm,hzero'.eventually (gt_mem_nhds (half_pos hε))] with i hi hi' hsmall'
  have hn : 0 ≤ w.avg i (e396_fejer (Fin d) (H i) (fun _ => x.val i)) := by
    rw [← map_zero (w.avg i)]
    exact w.mono i fun n => e396_fejer_nonneg (Fin d) hi (x.val i) n
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  have hu := e396_fejer_cut (Fin d) hi (w.avg i) (w.mono i) (x.val i) M C hC
    (by simpa only [Fintype.card_fin,Nat.cast_mul] using hi')
  rw [Fintype.card_fin] at hu
  exact hu.trans_lt ((add_lt_add_of_lt_of_le hsmall' hsmall).trans_eq (add_halves ε))

end
end

                 
section
open Filter Topology Finset
open scoped BigOperators

section

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_fejer_nonroot (H : ℕ) (g : ℤ → ℝ) (n : ℤ) : ℝ :=
  𝔼 x : ι → Ico (0:ℤ) H, e396_interval_dual univ H
    (fun T z => g (z - ∑ i ∈ T, (x i).val)) n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_nonroot_bound (H : ℕ) (g : ℤ → ℝ) (hg : ∀ n, |g n| ≤ 1) (n : ℤ) :
    |e396_fejer_nonroot ι H g n| ≤ 1 := by
  by_cases h : Nonempty (ι → Ico (0:ℤ) H)
  · refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
    exact fun x _ => e396_dual_le_one _ _ _ (fun T z => hg _) n
  · have : IsEmpty (ι → Ico (0:ℤ) H) := not_nonempty_iff.mp h
    simp [e396_fejer_nonroot]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fejer_mixed_eq (H : ℕ) (f g : ℤ → ℝ) (n : ℤ) :
    e396_fejer ι H (fun T z => if T = ∅ then f z else g z) n =
      𝔼 u : ι → Ico (0:ℤ) H, f (n + ∑ j, (u j).val) *
        e396_interval_dual univ H (fun T z => g (z - ∑ j ∈ T, (u j).val))
          (n + ∑ j, (u j).val) := by
  rw [e396_fejer_dual]
  apply Finset.expect_congr rfl
  intro u _
  rw [ite_eq_left rfl]
  congr 1
  unfold e396_interval_dual
  apply Finset.expect_congr rfl
  intro v _
  apply Finset.prod_congr rfl
  intro T hT
  exact ite_eq_right (mem_erase.mp hT).1

end

section

variable {w : E396Window} {d : ℕ} {R : (ℕ → ℕ) → Prop} {H : ℕ → ℕ}
    (g : w.A) (hg : ∀ i n, |g.val i n| ≤ 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.fejerDual (w : E396Window) (d : ℕ) (H : ℕ → ℕ)
    (g : w.A) (hg : ∀ i n, |g.val i n| ≤ 1) : w.A :=
  ⟨fun i => e396_fejer_nonroot (Fin d) (H i) (g.val i),
   w.bdd 1 (fun i n => e396_fejer_nonroot_bound _ _ _ (hg i) n)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.fejerDual_bound (d : ℕ) (H : ℕ → ℕ) (i : ℕ) (n : ℤ) :
    |(w.fejerDual d H g hg).val i n| ≤ 1 :=
  e396_fejer_nonroot_bound _ _ _ (hg i) n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.fejerDual_mem (hH : R H) (hp : ∀ᶠ i in w.base, 0 < H i) :
    w.fejerDual d H g hg ∈ w.tests d R := by
  apply E396Window.mem_tests_of_orth (E396Window.fejerDual_bound g hg d H)
  intro x horth
  refine tendsto_nhds_unique (w.limit _) (Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  filter_upwards [hp,w.uniform_dual d R H hH x horth (ε/2) (half_pos hε)] with i hi hu
  have : Nonempty (Ico (0:ℤ) (H i)) := ⟨⟨0,by simp [hi]⟩⟩
  change dist (w.avg i (fun n => x.val i n * e396_fejer_nonroot (Fin d) (H i) (g.val i) n)) 0 < ε
  simp only [Real.dist_eq,sub_zero,e396_fejer_nonroot,Finset.mul_expect,e396_map_expect]
  refine ((abs_expect_le _ _).trans (expect_le univ_nonempty
    (a := ε/2) ?_)).trans_lt (half_lt_self hε)
  exact fun u _ => hu _ (fun T z => hg i _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.fejerEnergy (w : E396Window) (d : ℕ) (H : ℕ → ℕ)
    (g : w.A) (hg : ∀ i n, |g.val i n| ≤ 1) : ℝ :=
  w.E (g * w.fejerDual d H g hg)

variable [NeZero d]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.fejerDual_limit (hp : ∀ᶠ i in w.base, 0 < H i)
    (hs : w.shortStable (fun i => d * H i)) (x : w.A)
    (hx : w.shortMoments (fun i => d * H i) x) :
    Tendsto (fun i => w.avg i (e396_fejer (Fin d) (H i)
      (fun T n => if T = ∅ then x.val i n else g.val i n)))
      w.base (𝓝 (w.E (x * w.fejerDual d H g hg))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/3
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hp,hs.test x hx η hη,
    Metric.tendsto_nhds.mp (w.limit (x * w.fejerDual d H g hg)) η hη] with i hi ht hlim
  have : Nonempty (Ico (0:ℤ) (H i)) := ⟨⟨0,by simp [hi]⟩⟩
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt ?_ hlim).trans
    (show η + η < ε by unfold η; linarith))
  change dist (w.avg i (fun n => e396_fejer (Fin d) (H i)
      (fun T z => if T = ∅ then x.val i z else g.val i z) n))
    (w.avg i (fun n => x.val i n * e396_fejer_nonroot (Fin d) (H i) (g.val i) n)) ≤ η
  simp only [Real.dist_eq,e396_fejer_mixed_eq,e396_fejer_nonroot,Finset.mul_expect,e396_map_expect,
    ← Finset.expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro u _
  have hm : (∑ j, (u j).val) ∈ Ico (0:ℤ) ((d * H i:ℕ):ℤ) := by
    simpa only [Fintype.card_fin,Nat.cast_mul] using e396_fejer_shift_mem u
  exact ht _ hm _ (e396_dual_le_one _ _ _ (fun T z => hg i _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.fejerEnergy_limit (hp : ∀ᶠ i in w.base, 0 < H i)
    (hs : w.shortStable (fun i => d * H i)) :
    Tendsto (fun i => w.avg i (e396_fejer (Fin d) (H i)
      (fun _ => g.val i))) w.base (𝓝 (w.fejerEnergy d H g hg)) := by
  simpa only [ite_self,E396Window.fejerEnergy] using E396Window.fejerDual_limit g hg hp hs g
    (w.shortMoments_bdd _ g ⟨1,hg⟩)

end
end

               
section
open Filter Topology Finset Function

variable {w : E396Window} {B : ℕ → ℕ}

                                                                        
                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.shortStable_mul (hw : w.harmonic B) (h : lowDigitLong id B)
    (d : ℕ) (H : ℕ → ℕ) (hH : ∀ᶠ X in w.base, H X ≤ X) :
    w.shortStable (fun X => d * H X) := by
  intro ε hε
  have ht := (h.const_div_atTop (2*(d:ℝ))).eventually (gt_mem_nhds hε)
  filter_upwards [hw, hH, w.cofinal (eventually_gt_atTop 0), w.cofinal h.le,
    w.cofinal ht] with X hwX hHX hX hXY hc b hb F hF
  let f (n : ℕ) := F n
  let W := lowDigitWeightAB X (B X) X
  have hW : 0 ≤ W := lowDigitWeightAB_nonneg _ _ _
  have hs : ∀ j : ℕ, |lowDigitRAvg X (B X) f - lowDigitRAvg X (B X) (fun n => f (n+j))| ≤
      j * (2 * W) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      refine (abs_sub_le _ (lowDigitRAvg X (B X) (fun n => f (n+j))) _).trans (add_le_add ih ?_)
      simpa only [add_assoc, add_comm 1 j] using
        e396_harm_shift_step hX hXY (fun n => f (n+j)) (fun _ => hF _)
  obtain ⟨hb₀,hb₁⟩ := mem_Ico.mp hb
  have hu : b.toNat ≤ d*X := (show b.toNat ≤ d * H X by omega).trans (Nat.mul_le_mul_left d hHX)
  have he := (hs b.toNat).trans (mul_le_mul_of_nonneg_right
    (show (b.toNat:ℝ) ≤ d*X by exact_mod_cast hu) (by positivity))
  rw [hwX,hwX,abs_sub_comm]
  simp only [f,Nat.cast_add,Int.toNat_of_nonneg hb₀] at he
  refine he.trans ((le_of_eq ?_).trans hc.le)
  simp only [W, lowDigitWeightAB, id_eq]
  have hX' : (X:ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc, ← mul_div_assoc]
  congr 1
  field_simp

                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.orth_of_fejer (hw : w.harmonic B) (h : lowDigitLong id B)
    (d : ℕ) [Nontrivial (Fin d)] (H L : ℕ → ℕ) (hL : Tendsto L w.base atTop)
    (hLH : ∀ᶠ X in w.base, L X ≤ 2*H X) (hH : ∀ᶠ X in w.base, H X ≤ X)
    (x : w.A) (hx : w.shortMoments H x)
    (hc : Tendsto (fun X => w.avg X (e396_fejer (Fin d) (L X) (fun _ => x.val X)))
      w.base (𝓝 0)) (z : w.A) (hz : z ∈ w.tests d (fun a => a=H)) :
    w.E (x*z) = 0 := by
  obtain ⟨M,hM⟩ := hx 2
  have ht := hw.fejer_marginal h d (fun _ => {1}) ⟨1,by simp⟩ H hH
    (fun X _ => L X)
    (fun a => (hL.eventually (eventually_ge_atTop a)).mono fun _ ha _ _ => ha)
    (hLH.mono fun _ ha _ _ => ha) (fun X _ => x.val X)
    ⟨M,hM.mono fun _ ha _ _ => ha⟩ (by simpa using hc) z hz
  simp only [sum_singleton,Nat.cast_one,inv_one,one_mul] at ht
  exact abs_eq_zero.mp (tendsto_nhds_unique (w.limit (x*z)).abs ht)



                                                                      
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.tests_nest_two (hw : w.harmonic B) (h : lowDigitLong id B)
    (d : ℕ) [Nontrivial (Fin d)] (H L : ℕ → ℕ) (hL : Tendsto L w.base atTop)
    (hLH : ∀ᶠ X in w.base, L X ≤ 2*H X) (hH : ∀ᶠ X in w.base, H X ≤ X) :
    w.tests d (fun a => a=H) ≤ w.tests d (fun a => a=L) := by
  have : NeZero d := ⟨(Nat.zero_le _ |>.trans_lt (Classical.arbitrary (Fin d)).isLt).ne'⟩
  have hs : w.shortStable (fun X => d * L X) := by
    have hu := hw.shortStable_mul h (d*2) H hH
    intro ε hε
    filter_upwards [hLH,hu ε hε] with X hle hX b hb
    apply hX b
    apply Ico_subset_Ico le_rfl _ hb
    rw [mul_assoc]
    exact_mod_cast Nat.mul_le_mul_left d hle
  have hd : w.duals d (fun a => a=H) ≤ w.tests d (fun a => a=L) := by
    apply Algebra.adjoin_le
    intro z hz
    obtain ⟨s,T,g,hT,hg,he⟩ := (show w.Dual d (fun a => a=H) z from hz)
    have hz' : z ∈ w.tests d (fun a => a=H) :=
      (show w.Dual d (fun a => a=H) z from hz).test
    have hb (X n) : |z.val X n| ≤ 1 := by
      rw [he]
      exact e396_dual_le_one _ _ _ (hg X) _
    obtain ⟨y,hy,hy',ho⟩ := E396Window.test_project_signed (ν := 1) (d := d)
      (R := fun a => a=L) (V := z) hb (by simp)
    have hb' : w.bounded (z-y) := by
      refine ⟨2,fun X n => ?_⟩
      exact (abs_sub _ _).trans ((add_le_add (hb X n) (hy' X n)).trans (by norm_num))
    have hc := E396Window.fejer_of_orth (R := fun a => a=L) (H := L) rfl (hL.eventually (eventually_gt_atTop 0))
      hs (z-y) (w.shortMoments_bdd _ _ hb') ho
    have hu := hw.orth_of_fejer h d H L hL hLH hH (z-y) (w.shortMoments_bdd _ _ hb') hc z hz'
    have hzero : w.E ((z-y)^2) = 0 := by
      rw [sq,mul_sub,map_sub,hu,ho y hy,sub_zero]
    apply w.test_closed _ (w.duals_bdd d _) z ⟨1,hb⟩
    exact fun _ hε => ⟨y,hy,hzero.trans_lt hε⟩
  intro z hz
  apply w.test_closed _ (w.duals_bdd d _) z hz.1
  intro ε hε
  obtain ⟨y,hy,he⟩ := hz.2 ε hε
  exact ⟨y,hd hy,he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.tests_nest (hw : w.harmonic B) (h : lowDigitLong id B)
    (d : ℕ) [Nontrivial (Fin d)] (H L : ℕ → ℕ) (hL : Tendsto L w.base atTop)
    (hLH : ∀ᶠ X in w.base, L X ≤ H X) (hH : ∀ᶠ X in w.base, H X ≤ X) :
    w.tests d (fun a => a=H) ≤ w.tests d (fun a => a=L) :=
  hw.tests_nest_two h d H L hL (hLH.mono fun _ hle => by omega) hH
end

                
section
                                                     
open Finset Filter Topology
open scoped BigOperators
noncomputable section

                                                                         
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389_fejer_close (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : ℕ} (hH : 0 < H)
    (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A) (h1 : A 1 = 1)
    (f g : ℤ → ℝ) (hf : ∀ z, |f z| ≤ 1) (hg : ∀ z, |g z| ≤ 1)
    {η : ℝ} (hη : 0 < η)
    (hs : ∀ t ∈ Ico (0:ℤ) (Fintype.card ι * H), ∀ F : ℤ → ℝ, (∀ n, |F n| ≤ 1) →
      |A (fun n => F (n+t)) - A F| ≤ η) :
    |A (e396_fejer ι H (fun _ => f)) - A (e396_fejer ι H (fun _ => g))| ≤
      (2:ℝ) ^ Fintype.card ι * (3 * η + η⁻¹ * A (fun n => (f n - g n)^2)) := by
  let D := fun n => |f n - g n|
  let V := fun n => (f n - g n)^2
  have hd (n : ℤ) : D n ≤ 2 := (abs_sub _ _).trans (by linarith [hf n,hg n])
  have hd' : A D ≤ η + η⁻¹ * A V := by
    have hu : D ≤ η • (1 : ℤ → ℝ) + η⁻¹ • V := by
      intro n
      change |f n - g n| ≤ η * 1 + η⁻¹ * (f n - g n)^2
      rw [mul_one, ← div_eq_inv_mul, ← sub_le_iff_le_add', le_div_iff₀ hη]
      nlinarith [sq_nonneg (|f n - g n| - η), sq_abs (f n - g n),abs_nonneg (f n - g n)]
    simpa only [map_add,map_smul,h1,smul_eq_mul,mul_one] using hA hu
  have ht (t : ℤ) (ht : t ∈ Ico (0:ℤ) (Fintype.card ι * H)) :
      A (fun n => D (n+t)) ≤ 3 * η + η⁻¹ * A V := by
    let T := fun n => D (n+t)
    have hbb : ∀ n, |(((2:ℝ)⁻¹ • D : ℤ → ℝ) n)| ≤ 1 := by
      intro n
      change |(2:ℝ)⁻¹ * D n| ≤ 1
      rw [abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),abs_of_nonneg (show 0 ≤ D n from abs_nonneg _)]
      linarith [hd n]
    have hu := (abs_le.mp (hs t ht _ hbb)).2
    change A ((2:ℝ)⁻¹ • T) - A ((2:ℝ)⁻¹ • D) ≤ η at hu
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hu
    change A T ≤ _
    linarith
  have : Nonempty (Ico (0:ℤ) H) := ⟨⟨0,by simp [hH]⟩⟩
  unfold e396_fejer
  simp only [e396_map_expect, ← Finset.expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro x _
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro y _
  let t (T : Finset ι) := ∑ i, (e396_box_corner x y T i).val
  rw [← map_sub]
  refine (e396_linear_abs A hA _).trans ?_
  have hu : A (∑ T : Finset ι, fun n => D (n+t T)) ≤
      ∑ _ : Finset ι, (3 * η + η⁻¹ * A V) := by
    rw [map_sum]
    exact sum_le_sum (fun T _ => ht (t T) (e396_fejer_shift_mem _))
  simp only [sum_const,card_univ,Fintype.card_finset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hu
  refine le_trans (hA ?_) hu
  intro n
  rw [Finset.sum_apply]
  exact e396_prod_diff univ (fun T => f (n+t T)) (fun T => g (n+t T))
    (fun _ => hf _) (fun _ => hg _)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389Small_coeff {D r : ℝ} (hr : 0 < r) (h : ∀ η : ℝ, 0 < η → D ≤ r * η) :
    D ≤ 0 := by
  by_contra! hD
  have hh := h (D/2/r) (by positivity)
  rw [mul_div_cancel₀ _ hr.ne'] at hh
  linarith

variable {w : E396Window} {d : ℕ} [NeZero d] {H : ℕ → ℕ}

                                                                        
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.fejerEnergy_congr (f g : w.A)
    (hf : ∀ i n, |f.val i n| ≤ 1) (hg : ∀ i n, |g.val i n| ≤ 1)
    (hp : ∀ᶠ X in w.base, 0 < H X) (hs : w.shortStable (fun i => d * H i))
    (hfg : w.E ((f-g)^2) = 0) :
    w.fejerEnergy d H f hf = w.fejerEnergy d H g hg := by
  have hl := ((E396Window.fejerEnergy_limit f hf hp hs).sub
    (E396Window.fejerEnergy_limit g hg hp hs)).abs
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm ?_ (abs_nonneg _)
  apply e389Small_coeff (r := (2:ℝ)^d * 3) (by positivity)
  intro η hη
  have hr := ((((w.limit ((f-g)^2)).const_mul η⁻¹).const_add (3*η)).const_mul ((2:ℝ)^d))
  rw [hfg, mul_zero, add_zero, ← mul_assoc] at hr
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [hp,hs η hη] with X hX hu
  have ht := e389_fejer_close (Fin d) hX (w.avg X) (w.mono X) (w.norm X)
    (f.val X) (g.val X) (hf X) (hg X) hη (by simpa only [Fintype.card_fin,Nat.cast_mul] using hu)
  rw [Fintype.card_fin] at ht
  exact ht


                      
end
end

               
section
                                              
open Finset Filter Topology
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389_fejer_ratio {d s h C : ℕ} {η : ℝ} (hη : 0 < η) (hh : 0 < h)
    (hC : 4 * (d:ℝ) / η ≤ C) (hCs : C*s ≤ h) :
    2 * ((d:ℝ) * (2 * s / h)) ≤ η := by
  have hc := (div_le_iff₀ hη).mp hC
  have hh' : (C:ℝ)*s ≤ h := by exact_mod_cast hCs
  have hf := (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg s)).trans
    (show (C:ℝ)*η*s ≤ h*η by simpa only [mul_right_comm _ η] using
      mul_le_mul_of_nonneg_right hh' hη.le)
  field_simp
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389_fejer_prime (d : ℕ) [NeZero d] {h H s : ℕ} (hh : 0 < h) (hs : 0 < s)
    (A : (ℤ → ℝ) →ₗ[ℝ] ℝ) (hA : Monotone A) (h1 : A 1 = 1)
    (f g : ℤ → ℝ) (hf : ∀ z, |f z| ≤ 1) (hg : ∀ z, |g z| ≤ 1)
    {η : ℝ} (hη : 0 < η)
    (hst : ∀ t ∈ Ico (0:ℤ) ((d*h:ℕ):ℤ), ∀ F : ℤ → ℝ, (∀ n, |F n| ≤ 1) →
      |A (fun n => F (n+t)) - A F| ≤ η)
    (hr : 2 * ((d:ℝ) * (2 * s / h)) ≤ η) :
    A (e396_fejer (Fin d) h (fun _ => f)) - A (e396_fejer (Fin d) H (fun _ => f)) ≤
      (3*(2:ℝ)^d+2)*η + (2^d*η⁻¹)*A (fun n => (f n - g n)^2) +
      |A (e396_fejer (Fin d) s (fun _ => g)) - A (e396_fejer (Fin d) H (fun _ => f))| := by
  have hst' : ∀ t ∈ Ico (0:ℤ) (Fintype.card (Fin d) * h),
      ∀ F : ℤ → ℝ, (∀ n, |F n| ≤ 1) → |A (fun n => F (n+t)) - A F| ≤ η := by
    simpa only [Fintype.card_fin,Nat.cast_mul] using hst
  have hcl := (abs_le.mp (e389_fejer_close (Fin d) hh A hA h1 f g hf hg hη hst')).2
  have hm := e396_fejer_mono (Fin d) hh hs A hA h1 g hg η hη.le hst'
  rw [Fintype.card_fin] at hcl hm
  have hb := le_abs_self
    (A (e396_fejer (Fin d) s (fun _ => g)) - A (e396_fejer (Fin d) H (fun _ => f)))
  linarith only [hcl,hm,hb,hr]


variable {w : E396Window} {P : ℕ → Finset ℕ}
    {B H h M : ℕ → ℕ} {d : ℕ} [NeZero d]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389_larger_length {u : Filter ℕ}
    (hh : Tendsto h u atTop) (hle : ∀ᶠ X in u, h X ≤ H X) :
    Tendsto H u atTop :=
  tendsto_atTop.2 (fun a =>
    ((hh.eventually_ge_atTop a).and hle).mono (fun _ hx => hx.1.trans hx.2))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e389_short_length {u : Filter ℕ} (d : ℕ) (hH : Tendsto H u atTop)
    (hsmall : ∀ᶠ X in u, H X ^ 4 ≤ X) :
    ∀ᶠ X in u, d * H X ≤ X := by
  filter_upwards [hH.eventually_ge_atTop d,hH.eventually_gt_atTop 0,hsmall] with X hd hh hx
  calc
    _ ≤ H X * H X := Nat.mul_le_mul_right _ hd
    _ = H X ^ 2 := (sq _).symm
    _ ≤ H X ^ 4 := Nat.pow_le_pow_right hh (by decide)
    _ ≤ _ := hx

                                                                     
                                                                      
                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.fejerEnergy_sampled
    (hp : w.PrimeBand P) (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hL : 0 < w.E (hp.array hw hB))
    (hh : Tendsto h w.base atTop) (hle : ∀ᶠ X in w.base, h X ≤ H X)
    (hsmall : ∀ᶠ X in w.base, H X ^ 4 ≤ X)
    (hratio : ∀ C : ℕ, ∀ᶠ X in w.base, ∀ q ∈ P X, C * ((H X - 1)/q + 1) ≤ h X)
    (f : w.A) (hf : ∀ i n, |f.val i n| ≤ 1)
    (hst : Tendsto (fun X => ∑ q ∈ P X, (q:ℝ)⁻¹ *
      w.avg X (fun n => (f.val X n - f.val X (q*n))^2)) w.base (𝓝 0))
    (hgrid : Tendsto (fun X => ∑ q ∈ P X, (q:ℝ)⁻¹ *
      |w.avg X (e396_fejer (Fin d) ((H X-1)/q+1) (fun _ n => f.val X (q*n))) -
       w.avg X (e396_fejer (Fin d) (H X) (fun _ => f.val X))|) w.base (𝓝 0)) :
    w.fejerEnergy d h f hf ≤ w.fejerEnergy d H f hf := by
  have hH := e389_larger_length hh hle
  have hshort := e389_short_length d hH hsmall
  have hhshort := (hle.and hshort).mono (fun _ he => (Nat.mul_le_mul_left d he.1).trans he.2)
  have ss := hw.shortStable hB (fun X => d * h X) hhshort
  have sh := hw.shortStable hB (fun X => d * H X) hshort
  have th := E396Window.fejerEnergy_limit f hf (hh.eventually_gt_atTop 0) ss
  have tH := E396Window.fejerEnergy_limit f hf (hH.eventually_gt_atTop 0) sh
  have tm := hp.mass_tendsto hw hB
  have tl := tm.mul (th.sub tH)
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ hL
  apply e389Small_coeff (r := w.E (hp.array hw hB) * (3*(2:ℝ)^d+2)) (by positivity)
  intro η hη
  obtain ⟨C,hC⟩ := exists_nat_gt (4*(d:ℝ)/η)
  have tr := ((tm.mul_const ((3*(2:ℝ)^d+2)*η)).add
    (hst.const_mul ((2:ℝ)^d * η⁻¹))).add hgrid
  rw [mul_zero,add_zero,add_zero,← mul_assoc] at tr
  refine le_of_tendsto_of_tendsto tl tr ?_
  filter_upwards [hh.eventually_gt_atTop 0,ss η hη,hratio C] with X hX hu hr
  dsimp only [e396_pmass]
  rw [sum_mul, sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro q hq
  rw [mul_left_comm ((2:ℝ)^d*η⁻¹), ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact e389_fejer_prime d hX (Nat.succ_pos _) (w.avg X) (w.mono X) (w.norm X)
    (f.val X) (fun n => f.val X (q*n)) (hf X) (fun _ => hf X _) hη hu
    (e389_fejer_ratio hη hX hC.le (hr q hq))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.fejerCenter_bound {G : w.A} {μ : ℝ} (hb : 0 ≤ G ∧ G ≤ 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) (X : ℕ) (n : ℤ) :
    |(G - μ • (1:w.A)).val X n| ≤ 1 := by
  have hh : G.val X n ≤ 1 := hb.2 X n
  have hl : 0 ≤ G.val X n := hb.1 X n
  change |G.val X n - μ * 1| ≤ 1
  rw [abs_le]
  constructor <;> linarith [hμ.1,hμ.2]

                                                                      
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.fejerEnergy_step [Nontrivial (Fin d)]
    (hp : w.PrimeBand P) (hw : w.harmonic B) (hB : lowDigitLong id B)
    (hL : 0 < w.E (hp.array hw hB))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ q ∈ P X, q ≤ M X)
    (hh : Tendsto h w.base atTop) (hle : ∀ᶠ X in w.base, h X ≤ H X)
    (hsmall : ∀ᶠ X in w.base, H X ^ 4 ≤ X)
    (hratio : ∀ C : ℕ, ∀ᶠ X in w.base, ∀ q ∈ P X, C * ((H X - 1)/q + 1) ≤ h X)
    {G : w.A} (hG : G ∈ w.tests d (fun L => L = H)) (hb : 0 ≤ G ∧ G ≤ 1)
    (he : w.E (G * hp.sample hw hB G hb) = w.E (G^2))
    {μ : ℝ} (hμ : 0 ≤ μ ∧ μ ≤ 1)
    (hgrid : let f := G - μ • (1:w.A);
      Tendsto (fun X => ∑ q ∈ P X, (q:ℝ)⁻¹ *
        |w.avg X (e396_fejer (Fin d) ((H X-1)/q+1) (fun _ n => f.val X (q*n))) -
         w.avg X (e396_fejer (Fin d) (H X) (fun _ => f.val X))|) w.base (𝓝 0)) :
    w.fejerEnergy d h (G - μ • (1:w.A)) (E396Window.fejerCenter_bound hb hμ) ≤
      w.fejerEnergy d H (G - μ • (1:w.A)) (E396Window.fejerCenter_bound hb hμ) := by
  refine hp.fejerEnergy_sampled hw hB hL hh hle hsmall hratio _ _ ?_ hgrid
  have ht := hp.stationary_square hw hB hL hsize hM (e389_larger_length hh hle) hG hb he
  refine ht.congr (fun X => sum_congr rfl ?_)
  intro p _
  congr 2
  funext n
  change (G.val X (p*n) - G.val X n)^2 =
    (G.val X n - μ * 1 - (G.val X (p*n) - μ * 1))^2
  rw [sub_sub_sub_cancel_right, sub_sq_comm]


                      
end
end

                 
section
open Filter Topology Finset

variable {w : E396Window} {A : ℕ → Finset ℕ} {B M : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.mul_null_of_nonneg (w : E396Window) (a t : w.A)
    (ht : 0 ≤ t) (he : w.E t = 0) : w.E (a*t) = 0 := by
  let F : w.A →ₗ[ℝ] ℝ := w.E.comp (LinearMap.mulRight ℝ t)
  have hp (x : w.A) : 0 ≤ F (x^2) := by
    change 0 ≤ w.E (x^2*t)
    simpa using w.E_mono (mul_nonneg (w.sq_nonneg x) ht)
  have hh := erdos389_entropy_cauchy F hp a 1
  have he' : F 1 = 0 := by change w.E (1*t) = 0; rwa [one_mul]
  rw [mul_one,one_pow,he',mul_zero] at hh
  exact eq_zero_of_pow_eq_zero (le_antisymm hh (Erdos389Aux.rootSqNonnegative _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.sq_congr_of_null (w : E396Window) {x y : w.A}
    (hxy : w.E ((x-y)^2) = 0) : w.E (x^2) = w.E (y^2) := by
  have hu := w.E_cs (x-y) (x+y)
  rw [show (x-y)*(x+y) = x^2-y^2 by ring,map_sub,hxy,zero_mul] at hu
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm hu (Erdos389Aux.rootSqNonnegative _)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.unit_sub_sq (w : E396Window) (z z' : w.A)
    (hz : 0 ≤ z ∧ z ≤ 1) (hz' : 0 ≤ z' ∧ z' ≤ 1) :
    0 ≤ (z-z')^2 ∧ (z-z')^2 ≤ 1 := by
  refine ⟨w.sq_nonneg _,?_⟩
  intro i n
  change (z.val i n - z'.val i n)^2 ≤ (1:ℝ)
  have h0 : 0 ≤ z.val i n := hz.1 i n
  have h1 : z.val i n ≤ 1 := hz.2 i n
  have h0' : 0 ≤ z'.val i n := hz'.1 i n
  have h1' : z'.val i n ≤ 1 := hz'.2 i n
  nlinarith only [mul_nonneg (by linarith : 0 ≤ 1 + z.val i n - z'.val i n)
    (by linarith : 0 ≤ 1 - z.val i n + z'.val i n)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_sub_sq (ha : w.PrimeBand A) (hw : w.harmonic B)
    (h : lowDigitLong id B) (z z' : w.A) (hz : 0 ≤ z ∧ z ≤ 1) (hz' : 0 ≤ z' ∧ z' ≤ 1) :
    (ha.sample hw h z hz - ha.sample hw h z' hz')^2 ≤
      ((w.E (ha.array hw h))⁻¹ • ha.array hw h) *
      ha.sample hw h ((z-z')^2) (w.unit_sub_sq z z' hz hz') := by
  intro X n
  change ((ha.sample hw h z hz).val X n - (ha.sample hw h z' hz').val X n)^2 ≤
    ((w.E (ha.array hw h))⁻¹ * (e396_pcount A X n:ℝ)) *
      (ha.sample hw h ((z-z')^2) (w.unit_sub_sq z z' hz hz')).val X n
  rw [ha.sample_apply,ha.sample_apply,ha.sample_apply,
    ← sum_filter,← sum_filter,← sum_filter,← mul_sub,← sum_sub_distrib,mul_pow]
  let s := (A X).filter (fun p : ℕ => (p:ℤ) ∣ n)
  let f (p : ℕ) := z.val X (n/p) - z'.val X (n/p)
  have he : (∑ p ∈ s, f p)^2 ≤ (s.card:ℝ) * ∑ p ∈ s, f p ^ 2 := sq_sum_le_card_mul_sum_sq
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity)) ?_
  simp only [s,e396_pcount,f,Subalgebra.coe_pow,Subalgebra.coe_sub,Pi.pow_apply,Pi.sub_apply]
  exact le_of_eq (by ring)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_congr (ha : w.PrimeBand A) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hA : 0 < w.E (ha.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ A X, p ≤ M X)
    (z z' : w.A) (hz : 0 ≤ z ∧ z ≤ 1) (hz' : 0 ≤ z' ∧ z' ≤ 1)
    (hzz : w.E ((z-z')^2) = 0) :
    w.E ((ha.sample hw h z hz - ha.sample hw h z' hz')^2) = 0 := by
  refine le_antisymm ((w.E_mono (ha.sample_sub_sq hw h z z' hz hz')).trans_eq ?_) (w.E_sq _)
  apply w.mul_null_of_nonneg
  · exact (ha.sample_bounds hw h _ _).1
  · rw [ha.E_sample hw h _ _ hA hsize hM,hzz]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.off_congr (ha : w.PrimeBand A) (hw : w.harmonic B)
    (h : lowDigitLong id B) (hA : 0 < w.E (ha.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ A X, p ≤ M X)
    (z z' : w.A) (hz : 0 ≤ z ∧ z ≤ 1) (hz' : 0 ≤ z' ∧ z' ≤ 1)
    (hzz : w.E ((z-z')^2) = 0) :
    w.E (ha.off hw h z hz) = w.E (ha.off hw h z' hz') := by
  have he := ha.sample_congr hw h hA hsize hM z z' hz hz' hzz
  rw [off,off,map_sub,map_sub,map_smul,map_smul,w.sq_congr_of_null he,
    ha.E_sample hw h (z^2) _ hA hsize hM,ha.E_sample hw h (z'^2) _ hA hsize hM,
    w.sq_congr_of_null hzz]
end

              
section
open Filter Topology Finset

variable {w : E396Window} {B M H L : ℕ → ℕ} {P : ℕ → Finset ℕ}
    {d : ℕ} {x y : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.boxGrid (w : E396Window) (d : ℕ) (H L : ℕ → ℕ) (P : ℕ → Finset ℕ) :=
  ∀ z ∈ w.duals d (fun a => a=L), ∀ b ∈ w.duals d (fun a => a=H), ∀ A : ℝ,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X in w.base, ∀ n : ℤ,
      e396_grid_cube_error d (H X) (P X) A (z.val X) (b.val X) n ≤ ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.gridError (w : E396Window) (d : ℕ) (H : ℕ → ℕ)
    (P : ℕ → Finset ℕ) (A : ℝ) (X : ℕ) (z b : ℤ → ℝ) :=
  ∑ q ∈ P X, (q:ℝ)⁻¹ *
    |w.avg X (e396_fejer (Fin d) (e396_grid_length (H X) q)
      (fun _ n => e396_grid_difference_drop (P X) A z b q ((q:ℤ)*n))) -
     w.avg X (e396_fejer (Fin d) (H X)
      (fun _ => e396_grid_difference (P X) A z b))|

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Window.blockStep (w : E396Window) (B : ℕ → ℕ) (d : ℕ)
    (H L M : ℕ → ℕ) (P : ℕ → Finset ℕ) : Prop where
  hw : w.harmonic B
  long : lowDigitLong id B
  band : w.PrimeBand P
  pos : 0 < w.E (band.array hw long)
  size : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0)
  top : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X
  pow : ∀ᶠ X in w.base, ∀ p ∈ P X, p^(10*2^d) ≤ H X
  small : ∀ᶠ X in w.base, H X ^ 4 ≤ X
  growth : Tendsto L w.base atTop
  nested : ∀ᶠ X in w.base, L X ≤ H X
  ratio : ∀ C : ℕ, ∀ᶠ X in w.base, ∀ q ∈ P X, C * ((H X - 1)/q + 1) ≤ L X
  grid : w.boxGrid d H L P

variable (s : w.blockStep B d H L M P)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.blockStep.pos_mass (s : w.blockStep B d H L M P) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in w.base, c ≤ e396_pmass P X :=
  ⟨_,half_pos s.pos,
    (s.band.mass_tendsto s.hw s.long).eventually (le_mem_nhds (half_lt_self s.pos))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.blockStep.high (s : w.blockStep B d H L M P) : Tendsto H w.base atTop :=
  e389_larger_length s.growth s.nested

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.blockStep.ends (s : w.blockStep B d H L M P) :
    w.shortStable (fun X => d * H X) :=
  s.hw.shortStable s.long _ (e389_short_length d s.high s.small)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.blockStep.nest [Nontrivial (Fin d)] (s : w.blockStep B d H L M P) :
    w.tests d (fun a => a=H) ≤ w.tests d (fun a => a=L) :=
  s.hw.tests_nest s.long d H L s.growth s.nested (by
    simpa only [one_mul] using e389_short_length 1 s.high s.small)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.blockStep.disc [Nonempty (Fin d)] (s : w.blockStep B d H L M P)
    (x : w.A) (hx : x ∈ w.duals d (fun a => a=L))
    (y : w.A) (hy : y ∈ w.duals d (fun a => a=H)) (A : ℝ) :
    Tendsto (fun X => w.gridError d H P A X (x.val X) (y.val X)) w.base (𝓝 0) :=
  s.band.grid_fejer_change s.hw s.long s.pos_mass s.pow s.small s.size s.top
    (w.duals_bdd _ _ x hx) (w.duals_bdd _ _ y hy) A (s.grid x hx y hy A)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.null_pair (h : w.E ((x-y)^2) = 0) (z : w.A) :
    w.E (x*z) = w.E (y*z) := by
  have hc := w.E_cs (x-y) z
  rw [h,zero_mul,sub_mul,map_sub] at hc
  by_contra hn
  exact not_lt_of_ge hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.isEstimator.of_null {Z : Subalgebra ℝ w.A}
    (hZ : w.apClosed Z) (hx : x ∈ Z) (hy : 0 ≤ y ∧ y ≤ 1) (hxy : w.E ((x-y)^2) = 0) :
    w.isEstimator Z y := by
  refine ⟨hZ _ (w.unit_bdd _ hy) ?_,hy⟩
  intro ε hε
  refine ⟨x,hx,?_⟩
  rw [sub_sq_comm,hxy]
  exact hε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_zero (P : Finset ℕ) (u v : ℤ → ℝ) :
    e396_grid_difference P 0 u v = -v := by
  ext n
  simp [e396_grid_difference]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.blockStep.grid_mono [NeZero d] [Nontrivial (Fin d)]
    (s : w.blockStep B d H L M P)
    {G : w.A} (hG : G ∈ w.tests d (fun a => a=H)) (hb : 0 ≤ G ∧ G ≤ 1)
    (he : w.E (G * s.band.sample s.hw s.long G hb) = w.E (G^2))
    {μ : ℝ} (hμ : 0 ≤ μ ∧ μ ≤ 1) :
    w.fejerEnergy d L (G - μ • (1:w.A)) (E396Window.fejerCenter_bound hb hμ) ≤
      w.fejerEnergy d H (G - μ • (1:w.A)) (E396Window.fejerCenter_bound hb hμ) := by
  let D (X : ℕ) (u v : ℤ → ℝ) :=
    w.gridError d H P 0 X u (μ • (1:ℤ → ℝ)-v)
  let Z := w.duals d (fun a => a=H)
  have hd (u : w.A) (_hu : u ∈ Z) (v : w.A) (hv : v ∈ Z) :
      Tendsto (fun X => D X (u.val X) (v.val X)) w.base (𝓝 0) := by
    have hh := s.disc 0 (Subalgebra.zero_mem _) (μ • (1:w.A)-v)
      (Z.sub_mem (Z.smul_mem Z.one_mem _) hv) 0
    refine hh.congr fun X => ?_
    simp only [D,E396Window.gridError,e396_grid_difference_drop,e396_grid_zero,
      zero_mul,Subalgebra.coe_sub,Subalgebra.coe_smul,Subalgebra.coe_one,
      Pi.smul_apply,Pi.one_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul,neg_sub]
  have ha : w.approx Z G := hG.2
  obtain ⟨a,b,_,hb',_,hn,hdisc⟩ :=
    ha.pair ha (w.duals_bdd _ _) (w.duals_bdd _ _) hb hb D hd
  have ht := E396Window.isEstimator.of_null (w.test_closed _ (w.duals_bdd _ _)) hG hb' hn
  have hq := s.band.sample_congr s.hw s.long s.pos s.size s.top G b hb hb' hn
  have he' : w.E (b * s.band.sample s.hw s.long b hb') = w.E (b^2) := by
    rw [← w.sq_congr_of_null hn,← he, E396Window.null_pair hn, mul_comm b,
      mul_comm b, E396Window.null_pair hq]
  have hg := s.band.fejerEnergy_step s.hw s.long s.pos s.size s.top
    s.growth s.nested s.small s.ratio ht.1 hb' he' hμ
  have hh : w.E (((G-μ • (1:w.A))-(b-μ • (1:w.A))) ^ 2) = 0 := by
    rwa [sub_sub_sub_cancel_right]
  have hsl := s.hw.shortStable s.long (fun X => d * L X)
    ((s.nested.and (e389_short_length d s.high s.small)).mono
      fun _ hh => (Nat.mul_le_mul_left _ hh.1).trans hh.2)
  have hbk := E396Window.fejerCenter_bound hb' hμ
  rw [E396Window.fejerEnergy_congr _ _ _ hbk (s.growth.eventually_gt_atTop 0) hsl hh,
    E396Window.fejerEnergy_congr _ _ _ hbk (s.high.eventually_gt_atTop 0) s.ends hh]
  apply hg
  refine hdisc.congr fun X => ?_
  simp only [D,gridError,e396_grid_length,e396_grid_difference_drop,e396_grid_zero,
    zero_mul,sub_zero,Subalgebra.coe_sub,Subalgebra.coe_smul,
    Subalgebra.coe_one,Pi.smul_apply,Pi.one_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul,neg_sub]
end

              
section
open Filter Topology Finset

variable {w : E396Window} {B M H L : ℕ → ℕ} {P : ℕ → Finset ℕ}
    {d : ℕ} {x y : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.blockStep.grid_grow (s : w.blockStep B d H L M P) (a : ℕ) :
    ∀ᶠ X in w.base, ∀ q ∈ P X, a ≤ e396_grid_length (H X) q := by
  filter_upwards [s.pow,s.band.prime,s.band.grow a] with X he hp hq q h
  have hh : q*q ≤ H X := by
    rw [← sq]
    exact (Nat.pow_le_pow_right (hp q h).pos (by have := Nat.two_pow_pos d; omega :
      2 ≤ 10*2^d)).trans (he q h)
  have ht := Nat.lt_div_mul_add (a := H X - 1) (hp q h).pos
  have ht' : H X ≤ (e396_grid_length (H X) q)*q := by
    unfold e396_grid_length
    rw [Nat.add_mul,one_mul]
    omega
  exact (hq q h).le.trans (Nat.le_of_mul_le_mul_right (hh.trans ht') (hp q h).pos)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.compare_zero (hp : w.PrimeBand P)
    (hw : w.harmonic B) (h : lowDigitLong id B)
    {f : ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    (hu : Tendsto a w.base (𝓝 0))
    (hf : Tendsto (fun X => ∑ q ∈ P X, (q:ℝ)⁻¹ * |f X q - a X|) w.base (𝓝 0)) :
    Tendsto (fun X => ∑ q ∈ P X, (q:ℝ)⁻¹ * f X q) w.base (𝓝 0) := by
  have he : Tendsto (fun X => (∑ q ∈ P X, (q:ℝ)⁻¹ * f X q) -
      e396_pmass P X * a X) w.base (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hf)
    refine Eventually.of_forall fun X => ?_
    rw [Real.norm_eq_abs,e396_pmass,sum_mul,← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun q _ => ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)⁻¹)]
  simpa only [sub_add_cancel,mul_zero,zero_add] using he.add ((hp.mass_tendsto hw h).mul hu)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.blockStep.off_approx [NeZero d] [Nontrivial (Fin d)]
    (s : w.blockStep B d H L M P) {z b : w.A}
    (hz : w.isEstimator (w.tests d (fun a => a=L)) z)
    (hb : w.isEstimator (w.tests d (fun a => a=H)) b)
    (hproj : ∀ a ∈ w.tests d (fun T => T=H),
      w.E ((s.band.sample s.hw s.long z hz.2 - b)*a)=0)
    (hgrid : Tendsto (fun X => w.gridError d H P (w.E (s.band.array s.hw s.long))⁻¹
        X (z.val X) (b.val X)) w.base (𝓝 0)) :
    w.E (s.band.off s.hw s.long z hz.2) = w.E (b^2) := by
  let V := s.band.sample s.hw s.long z hz.2
  let A := (w.E (s.band.array s.hw s.long))⁻¹
  let f (X q : ℕ) (n : ℤ) := e396_grid_difference_drop (P X) A (z.val X) (b.val X) q
    ((q:ℤ)*n)
  let R (X q : ℕ) := e396_grid_length (H X) q
  have hh : ∀ᶠ X in w.base, L X ≤ X := by
    simpa only [one_mul] using
      (s.nested.and (e389_short_length 1 s.high s.small)).mono
        (fun _ hx => (Nat.mul_le_mul_left 1 hx.1).trans hx.2)
  have hc := E396Window.fejer_of_orth (R := fun T => T=H) rfl (s.high.eventually_gt_atTop 0)
    s.ends (V-b) (s.band.sample_sub_shortMoments s.hw s.long hz.2 hb.2 _) hproj
  have ha := s.band.compare_zero s.hw s.long
    (f := fun X q => w.avg X (e396_fejer (Fin d) (R X q) (fun _ => f X q))) hc hgrid
  have hr : ∀ᶠ X in w.base, ∀ q ∈ P X, R X q ≤ 2*L X := by
    filter_upwards [s.ratio 2] with X hx q hq
    have he : 2*R X q ≤ L X := hx q hq
    omega
  obtain ⟨K,hK⟩ := s.band.grid_harm_moment_all s.hw s.long A hz.1.1 hb.1.1 2
  have hf : ∀ᶠ X in w.base, ∀ q ∈ P X, ∀ t ∈ Ico (0:ℤ) (L X),
      w.avg X (fun n => |f X q (n+t)|^2) ≤ K :=
    hK.mono fun _ hk q hq t _ => hk q hq t
  have hu := s.hw.fejer_marginal s.long d P s.band.mass L hh R s.grid_grow hr f
    ⟨K,hf⟩ ha z hz.1
  rw [s.band.off_of_drop s.hw s.long s.size s.top z hz.2 b hb.2 s.pos hu]
  have h := hproj b hb.1
  rw [sub_mul,map_sub] at h
  rw [mul_comm,sq]
  exact sub_eq_zero.mp h

                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.blockStep.off_diag [NeZero d] [Nontrivial (Fin d)]
    (s : w.blockStep B d H L M P) (z : w.A)
    (hz : w.isEstimator (w.tests d (fun a => a=L)) z) (b : w.A)
    (hb : w.isEstimator (w.tests d (fun a => a=H)) b)
    (hproj : ∀ a ∈ w.tests d (fun T => T=H),
      w.E ((s.band.sample s.hw s.long z hz.2 - b)*a)=0) :
    w.E (s.band.off s.hw s.long z hz.2) = w.E (b^2) := by
  let A := (w.E (s.band.array s.hw s.long))⁻¹
  obtain ⟨z',b',hz',hb',hz₀,hb₀,hdisc⟩ :=
    E396Window.approx.pair hz.1.2 hb.1.2 (w.duals_bdd d _) (w.duals_bdd d _)
      hz.2 hb.2 (w.gridError d H P A) (fun u hu v hv => s.disc u hu v hv A)
  have hz₁ := E396Window.isEstimator.of_null (w.test_closed _ (w.duals_bdd _ _)) hz.1 hz' hz₀
  have hb₁ := E396Window.isEstimator.of_null (w.test_closed _ (w.duals_bdd _ _)) hb.1 hb' hb₀
  have hs := s.band.sample_congr s.hw s.long s.pos s.size s.top z z' hz.2 hz' hz₀
  rw [s.band.off_congr s.hw s.long s.pos s.size s.top z z' hz.2 hz' hz₀,
    w.sq_congr_of_null hb₀]
  refine s.off_approx hz₁ hb₁ ?_ hdisc
  intro u hu
  have he := hproj u hu
  rw [sub_mul,map_sub,E396Window.null_pair hs,E396Window.null_pair hb₀] at he
  rw [sub_mul,map_sub]
  exact he
end

                 
section
open Filter Topology

section

variable {w : E396Window} {Z : Subalgebra ℝ w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.E_three (w : E396Window) (a b c : w.A) :
    w.E ((a-c)^2) ≤ 2 * (w.E ((a-b)^2) + w.E ((b-c)^2)) := by
  have he : (a-c)^2 + (a-b-(b-c))^2 = (a-b)^2 + (a-b)^2 + ((b-c)^2 + (b-c)^2) := by
    ring
  have hh := congrArg w.E he
  simp only [map_add] at hh
  linarith only [hh,w.E_sq (a-b-(b-c))]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.estimate_complete (hZ : w.apClosed Z) (B : ℕ → w.A)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (hb : ∀ j, w.isEstimator Z (B j))
    (hpair : ∀ k j, w.E ((B k - B j)^2) < 16 * (e k + e j)) :
    ∃ G, w.isEstimator Z G ∧ ∀ j, w.E ((G-B j)^2) ≤ 16 * e j := by
  let R (k i : ℕ) := ∀ j ∈ Finset.range (k+1),
    w.avg i (((B k - B j)^2 : w.A).val i) < 16 * (e k + e j)
  have hr (k : ℕ) : ∀ᶠ i in w.base, R k i := by
    apply (eventually_all_finset _).mpr
    intro j _
    exact (w.limit _).eventually (gt_mem_nhds (hpair k j))
  obtain ⟨k,hk,hkR⟩ := w.diagonal R hr
  let f : ℕ → ℤ → ℝ := fun i => (B (k i)).val i
  have hf0 : 0 ≤ f := fun i => (show (0 : ℕ → ℤ → ℝ) ≤ (B (k i)).val from (hb (k i)).2.1) i
  have hf1 : f ≤ 1 := fun i => (show (B (k i)).val ≤ (1 : ℕ → ℤ → ℝ) from (hb (k i)).2.2) i
  let G : w.A := ⟨f,w.bdd (f := f) 1 (fun i n =>
    (abs_of_nonneg (show 0 ≤ f i n from hf0 i n)).le.trans (hf1 i n))⟩
  have hx : 0 ≤ G ∧ G ≤ 1 := ⟨hf0,hf1⟩
  have ht := he.comp hk
  have hG (j : ℕ) : w.E ((G-B j)^2) ≤ 16 * e j := by
    have hu := (ht.add_const (e j)).const_mul 16
    rw [zero_add] at hu
    refine le_of_tendsto_of_tendsto (w.limit _) hu ?_
    filter_upwards [hkR,hk.eventually (eventually_ge_atTop j)] with i hi hi'
    exact (hi j (Finset.mem_range.mpr (Nat.lt_succ_of_le hi'))).le
  refine ⟨G,⟨hZ G (w.unit_bdd G hx) ?_,hx⟩,hG⟩
  intro ε hε
  obtain ⟨j,hj⟩ := ((he.const_mul 16).eventually (gt_mem_nhds
    (by simpa using hε : 16*(0:ℝ) < ε))).exists
  exact ⟨B j,(hb j).1,(hG j).trans_lt hj⟩

                                                                          
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.weakHull (w : E396Window) (Z : Subalgebra ℝ w.A) (g : ℕ → w.A)
    (S : Set ℕ) (x : w.A) : Prop :=
  w.isEstimator Z x ∧ ∀ (z : w.A) (b : ℝ), (∀ n ∈ S, w.E (g n * z) ≤ b) → w.E (x*z) ≤ b

variable {g : ℕ → w.A} {S T : Set ℕ} {x y : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.weakHull.mono (hx : w.weakHull Z g S x) (h : S ⊆ T) :
    w.weakHull Z g T x :=
  ⟨hx.1,fun z b hb => hx.2 z b (fun n hn => hb n (h hn))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.weakHull.midpoint (hx : w.weakHull Z g S x)
    (hy : w.weakHull Z g S y) :
    w.weakHull Z g S ((1/2:ℝ) • x + (1 - 1/2:ℝ) • y) := by
  refine ⟨E396Window.convex hx.1 hy.1 (by norm_num) (by norm_num),?_⟩
  intro z b hb
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  linarith only [hx.2 z b hb,hy.2 z b hb]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.hullMin (w : E396Window) (Z : Subalgebra ℝ w.A)
    (g : ℕ → w.A) (S : Set ℕ) : ℝ :=
  sInf ((fun x => w.E (x^2)) '' {x | w.weakHull Z g S x})

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.weakHull.lower (hx : w.weakHull Z g S x) :
    w.hullMin Z g S ≤ w.E (x^2) := by
  refine csInf_le ⟨0,?_⟩ ⟨x,hx,rfl⟩
  rintro _ ⟨y,_,rfl⟩
  exact w.E_sq _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.weakHull.close (hx : w.weakHull Z g S x)
    (hy : w.weakHull Z g S y) {m e : ℝ} (hm : m - e < w.hullMin Z g S)
    (he : w.E (x^2) < m + e) (hf : w.E (y^2) < m + e) :
    w.E ((x-y)^2) < 8 * e := by
  have h := hm.trans_le (hx.midpoint hy).lower
  rw [show ((1/2:ℝ) • x + (1-1/2:ℝ) • y)^2 =
      (1/2:ℝ) • (x^2) + (1/2:ℝ) • (y^2) - (1/4:ℝ) • ((x-y)^2) by
        apply Subtype.ext
        ext t u
        simp only [Subalgebra.coe_add,Subalgebra.coe_sub,Subalgebra.coe_pow,Subalgebra.coe_smul,
          Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.pow_apply,smul_eq_mul]
        ring] at h
  simp only [map_sub,map_add,map_smul,smul_eq_mul] at h
  linarith only [h,he,hf]

end

section

variable {w : E396Window} {Z : Subalgebra ℝ w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.weak_refine (hZ : w.apClosed Z) (g : ℕ → w.A)
    (hg : ∀ i, w.isEstimator Z (g i)) :
    ∃ G, w.isEstimator Z G ∧ ∀ (z : w.A) (b : ℝ),
      (∀ᶠ i in w.base, w.E (g i * z) ≤ b) → w.E (G*z) ≤ b := by
  let D := w.hullMin Z g '' {S | S ∈ w.base}
  have hnon : D.Nonempty := ⟨_,Set.univ,univ_mem,rfl⟩
  have hn (S : Set ℕ) (hS : S ∈ w.base) : ∃ x, w.weakHull Z g S x := by
    obtain ⟨i,hi⟩ := Filter.nonempty_of_mem hS
    exact ⟨g i,hg i,fun z b hb => hb i hi⟩
  have hb : BddAbove D := by
    refine ⟨1,?_⟩
    rintro _ ⟨S,hS,rfl⟩
    obtain ⟨x,hx⟩ := hn S hS
    exact hx.lower.trans ((w.E_mono (pow_le_one₀ hx.1.2.1 hx.1.2.2)).trans (w.E_one.le))
  let m := sSup D
  have hr (S : Set ℕ) (hS : S ∈ w.base) (ε : ℝ) (hε : 0 < ε) :
      ∃ x, w.weakHull Z g S x ∧ w.E (x^2) < m + ε := by
    have hu : w.hullMin Z g S ≤ m := le_csSup hb ⟨S,hS,rfl⟩
    obtain ⟨x,hx⟩ := hn S hS
    unfold E396Window.hullMin at hu
    have hh : ((fun y => w.E (y^2)) '' {y | w.weakHull Z g S y}).Nonempty := ⟨_,x,hx,rfl⟩
    obtain ⟨_,⟨y,hy,rfl⟩,ht⟩ := exists_lt_of_csInf_lt hh
      (hu.trans_lt (lt_add_of_pos_right _ hε))
    exact ⟨y,hy,ht⟩
  let e (k : ℕ) := 1 / ((k:ℝ)+1)
  have he (k : ℕ) : 0 < e k := by unfold e; positivity
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hS (k : ℕ) : ∃ S ∈ w.base, m - e k < w.hullMin Z g S := by
    obtain ⟨_,⟨S,hS,rfl⟩,ht'⟩ := exists_lt_of_lt_csSup hnon (sub_lt_self m (he k))
    exact ⟨S,hS,ht'⟩
  choose S hs hm using hS
  choose B hB hE using fun k => hr (S k) (hs k) (e k) (he k)
  have hp (k j : ℕ) : w.E ((B k - B j)^2) < 16 * (e k + e j) := by
    obtain ⟨y,hy,hy'⟩ := hr _ (inter_mem (hs k) (hs j)) (min (e k) (e j))
      (lt_min (he k) (he j))
    have hu := (hB k).close (hy.mono Set.inter_subset_left) (hm k) (hE k)
      (hy'.trans_le (add_le_add le_rfl (min_le_left _ _)))
    have hv := (hy.mono Set.inter_subset_right).close (hB j) (hm j)
      (hy'.trans_le (add_le_add le_rfl (min_le_right _ _))) (hE j)
    linarith only [hu,hv,w.E_three (B k) y (B j)]
  obtain ⟨G,hG,hx⟩ := E396Window.estimate_complete hZ B e ht (fun k => (hB k).1) hp
  refine ⟨G,hG,?_⟩
  intro z b h
  by_contra! hbad
  have hpos : 0 < (w.E (G*z)-b)^2 := sq_pos_of_pos (sub_pos.mpr hbad)
  have hh := (ht.const_mul 48).mul_const (w.E (z^2))
  rw [mul_zero,zero_mul] at hh
  obtain ⟨k,hk⟩ := (hh.eventually (gt_mem_nhds hpos)).exists
  obtain ⟨y,hy,hy'⟩ := hr _ (inter_mem (hs k) h) (e k) (he k)
  have hu := (hB k).close (hy.mono Set.inter_subset_left) (hm k) (hE k) hy'
  have hv : w.E ((G-y)^2) ≤ 48 * e k := by
    linarith only [hu,hx k,w.E_three G (B k) y]
  have hw : w.E (y*z) ≤ b := hy.2 z b (fun _ hn => hn.2)
  have hd : (w.E (G*z)-b)^2 ≤ w.E ((G-y)*z)^2 := by
    rw [sub_mul,map_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hbad.le) (sub_le_sub le_rfl hw) _
  exact (not_lt.mpr (hd.trans ((w.E_cs _ _).trans
    (mul_le_mul_of_nonneg_right hv (w.E_sq z))))) hk

end


                                                                             
                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.weak_compact {w : E396Window} {Z : Subalgebra ℝ w.A}
    (hZ : w.apClosed Z) (g : ℕ → w.A) (hg : ∀ i, w.isEstimator Z (g i)) :
    ∃ G, w.isEstimator Z G ∧ ∀ z : w.A,
      Tendsto (fun i => w.E (g i * z)) w.base (𝓝 (w.E (G*z))) := by
  obtain ⟨G,hG,h⟩ := E396Window.weak_refine hZ g hg
  refine ⟨G,hG,fun z => tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    rcases w.u.em (fun i => b < w.E (g i * z)) with hu|hu
    · exact hu
    · exact False.elim (hb.not_ge (h z b (hu.mono fun _ hi => le_of_not_gt hi)))
  · intro b hb
    rcases w.u.em (fun i => w.E (g i * z) < b) with hu|hu
    · exact hu
    · have hv := h (-z) (-b) (hu.mono fun i hi => by
        rw [show g i * -z = -(g i * z) by ring,map_neg,neg_le_neg_iff]
        exact le_of_not_gt hi)
      rw [show G * -z = -(G * z) by ring,map_neg,neg_le_neg_iff] at hv
      exact False.elim (hb.not_ge hv)
end

                   
section
open Filter Topology Finset

section

variable {w : E396Window} {Z : Subalgebra ℝ w.A}

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.nuAvg (w : E396Window) (ν : ℕ → w.A) (n : ℕ) : w.A :=
  ((n:ℝ)+1)⁻¹ • ∑ m ∈ range (n+1), ν (m+2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.nuAvg_pos {ν : ℕ → w.A} (hν : ∀ m, 0 ≤ ν m) (n : ℕ) :
    0 ≤ w.nuAvg ν n := by
  let _ := w.smul_mono
  exact smul_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)⁻¹) (sum_nonneg fun _ _ => hν _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.nuAvg_mem {ν : ℕ → w.A} (hν : ∀ m, ν m ∈ Z) (n : ℕ) :
    w.nuAvg ν n ∈ Z :=
  Z.smul_mem (Z.sum_mem (fun _ _ => hν _)) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.nuAvg_pair (w : E396Window) (ν : ℕ → w.A) (n : ℕ) (Y z : w.A) :
    w.E (Y * w.nuAvg ν n * z) =
      ((n:ℝ)+1)⁻¹ * ∑ m ∈ range (n+1), w.E (Y * ν (m+2) * z) := by
  rw [E396Window.nuAvg,mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,
    Finset.mul_sum,Finset.sum_mul,map_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.nuAvg_orth {ν : ℕ → w.A}
    (horth : ∀ m, ∀ z ∈ Z, w.E ((ν m - 1) * z) = 0) (n : ℕ) :
    ∀ z ∈ Z, w.E ((w.nuAvg ν n - 1) * z) = 0 := by
  intro z hz
  have he (m : ℕ) : w.E (ν m * z) = w.E z := by
    have hu := horth m z hz
    rw [sub_mul,one_mul,map_sub] at hu
    exact sub_eq_zero.mp hu
  have hv := w.nuAvg_pair ν n 1 z
  simp only [one_mul,he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,inv_mul_cancel_left₀ (by positivity : (n:ℝ)+1 ≠ 0)] at hv
  rw [sub_mul,one_mul,map_sub,hv,sub_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.nuAvg_E {ν : ℕ → w.A} (hν : ∀ m, w.E (ν m) = 1) (n : ℕ) :
    w.E (w.nuAvg ν n) = 1 := by
  have hv := w.nuAvg_pair ν n 1 1
  simpa only [one_mul,mul_one,hν,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,inv_mul_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)] using hv

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.nuAvg_weak (hZ : w.apClosed Z) (hb : ∀ z ∈ Z, w.bounded z)
    (Y : w.A) (hY : 0 ≤ Y ∧ Y ≤ 1) (ν : ℕ → w.A) (hν : ∀ m, 0 ≤ ν m)
    (horth : ∀ m, ∀ z ∈ Z, w.E ((ν m - 1) * z) = 0) :
    ∃ G, w.isEstimator Z G ∧ ∀ z ∈ Z,
      Tendsto (fun n => w.E (Y * w.nuAvg ν n * z)) w.base (𝓝 (w.E (G*z))) := by
  have hp := E396Window.nuAvg_pos hν
  choose g hg ho using fun n => w.project hZ hb (Y * w.nuAvg ν n) (w.nuAvg ν n)
    (mul_nonneg hY.1 (hp n)) (mul_le_of_le_one_left (hp n) hY.2)
    (E396Window.nuAvg_orth horth n)
  obtain ⟨G,hG,ht⟩ := E396Window.weak_compact hZ g hg
  refine ⟨G,hG,fun z hz => (ht z).congr' (Eventually.of_forall fun n => ?_)⟩
  have hu := ho n z hz
  rw [sub_mul,map_sub] at hu
  exact (sub_eq_zero.mp hu).symm

end


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cesaro_shift (f g : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    (h : ∀ M : ℕ, 2 ≤ M → |f (M-1) - g M|^2 ≤ 1 / (M:ℝ)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹ * (∑ m ∈ range (n+1), f (m+2)) -
      ((n:ℝ)+1)⁻¹ * (∑ m ∈ range (n+1), g (m+2))) atTop (𝓝 0) := by
  let d (m : ℕ) := f (m+1) - g (m+2)
  have hzero : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto d atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hu := hzero.comp (tendsto_add_atTop_nat 1)
    filter_upwards [hu.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with m hm
    rw [Real.dist_eq,sub_zero]
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    refine (h (m+2) (by omega)).trans_lt ?_
    simpa only [Function.comp_apply,Nat.cast_succ] using hm
  have he : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹ * (f (n+2) - f 1)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hzero.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (by positivity : 0 < ((n:ℝ)+1)⁻¹)]
    have hb : |f (n+2) - f 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [(hf (n+2)).1,(hf (n+2)).2,(hf 1).1,(hf 1).2]
    rw [one_div] at hn
    exact (mul_le_of_le_one_right (by positivity) hb).trans_lt hn
  have hd := (ht.cesaro.comp (tendsto_add_atTop_nat 1)).add he
  rw [zero_add] at hd
  refine hd.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,d,sum_sub_distrib]
  have hx := Finset.sum_range_sub (fun k => f (k+1)) (n+1)
  rw [sum_sub_distrib,zero_add] at hx
  rw [← mul_add,← mul_sub]
  congr 1
  linarith only [hx]

section

variable {w : E396Window} {Z : Subalgebra ℝ w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.nuAvg_marked {Y : w.A} (hY : 0 ≤ Y ∧ Y ≤ 1)
    {ν : ℕ → w.A} (hν : ∀ m, 0 ≤ ν m)
    (horth : ∀ m, ∀ z ∈ Z, w.E ((ν m - 1) * z) = 0)
    {G : w.A} (ht : ∀ z ∈ Z,
      Tendsto (fun n => w.E (Y * w.nuAvg ν n * z)) w.base (𝓝 (w.E (G*z))))
    {z b : w.A} (hz : w.isEstimator Z z) (hb : b ∈ Z)
    (hmark : ∀ M : ℕ, 2 ≤ M →
      |w.E (Y * ν (M-1) * z) - w.E (Y * ν M * b)|^2 ≤ 1 / (M:ℝ)) :
    w.E (G*z) = w.E (G*b) := by
  have hh (n : ℕ) : 0 ≤ w.E (Y * ν n * z) ∧ w.E (Y * ν n * z) ≤ 1 := by
    have hpos := mul_nonneg hY.1 (hν n)
    have hm := horth n 1 Z.one_mem
    rw [mul_one,map_sub,w.E_one] at hm
    refine ⟨?_,?_⟩
    · simpa using w.E_mono (mul_nonneg hpos hz.2.1)
    · exact (w.E_mono ((mul_le_of_le_one_right hpos hz.2.2).trans
        (mul_le_of_le_one_left (hν n) hY.2))).trans (sub_eq_zero.mp hm).le
  have hc := e396_cesaro_shift (fun n => w.E (Y * ν n * z))
    (fun n => w.E (Y * ν n * b)) hh hmark
  refine sub_eq_zero.mp (tendsto_nhds_unique ((ht z hz.1).sub (ht b hb)) ?_)
  simpa only [w.nuAvg_pair] using hc.mono_left w.cofinal

end
end

                  
section
open Filter Topology Finset

section

variable {w : E396Window} {B M : ℕ → ℕ} {P : ℕ → Finset ℕ}
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.sample_young (hL : 0 < w.E (hp.array hw h))
    (F z : w.A) (hz : 0 ≤ z ∧ z ≤ 1) :
    (2:ℝ) • (F * hp.sample hw h z hz) ≤
      ((w.E (hp.array hw h))⁻¹ • hp.array hw h) * F^2 +
        hp.sample hw h (z^2) (w.unit_sq z hz) := by
  let c := (w.E (hp.array hw h))⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr hL.le
  change ((2:ℝ) • (F * hp.sample hw h z hz)).val ≤
    ((c • hp.array hw h) * F^2 + hp.sample hw h (z^2) (w.unit_sq z hz)).val
  intro X n
  let S := (P X).filter (fun p : ℕ => (p:ℤ) ∣ n)
  let f (p : ℕ) := z.val X (n / (p:ℤ))
  have hs : ∑ p ∈ S, 2 * F.val X n * f p ≤ ∑ p ∈ S, ((F.val X n)^2 + (f p)^2) := by
    refine sum_le_sum fun p _ => ?_
    nlinarith only [Erdos389Aux.rootSqNonnegative (F.val X n - f p)]
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  change 2 * (F.val X n * (hp.sample hw h z hz).val X n) ≤
    c * (e396_pcount P X n:ℝ) * (F.val X n)^2 + (hp.sample hw h (z^2) (w.unit_sq z hz)).val X n
  rw [hp.sample_apply,hp.sample_apply,← sum_filter,← sum_filter]
  change 2 * (F.val X n * (c * ∑ p ∈ S, f p)) ≤
    c * S.card * (F.val X n)^2 + c * ∑ p ∈ S, (f p)^2
  linarith only [mul_le_mul_of_nonneg_left hs hc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.E_sample_young (hL : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (F z : w.A) (hz : 0 ≤ z ∧ z ≤ 1)
    (hone : w.E (((w.E (hp.array hw h))⁻¹ • hp.array hw h - 1) * F^2) = 0) :
    2 * w.E (F * hp.sample hw h z hz) ≤ w.E (F^2) + w.E (z^2) := by
  have hh := w.E_mono (hp.sample_young hw h hL F z hz)
  rw [sub_mul,one_mul,map_sub,sub_eq_zero] at hone
  rw [map_smul,smul_eq_mul,map_add,hone,
    hp.E_sample hw h (z^2) (w.unit_sq z hz) hL hsize hM] at hh
  exact hh

end


section

variable {w : E396Window} {Z : Subalgebra ℝ w.A}

                                                                         
                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.stationary_step (hZ : w.apClosed Z) (hb : ∀ a ∈ Z, w.bounded a)
    (G : w.A) (hG : 0 ≤ G ∧ G ≤ 1) (V W : w.A) (hV : 0 ≤ V ∧ V ≤ W)
    (hone : ∀ z ∈ Z, w.E ((W-1)*z) = 0)
    (hcs : ∀ z ∈ Z, 2 * w.E (z * V) ≤ w.E (z^2) + w.E (G^2))
    (hfit : ∀ b, w.isEstimator Z b → (∀ z ∈ Z, w.E ((V-b)*z) = 0) →
      w.E (G*G) = w.E (G*b)) :
    G ∈ Z ∧ w.E (G*V) = w.E (G^2) := by
  obtain ⟨b,hb',ho⟩ := w.project hZ hb V W hV.1 hV.2 hone
  have he := hfit b hb' ho
  rw [← sq] at he
  have hy := ho b hb'.1
  rw [sub_mul,map_sub,sub_eq_zero,mul_comm V,← sq] at hy
  have hu := hcs b hb'.1
  rw [hy] at hu
  have hd : w.E ((G-b)^2) ≤ 0 := by
    rw [show (G-b)^2 = G^2 + b^2 - G*b - G*b by ring]
    simp only [map_sub,map_add]
    linarith only [he,hu]
  have hmem : G ∈ Z := hZ G (w.unit_bdd G hG) fun _ hε => ⟨b,hb'.1,hd.trans_lt hε⟩
  have hx := ho G hmem
  rw [sub_mul,map_sub,sub_eq_zero,mul_comm V,mul_comm b] at hx
  exact ⟨hmem,hx.trans he.symm⟩

end
end

                
section
open Filter Topology Finset

section

variable {w : E396Window} {B M : ℕ → ℕ} {P : ℕ → Finset ℕ}

                                                                         
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.stationary_weak
    (Z : ℕ → Subalgebra ℝ w.A) (hZ : ∀ i, w.apClosed (Z i))
    (hb : ∀ i z, z ∈ Z i → w.bounded z) (nest : ∀ i, Z (i+1) ≤ Z i)
    (Y : w.A) (hY : 0 ≤ Y ∧ Y ≤ 1) (ν : ℕ → w.A) (hν : ∀ m, 0 ≤ ν m)
    (horth : ∀ m, ∀ z ∈ Z 0, w.E ((ν m - 1) * z) = 0)
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hL : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (hone : ∀ z ∈ Z 0, w.E (((w.E (hp.array hw h))⁻¹ • hp.array hw h - 1)*z) = 0)
    (hmark : ∀ i z, ∀ hz : w.isEstimator (Z i) z,
      ∀ b, w.isEstimator (Z (i+1)) b →
        (∀ a ∈ Z (i+1), w.E ((hp.sample hw h z hz.2 - b)*a) = 0) →
          ∀ m : ℕ, 2 ≤ m →
            |w.E (Y * ν (m-1) * z) - w.E (Y * ν m * b)|^2 ≤ 1 / (m:ℝ)) :
    ∃ G, ∃ hG : w.isEstimator (Z 0) G,
      (∀ z ∈ Z 0, Tendsto (fun n => w.E (Y * w.nuAvg ν n * z)) w.base (𝓝 (w.E (G*z)))) ∧
      (∀ i, G ∈ Z i) ∧ w.E (G * hp.sample hw h G hG.2) = w.E (G^2) := by
  obtain ⟨G,hG,ht⟩ := E396Window.nuAvg_weak (hZ 0) (hb 0) Y hY ν hν horth
  have hn (i : ℕ) : Z i ≤ Z 0 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (nest i).trans ih
  have hstep (i : ℕ) (hi : G ∈ Z i) :
      G ∈ Z (i+1) ∧ w.E (G * hp.sample hw h G hG.2) = w.E (G^2) := by
    refine E396Window.stationary_step (hZ (i+1)) (hb (i+1)) G hG.2 _ _
      (hp.sample_bounds hw h G hG.2) (fun z hz => hone z (hn _ hz)) ?_ ?_
    · intro z hz
      exact hp.E_sample_young hw h hL hsize hM z G hG.2
        (hone _ (hn _ ((Z (i+1)).pow_mem hz 2)))
    · intro b hb' hproj
      exact E396Window.nuAvg_marked hY hν horth ht hG (hn _ hb'.1)
        (hmark i G ⟨hi,hG.2⟩ b hb' hproj)
  refine ⟨G,hG,ht,?_,(hstep 0 hG.1).2⟩
  intro i
  induction i with
  | zero => exact hG.1
  | succ i ih => exact (hstep i ih).1

end
end
