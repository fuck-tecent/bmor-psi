import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.VendorMass

open Filter Finset ChenG3SwitchedUpper

namespace ChenP3Sieve
noncomputable section

def twin (X : ℕ) : ℝ := ∏ p ∈ (Icc 3 X).filter Nat.Prime, (1 - 1 / ((p:ℝ)-1)^2)
def correction (N : ℕ) : ℝ := ∏ p ∈ (Icc 3 (2*N)).filter (fun p => p.Prime ∧ p ∣ N),
  ((p:ℝ)-1)/((p:ℝ)-2)
def series (N : ℕ) : ℝ := 2*twin (2*N)*correction N

private theorem finite_twin_ge (X : ℕ) : (∏' p : Nat.Primes, c2Factor p) ≤ twin X := by
  classical
  let S := (Icc 3 X).filter Nat.Prime
  let lift : ↥S ↪ Nat.Primes := ⟨fun p => ⟨p.val,(mem_filter.mp p.property).2⟩,
    fun _ _ he => Subtype.ext (congrArg (fun z : Nat.Primes => z.1) he)⟩
  let T := S.attach.map lift
  have hprod : (∏ p ∈ T, c2Factor p) = twin X := by
    dsimp [T]; rw [prod_map]
    calc
      _ = ∏ p ∈ S.attach, (1 - 1 / ((p.val:ℝ)-1)^2) := by
        apply prod_congr rfl
        intro p _
        have hp := (mem_Icc.mp (mem_filter.mp p.property).1).1
        change (if 2 < p.val then _ else 1) = _
        rw [ite_eq_left (show 2<p.val by omega)]; rfl
      _ = _ := prod_attach S (fun p : ℕ => 1-1/((p:ℝ)-1)^2)
  rw [← hprod]
  apply le_of_tendsto c2Factor_multipliable.hasProd
  filter_upwards [eventually_ge_atTop T] with V hV
  rw [← prod_sdiff hV]
  have hlo := prod_le_one_real (V \ T) c2Factor (fun p _ => (c2Factor_pos p).le)
    (fun p _ => c2Factor_le_one p)
  exact mul_le_of_le_one_left (prod_nonneg fun p _ => (c2Factor_pos p).le) hlo

theorem series_pos {N : ℕ} : 0 < series N := by
  have hprod : 0 < correction N := by
    apply prod_pos
    intro p hp
    have hp3 : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    exact div_pos (by linarith) (by linarith)
  exact mul_pos (mul_pos (by norm_num) (c2_pos.trans_le (finite_twin_ge _))) hprod

theorem series_lower (N : ℕ) : 2*(∏' p : Nat.Primes, c2Factor p) ≤ series N := by
  have hc : 1 ≤ correction N := by
    apply prod_one_le_real
    intro p hp
    have h : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    apply (one_le_div (by linarith)).mpr
    linarith
  calc
    2*(∏' p : Nat.Primes, c2Factor p) ≤ 2*twin (2*N) :=
      mul_le_mul_of_nonneg_left (finite_twin_ge _) (by norm_num)
    _ ≤ series N := le_mul_of_one_le_right
      (mul_nonneg (by norm_num) (c2_pos.le.trans (finite_twin_ge _))) hc

private theorem inverse_correction (N : ℕ) (hn : 0<N) :
    ∏ p ∈ (2*N).primeFactors.filter (2 < ·), (((p:ℝ)-2)/((p:ℝ)-1)) = (correction N)⁻¹ := by
  have hs : (2*N).primeFactors.filter (2 < ·) =
      (Icc 3 (2*N)).filter (fun p => p.Prime ∧ p ∣ N) := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors, mem_Icc]
    constructor
    · rintro ⟨⟨hp,hd,-⟩,h⟩
      have hnz : 0<2*N := by omega
      refine ⟨⟨h,Nat.le_of_dvd hnz hd⟩,hp,?_⟩
      exact (hp.dvd_mul.mp hd).resolve_left fun h2 => by have := Nat.le_of_dvd (by decide) h2; omega
    · rintro ⟨⟨hp3,-⟩,hp,hpN⟩
      exact ⟨⟨hp,dvd_mul_of_dvd_right hpN _,by omega⟩,hp3⟩
  rw [hs,correction,←prod_inv_distrib]
  apply prod_congr rfl
  intro p _
  rw [inv_div]

theorem inverse_bound (ε : ℝ) (hε : 0<ε) :
    ∃ σ : ℝ, 0<σ ∧ σ<1/4 ∧ ∀ᶠ N : ℕ in atTop, ∀ R : ℕ,
      ((2*N:ℕ):ℝ)^σ ≤ (R:ℝ) →
      (selbergG (2*N) R)⁻¹ ≤ (4+ε)*series N / Real.log (2*(N:ℝ)) := by
  classical
  let β : ℝ := (4+ε)⁻¹
  have hβ : 0<β := by dsimp [β]; positivity
  have hβ4 : β < 1/4 := by
    dsimp [β]; rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  let σ := (β+1/4)/2
  have hbs : β<σ := by dsimp [σ]; linarith
  have hs4 : σ<1/4 := by dsimp [σ]; linarith
  let γ := (β+σ)/2
  have hbg : β<γ := by dsimp [γ]; linarith
  have hgs : γ<σ := by dsimp [γ]; linarith
  have hg : 0<γ := hβ.trans hbg
  let δ := 1-β/γ
  have hδ0 : 0<δ := by dsimp [δ]; have := (div_lt_one hg).mpr hbg; linarith
  have hδ1 : δ<1 := by dsimp [δ]; have := div_pos hβ hg; linarith
  obtain ⟨Y,-,hY⟩ := exists_cutoff_c2_approx hδ0 hδ1
  let prim := ∏ p ∈ (Icc 3 Y).filter Nat.Prime,p
  have hNat : Tendsto (fun N : ℕ => ((2*N:ℕ):ℝ)) atTop atTop := by
    have hm : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_atTop_atTop.mpr fun b =>
      ⟨b, fun n hn => by omega⟩
    exact tendsto_natCast_atTop_atTop.comp hm
  have grow := (tendsto_rpow_atTop (sub_pos.mpr hgs)).comp hNat
  refine ⟨σ,hβ.trans hbs,hs4,?_⟩
  filter_upwards [eventually_ge_atTop 2, grow.eventually_ge_atTop (prim:ℝ)] with N hN hcut
  intro R hR
  let X : ℕ := 2*N
  have hX : 1<X := by dsimp [X]; omega
  have hx : (1:ℝ)<X := by exact_mod_cast hX
  have hx0 : (0:ℝ)<X := zero_lt_one.trans hx
  have hl : 0<Real.log (X:ℝ) := Real.log_pos hx
  let P := ∏ p ∈ (Icc 3 Y).filter (fun p => p.Prime ∧ ¬p∣X),p
  have hP : 0<P := prod_pos fun p hp => (mem_filter.mp hp).2.1.pos
  have hsub : P ≤ prim := by
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp; exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
    · intro p hp _; exact (mem_filter.mp hp).2.pos
  have hPR : (0:ℝ)<P := by exact_mod_cast hP
  have hpr : (P:ℝ) ≤ (X:ℝ)^(σ-γ) := (by exact_mod_cast hsub : (P:ℝ) ≤ prim).trans hcut
  have hratio : (X:ℝ)^γ ≤ (R:ℝ)/P := by
    apply (le_div_iff₀ hPR).mpr
    calc
      _ ≤ (X:ℝ)^γ * (X:ℝ)^(σ-γ) := by gcongr
      _ = (X:ℝ)^σ := by rw [←Real.rpow_add hx0]; congr 1; ring
      _ ≤ _ := hR
  have hPR' : P ≤ R := by
    have h : 1 ≤ (R:ℝ)/P := (Real.one_le_rpow hx.le hg.le).trans hratio
    exact_mod_cast (one_le_div hPR).mp h
  have hlg : γ*Real.log (X:ℝ) ≤ Real.log ((R:ℝ)/P) := by
    simpa [Real.log_rpow hx0] using Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hratio
  have hG := selbergG_lower_bound (N:=X) (Y:=Y) (even_two_mul N) (by omega) hPR'
  rw [show X=2*N from rfl, inverse_correction N (by omega)] at hG
  have hCp : 0<correction N := by
    apply prod_pos
    intro p hp
    have h : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    exact div_pos (by linarith) (by linarith)
  have hcoef : (1-δ)/twin X ≤ ∏ p ∈ (Icc 3 Y).filter Nat.Prime, (1-1/((p:ℝ)-1)^2)⁻¹ :=
    (div_le_div_of_nonneg_left (by linarith) c2_pos (finite_twin_ge X)).trans hY
  have ht : 0<twin X := c2_pos.trans_le (finite_twin_ge X)
  have hposcy : 0≤∏ p ∈ (Icc 3 Y).filter Nat.Prime, (1-1/((p:ℝ)-1)^2)⁻¹ :=
    (div_nonneg (by linarith) ht.le).trans hcoef
  have hmain : 1/2 * ((1-δ)/twin X) * (correction N)⁻¹ * (γ*Real.log (X:ℝ))
      ≤ selbergG X R := by
    apply le_trans _ hG
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (by norm_num))
      (inv_nonneg.mpr hCp.le)) hlg (mul_nonneg hg.le hl.le)
      (mul_nonneg (mul_nonneg (by norm_num) hposcy) (inv_nonneg.mpr hCp.le))
  have he : 1/2 * ((1-δ)/twin X) * (correction N)⁻¹ * (γ*Real.log (X:ℝ)) =
      Real.log (X:ℝ) / ((4+ε)*series N) := by
    change _ = Real.log (X:ℝ) / ((4+ε)*(2*twin X*correction N))
    dsimp only [δ,β]
    field_simp [hg.ne',ht.ne',hCp.ne',show (4:ℝ)+ε ≠ 0 by linarith]
    ring
  rw [he] at hmain
  have hSS : 0<(4+ε)*series N := mul_pos (by linarith) series_pos
  have hGp := (div_pos hl hSS).trans_le hmain
  change (selbergG X R)⁻¹ ≤ (4+ε)*series N / Real.log (2*(N:ℝ))
  rw [show 2*(N:ℝ)=(X:ℝ) by dsimp [X]; push_cast; rfl, inv_eq_one_div, div_le_div_iff₀ hGp hl, one_mul]
  simpa [mul_comm] using (div_le_iff₀ hSS).mp hmain

theorem sift_pairs {X R : ℕ} (he : Even X) (hR : 1 ≤ R) (B : Finset (ℕ×ℕ)) :
    (((B.filter fun x => R < X-x.1*x.2 ∧ (X-x.1*x.2).Prime).card : ℕ):ℝ)
    ≤ (B.card:ℝ) / selbergG X R +
      ∑ d ∈ DsetSquare X R, (3:ℝ)^d.primeFactors.card * |pairRem B X d| := by
  classical
  apply le_trans _ (selberg_upper_sieve he hR B)
  let ok : ℕ × ℕ → Prop := fun x => R < X-x.1*x.2 ∧ (X-x.1*x.2).Prime
  let Q : ℕ × ℕ → ℝ := fun x => (∑ d ∈ (Dset X R).filter (fun d => Nat.ModEq d (x.1*x.2) X),
    lambda X R d)^2
  change ((B.filter ok).card : ℝ) ≤ ∑ x ∈ B, Q x
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset ok B)
    (f:=Q) (fun _ _ _ => sq_nonneg _))
  rw [card_eq_sum_ones, Nat.cast_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨hpx,hP⟩ := (mem_filter.mp hx).2
  have hfilt : (Dset X R).filter (fun d => Nat.ModEq d (x.1*x.2) X) = {1} := by
    ext d
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hd, hmod⟩
      have hdX := mem_Dset_iff.mp hd
      have hdvd := Nat.modEq_iff_dvd' (by omega : x.1*x.2 ≤ X) |>.mp hmod
      rcases hP.eq_one_or_self_of_dvd d hdvd with rfl|rfl
      · rfl
      · omega
    · rintro rfl
      exact ⟨one_mem_Dset hR,Nat.modEq_one⟩
  simp [Q,hfilt,lambda_one hR]

end

end ChenP3Sieve
