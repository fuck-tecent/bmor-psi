import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part061

section
namespace DiAdditiveResearch.Arithmetic
open Real
noncomputable section

theorem mask_log_cost {ν M K τ : ℝ} (hν : 0 < ν) (hm : 3 ≤ M) (hK : 0 ≤ K)
    (k : K ≤ M^6) (ht : 0 < τ) (ht' : 2/τ ≤ M^3) :
    ((Nat.log 2 ⌊2*K⌋₊ + 1:ℕ)+1:ℝ) ≤ (2+8/(ν*Real.log 2))*M^ν ∧
    2+Real.log (2/τ) ≤ (2+3/ν)*M^ν := by
  have hm1 : 1 ≤ M := by linarith
  have hm0 : 0 < M := by linarith
  have hp := Real.one_le_rpow hm1 hν.le
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have lb := Real.log_le_rpow_div hm0.le hν
  have l' := Real.log_le_log (by positivity : 0 < 2/τ) ht'
  rw [Real.log_pow] at l'
  let n := Nat.log 2 ⌊2*K⌋₊
  have a : (2:ℝ)^n ≤ (⌊2*K⌋₊:ℝ)+1 := by exact_mod_cast Nat.pow_log_le_add_one 2 ⌊2*K⌋₊
  have m6 : 1 ≤ M^6 := one_le_pow₀ hm1
  have sm : 3*M^6 ≤ M^8 := by nlinarith only [mul_le_mul_of_nonneg_right (show 3 ≤ M^2 by nlinarith [sq_nonneg (M-1)]) (pow_nonneg hm0.le 6)]
  have ub : (2:ℝ)^n ≤ M^8 := a.trans (le_trans (by linarith [Nat.floor_le (show 0 ≤ 2*K by positivity)] : (⌊2*K⌋₊:ℝ)+1 ≤ 3*M^6) sm)
  have lg := Real.log_le_log (by positivity : 0 < (2:ℝ)^n) ub
  rw [Real.log_pow,Real.log_pow] at lg
  norm_num at lg l'
  have bn : (n:ℝ) ≤ 8/(ν*Real.log 2)*M^ν := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hν h2)]
    nlinarith only [mul_le_mul_of_nonneg_right lg hν.le,(le_div_iff₀ hν).mp lb]
  constructor
  · change ((n+1:ℕ):ℝ)+1 ≤ _
    push_cast;linarith only [bn,hp]
  · have l3 : 3*Real.log M ≤ 3/ν*M^ν := by rw [div_mul_eq_mul_div,le_div_iff₀ hν];linarith [(le_div_iff₀ hν).mp lb]
    linarith only [l',l3,hp]

theorem spectral_rpow_cost {M E ε : ℝ} (hm : 0 ≤ M) (he : 0 ≤ E) (hb : E ≤ M^14) (hε : 0 ≤ ε) :
    E^ε ≤ M^(14*ε) := by
  have h := Real.rpow_le_rpow he hb hε
  rwa [←Real.rpow_natCast M 14,←Real.rpow_mul hm] at h

theorem width_saving {M Δ ν : ℝ} (hm : 0 < M) (hs : M^(2/3:ℝ) ≤ Δ) :
    M*√(M^ν)/√Δ ≤ M^(2/3+ν/2) := by
  have hd : 0 < Δ := (Real.rpow_pos_of_pos hm _).trans_le hs
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hd)]
  calc M*√(M^ν) = M^(2/3+ν/2)*√(M^(2/3:ℝ)) := by
          simp only [Real.sqrt_eq_rpow,←Real.rpow_mul hm.le,←Real.rpow_add hm]
          conv_lhs => lhs;rw [←Real.rpow_one M]
          rw [←Real.rpow_add hm];congr 1;ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (Real.rpow_nonneg hm.le _)
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 Filter
noncomputable section

set_option maxHeartbeats 800000 in
theorem retained_cell_power {ν ε : ℝ} (hν : 0 < ν) (hν' : ν < 1/6)
    (hε : 0 < ε) (hε' : ε ≤ 1/2) (h : ℕ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ᶠ M : ℝ in atTop, ∀ (g i j : ℕ) (k l : ℤ) (Δ H K x : ℝ),
    g ∈ h.divisors → (i,j) ∈ radialGrid (weilDivisorLimit M h g) → M^(2/3:ℝ) ≤ Δ →
    x ∈ Icc (M/2) (4*M) → 1/2 ≤ H → 1/2 ≤ K →
    H ≤ |(k:ℝ)| → |(k:ℝ)| ≤ 2*H → K ≤ |(l:ℝ)| → |(l:ℝ)| ≤ 2*K →
    retainedMode M Δ (M^ν) g (i,j) k l →
    ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (U B : Finset ℕ) (flip : Bool), (∀ u∈U,0<u) → (∀ b∈B,0<b) →
    (∀ u∈U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) → (∀ b∈B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) →
    ‖maskedArithmeticRectangle W h g i j M Δ (M^ν) x flip U B‖ ≤
      P*M^(2/3+5*ν/2+14*ε)*windowBudget W x := by
  obtain ⟨C,D,hC,hD,Hrect⟩ := masked_arithmetic_bound hν hν' hε hε' h
  let L := 2+8/(ν*Real.log 2)
  let G := 2+3/ν
  let F := 1+800*(h:ℝ)
  have Lpos : 0 ≤ L := by dsimp only [L];have := Real.log_pos (by norm_num : (1:ℝ)<2);positivity
  have Gpos : 0 ≤ G := by dsimp only [G];positivity
  have Fpos : 0 ≤ F := by dsimp only [F];positivity
  refine ⟨2*L*(8*C*D*F)*G*(1024*√Real.pi),by positivity,?_⟩
  obtain ⟨N,_,domain⟩ := stationary_sieve_domain hν hν' h
  filter_upwards [domain,Hrect,eventually_ge_atTop (1600:ℝ),eventually_ge_atTop (4*(16*Real.pi)^2),
    eventually_ge_atTop (h:ℝ)] with M dom Hrect hm hmπ hhM
  intro g i j k l Δ H K x hg hs hΔ hx hH hK hk hk' hl hl' ret W hW U B flip hu hb hu' hb'
  let A := (2:ℝ)^i
  let R := (2:ℝ)^j
  let d : ℝ := (h/g:ℕ)
  let Q := d*H
  let τ := 2*Real.pi*√(Q*K)/A
  let z := √(x/(h:ℝ))*τ
  let Y := 8*z
  let J := M^(14*ε)
  let w := windowBudget W x
  have hm1 : 1 ≤ M := by linarith
  have hm0 := zero_lt_one.trans_le hm1
  have hx0 : 0 < x := by linarith [hx.1]
  have hg0 := Nat.pos_of_mem_divisors hg
  have hh0 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hg' := Nat.le_of_dvd hh0 (Nat.dvd_of_mem_divisors hg)
  have hd0 := Nat.div_pos hg' hg0
  have hgd : (g:ℝ)*d = h := by dsimp only [d];exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
  have g1 : (1:ℝ) ≤ g := by exact_mod_cast hg0
  have d1 : 1 ≤ d := by dsimp only [d];exact_mod_cast hd0
  have gM : (g:ℝ) ≤ M := (by exact_mod_cast hg' : (g:ℝ) ≤ h).trans hhM
  have dM : d ≤ M := (by dsimp only [d];exact_mod_cast Nat.div_le_self h g : d ≤ (h:ℝ)).trans hhM
  have A1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  have R1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have Hp : 0 < H := by linarith
  have Kp : 0 < K := by linarith
  have Ap := zero_lt_one.trans_le A1
  have Rp := zero_lt_one.trans_le R1
  have dpos := zero_lt_one.trans_le d1
  have qpos : 0 ≤ Q := mul_nonneg dpos.le Hp.le
  have τpos : 0 < τ := by dsimp [τ,Q];positivity
  have zp : 0 < z := mul_pos (Real.sqrt_pos.mpr (div_pos hx0 (Nat.cast_pos.mpr hh0))) τpos
  have yp : 0 < Y := by dsimp only [Y];positivity
  have Δ1 := (Real.one_le_rpow hm1 (by norm_num : (0:ℝ)≤2/3)).trans hΔ
  have wid := width_saving hm0 hΔ (ν:=ν)
  have hT := Real.rpow_pos_of_pos hm0 ν
  have hTM : M^ν ≤ M := (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith : ν ≤ 1)).trans_eq (Real.rpow_one _)
  obtain ⟨ha,_,area⟩ := actual_box_scales hm1 hhM hg0 hs
  have yid : Y^2*g*A^2=(16*Real.pi)^2*x*H*K := physical_Y_square (Nat.cast_pos.mpr hg0) dpos hx0 Hp Kp Ap hgd
  obtain ⟨bal,cut⟩ := genuine_block_scales hm0 ((by norm_num : (0:ℝ) ≤ 1).trans Δ1) hk hk' hl ret
  obtain ⟨_,k6,q14,k14⟩ := retained_polynomial_ranges hm hmπ g1 gM dpos.le dM A1 R1 Hp.le Kp.le yp.le hT.le hTM Δ1 hx.2 area yid bal cut
  have bnd := spectral_band_sizes hm0 g1 d1 hH hK hx.1 ha yid
  rw [hgd] at bnd
  have Jq := spectral_rpow_cost hm0.le (by positivity : 0 ≤ (d*H+1)*Y) q14 hε.le
  have Jk := spectral_rpow_cost hm0.le (by positivity : 0 ≤ (K+1)*Y) k14 hε.le
  have hτbound : 2/τ ≤ M^3 := by
    have hk2 : 1/4 ≤ H*K := by nlinarith only [mul_le_mul hH hK (by norm_num : (0:ℝ) ≤ 1/2) Hp.le]
    have root : 1/2 ≤ √(Q*K) := Real.le_sqrt_of_sq_le (by dsimp only [Q];nlinarith only [hk2,mul_le_mul_of_nonneg_right d1 (mul_nonneg Hp.le Kp.le)])
    have num : 2 ≤ 2*Real.pi*√(Q*K) := by nlinarith only [Real.pi_gt_three,mul_le_mul_of_nonneg_left root Real.pi_pos.le]
    have hA : A ≤ 200*M := by nlinarith only [area,mul_le_mul_of_nonneg_left R1 Ap.le]
    have aτ : 2 ≤ A*τ := by dsimp only [τ];field_simp;linarith only [num]
    apply (div_le_iff₀ τpos).mpr
    apply aτ.trans (mul_le_mul_of_nonneg_right (hA.trans _) τpos.le)
    nlinarith only [mul_le_mul_of_nonneg_right (show 200 ≤ M^2 by nlinarith [sq_nonneg (M-1)]) hm0.le]
  have logs := mask_log_cost hν (by linarith : 3 ≤ M) Kp.le k6 τpos hτbound
  have en := band_energy_product Hp Kp U B flip hu hb hu' hb'
  have wpos : 0 ≤ w := by dsimp only [w,windowBudget];positivity
  have tiny : 8*τ ≤ 1/100 := (dom g i j k l Δ H K x hg hs hΔ hx.1 hH hK hk hk' hl hl' ret).2.1
  have logpos := Real.log_nonneg ((le_div_iff₀ τpos).mpr (by linarith : 1*τ ≤ 2))
  have lc : 0 ≤ 2+Real.log (2/τ) := by linarith
  have cost := masked_cost_assembly hC.le hD Rp.le wpos zp qpos Kp.le Hp lc en
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) bnd.1 bnd.2 Jq Jk
  have sc := stationary_sieve_power yp hm0 Ap Rp g1 Hp Kp (zero_lt_one.trans_le Δ1) hT.le hx.2 yid bal cut
  have sc' : R*√(Y*K/H) ≤ (1024*√Real.pi)*M^(2/3+ν/2) := sc.trans (by
    calc _ = (1024*√Real.pi)*(M*√(M^ν)/√Δ) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left wid (by positivity))
  have bound := Hrect g i j k l Δ H K x hg hs hΔ hx hH hK hk hk' hl hl' ret W hW U B flip hu hb hu' hb'
  let depth : ℝ := ((Nat.log 2 ⌊2*K⌋₊ + 1:ℕ):ℝ)+1
  have dep : 0 ≤ depth := by dsimp only [depth];positivity
  have ml : depth ≤ L*M^ν := logs.1
  have gl : 2+Real.log (2/τ) ≤ G*M^ν := logs.2
  have mulb := mul_le_mul_of_nonneg_left cost (show 0 ≤ 2*depth by positivity)
  have fin := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (show 2*depth ≤ 2*(L*M^ν) by linarith only [ml])
    (le_refl (8*C*D*F*J)) (by dsimp only [J];positivity) (by positivity)) gl lc (by dsimp only [J];positivity)) (le_refl w) wpos (by dsimp only [J];positivity)) sc' (by positivity) (by dsimp only [J];positivity)
  calc
    _ ≤ 2*depth*(rectangleCost C D R w z τ Q K ε * _ * _) := bound.trans_eq (by dsimp only [depth,R,w,z,τ,Q,d,A];ring)
    _ ≤ _ := mulb
    _ = 2*depth*(8*C*D*F*J)*(2+Real.log (2/τ))*w*(R*√(Y*K/H)) := by ring
    _ ≤ _ := fin
    _ = _ := by
      have id : M^(2/3+5*ν/2+14*ε) = M^ν*M^(14*ε)*M^ν*M^(2/3+ν/2) := by
        rw [←Real.rpow_add hm0,←Real.rpow_add hm0,←Real.rpow_add hm0];congr 1;ring
      rw [id];dsimp only [J];ring
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Real Set
noncomputable section
open Classical

def signedRows (S : Finset ℤ) (N : ℕ) (f : Bool) :=
  (Finset.Icc 1 N).filter (fun u => orientedK f u ∈ S)

theorem oriented_abs (f : Bool) (u : ℕ) : (orientedK f u).natAbs = u := by cases f <;> simp [orientedK]

theorem nat_reindex (S : Finset ℤ) (N : ℕ) (f : Bool) (F : ℤ → ℂ)
    (ok : ∀ k ∈ S, 0 < k.natAbs ∧ k.natAbs ≤ N ∧ orientedK f k.natAbs=k) :
    (∑ k ∈ S,F k) = ∑ u ∈ signedRows S N f,F (orientedK f u) := by
  classical
  symm
  apply Finset.sum_bij (fun u _ => orientedK f u)
  · exact fun u hu => (Finset.mem_filter.mp hu).2
  · intro a ha b hb eq
    simpa only [oriented_abs] using congrArg Int.natAbs eq
  · intro k hk
    obtain ⟨h0,hN,hk'⟩ := ok k hk
    exact ⟨k.natAbs,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h0,hN⟩,by rw [hk'];exact hk⟩,hk'⟩
  · intro a ha;rfl

theorem oriented_restore (k : ℤ) (f : Bool) (hk : if f then 0 < k else k < 0) :
    orientedK f k.natAbs=k := by
  cases f <;> cases k <;> simp_all [orientedK] <;> omega

theorem signed_rows_total (S : Finset ℤ) (N : ℕ) (F : ℤ → ℂ)
    (ok : ∀ k ∈ S,k ≠ 0 ∧ k.natAbs ≤ N) :
    (∑ k∈S,F k) = (∑ u∈signedRows S N false,F (orientedK false u))+
      ∑ u∈signedRows S N true,F (orientedK true u) := by
  classical
  let neg := S.filter (fun k => k < 0)
  let pos := S.filter (fun k => ¬k < 0)
  have n := nat_reindex neg N false F (fun k hk => by
    have ha := Finset.mem_filter.mp hk;have ⟨ne,bd⟩ := ok k ha.1
    exact ⟨Int.natAbs_pos.mpr ne,bd,oriented_restore _ false ha.2⟩)
  have p := nat_reindex pos N true F (fun k hk => by
    have ha := Finset.mem_filter.mp hk;have ⟨ne,bd⟩ := ok k ha.1
    exact ⟨Int.natAbs_pos.mpr ne,bd,oriented_restore _ true (by dsimp;omega)⟩)
  have hn : signedRows neg N false = signedRows S N false := by
    ext u;simp only [signedRows,Finset.mem_filter,Finset.mem_Icc,neg,orientedK,ite_false,Bool.false_eq_true]
    constructor
    · rintro ⟨a,b,c⟩;exact ⟨a,b⟩
    · rintro ⟨a,b⟩;exact ⟨a,b,by omega⟩
  have hp : signedRows pos N true = signedRows S N true := by
    ext u;simp [signedRows,pos,orientedK]
  rw [←hn,←hp,←p,←n]
  exact (Finset.sum_filter_add_sum_filter_not S (fun k => k<0) F).symm

theorem signed_cols_total (L : Finset ℤ) (P : ℤ → Prop) (F : ℤ → ℂ) (f : Bool) (u N : ℕ)
    (hu : 0<u) (small : ∀ l∈L,P l → l.natAbs ≤ N)
    (neg : ∀ l,P l → (orientedK f u:ℤ)*l < 0) (inside : ∀ l,P l → l ∈ L) :
    (∑ l∈L.filter P,F l) = ∑ b∈Finset.Icc 1 N, if P (orientedL f b) then F (orientedL f b) else 0 := by
  classical
  have restore (l : ℤ) (pl : P l) : (if !f then 0<l else l<0) := by
    have hg := neg l pl
    have up : (0:ℤ) < u := by exact_mod_cast hu
    cases f
    · simpa [orientedK,up] using (show 0 < l from pos_of_mul_pos_right (by simpa [orientedK] using hg : 0 < (u:ℤ)*l) up.le)
    · simpa using (neg_of_mul_neg_right (by simpa [orientedK] using hg : (u:ℤ)*l < 0) up.le)
  have eq (b : ℕ) : orientedK (!f) b = orientedL f b := by cases f <;> rfl
  have a := nat_reindex (L.filter P) N (!f) F (fun l hl => by
    obtain ⟨hm,pl⟩ := Finset.mem_filter.mp hl
    have ne : l ≠ 0 := by intro z;have := neg l pl;simpa [z] using this
    exact ⟨Int.natAbs_pos.mpr ne,small l hm pl,oriented_restore _ _ (restore l pl)⟩)
  rw [a];unfold signedRows;rw [Finset.sum_filter];apply Finset.sum_congr rfl
  intro b hb;rw [eq];by_cases pb : P (orientedL f b) <;> simp [pb,inside _]
end
end DiAdditiveResearch.Arithmetic
end
