import Conjectures.Goldbach.KcTargetThm113Powers.VaughanClosure

namespace GoldbachFewMultiples

lemma coprime_below_cofactor {N v a q t : ℕ} (ha : a.Coprime N) (hq : q.Prime)
    (hs : a*q = N-v) (ht : t ∣ v) (ht0 : 0<t) (htq : t<q) : t.Coprime N := by
  apply Nat.coprime_of_dvd
  intro p hp hpt hpn
  have hd : p ∣ a*q := hs ▸ Nat.dvd_sub hpn (hpt.trans ht)
  rcases hp.dvd_mul.mp hd with hpa | hpq
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa,hpn⟩) ha
  · have he : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    subst p
    exact (not_le_of_gt htq) (Nat.le_of_dvd ht0 hpt)

lemma pair_below_cofactor {N a d r q : ℕ} (hsize : N ≤ 4*(a*q)) (hcenter : d*r ≤ N)
    (hd : 4*a < d) (hr : 4*a < r) : d<q ∧ r<q := by
  have dpos : 0<d := lt_of_le_of_lt (Nat.zero_le _) hd
  have rpos : 0<r := lt_of_le_of_lt (Nat.zero_le _) hr
  have get {x y : ℕ} (hx : 0 < x) (hy : 4*a < y) (hxy : x*y ≤ N) : x < q := by
    by_contra! h
    have h1 : 4*a*q ≤ 4*a*x := Nat.mul_le_mul_left _ h
    have h2 : x*(4*a) < x*y := Nat.mul_lt_mul_of_pos_left hy hx
    have h3 : N ≤ 4*a*q := by simpa only [Nat.mul_assoc] using hsize
    rw [Nat.mul_comm x (4*a)] at h2
    omega
  exact ⟨get dpos hr hcenter, get rpos hd (by simpa only [Nat.mul_comm r d] using hcenter)⟩

lemma mark_cofactor_bigger_than {N a q V : ℕ} (hs : N ≤ 4*(a*q)) (hV : 4*a*V<N) : V<q := by
  by_contra! h
  have h' := Nat.mul_le_mul_left (4*a) h
  rw [Nat.mul_assoc] at h'
  omega

end GoldbachFewMultiples

open Filter in
theorem GoldbachFewMultiples.cutoff_sizes (D : ℝ) :
    ∀ᶠ N : ℕ in atTop, let U := ⌊(N:ℝ)^(3/50:ℝ)⌋₊; let V := ⌊(N:ℝ)^(2/5:ℝ)⌋₊
      U ≤ V ∧ U*V < N ∧ ∀ a : ℕ, (a:ℝ) ≤ (Real.log (N:ℝ))^D → 4*a ≤ U := by
  have small := (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0:ℝ)<3/50)).bound
    (by norm_num : (0:ℝ)<1/4)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually small,eventually_ge_atTop (2:ℕ)] with N hn hN
  have one : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have pos : (0:ℝ)<N := one_pos.trans one
  have lp := Real.log_pos one
  dsimp only
  refine ⟨Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one.le (by norm_num)), ?_, ?_⟩
  · have h₁ := Nat.floor_le (Real.rpow_pos_of_pos pos (3/50:ℝ)).le
    have h₂ := Nat.floor_le (Real.rpow_pos_of_pos pos (2/5:ℝ)).le
    have mul := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    rw [← Real.rpow_add pos] at mul
    have lt : (N:ℝ)^(3/50+2/5:ℝ)<N := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one (by norm_num : (3/50+2/5:ℝ)<1)
    exact_mod_cast mul.trans_lt lt
  · intro a ha
    apply Nat.le_floor
    simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos lp _),abs_of_pos (Real.rpow_pos_of_pos pos _)] at hn
    push_cast
    linarith


namespace GoldbachFewMultiples
open Finset Filter GoldbachPreparation.TypeICenter GoldbachPreparation.TypeICombined
open GoldbachPreparation.VaughanClosure

theorem F_small_masks (D : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ fam : Finset ℕ,
    (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ) ≤ (Real.log N)^D) →
    ∀ v : ℕ, primeCenterF N fam v ≠ 0 →
      (∀ t : ℕ, t∣v → t≤Vcut N → 0<t → t.Coprime N) ∧
      (∀ d r : ℕ, d*r=v → Ucut N<d → Vcut N<r → d.Coprime N ∧ r.Coprime N) := by
  filter_upwards [cutoff_sizes D] with N hsize
  intro fam hf v hF
  obtain ⟨⟨vl,vu⟩,a,ham,had,qp⟩ := F_support hF
  obtain ⟨apos,ac,asize⟩ := hf a ham
  let q := (N-v)/a
  have eq : a*q=N-v := Nat.mul_div_cancel' had
  have vn : v≤N := by omega
  have lower : N ≤ 4*(a*q) := by omega
  obtain ⟨huv,huvt,haft⟩ := hsize
  have UV : Ucut N ≤ Vcut N := huv
  have UVbound : Ucut N * Vcut N < N := huvt
  have aU : 4*a ≤ Ucut N := haft a asize
  have Vq : Vcut N < q := mark_cofactor_bigger_than lower ((Nat.mul_le_mul_right _ aU).trans_lt UVbound)
  refine ⟨fun t ht ts hpos => coprime_below_cofactor ac qp eq ht hpos (ts.trans_lt Vq), ?_⟩
  intro d r hprod hd hr
  have dr := pair_below_cofactor lower (hprod.trans_le vn) (aU.trans_lt hd) ((aU.trans UV).trans_lt hr)
  have dp : 0<d := (Nat.zero_le _).trans_lt hd
  have rp : 0<r := (Nat.zero_le _).trans_lt hr
  exact ⟨coprime_below_cofactor ac qp eq (hprod ▸ dvd_mul_right d r) dp dr.1,
    coprime_below_cofactor ac qp eq (hprod ▸ dvd_mul_left r d) rp dr.2⟩

end GoldbachFewMultiples
