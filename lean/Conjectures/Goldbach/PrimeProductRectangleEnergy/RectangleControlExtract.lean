import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleControlArithmetic
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleControlModular

namespace RectangleControlExtract
open Finset
open RectangleControlMaximum (control)

theorem cast_narrow {K p : ℕ} (hkp : K < p) (A : Finset ℤ)
    (hA : ∀ x∈A,∀ y∈A,y-x < (K:ℤ)) :
    Set.InjOn (fun z : ℤ => (z:ZMod p)) (↑A : Set ℤ) := by
  intro x hx y hy he
  have hk : (K:ℤ) < (p:ℤ) := by exact_mod_cast hkp
  have hp : 0 < (p:ℤ) := by omega
  have hx' := hA x hx y hy
  have hy' := hA y hy x hx
  obtain ⟨z,hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp he
  have hz0 : z=0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hn|hn
    · have hz' : z ≤ -1 := by omega
      have ht := mul_le_mul_of_nonneg_left hz' hp.le
      rw [←hz,mul_neg_one] at ht
      omega
    · have hz' : 1 ≤ z := by omega
      have ht := mul_le_mul_of_nonneg_left hz' hp.le
      rw [←hz,mul_one] at ht
      omega
  rw [hz0,mul_zero] at hz
  omega

theorem test_narrow {K : ℕ} {J : Finset ℤ} (hJ : J∈RectangleControlMaximum.tests K) :
    ∀ x∈J, ∀ y∈J, y-x < (K:ℤ) := by
  intro x hx y hy
  have hJ' : J⊆Finset.Ico 0 (K:ℤ) := Finset.mem_powerset.mp hJ
  obtain ⟨h1,_⟩ := Finset.mem_Ico.mp (hJ' hx)
  obtain ⟨_,h2⟩ := Finset.mem_Ico.mp (hJ' hy)
  omega

theorem moment_trivial (p : ℕ) [Fact p.Prime] (X Y : Finset (ZMod p)) (m : ℕ)
    (hm : X.card ≤ m) (hX : ∀ x∈X,x≠0) (hY : ∀ y∈Y,y≠0) :
    RectangleControlModular.moment p X Y ≤ m^3*Y.card := by
  let r := RectangleControlModular.prodWeight p X Y
  have hc (c : ZMod p) : r c ≤ m := ((RectangleControlModular.weight_bound p X Y c hX hY).trans
    (min_le_left _ _)).trans hm
  calc
    _ ≤ ∑ c : ZMod p,r c * m^2 := by
      apply Finset.sum_le_sum
      intro c _
      calc
        (r c)^3 = r c*(r c)^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hc c) 2)
    _ = (X.card*Y.card)*m^2 := by rw [←Finset.sum_mul,RectangleControlModular.total_weights]
    _ ≤ (m*Y.card)*m^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
    _ = _ := by ring


theorem selected_uniform {K : ℕ} (hK : 0 < K) (A X J S : Finset ℤ) (k t : ℕ)
    (hA : ∀ x∈A,∀ y∈A,y-x < (K:ℤ))
    (hs : RectangleControlSelect.Selection K A X J S k t)
    (p : ℕ) [Fact p.Prime] (hkp : K < p) (hscale : A.card^3 ≤ p)
    (Y : Finset (ZMod p)) (hY : ∀ y∈Y,y≠0) :
    control K A * (RectangleControlModular.moment p (RectangleControlModular.nzImage p X) Y:ℝ) ≤ 500000*((Nat.log 2 (A.card+K)+1:ℕ):ℝ)^5*(X.card:ℝ)^3*(Y.card:ℝ)^2 := by
  classical
  let Z := RectangleControlModular.nzImage p X
  let M := RectangleControlModular.moment p Z Y
  let r := RectangleControlModular.prodWeight p Z Y
  let L : ℝ := ((Nat.log 2 (A.card+K)+1:ℕ):ℝ)
  let u := control K A
  have hL : 1 ≤ L := by
    dsimp [L]
    exact_mod_cast (show 1 ≤ Nat.log 2 (A.card+K)+1 by omega)
  have hL0 : 0 ≤ L := by linarith
  have hu : 0 ≤ u := RectangleControlMaximum.control_nonneg hK A
  have hZ (z : ZMod p) (hz : z∈Z) : z≠0 := RectangleControlModular.nz_nonzero p _ hz
  have hZm : Z.card ≤ X.card := RectangleControlModular.nz_card p _
  have hXA : X.card ≤ A.card := Finset.card_le_card hs.inside
  have hm : 0 < (X.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs.nonempty
  have hM : M ≤ X.card^3*Y.card := moment_trivial p Z Y X.card hZm hZ hY
  change u*(M:ℝ) ≤ 500000*L^5*(X.card:ℝ)^3*(Y.card:ℝ)^2
  by_cases hz : M=0
  · rw [hz,Nat.cast_zero,mul_zero]
    positivity
  have My : 0 < Y.card := by
    by_contra! hy
    have hz' : Y.card=0 := by omega
    have hh : M≤0 := by simpa [hz'] using hM
    exact hz (Nat.eq_zero_of_le_zero hh)
  have hy : 0 < (Y.card:ℝ) := by exact_mod_cast My
  by_cases hbig : u ≤ (Y.card:ℝ)
  · have hM' : (M:ℝ) ≤ (X.card:ℝ)^3*(Y.card:ℝ) := by exact_mod_cast hM
    have hC : 1 ≤ (500000:ℝ)*L^5 := by
      have hi : 1 ≤ L^5 := one_le_pow₀ hL
      nlinarith only [hi]
    calc
      _ ≤ (Y.card:ℝ)*((X.card:ℝ)^3*(Y.card:ℝ)) := by gcongr
      _ = (X.card:ℝ)^3*(Y.card:ℝ)^2 := by ring
      _ ≤ _ := by
        calc
          _ = 1*((X.card:ℝ)^3*(Y.card:ℝ)^2) := by ring
          _ ≤ ((500000:ℝ)*L^5)*((X.card:ℝ)^3*(Y.card:ℝ)^2) :=
            mul_le_mul_of_nonneg_right hC (by positivity)
          _ = _ := by ring
  · have hsmall : J.card*Y.card ≤ p := by
      have hp : (A.card:ℝ)^3 ≤ (p:ℝ) := by exact_mod_cast hscale
      have hcast : (J.card:ℝ)*(Y.card:ℝ) ≤ (p:ℝ) := by
        calc
          _ ≤ (J.card:ℝ)*u := mul_le_mul_of_nonneg_left (lt_of_not_ge hbig).le (Nat.cast_nonneg _)
          _ ≤ _ := (by simpa [u,mul_comm] using hs.test_budget :
            (J.card:ℝ)*u ≤ (A.card:ℝ)^3).trans hp
      exact_mod_cast hcast
    have hw (c : ZMod p) : r c ≤ min X.card Y.card :=
      (RectangleControlModular.weight_bound p Z Y c hZ hY).trans (min_le_min hZm le_rfl)
    have hMo : 0 < M := Nat.pos_of_ne_zero hz
    obtain ⟨i,_,hCn,hcap⟩ := RectangleDyadic.capture (univ : Finset (ZMod p)) r
      (fun c=>r c^3) (A.card+K)
      (fun c _ => ((hw c).trans (min_le_left _ _)).trans (hXA.trans (Nat.le_add_right _ _)))
      (by intro c _ he; simp [he]) hMo
    let l := 2^i
    let C := RectangleDyadic.layer (univ : Finset (ZMod p)) r i
    have hl : 0 < l := by dsimp [l]; positivity
    have hCr : ∀ c∈C, l ≤ r c ∧ r c < 2*l := by
      intro c hc
      exact (RectangleDyadic.layer_bounds hc).2
    have hlm : l ≤ X.card ∧ l ≤ Y.card := by
      obtain ⟨c,hc⟩ := hCn
      exact ⟨(hCr c hc).1.trans ((hw c).trans (min_le_left _ _)),
        (hCr c hc).1.trans ((hw c).trans (min_le_right _ _))⟩
    have hweight : M ≤ 8*(Nat.log 2 (A.card+K)+1)*C.card*l^3 := by
      calc
        _ ≤ (Nat.log 2 (A.card+K)+1)*(∑ c∈C,r c^3) := hcap
        _ ≤ (Nat.log 2 (A.card+K)+1)*(∑ _c∈C,(2*l)^3) := by
          apply Nat.mul_le_mul_left
          exact Finset.sum_le_sum (fun c hc=>Nat.pow_le_pow_left (hCr c hc).2.le 3)
        _ = _ := by simp; ring
    have hf' : C.card*l ≤ ∑ c∈C,r c := by
      calc
        _ = ∑ _c∈C,l := by simp
        _ ≤ _ := Finset.sum_le_sum (fun c hc => (hCr c hc).1)
    have hf : C.card*l ≤ X.card*Y.card := by
      calc
        _ ≤ ∑ c∈C,r c := hf'
        _ ≤ ∑ c : ZMod p,r c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
        _ = Z.card*Y.card := RectangleControlModular.total_weights p Z Y
        _ ≤ _ := Nat.mul_le_mul_right _ hZm
    have hX := cast_narrow hkp X (fun x hx y hy => hA x (hs.inside hx) y (hs.inside hy))
    have hJ := cast_narrow hkp J (test_narrow hs.test)
    have hin := RectangleControlModular.incidence_for_test p X J S Y C t
      hX hJ hY hs.enough_marks hsmall
    have hi' : (t:ℝ)*(l:ℝ)*(C.card:ℝ) ≤ (t:ℝ)*(∑ c∈C,(r c:ℝ)) := by
      rw [mul_assoc,mul_comm (l:ℝ) (C.card:ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hf') (Nat.cast_nonneg _)
    have hI := hi'.trans hin
    exact RectangleControlArithmetic.one_level (u:=u) (L:=L) (k:=(k:ℝ)) (t:=(t:ℝ))
      (b:=(J.card:ℝ)) (s:=(S.card:ℝ)) (m:=(X.card:ℝ)) (y:=(Y.card:ℝ))
      (l:=(l:ℝ)) (n:=(C.card:ℝ)) (F:=(M:ℝ)) hu hL
      (by exact_mod_cast hs.k_pos) (by exact_mod_cast hs.t_pos) hm hy
      (by exact_mod_cast hl) (by exact_mod_cast Finset.card_pos.mpr hCn)
      (by exact_mod_cast hs.k_le) (by exact_mod_cast hs.t_le)
      hs.score_budget (by dsimp [L]; exact_mod_cast hs.mark_budget) (by exact_mod_cast hs.second_budget)
      (by dsimp [L]; exact_mod_cast hweight) (by exact_mod_cast hf)
      (by exact_mod_cast hlm.2) (by exact_mod_cast hlm.1) hI

theorem uniform_piece {K : ℕ} (hK : 0 < K) (A : Finset ℤ) (hA : A.Nonempty)
    (hw : ∀ x∈A,∀ y∈A,y-x < (K:ℤ)) :
    ∃ X : Finset ℤ, X.Nonempty ∧ X⊆A ∧
      ∀ (p : ℕ) [Fact p.Prime], K < p → A.card^3 ≤ p →
        ∀ Y : Finset (ZMod p), (∀ y∈Y,y≠0) →
        control K A * (RectangleControlModular.moment p (RectangleControlModular.nzImage p X) Y:ℝ) ≤ 500000*((Nat.log 2 (A.card+K)+1:ℕ):ℝ)^5*(X.card:ℝ)^3*(Y.card:ℝ)^2 := by
  obtain ⟨X,J,S,k,t,hs⟩ := RectangleControlSelect.choose hK A hA
  exact ⟨X,hs.nonempty,hs.inside,fun p _ hkp hscale Y hY =>
    selected_uniform hK A X J S k t hw hs p hkp hscale Y hY⟩

end RectangleControlExtract
