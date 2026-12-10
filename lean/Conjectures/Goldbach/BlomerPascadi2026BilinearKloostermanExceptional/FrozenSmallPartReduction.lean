import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.RingPacketTransfer
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.FrozenSquarefreeModuli
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.EvenSquarefreeMoment

section

open scoped BigOperators Classical InnerProductSpace
open Matrix

namespace BlomerPascadiResearch

theorem ring_box_energy_bound {c : ℕ} [NeZero c] {I : Type*} (s : Finset I)
    (f : I → ZMod c) (hi : Set.InjOn f (s : Set I)) (a : I → ℂ) (ha : ∀ i∈s,‖a i‖≤2) :
    (∑ x,‖packet s f a x‖^2) ≤ 4*(c:ℝ)*s.card := by
  rw [packet_parseval _ _ _ hi]
  calc
    _ ≤ (c:ℝ)*∑ _i ∈ s,(2:ℝ)^2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum (fun i h => pow_le_pow_left₀ (norm_nonneg _) (ha i h) 2)
    _ = _ := by simp; ring

theorem square_box_from_spectral {c : ℕ} [NeZero c] [Fintype (RingLine (ZMod c))] [DecidableEq (RingLine (ZMod c))]
    (hc : 2≤c) {R : ℝ} (hR : 0≤R)
    (henergy : let H := c.sqrt/8+1
      let s := unitInterval c c.sqrt
      ∀ b : ℕ → ℂ, let v := WithLp.toLp 2 (ringLift (fun x => packet s (fun n => (n:ZMod c)) b (-x)))
        ‖(ringSandwich c H).toEuclideanLin v‖^2 ≤ R*‖v‖^2)
    (a b : ℕ → ℂ) (ha : ∀ i,‖a i‖≤1) (hb : ∀ i,‖b i‖≤1) :
    ‖∑ m ∈ unitInterval c c.sqrt,∑ n ∈ unitInterval c c.sqrt,a m*b n*frozenKernel c m n‖^2 ≤
      65536*(c:ℝ)*R := by
  classical
  let H := c.sqrt/8+1
  let s := unitInterval c c.sqrt
  let freq (m : ℕ) := (m:ZMod c)
  let S := ∑ m ∈ s,∑ n ∈ s,a m*b n*frozenKernel c m n
  obtain ⟨hH,_hsq,hphase,hLH⟩ := squarefree_window hc
  have hfreq (m : ℕ) (hm : m∈s) : m≤c.sqrt := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hinj : Set.InjOn freq (s : Set ℕ) := by
    intro m hm n hn h
    exact ((ZMod.natCast_eq_natCast_iff ..).mp h).eq_of_lt_of_lt
      ((hfreq _ hm).trans_lt (Nat.sqrt_lt_self hc)) ((hfreq _ hn).trans_lt (Nat.sqrt_lt_self hc))
  obtain ⟨a',b',ha',hb',heq⟩ := ring_bilinear_sandwich hH hphase s s hfreq hfreq a b (fun i _ => ha i) (fun i _ => hb i)
  let F := ringLift (packet s freq a')
  let G := ringLift (fun x => packet s freq b' (-x))
  let Y := ringSandwich c H *ᵥ G
  have hF : (∑ x,‖F x‖^2) ≤ 4*(c:ℝ)*s.card := (ring_lift_energy _).trans_le (ring_box_energy_bound s freq hinj a' ha')
  have hG : (∑ x,‖G x‖^2) ≤ 4*(c:ℝ)*s.card :=
    (ring_lift_energy _).trans_le ((Equiv.sum_comp (Equiv.neg (ZMod c))
      (fun x => ‖packet s freq b' x‖^2)).trans_le (ring_box_energy_bound s freq hinj b' hb'))
  have hY : (∑ x,‖Y x‖^2) ≤ R*(∑ x,‖G x‖^2) := by
    have he := henergy b'
    change ‖WithLp.toLp 2 Y‖^2 ≤ R*‖WithLp.toLp 2 G‖^2 at he
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at he
    exact he
  have htriangle : ‖F ⬝ᵥ Y‖ ≤ ∑ x,‖F x‖*‖Y x‖ := by
    simpa only [dotProduct,norm_mul] using norm_sum_le Finset.univ (fun x => F x*Y x)
  have hcauchy := (pow_le_pow_left₀ (norm_nonneg _) htriangle 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖F x‖) (fun x => ‖Y x‖))
  change (H:ℂ)^2*S = F ⬝ᵥ Y at heq
  rw [← heq,norm_mul,norm_pow,Complex.norm_natCast] at hcauchy
  have hsc : (s.card:ℝ) ≤ 8*(H:ℝ) := by exact_mod_cast (card_unitInterval_le c c.sqrt).trans hLH
  have hx : (4*(c:ℝ)*s.card) ≤ 32*(c:ℝ)*H := by
    calc
      _ ≤ 4*(c:ℝ)*(8*H) := mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = _ := by ring
  have hmain : (H:ℝ)^2*((H:ℝ)^2*‖S‖^2) ≤ (H:ℝ)^2*(1024*(c:ℝ)^2*R) := by
    calc
      _ = ((H:ℝ)^2*‖S‖)^2 := by ring
      _ ≤ _ := hcauchy
      _ ≤ (32*(c:ℝ)*H)*(R*(32*(c:ℝ)*H)) := by
        apply mul_le_mul (hF.trans hx) (hY.trans (mul_le_mul_of_nonneg_left (hG.trans hx) hR))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hHpos : 0<(H:ℝ) := by exact_mod_cast (show 0<H from hH)
  have hs1 := le_of_mul_le_mul_left hmain (sq_pos_of_pos hHpos)
  have hbound : (c:ℝ) ≤ 64*(H:ℝ)^2 := by
    have hh : c.sqrt.succ ≤ 8*H := by dsimp [H]; omega
    have hc' := (Nat.lt_succ_sqrt' c).le.trans (Nat.pow_le_pow_left hh 2)
    calc
      _ ≤ (8*(H:ℝ))^2 := by exact_mod_cast hc'
      _ = _ := by ring
  have hcpos : 0<(c:ℝ) := by exact_mod_cast (show 0<c by omega)
  apply le_of_mul_le_mul_left (a := (c:ℝ)) _ hcpos
  calc
    (c:ℝ)*‖S‖^2 ≤ (64*(H:ℝ)^2)*‖S‖^2 := mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
    _ = 64*((H:ℝ)^2*‖S‖^2) := by ring
    _ ≤ 64*(1024*(c:ℝ)^2*R) := by gcongr
    _ = _ := by ring

end BlomerPascadiResearch

end

section

open scoped Classical BigOperators MatrixGroups
open Matrix

namespace BlomerPascadiResearch

noncomputable section
local instance (α : Type*) [Finite α] : Fintype α := Fintype.ofFinite α

theorem frozen_large_squarefull_part {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (q D : ℕ) (a b : ℕ → ℂ), Squarefree q → 0<D → q.Coprime D →
      (∀ p,D.factorization p≠1) → 2≤q*D → ((q*D:ℕ):ℝ)^(3/16:ℝ) ≤ D →
      (∀ i,‖a i‖≤1) → (∀ i,‖b i‖≤1) →
      let c := q*D
      ‖∑ m ∈ unitInterval c c.sqrt, ∑ n ∈ unitInterval c c.sqrt,a m*b n*frozenKernel c m n‖ ≤
        C*(c:ℝ)^(47/32+ε:ℝ) := by
  obtain ⟨A,hA,hgate⟩ := regular_sixth_gate (show 0<2*ε by positivity)
  let C := max 1 (65536*A)
  have hC : 1≤C := le_max_left _ _
  have hC2 : 65536*A ≤ C^2 := (le_max_right ..).trans (le_self_pow₀ hC (by decide : (2:ℕ)≠0))
  refine ⟨C,by linarith,?_⟩
  intro q D a b hq hD hcop hfull hc hsize ha hb
  obtain ⟨e,d,he,hd,hed,hedvd,hg⟩ := sixth_level_exists hq hD hcop hfull hsize
  subst D
  let c := q*(e*d)
  let H := c.sqrt/8+1
  have hcN : 0<c := by change 0<q*(e*d); omega
  have hcR : 0<(c:ℝ) := by exact_mod_cast hcN
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero e := ⟨he.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero c := ⟨hcN.ne'⟩
  have hdr : d∣c := (dvd_mul_left d e).trans (dvd_mul_left (e*d) q)
  let π := (modulusHom hdr).rangeRestrict
  let R := A*(c:ℝ)^(31/16+2*ε:ℝ)
  have hR : 0≤R := mul_nonneg hA.le (Real.rpow_nonneg hcR.le _)
  obtain ⟨hH,hH2,_,_⟩ := squarefree_window hc
  have hs : H^2≤c := (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans hH2
  have hτ := hgate c q e d H hdr rfl hH hs hg
  have hB := reduction_kernel_rank hcop hedvd hdr
  have hu (i : ℕ) (hi : i∈unitInterval c c.sqrt) : IsUnit (i:ZMod c) := by
    rw [← ZMod.coe_unitOfCoprime i (Finset.mem_filter.mp hi).2]
    exact Units.isUnit _
  have hmain := square_box_from_spectral (c:=c) hc hR (fun b' =>
    ring_packet_energy_of_trace π (reductionSection hdr) (reduction_section_spec hdr) hB
      (by decide : (3:ℕ)≠0) hR hτ _ _ b' hu) a b ha hb
  let X := (c:ℝ)^(47/32+ε:ℝ)
  have hX : 0≤X := Real.rpow_nonneg hcR.le _
  have hp : (c:ℝ)*(c:ℝ)^(31/16+2*ε:ℝ)=X^2 := by
    dsimp only [X]
    nth_rw 1 [← Real.rpow_one (c:ℝ)]
    rw [← Real.rpow_add hcR,← Real.rpow_mul_natCast hcR.le]
    congr 1
    push_cast; ring
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (mul_nonneg (by linarith : 0≤C) hX)
  calc
    _ ≤ 65536*(c:ℝ)*R := hmain
    _ = (65536*A)*((c:ℝ)*(c:ℝ)^(31/16+2*ε:ℝ)) := by dsimp only [R]; ring
    _ ≤ C^2*X^2 := by rw [hp]; gcongr
    _ = _ := (mul_pow ..).symm

end
end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

def smallPartBound (C ε : ℝ) : Prop :=
  ∀ (q d : ℕ) (a b : ℕ → ℂ), Squarefree q → (¬2∣q) → 0<d → q.Coprime d → 2≤q*d →
    (d:ℝ)≤((q*d:ℕ):ℝ)^(3/8:ℝ) → (∀ m,‖a m‖≤1) → (∀ n,‖b n‖≤1) →
    let c := q*d
    ‖∑ m∈unitInterval c c.sqrt,∑ n∈unitInterval c c.sqrt,a m*b n*frozenKernel c m n‖ ≤
      C*(c:ℝ)^(47/32+ε:ℝ)

theorem frozen_remaining_from_small_parts {ε A : ℝ} (hε : 0<ε) (_hA : 0<A) (hsmall : smallPartBound A ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (c : ℕ) (a b : ℕ → ℂ), 0<c → (∀ m,‖a m‖≤1) → (∀ n,‖b n‖≤1) →
    ‖∑ m∈unitInterval c c.sqrt,∑ n∈unitInterval c c.sqrt,a m*b n*frozenKernel c m n‖ ≤
       C*(c:ℝ)^(47/32+ε:ℝ) := by
  obtain ⟨B,hB,hlarge⟩ := frozen_large_squarefull_part hε
  let C := max 64 (max A B)
  have h64 : 64≤C := le_max_left _ _
  have hAC : A≤C := (le_max_left ..).trans (le_max_right ..)
  have hBC : B≤C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,by linarith,?_⟩
  intro c a b hc ha hb
  have hcR : 0<(c:ℝ) := by exact_mod_cast hc
  have hc1 : 1≤(c:ℝ) := by exact_mod_cast hc
  let X := (c:ℝ)^(47/32+ε:ℝ)
  have hX : 0≤X := Real.rpow_nonneg hcR.le _
  have hfinal (K : ℝ) (hk : K≤C) : K*X ≤ C*X := mul_le_mul_of_nonneg_right hk hX
  by_cases hcut : c<64
  · have ht := frozen_three_halves c c.sqrt c.sqrt a b hc (by simp) (by simp) ha hb
    refine ht.trans ?_
    have h₁ : (c:ℝ)^(1/32:ℝ) ≤ 64 := by
      calc
        _ ≤ (c:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
        _ = _ := Real.rpow_one _
        _ ≤ 64 := by exact_mod_cast hcut.le
    have h₂ : (c:ℝ)^(47/32:ℝ) ≤ X := Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)
    calc
      _ = (c:ℝ)^(1/32:ℝ)*(c:ℝ)^(47/32:ℝ) := by rw [← Real.rpow_add hcR]; norm_num
      _ ≤ 64*X := mul_le_mul h₁ h₂ (Real.rpow_nonneg hcR.le _) (by norm_num)
      _ ≤ _ := hfinal 64 h64
  have hc2 : 2≤c := by omega
  obtain ⟨q,D,_,hD,hprod,hsf,hcop,hfull⟩ := squarefree_squarefull_split hc
  by_cases hmajor : (c:ℝ)^(3/16:ℝ) ≤ D
  · have h := hlarge q D a b hsf hD hcop hfull (hprod ▸ hc2) (hprod ▸ hmajor) ha hb
    simpa only [hprod] using (show _ ≤ _ from (show _ ≤ B*X by simpa only [hprod,X] using h).trans (hfinal B hBC))
  have hD' := (le_of_not_ge hmajor)
  have hpow : (c:ℝ)^(3/16:ℝ)*(c:ℝ)^(3/16:ℝ)=(c:ℝ)^(3/8:ℝ) := by rw [← Real.rpow_add hcR]; norm_num
  by_cases he : 2∣q
  · obtain ⟨k,hk⟩ := he
    have hs := hk ▸ hsf
    have hk2 := Nat.coprime_of_squarefree_mul hs
    have hodd : ¬2∣k := Nat.prime_two.coprime_iff_not_dvd.mp hk2
    have hc' : k*(2*D)=c := by rw [← hprod,hk]; ring
    have h2 : (2:ℝ)≤(c:ℝ)^(3/16:ℝ) := by
      apply le_of_pow_le_pow_left₀ (n:=16) (by decide) (Real.rpow_nonneg hcR.le _)
      rw [← Real.rpow_mul_natCast hcR.le]
      norm_num
      calc
        (65536:ℝ) ≤ (64:ℝ)^3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast Nat.le_of_not_gt hcut) 3
    have hdc : ((2*D:ℕ):ℝ)≤(c:ℝ)^(3/8:ℝ) := by
      push_cast; rw [← hpow]
      exact mul_le_mul h2 hD' (Nat.cast_nonneg _) (Real.rpow_nonneg hcR.le _)
    have hkD : k.Coprime D := hcop.coprime_dvd_left (hk ▸ dvd_mul_left k 2)
    have h := hsmall k (2*D) a b hs.of_mul_right hodd (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨hk2.symm,hkD⟩)
      (hc' ▸ hc2) (hc' ▸ hdc) ha hb
    exact (show _ ≤ A*X by simpa only [hc',X] using h).trans (hfinal A hAC)
  · have hdc := hD'.trans (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num : (3/16:ℝ)≤3/8))
    have h := hsmall q D a b hsf he hD hcop (hprod ▸ hc2) (hprod ▸ hdc) ha hb
    exact (show _ ≤ A*X by simpa only [hprod,X] using h).trans (hfinal A hAC)

end BlomerPascadiResearch

end
