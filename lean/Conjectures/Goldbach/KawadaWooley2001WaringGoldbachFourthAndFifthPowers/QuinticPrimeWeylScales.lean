import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticPairSymmetry
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticShiftAggregate
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticVaughanRanges
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticTrilinearLock
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticWeylDichotomy
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticDivisorAverage
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDyadicWindows
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticVaughanPrime
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMoments
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.PrimeArc
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticFengLiuHeight

section
namespace KawadaWooley.QuinticBilinear
open KawadaWooley.Bilinear
open Finset KawadaWooley.QuinticWeight
noncomputable section

/-- The rational-approximation condition in the off-diagonal shift estimate. -/
def orderedArc (M : ℕ) (α : ℝ) (p : ℕ × ℕ) (r : ℤ × ℕ) : Prop :=
  0 < r.2 ∧ r.1.natAbs.Coprime r.2 ∧
    (r.2:ℝ)*(1+|pairFreq α p-(r.1:ℝ)/r.2| *(M:ℝ)^5) < (M:ℝ)^(5/16:ℝ)/64

private def swapRat (r : ℤ × ℕ) : ℤ × ℕ := (-r.1,r.2)

private theorem freq_swap (α : ℝ) (p : ℕ × ℕ) :
    pairFreq α p.swap = -pairFreq α p := by
  simp only [pairFreq,frequency,Prod.fst_swap,Prod.snd_swap]
  ring

private theorem error_swap (α : ℝ) (p : ℕ × ℕ) (r : ℤ × ℕ) :
    |pairFreq α p.swap-((swapRat r).1:ℝ)/(swapRat r).2| = |pairFreq α p-(r.1:ℝ)/r.2| := by
  dsimp only [swapRat]
  rw [freq_swap,Int.cast_neg,neg_div,neg_sub_neg,abs_sub_comm]

private theorem mass_swap (M : ℕ) (α : ℝ) (p : ℕ × ℕ) (r : ℤ × ℕ) :
    rationalMass M (pairFreq α p.swap) (swapRat r) = rationalMass M (pairFreq α p) r := by
  unfold rationalMass
  rw [error_swap]
  rfl

private theorem arc_swap {M : ℕ} {α : ℝ} {p : ℕ × ℕ} {r : ℤ × ℕ}
    (h : orderedArc M α p r) : orderedArc M α p.swap (swapRat r) := by
  obtain ⟨hq,hc,he⟩ := h
  refine ⟨hq,by simpa [swapRat] using hc,?_⟩
  rw [error_swap]
  exact he

/-- A reduced fraction meeting the exceptional cutoff at zero frequency must be 0/1. -/
private theorem mass_diag {M : ℕ} {α : ℝ} {p : ℕ × ℕ} {r : ℤ × ℕ}
    (hM : 0<M) (he : p.1=p.2) (h : orderedArc M α p r) :
    rationalMass M (pairFreq α p) r = 1 := by
  have hz : pairFreq α p = 0 := by simp [pairFreq,frequency,he]
  rcases r with ⟨a,q⟩
  obtain ⟨hq,hc,herr⟩ := h
  have hq' : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hM' : (1:ℝ)≤M := by exact_mod_cast hM
  change (q:ℝ)*(1+|pairFreq α p-(a:ℝ)/q| *(M:ℝ)^5) < (M:ℝ)^(5/16:ℝ)/64 at herr
  rw [hz,zero_sub,abs_neg,abs_div,abs_of_pos hq'] at herr
  have hid : (q:ℝ)*(1+|(a:ℝ)|/q*(M:ℝ)^5) = q+|(a:ℝ)| * (M:ℝ)^5 := by field_simp [hq'.ne']
  rw [hid] at herr
  have hroot : (M:ℝ)^(5/16:ℝ) ≤ (M:ℝ) := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM' (by norm_num : (5/16:ℝ)≤1)
  have hpow : (M:ℝ) ≤ (M:ℝ)^5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hM' (by decide : 1≤5)
  have ha : a=0 := by
    by_contra hh
    have hab : (1:ℝ) ≤ |(a:ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (show (1:ℤ)≤|a| by have : 0 < |a| := abs_pos.mpr hh; omega)
    have hprod := mul_le_mul_of_nonneg_right hab (by positivity : (0:ℝ)≤(M:ℝ)^5)
    linarith
  subst a
  have hq1 : q=1 := by simpa using hc
  simp [rationalMass,hz,hq1]

private theorem mass_nonneg (M : ℕ) (θ : ℝ) (r : ℤ × ℕ) : 0 ≤ rationalMass M θ r :=
  div_nonneg (w5_nonneg _) (by positivity)

private theorem pair_box {T : Finset ℕ} {N : ℝ} (ht : ∀ n ∈ T, N≤(n:ℝ) ∧ (n:ℝ)≤4*N)
    {p : ℕ × ℕ} (hp : p ∈ T ×ˢ T) (ho : p.1<p.2) :
    0<p.1 ∧ p.1<p.2 ∧ N≤p.1 ∧ (p.2:ℝ)≤4*N := by
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have hxy : (0:ℝ)<p.2 := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt ho)
  have hN : 0<N := by linarith only [hxy,(ht _ hy).2]
  exact ⟨Nat.cast_pos.mp (hN.trans_le (ht _ hx).1),ho,(ht _ hx).1,(ht _ hy).2⟩

/-- The two orientations of an exceptional pair use independent signed numerators.
After reversing a decreasing pair, both its mass and its admissibility are preserved. -/
theorem ordered_mass_split {M : ℕ} {N α L : ℝ} {T : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {r : ℕ × ℕ → ℤ × ℕ} (hM : 0<M) (hT : ∀ n ∈ T, N≤(n:ℝ) ∧ (n:ℝ)≤4*N)
    (hE : E ⊆ T ×ˢ T) (hr : ∀ p ∈ E, orderedArc M α p (r p))
    (hL : ∀ (S : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℤ × ℕ),
      (∀ p ∈ S, 0<p.1 ∧ p.1<p.2 ∧ N≤p.1 ∧ (p.2:ℝ)≤4*N) →
      (∀ p ∈ S, orderedArc M α p (v p)) →
        (∑ p ∈ S, rationalMass M (pairFreq α p) (v p)) ≤ L) :
    (∑ p ∈ E, rationalMass M (pairFreq α p) (r p)) ≤ T.card+2*L := by
  classical
  let F := fun p => rationalMass M (pairFreq α p) (r p)
  let D := E.filter (fun p => p.1=p.2)
  let U := E.filter (fun p => p.1<p.2)
  let V := E.filter (fun p => p.2<p.1)
  have hp : (∑ p ∈ E, F p) = (∑ p ∈ D, F p)+(∑ p ∈ U, F p)+(∑ p ∈ V, F p) := by
    simp only [D,U,V,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rcases lt_trichotomy p.1 p.2 with h|h|h
    · simp [h,h.ne,not_lt.mpr h.le]
    · simp [h]
    · simp [h,h.ne',not_lt.mpr h.le]
  have hd : (∑ p ∈ D, F p) ≤ T.card := by
    have he : (∑ p ∈ D, F p) = D.card := by
      calc _ = ∑ _p ∈ D, (1:ℝ) := sum_congr rfl (fun p hp =>
              mass_diag hM (mem_filter.mp hp).2 (hr p (mem_filter.mp hp).1))
           _ = _ := by simp
    rw [he]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (hE (mem_filter.mp hp).1)).1
    · intro p hp q hq he
      exact Prod.ext he (by rw [← (mem_filter.mp hp).2,← (mem_filter.mp hq).2]; exact he)
  have hu : (∑ p ∈ U, F p) ≤ L := hL U r
    (fun p hp => pair_box hT (hE (mem_filter.mp hp).1) (mem_filter.mp hp).2)
    (fun p hp => hr p (mem_filter.mp hp).1)
  let S := V.image Prod.swap
  let v := fun p : ℕ × ℕ => swapRat (r p.swap)
  have hv : (∑ p ∈ V, F p) ≤ L := by
    have hbox : ∀ p ∈ S, 0<p.1 ∧ p.1<p.2 ∧ N≤p.1 ∧ (p.2:ℝ)≤4*N := by
      rintro _ hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨he,ho⟩ := mem_filter.mp hq
      have h := mem_product.mp (hE he)
      exact pair_box hT (mem_product.mpr ⟨h.2,h.1⟩) ho
    have harc : ∀ p ∈ S, orderedArc M α p (v p) := by
      rintro _ hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact arc_swap (hr _ (mem_filter.mp hq).1)
    have hs := hL S v hbox harc
    rw [show S = V.image Prod.swap from rfl, sum_image (fun p _ q _ he => Prod.swap_injective he)] at hs
    simpa only [v,Prod.swap_swap,mass_swap,F] using hs
  change (∑ p ∈ E, F p) ≤ _
  rw [hp]
  linarith only [hd,hu,hv]

/-- A single positive ordered-pair bound controls both off-diagonal orientations
in the original cutoff bilinear sum. Diagonal pairs contribute at most one per
index before applying the coefficient bound. -/
theorem quintic_bilinear_ordered_budget {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (α N : ℝ) {M M' : ℕ} (T : Finset ℕ) (lo hi : ℕ → ℕ)
      (a b : ℕ → ℂ) (K L : ℝ), 0<M → M'≤2*M → 0≤K →
      (∀ n ∈ T, N≤(n:ℝ) ∧ (n:ℝ)≤4*N) → (∀ n ∈ T, ‖b n‖≤K) →
      (∀ (S : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℤ × ℕ),
        (∀ p ∈ S, 0<p.1 ∧ p.1<p.2 ∧ N≤p.1 ∧ (p.2:ℝ)≤4*N) →
        (∀ p ∈ S, orderedArc M α p (v p)) →
          (∑ p ∈ S, rationalMass M (pairFreq α p) (v p)) ≤ L) →
      let B := C*(M:ℝ)^(15/16+ε)
      ‖bilinear 5 α M M' T lo hi a b‖^2 ≤ (∑ m ∈ Ioc M M', ‖a m‖^2) *
        (B*(K*T.card)^2+C*(M:ℝ)*K^2*(T.card+2*L)) := by
  classical
  obtain ⟨C,hC,H⟩ := quintic_bilinear_arc_budget (ρ := 1/64) (by norm_num) hε
  refine ⟨C,hC,?_⟩
  intro α N M M' T lo hi a b K L hM hM' hK hT hb hL
  let B := C*(M:ℝ)^(15/16+ε)
  let E := largePairs T α M M' lo hi B
  obtain ⟨r,hr,hbil⟩ := H α T lo hi a b hM hM'
  have hE : E ⊆ T ×ˢ T := filter_subset _ _
  have harc (p : ℕ × ℕ) (hp : p ∈ E) : orderedArc M α p (r p) := by
    obtain ⟨hq,hc,he⟩ := hr p hp
    refine ⟨hq,hc,?_⟩
    linarith only [he]
  have hsum := ordered_mass_split hM hT hE harc hL
  have hnorm : (∑ n ∈ T, ‖b n‖) ≤ K*T.card := calc
    _ ≤ ∑ _n ∈ T, K := sum_le_sum hb
    _ = _ := by simp [mul_comm]
  have hweighted :
      (∑ p ∈ E, ‖b p.1‖*‖b p.2‖*rationalMass M (pairFreq α p) (r p)) ≤
        K^2*(T.card+2*L) := by
    calc
      _ ≤ ∑ p ∈ E, K^2*rationalMass M (pairFreq α p) (r p) := by
        apply sum_le_sum
        intro p hp
        have hh := mem_product.mp (hE hp)
        apply mul_le_mul_of_nonneg_right _ (mass_nonneg ..)
        rw [sq]
        exact mul_le_mul (hb p.1 hh.1) (hb p.2 hh.2) (norm_nonneg _) hK
      _ = K^2*∑ p ∈ E, rationalMass M (pairFreq α p) (r p) := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  apply hbil.trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  change B*(∑ n ∈ T, ‖b n‖)^2+C*M*(∑ p ∈ E, ‖b p.1‖*‖b p.2‖*rationalMass M (pairFreq α p) (r p))
    ≤ B*(K*T.card)^2+C*M*K^2*(T.card+2*L)
  rw [mul_assoc (C*M) (K^2)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun n _ => norm_nonneg (b n)) hnorm 2)
      (show 0 ≤ B by dsimp [B]; positivity)
  · exact mul_le_mul_of_nonneg_left hweighted (by positivity)

end
end KawadaWooley.QuinticBilinear
end

section
namespace KawadaWooley.QuinticShift
open Finset KawadaWooley.QuinticBilinear KawadaWooley.Bilinear KawadaWooley.QuinticWeight
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
/-- Absorb the logarithms, the denominator loss, and the primitive width factor
in the positive-pair estimate into one arbitrarily small power of P. The
nonnegative input W is the damped quintic weight of the global denominator. -/
theorem positive_pair_envelope_sharp {ε C J W₀ : ℝ} (hε : 0<ε) (hC : 0<C) (hJ : 0<J) (hW₀ : 0<W₀) :
    ∃ K : ℝ, 0<K ∧ ∀ {P M N q W : ℝ}, 1024≤P → 1≤M → M≤P → 0<N → 2*M*N=P →
      0≤q → 0≤W →
      let θ := ε/4
      let B := 64*M^(75/16:ℝ)
      let E := W₀/M^(1/16:ℝ)
      let main := P^θ/M^(1/16:ℝ)+q^θ*W*Real.log (2*P)
      C*(B^(θ/12)*(4*N*(1+Real.log (4*N))) + (256*B^(θ/12)*E)*(2*(4*N)^2) +
        (512/M)*(J*P*N*(1+Real.log (2*P))*main)) ≤
        K*(P^ε*(N+N^2/M^(1/16:ℝ)) + N^2*q^θ*(1+Real.log (2*P))^2*W) := by
  let θ := ε/4
  let D := 1+2^θ/θ
  have hθ : 0<θ := by dsimp [θ]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  let G := 8192*W₀
  let F := 4*D+G+1024*J*D+1024*J
  have hG : 0<G := by dsimp [G]; positivity
  have hF : 0<F := by dsimp [F]; positivity
  refine ⟨C*F,mul_pos hC hF,?_⟩
  intro P M N q W hP hM hMP hN hscale hq hW
  have hp : 1≤P := by linarith
  have hp0 : 0<P := zero_lt_one.trans_le hp
  have hm0 : 0<M := zero_lt_one.trans_le hM
  let R := P^θ
  let U := M^(1/16:ℝ)
  let B := 64*M^(75/16:ℝ)
  have hR : 1≤R := Real.one_le_rpow hp hθ.le
  have hr0 : 0<R := zero_lt_one.trans_le hR
  have hu : 0<U := Real.rpow_pos_of_pos hm0 _
  have hr4 : R^4=P^ε := by
    dsimp [R]
    rw [← Real.rpow_mul_natCast hp0.le,show θ*((4:ℕ):ℝ)=ε by dsimp [θ]; ring]
  have hN' : 4*N≤2*P := by nlinarith only [mul_le_mul_of_nonneg_right hM hN.le,hscale]
  have hlog : 1+Real.log (2*P) ≤ D*R := by
    have hl := Real.log_le_rpow_div (mul_nonneg (by norm_num) hp0.le : 0≤2*P) hθ
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hp0.le] at hl
    change _ ≤ (1+2^θ/θ)*P^θ
    calc _ ≤ P^θ+(2^θ*P^θ/θ) := add_le_add hR hl
         _ = _ := by ring
  have hlN : 1+Real.log (4*N) ≤ D*R :=
    (add_le_add_right (Real.log_le_log (by positivity) hN') 1).trans hlog
  have hl0 : 0≤Real.log (2*P) := Real.log_nonneg (by linarith)
  have hlN0 : 0≤1+Real.log (4*N) := by
    have h2N : 1 ≤ 2*N := by
      by_contra! hh
      linarith only [mul_lt_mul_of_pos_left hh hm0,hscale,hMP]
    have h := Real.log_nonneg (show 1≤4*N by linarith)
    linarith
  have hB : B^(θ/12) ≤ R := by
    have hs : M^(75/16:ℝ) ≤ P^5 := by
      apply (Real.rpow_le_rpow hm0.le hMP (by norm_num : (0:ℝ)≤75/16)).trans
      simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (75/16:ℝ)≤5)
    have hb : B ≤ P^6 := calc
      _ ≤ P*P^5 := mul_le_mul (by linarith) hs (Real.rpow_nonneg hm0.le _) hp0.le
      _ = _ := by ring
    calc _ ≤ (P^6)^(θ/12) := Real.rpow_le_rpow (by dsimp [B]; positivity) hb (by positivity)
         _ = P^(6*(θ/12)) := by rw [←Real.rpow_natCast P 6,←Real.rpow_mul hp0.le]; norm_num
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  let V := N^2/U
  let Z := N^2*q^θ*(1+Real.log (2*P))^2*W
  have hv : 0≤V := by dsimp [V]; positivity
  have hz : 0≤Z := by dsimp [Z]; positivity
  have h₁ : B^(θ/12)*(4*N*(1+Real.log (4*N))) ≤ 4*D*R^2*N := calc
    _ ≤ R*(4*N*(D*R)) := by gcongr
    _ = _ := by ring
  have h₂ : (256*B^(θ/12)*(W₀/U))*(2*(4*N)^2) ≤ G*R*V := calc
    _ ≤ (256*R*(W₀/U))*(2*(4*N)^2) := by gcongr
    _ = _ := by dsimp [G,V]; ring
  have hlog' : Real.log (2*P) ≤ 1+Real.log (2*P) := by linarith
  have hl0' : 0≤1+Real.log (2*P) := by linarith
  have h₃ : (512/M)*(J*P*N*(1+Real.log (2*P))*(P^θ/U+q^θ*W*Real.log (2*P))) ≤
      (1024*J*D)*R^2*V+(1024*J)*Z := calc
    _ = 1024*J*N^2*(P^θ/U)*(1+Real.log (2*P)) +
          (1024*J)*N^2*q^θ*W*(1+Real.log (2*P))*Real.log (2*P) := by
            rw [←hscale]; field_simp; ring
    _ ≤ 1024*J*N^2*(P^θ/U)*(D*R) + (1024*J)*N^2*q^θ*W*(1+Real.log (2*P))*(1+Real.log (2*P)) := by gcongr
    _ = _ := by dsimp [V,Z,R]; ring
  have hR1 : R≤R^4 := by simpa only [pow_one] using pow_le_pow_right₀ hR (by decide : 1≤4)
  have hR2 : R^2≤R^4 := pow_le_pow_right₀ hR (by decide : 2≤4)
  have hsub : N≤N+V := by linarith
  have hvsub : V≤N+V := by linarith
  let A := R^4*(N+V)+Z
  have hsum : 0 ≤ R^4*(N+V) := by positivity
  have hmajor : R^4*(N+V) ≤ A := le_add_of_nonneg_right hz
  have hc₁ : 4*D*R^2*N ≤ (4*D)*A := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((mul_le_mul hR2 hsub hN.le (by positivity)).trans hmajor) (by positivity)
  have hc₂ : G*R*V ≤ G*A := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((mul_le_mul hR1 hvsub hv (by positivity)).trans hmajor) hG.le
  have hc₃ : (1024*J*D)*R^2*V ≤ (1024*J*D)*A := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((mul_le_mul hR2 hvsub hv (by positivity)).trans hmajor) (by positivity)
  have hc₄ : (1024*J)*Z ≤ (1024*J)*A :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hsum) (by positivity)
  change C*(_+_+_) ≤ (C*F)*(P^ε*(N+V)+Z)
  rw [←hr4,mul_assoc C F]
  apply mul_le_mul_of_nonneg_left _ hC.le
  change _ ≤ (4*D+G+1024*J*D+1024*J)*A
  linarith only [h₁,h₂,h₃,hc₁,hc₂,hc₃,hc₄]

/-- Positive-pair mass with the global rational term retaining logarithmic loss only. -/
def typeIIEnvelope (ε P M N q W : ℝ) :=
  P^ε*(N+N^2/M^(1/16:ℝ))+N^2*q^(ε/4)*(1+Real.log (2*P))^2*W

def typeIIRationalWeight (P α : ℝ) (a q : ℕ) :=
  w5 q/(1+P^5*|α-(a:ℝ)/q|)

theorem positive_pair_estimate_sharp {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ {M : ℕ} {P N α : ℝ} {q a : ℕ}
      (S : Finset (ℕ × ℕ)) (r : ℕ × ℕ → ℤ × ℕ),
      1024≤P → 0<M → (M:ℝ)≤P → 0<N → N≤M → 2*(M:ℝ)*N=P → 0≤α →
      0<q → a.Coprime q → (q:ℝ)≤P^(5/2:ℝ) → |(q:ℝ)*α-a|≤1/P^(5/2:ℝ) →
      (∀ p ∈ S, 0<p.1 ∧ p.1<p.2 ∧ N≤p.1 ∧ (p.2:ℝ)≤4*N) →
      (∀ p ∈ S, orderedArc M α p (r p)) →
      (∑ p ∈ S, rationalMass M (pairFreq α p) (r p)) ≤
        K*typeIIEnvelope ε P M N q (typeIIRationalWeight P α a q) := by
  let θ := ε/4
  have hθ : 0<θ := by dsimp [θ]; positivity
  obtain ⟨C,J,hC,hJ,H⟩ := positive_pair_estimate hθ
  obtain ⟨K,hK,G⟩ := positive_pair_envelope_sharp hε hC hJ (by positivity : (0:ℝ)<5^3125)
  refine ⟨K,hK,?_⟩
  intro M P N α q a S r hP hM hMP hN hNM hscale hα hq hc hqP he hbox harc
  let W := typeIIRationalWeight P α a q
  have hW : 0≤W := div_nonneg (w5_nonneg _) (by positivity)
  have hw : (q:ℝ)^θ*w5 q*Real.log (2*P)/(1+P^5*|α-(a:ℝ)/q|) =
      (q:ℝ)^θ*W*Real.log (2*P) := by dsimp [W,typeIIRationalWeight]; ring
  have hh := H S r hP hM hMP hN hNM hscale hα hq hc hqP he hbox harc
  dsimp only at hh
  rw [hw] at hh
  exact hh.trans (G hP (by exact_mod_cast hM) hMP hN hscale (Nat.cast_nonneg _) hW)

private theorem box_card {T : Finset ℕ} {N : ℝ} (hN : 0<N)
    (hT : ∀ n ∈ T, N≤(n:ℝ) ∧ (n:ℝ)≤4*N) : (T.card:ℝ) ≤ 4*N := by
  have ht : T ⊆ Icc 1 ⌊4*N⌋₊ := by
    intro n hn
    exact mem_Icc.mpr ⟨Nat.cast_pos.mp (hN.trans_le (hT n hn).1),Nat.le_floor (hT n hn).2⟩
  have h := card_le_card ht
  simp at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

/-- The squared, cutoff Type II sum, with the global denominator carrying only
a small power of q and two logarithms, before estimating the outer coefficients. -/
theorem quintic_typeII_square_sharp {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {M M' : ℕ} {P N α : ℝ} {q a : ℕ} (T : Finset ℕ)
      (lo hi : ℕ → ℕ) (A b : ℕ → ℂ) (K : ℝ),
      1024≤P → 0<M → M'≤2*M → (M:ℝ)≤P → 0<N → N≤M → 2*(M:ℝ)*N=P → 0≤α →
      0<q → a.Coprime q → (q:ℝ)≤P^(5/2:ℝ) → |(q:ℝ)*α-a|≤1/P^(5/2:ℝ) → 0≤K →
      (∀ n ∈ T, N≤(n:ℝ) ∧ (n:ℝ)≤4*N) → (∀ n ∈ T, ‖b n‖≤K) →
      ‖bilinear 5 α M M' T lo hi A b‖^2 ≤
        C*(∑ m ∈ Ioc M M', ‖A m‖^2)*K^2*M *
          typeIIEnvelope ε P M N q (typeIIRationalWeight P α a q) := by
  obtain ⟨C,hC,H⟩ := quintic_bilinear_ordered_budget hε
  obtain ⟨J,hJ,G⟩ := positive_pair_estimate_sharp hε
  refine ⟨C*(20+2*J),by positivity,?_⟩
  intro M M' P N α q a T lo hi A b K hP hM hM' hMP hN hNM heq hα hq hc hqP he hK hT hb
  let W := typeIIRationalWeight P α a q
  let U := (M:ℝ)^(1/16:ℝ)
  let F := typeIIEnvelope ε P M N q W
  let V := ∑ m ∈ Ioc M M', ‖A m‖^2
  let m : ℝ := M
  have hm : 0 < m := Nat.cast_pos.mpr hM
  have hp : 1≤P := by linarith
  have hu : 0<U := Real.rpow_pos_of_pos hm _
  have hv : 0≤V := sum_nonneg (fun _ _ => sq_nonneg _)
  have hW : 0≤W := div_nonneg (w5_nonneg _) (by positivity)
  have hPε := Real.one_le_rpow hp hε.le
  have hh := H α N T lo hi A b K (J*F) hM hM' hK hT hb
    (fun S r hbox harc => G S r hP hM hMP hN hNM heq hα hq hc hqP he hbox harc)
  have hcard := box_card hN hT
  have hbase : m^(15/16+ε) ≤ m*P^ε/U := by
    apply (le_div_iff₀ hu).mpr
    change m^(15/16+ε)*m^(1/16:ℝ) ≤ m*P^ε
    rw [← Real.rpow_add hm,show (15/16:ℝ)+ε+1/16=1+ε by ring,Real.rpow_add hm,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le hMP hε.le) hm.le
  have htail : 0≤N^2*(q:ℝ)^(ε/4)*(1+Real.log (2*P))^2*W := by positivity
  have hF₁ : P^ε*(N^2/U) ≤ F := by
    dsimp only [F,typeIIEnvelope]
    linarith only [htail, mul_nonneg (zero_le_one.trans hPε) hN.le]
  have hF₂ : N ≤ F := by
    have h : N ≤ P^ε*N := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hPε hN.le
    dsimp only [F,typeIIEnvelope]
    linarith only [h,htail,mul_nonneg (zero_le_one.trans hPε) (div_nonneg (sq_nonneg N) hu.le)]
  have hcard' : (T.card:ℝ) ≤ 4*F := hcard.trans (by linarith only [hF₂])
  have h₁ : C*m^(15/16+ε)*(K*T.card)^2 ≤ 16*C*m*K^2*F := calc
    _ ≤ C*(m*P^ε/U)*(K*(4*N))^2 := by gcongr
    _ = 16*C*m*K^2*(P^ε*(N^2/U)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hF₁ (by positivity)
  have h₂ : C*m*K^2*(T.card+2*(J*F)) ≤ C*m*K^2*((4+2*J)*F) :=
    mul_le_mul_of_nonneg_left (by linarith only [hcard']) (by positivity)
  apply hh.trans
  change V*(_+_) ≤ _
  calc _ ≤ V*(16*C*m*K^2*F+C*m*K^2*((4+2*J)*F)) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hv
       _ = _ := by change _ = (C*(20+2*J))*V*K^2*m*F; ring

end
end KawadaWooley.QuinticShift
end

section
namespace KawadaWooley.QuinticPrimeWeyl
open Finset KawadaWooley.Bilinear KawadaWooley.QuinticWeight KawadaWooley.QuinticShift
noncomputable section

/-- Uniform Type II bound with the coefficient energy of the four Vaughan pieces.
The denominator in the column interval is the actual long-variable dyadic scale. -/
def dyadicBilinearBound (P α E : ℝ) : Prop :=
  ∀ {m u : ℕ} (T : Finset ℕ) (lo hi : ℕ → ℕ) (a b : ℕ → ℂ),
    0 < m → m < u → u ≤ 2*m → (m:ℝ) ≤ 2*P^(3/4:ℝ) →
    (m:ℝ) ≤ P → P ≤ 2*(m:ℝ)^2 →
    (∀ n ∈ T, P/(2*m) < (n:ℝ) ∧ (n:ℝ) ≤ 4*(P/(2*m))) →
    (∑ r ∈ Ioc m u, ‖a r‖^2) ≤ (2*m:ℕ)*(1+Real.log (2*P))^3 →
    (∀ n ∈ T, ‖b n‖ ≤ 1+Real.log (2*P)) →
    ‖KawadaWooley.Bilinear.bilinear 5 α m u T lo hi a b‖ ≤ E

/-- Both non-rational terms of the quintic Type II estimate save at least P^(1/64)
throughout these four ranges. -/
theorem vaughan_scale_saving {P M : ℝ} (hP : 1 ≤ P) (hM : 0 < M)
    (hlo : P ≤ 2*M^2) (hhi : M ≤ 2*P^(3/4:ℝ)) :
    P/Real.sqrt (P/(2*M)) ≤ 2*P^(63/64:ℝ) ∧ P/M^(1/32:ℝ) ≤ 2*P^(63/64:ℝ) := by
  have hp : 0 < P := by linarith
  have hn : 0 < P/(2*M) := by positivity
  have hquarter : P^(1/4:ℝ) ≤ 4*(P/(2*M)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    calc _ ≤ P^(1/4:ℝ)*(2*(2*P^(3/4:ℝ))) := by gcongr
         _ = _ := by
           rw [show P^(1/4:ℝ)*(2*(2*P^(3/4:ℝ)))=4*(P^(1/4:ℝ)*P^(3/4:ℝ)) by ring,← Real.rpow_add hp]
           norm_num
  have hsr : P^(1/8:ℝ) ≤ 2*Real.sqrt (P/(2*M)) := by
    have h := Real.sqrt_le_sqrt hquarter
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_eq_rpow (P^(1/4:ℝ)),← Real.rpow_mul hp.le,
      show (1/4:ℝ)*(1/2)=1/8 by norm_num,show Real.sqrt 4=2 by norm_num] at h
    exact h
  have hmroot : P^(1/64:ℝ) ≤ 2*M^(1/32:ℝ) := by
    have h := Real.rpow_le_rpow hp.le hlo (by norm_num : (0:ℝ) ≤ 1/64)
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _),← Real.rpow_natCast_mul hM.le,
      show ((2:ℕ):ℝ)*(1/64)=1/32 by norm_num] at h
    apply h.trans
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  have one (d : ℝ) (hd : 0 < d) (h : P^(1/64:ℝ) ≤ 2*d) :
      P/d ≤ 2*P^(63/64:ℝ) := by
    apply (div_le_iff₀ hd).mpr
    have hx := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hp.le (63/64:ℝ))
    rw [← Real.rpow_add hp,show (63/64:ℝ)+1/64=1 by norm_num,Real.rpow_one] at hx
    linarith
  exact ⟨one _ (Real.sqrt_pos.mpr hn) ((Real.rpow_le_rpow_of_exponent_le hP (by norm_num : (1/64:ℝ) ≤ 1/8)).trans hsr),
    one _ (by positivity) hmroot⟩

/-- The Vaughan dyadic ranges and their coefficient energies convert the squared
Type II estimate to a saving of P^(1/64), with four logarithms on the rational term. -/
theorem quintic_vaughan_typeII {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {P α : ℝ} {q a : ℕ}, 1024≤P → 0≤α →
      0<q → a.Coprime q → (q:ℝ)≤P^(5/2:ℝ) → |(q:ℝ)*α-a|≤1/P^(5/2:ℝ) →
      dyadicBilinearBound P α (C*(P^(63/64+ε) +
        (q:ℝ)^ε*P*(1+Real.log (2*P))^4*Real.sqrt (typeIIRationalWeight P α a q))) := by
  obtain ⟨C,hC,H⟩ := quintic_typeII_square_sharp hε
  let γ := ε/5
  have hγ : 0<γ := by dsimp [γ]; positivity
  let D := 1+2^γ/γ
  have hD : 0<D := by dsimp [D]; positivity
  let c := 4*C*D^5+2*C
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨Real.sqrt c,Real.sqrt_pos.mpr hc,?_⟩
  intro P α q a hP hα hq hcop hqP he m u T lo hi A b hm _ hu hmhi hmP hmlo hbox hrow hcol
  let M : ℝ := m
  let N := P/(2*M)
  let L := 1+Real.log (2*P)
  let W := typeIIRationalWeight P α a q
  let U := M^(1/16:ℝ)
  let V := P^(63/64:ℝ)
  let Y := P^(63/64+ε)
  let Z := (q:ℝ)^ε*P*L^4*Real.sqrt W
  have hp : 1≤P := by linarith
  have hp0 := zero_lt_one.trans_le hp
  have hm0 : 0 < M := Nat.cast_pos.mpr hm
  have hn : 0<N := by dsimp [N]; positivity
  have hU : 0<U := Real.rpow_pos_of_pos hm0 _
  have hw : 0≤W := div_nonneg (w5_nonneg _) (by positivity)
  have hl : 1≤L := by dsimp [L]; linarith only [Real.log_nonneg (show 1≤2*P by linarith)]
  have hl0 := zero_lt_one.trans_le hl
  have hscale : 2*M*N=P := by dsimp [N]; field_simp
  have hNM : N≤M := (div_le_iff₀ (by positivity)).mpr (by linarith only [hmlo])
  have hY : 0≤Y := Real.rpow_nonneg hp0.le _
  have hz : 0≤Z := by dsimp [Z]; positivity
  have hV : 0≤V := Real.rpow_nonneg hp0.le _
  have hεP : 0≤P^ε := Real.rpow_nonneg hp0.le _
  have hF : 0≤typeIIEnvelope ε P M N q W := by dsimp [typeIIEnvelope]; positivity
  have hbnd := H T lo hi A b L hP hm hu hmP hn hNM hscale hα hq hcop hqP he hl0.le
    (fun n hn => ⟨(hbox n hn).1.le,(hbox n hn).2⟩) hcol
  have hrow' : (∑ r ∈ Ioc m u, ‖A r‖^2) ≤ 2*M*L^3 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hrow
  have hstart : ‖bilinear 5 α m u T lo hi A b‖^2 ≤ 2*C*L^5*M^2*typeIIEnvelope ε P M N q W := by
    apply hbnd.trans
    calc _ ≤ C*(2*M*L^3)*L^2*M*typeIIEnvelope ε P M N q W := by gcongr
         _ = _ := by ring
  have hlog : L≤D*P^γ := by
    have h := Real.log_le_rpow_div (by positivity : 0≤2*P) hγ
    rw [Real.mul_rpow (by norm_num) hp0.le] at h
    calc _ ≤ P^γ+2^γ*P^γ/γ := add_le_add (Real.one_le_rpow hp hγ.le) h
         _ = _ := by dsimp [D]; ring
  have hlogpow : L^5≤D^5*P^ε := by
    calc _ ≤ (D*P^γ)^5 := pow_le_pow_left₀ hl0.le hlog 5
         _ = _ := by rw [mul_pow,← Real.rpow_mul_natCast hp0.le,show γ*((5:ℕ):ℝ)=ε by dsimp [γ]; ring]
  obtain ⟨hs₁,hs₂⟩ := vaughan_scale_saving hp hm0 hmlo hmhi
  have h₁ : M^2*N ≤ V^2 := by
    change P/Real.sqrt N ≤ 2*V at hs₁
    have hs := (div_le_iff₀ (Real.sqrt_pos.mpr hn)).mp hs₁
    have heq : 2*M*N = 2*(M*Real.sqrt N)*Real.sqrt N := by
      rw [show 2*(M*Real.sqrt N)*Real.sqrt N=2*M*(Real.sqrt N)^2 by ring,Real.sq_sqrt hn.le]
    rw [←hscale,heq] at hs
    have hf : M*Real.sqrt N ≤ V := by
      linarith only [(le_of_mul_le_mul_right hs (Real.sqrt_pos.mpr hn))]
    have hf' := pow_le_pow_left₀ (mul_nonneg hm0.le (Real.sqrt_nonneg _)) hf 2
    rwa [mul_pow,Real.sq_sqrt hn.le] at hf'
  have h₂ : M^2*(N^2/U) ≤ V^2 := by
    change P/M^(1/32:ℝ) ≤ 2*V at hs₂
    have hs := (div_le_iff₀ (Real.rpow_pos_of_pos hm0 _)).mp hs₂
    rw [←hscale] at hs
    have hf : M*N ≤ V*M^(1/32:ℝ) := by linarith only [hs]
    have hf' := pow_le_pow_left₀ (mul_nonneg hm0.le hn.le) hf 2
    rw [mul_pow,mul_pow,←Real.rpow_mul_natCast hm0.le,show (1/32:ℝ)*((2:ℕ):ℝ)=1/16 by norm_num] at hf'
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hU).mpr hf'
  have hsum : M^2*(N+N^2/U)≤2*V^2 := by linarith only [h₁,h₂]
  have hmain : 2*C*L^5*M^2*(P^ε*(N+N^2/U)) ≤ (4*C*D^5)*Y^2 := by
    have heq : Y = V*P^ε := Real.rpow_add hp0 _ _
    calc _ = (2*C)*L^5*P^ε*(M^2*(N+N^2/U)) := by ring
         _ ≤ (2*C)*(D^5*P^ε)*P^ε*(2*V^2) := by gcongr
         _ = _ := by rw [heq]; ring
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hqp : (q:ℝ)^(ε/4) ≤ ((q:ℝ)^ε)^2 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg q)]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by push_cast; linarith)
  have hlp : L^7 ≤ (L^4)^2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hl (by decide)
  have hscale' : (M*N)^2 ≤ P^2 :=
    pow_le_pow_left₀ (mul_nonneg hm0.le hn.le) (by linarith only [hscale,mul_pos hm0 hn]) 2
  have hrat : 2*C*L^5*M^2*(N^2*(q:ℝ)^(ε/4)*L^2*W) ≤ (2*C)*Z^2 := by
    calc _ = (2*C)*(M*N)^2*(q:ℝ)^(ε/4)*L^7*W := by ring
         _ ≤ (2*C)*P^2*((q:ℝ)^ε)^2*(L^4)^2*W := by gcongr
         _ = _ := by dsimp [Z]; rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hw]; ring
  have hfinal : ‖bilinear 5 α m u T lo hi A b‖^2 ≤ (Real.sqrt c*(Y+Z))^2 := by
    apply hstart.trans
    change 2*C*L^5*M^2*(P^ε*(N+N^2/U)+N^2*(q:ℝ)^(ε/4)*L^2*W) ≤ _
    rw [mul_add,mul_pow,Real.sq_sqrt hc.le]
    have hy2 : Y^2≤(Y+Z)^2 := pow_le_pow_left₀ hY (le_add_of_nonneg_right hz) 2
    have hz2 : Z^2≤(Y+Z)^2 := pow_le_pow_left₀ hz (le_add_of_nonneg_left hY) 2
    have hy' := mul_le_mul_of_nonneg_left hy2 (by positivity : 0≤4*C*D^5)
    have hz' := mul_le_mul_of_nonneg_left hz2 (by positivity : 0≤2*C)
    dsimp only [c]
    linarith only [hmain,hrat,hy',hz']
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hY hz))).mp hfinal

end
end KawadaWooley.QuinticPrimeWeyl
end

section
namespace KawadaWooley.QuinticTrilinear
open Finset QuinticWeight QuinticMonomial AnalyticNumberTheory.ExponentialSums
noncomputable section

private theorem subinterval_rows {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {R N θ : ℝ}, 1≤R → 1≤N → N≤R → 0≤θ → N^15≤R^7 →
      ∃ c s : ℕ, 0<s ∧ c.Coprime s ∧ (s:ℝ)≤(R/N)^(75/16:ℝ) ∧
      |(s:ℝ)*θ-c| ≤ 1/(R/N)^(75/16:ℝ) ∧ ∀ n A L : ℕ, 0<n → (n:ℝ)≤N →
        let X := R/n
        X≤(A:ℝ)+1 → ((A+L:ℕ):ℝ)≤2*X →
        ‖∑ l ∈ Ioc A (A+L), e ((n:ℝ)^5*θ*(l:ℝ)^5)‖ ≤
        C*X^(15/16+ε) + C*X/(1+|θ-(c:ℝ)/s| *R^5)*w5 (s/((n^5).gcd s)) := by
  obtain ⟨C,hC,hw⟩ := quintic_dichotomy hε
  refine ⟨C,hC,?_⟩
  intro R N θ hR hN hNR hθ hscale
  obtain ⟨c,s,hs,hc,hsJ,he,hr⟩ := inner_fraction hR hN hNR hθ hscale
  refine ⟨c,s,hs,hc,hsJ,he,?_⟩
  intro n A L hn hnN
  let X := R/n
  have hn0 := Nat.cast_pos (α:=ℝ).mpr hn
  have hX : 1 ≤ X := (one_le_div hn0).mpr (hnN.trans hNR)
  have hp := zero_lt_one.trans_le hX
  dsimp only
  intro hA hL
  obtain h | ⟨b,r,hr0,hbr,hnear,h⟩ := hw hX (mul_nonneg (pow_nonneg hn0.le 5) hθ) hA hL
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg (mul_nonneg hC.le hp.le)
      (by have := zero_le_one.trans hR; positivity)) (w5_nonneg _)))
  have hlock := (hr n b r hn hnN hr0 hbr hnear).2
  apply h.trans
  apply le_trans (le_of_eq ?_) (le_add_of_nonneg_left (mul_nonneg hC.le (Real.rpow_nonneg hp.le (15/16+ε))))
  calc _ = (C*X)*(w5 r/(1+|(n:ℝ)^5*θ-(b:ℝ)/r| *X^5)) := by ring
       _ = _ := by rw [hlock]; ring

theorem inverse_sum_le {N : ℝ} (hN : 1≤N) :
    (∑ n ∈ Icc 1 ⌊N⌋₊, (n:ℝ)⁻¹) ≤ 1+Real.log N := by
  have hlog : Real.log (⌊N⌋₊:ℝ) ≤ Real.log N :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.floor_pos.mpr hN)) (Nat.floor_le (zero_le_one.trans hN))
  simpa [harmonic_eq_sum_Icc] using (harmonic_le_one_add_log ⌊N⌋₊).trans (add_le_add le_rfl hlog)

theorem short_power_sum {R N t ε : ℝ} (hR : 0<R) (hN : 1≤N) (ht : 0≤t) (hε : 0≤ε) :
    (∑ n ∈ Icc 1 ⌊N⌋₊,(R/n)^(1-t+ε)) ≤ R^(1-t+ε)*N^t*(1+Real.log N) := by
  let u := 1-t+ε
  have hR' := Real.rpow_nonneg hR.le u
  have hN0 := zero_le_one.trans hN
  have he n (hn : n∈Icc 1 ⌊N⌋₊) : (R/n)^u ≤ (R^u*N^t)*(n:ℝ)⁻¹ := by
    have hn0 := Nat.cast_pos (α:=ℝ).mpr (mem_Icc.mp hn).1
    have hn1 : (1:ℝ)≤n := by exact_mod_cast (mem_Icc.mp hn).1
    have hnN := (Nat.le_floor_iff hN0).mp (mem_Icc.mp hn).2
    have ha := Real.rpow_le_rpow_of_exponent_le (x := (n:ℝ)) hn1 (show -u ≤ t-1 by dsimp [u]; linarith)
    have hb := Real.rpow_le_rpow (Nat.cast_nonneg n) hnN ht
    rw [Real.div_rpow hR.le hn0.le,div_eq_mul_inv,←Real.rpow_neg hn0.le]
    apply (mul_le_mul_of_nonneg_left ha hR').trans
    rw [Real.rpow_sub hn0,Real.rpow_one,div_eq_mul_inv,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hR') (by positivity)
  apply (sum_le_sum he).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (inverse_sum_le hN) (mul_nonneg hR' (Real.rpow_nonneg hN0 _))

/-- The fixed-m part of (3.23)–(3.28), with the rational weight preserved
while summing across all n up to N and arbitrary subintervals in l. -/
theorem fixed_rows {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {R N θ : ℝ}, 1≤R → 2≤N → N≤R → 0≤θ → N^15≤R^7 →
      ∃ c s : ℕ, 0<s ∧ c.Coprime s ∧ (s:ℝ)≤(R/N)^(75/16:ℝ) ∧
      |(s:ℝ)*θ-c| ≤ 1/(R/N)^(75/16:ℝ) ∧ ∀ A L : ℕ → ℕ,
      (∀ n ∈ Icc 1 ⌊N⌋₊, R/n ≤ (A n:ℝ)+1 ∧ ((A n+L n:ℕ):ℝ)≤2*(R/n)) →
      (∑ n ∈ Icc 1 ⌊N⌋₊,‖∑ l ∈ Ioc (A n) (A n+L n),e ((n:ℝ)^5*θ*(l:ℝ)^5)‖) ≤
        C*(R^(15/16+ε)*N^(1/16:ℝ)*(1+Real.log N) +
          R/(1+|θ-(c:ℝ)/s| *R^5)*(s:ℝ)^ε*w5 s*Real.log N) := by
  obtain ⟨C,hC,hh⟩ := subinterval_rows hε
  obtain ⟨D,hD,hd⟩ := gcd_weight_average_real hε
  refine ⟨C*(1+D),by positivity,?_⟩
  intro R N θ hR hN hNR hθ hscale
  have hN1 : 1≤N := by linarith
  have hp := zero_lt_one.trans_le hR
  obtain ⟨c,s,hs,hc,hsJ,he,hrow⟩ := hh hR hN1 hNR hθ hscale
  refine ⟨c,s,hs,hc,hsJ,he,?_⟩
  intro A L hAL
  let V := R/(1+|θ-(c:ℝ)/s| *R^5)
  let X := R^(15/16+ε)*N^(1/16:ℝ)*(1+Real.log N)
  let Y := V*(s:ℝ)^ε*w5 s*Real.log N
  have hNlog := Real.log_nonneg hN1
  have hV : 0≤V := div_nonneg hp.le (by positivity)
  have hX : 0≤X := mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg (zero_le_one.trans hN1) _)) (by linarith)
  have hY : 0≤Y := mul_nonneg (mul_nonneg (mul_nonneg hV (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (w5_nonneg _)) hNlog
  have hfir : (∑ n ∈ Icc 1 ⌊N⌋₊,(R/n)^(15/16+ε)) ≤ X := by
    simpa only [show (1:ℝ)-1/16=15/16 by norm_num] using short_power_sum hp hN1 (by norm_num : (0:ℝ)≤1/16) hε.le
  have hsec := hd s N hs hN
  have hnn (n : ℕ) (hn : n∈Icc 1 ⌊N⌋₊) := hrow n (A n) (L n) (mem_Icc.mp hn).1
    ((Nat.le_floor_iff (zero_le_one.trans hN1)).mp (mem_Icc.mp hn).2) (hAL n hn).1 (hAL n hn).2
  have heach (n : ℕ) :
      C*(R/n)/(1+|θ-(c:ℝ)/s| *R^5)*w5 (s/((n^5).gcd s)) =
        (C*V)*(w5 (s/s.gcd (n^5))/(n:ℝ)) := by rw [Nat.gcd_comm]; dsimp only [V]; ring
  apply (sum_le_sum hnn).trans
  simp only [heach,sum_add_distrib,←mul_sum]
  have hadd := add_le_add (mul_le_mul_of_nonneg_left hfir hC.le) (mul_le_mul_of_nonneg_left hsec (mul_nonneg hC.le hV))
  apply hadd.trans
  change C*X+(C*V)*(D*(s:ℝ)^ε*w5 s*Real.log N) ≤ C*(1+D)*(X+Y)
  have hy' : (C*V)*(D*(s:ℝ)^ε*w5 s*Real.log N)=C*D*Y := by dsimp [Y]; ring
  rw [hy']
  nlinarith only [mul_nonneg (mul_nonneg hC.le hD.le) hX,mul_nonneg hC.le hY]

end
end KawadaWooley.QuinticTrilinear
end

section
namespace KawadaWooley.QuinticPrimeWeyl
open Finset AnalyticNumberTheory.ExponentialSums QuinticWeight QuinticMonomial QuinticTrilinear
noncomputable section

private theorem log_or_one_interval {P : ℝ} {A L : ℕ} {z c : ℕ → ℂ} {E : ℝ}
    (hP : 2 ≤ P) (hB : ((A+L:ℕ):ℝ) ≤ 2*P) (hE : 0 ≤ E)
    (hc : c=(fun _ => 1) ∨ c=(fun l : ℕ => (Real.log l:ℂ)))
    (h : ∀ ℓ ≤ L, ‖∑ j ∈ Ioc A (A+ℓ), z j‖ ≤ E) :
    ‖∑ j ∈ Ioc A (A+L), c j*z j‖ ≤ 2*(1+Real.log (2*P))*E := by
  have hl : 0 ≤ Real.log (2*P) := Real.log_nonneg (by linarith)
  rcases hc with rfl|rfl
  · simp only [one_mul]
    exact (h L le_rfl).trans (le_mul_of_one_le_left hE (by linarith))
  obtain rfl|hL := Nat.eq_zero_or_pos L
  · simpa using (show 0 ≤ 2*(1+Real.log (2*P))*E by positivity)
  have hb : 1 ≤ A+L := by omega
  have hb' := Real.log_le_log (Nat.cast_pos.mpr hb) hB
  apply (Vaughan.log_inner_of_unweighted (Nat.le_add_right ..) hb z hE fun t hat ht => ?_).trans
  · exact mul_le_mul_of_nonneg_right (by linarith only [hb']) hE
  · simpa only [Nat.add_sub_of_le hat] using h (t-A) (by omega)

/-- Uniform quintic short-dilation estimate over every initial subinterval. -/
theorem quintic_short_vaughan {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {P P' α : ℝ} {q a : ℕ} (u c : ℕ → ℂ),
      256≤P → P≤P' → P'≤2*P → 0≤α → 0<q → a.Coprime q →
      (q:ℝ)≤P^(5/2:ℝ) → |(q:ℝ)*α-a|≤1/P^(5/2:ℝ) →
      (∀ m ∈ Icc 1 ⌊P^(1/4:ℝ)⌋₊, ‖u m‖≤1+Real.log m) →
      (c=(fun _ => 1) ∨ c=(fun l : ℕ => (Real.log l:ℂ))) →
      ‖∑ m ∈ Icc 1 ⌊P^(1/4:ℝ)⌋₊, u m *
          ∑ l ∈ Ioc ⌊P/(m:ℝ)⌋₊ ⌊P'/(m:ℝ)⌋₊, c l*e (α*((m:ℝ)*l)^5)‖ ≤
        C*(P^(61/64+ε)+(q:ℝ)^ε*w5 q*P*(1+Real.log (2*P))^4/(1+|α-(a:ℝ)/q| *P^5)) := by
  let δ := ε/2
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨B,hB,hw⟩ := quintic_dichotomy hδ
  obtain ⟨D,hD,hg⟩ := gcd_weight_average_real hε
  obtain ⟨F,hF,hlabs⟩ := Vaughan.typeI_log_absorb hδ
  refine ⟨2*B*(F+D),by positivity,?_⟩
  intro P P' α q a u c hP hPP' hP' hα hq hcq hqP he hu hc
  let M := P^(1/4:ℝ)
  let H := 1+Real.log (2*P)
  let Z := 1+|α-(a:ℝ)/q| *P^5
  let X := fun m : ℕ => P/(m:ℝ)
  let W := fun m : ℕ => w5 (q/q.gcd (m^5))/(m:ℝ)
  let E := fun m : ℕ => (X m)^(15/16+δ)+P/Z*W m
  have hp : 1≤P := by linarith
  have hp0 := zero_lt_one.trans_le hp
  have hM : 2≤M := by
    calc (2:ℝ) ≤ (256:ℝ)^(1/4:ℝ) := by rw [show (256:ℝ)=4^4 by norm_num,← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤4)]; norm_num
         _ ≤ M := Real.rpow_le_rpow (by norm_num) hP (by norm_num)
  have hM1 : 1≤M := by linarith
  have hMP : M≤P := Real.rpow_le_self_of_one_le hp (by norm_num)
  have hH : 1≤H := by dsimp [H]; linarith only [Real.log_nonneg (show 1≤2*P by linarith)]
  have hH' := zero_lt_one.trans_le hH
  have hZ : 0<Z := by dsimp [Z]; positivity
  have hlog : 1+Real.log M≤H := add_le_add le_rfl (Real.log_le_log (by linarith) (by linarith))
  have each (m : ℕ) (hm : m∈Icc 1 ⌊M⌋₊) :
      ‖u m * ∑ l ∈ Ioc ⌊P/(m:ℝ)⌋₊ ⌊P'/(m:ℝ)⌋₊, c l*e (α*((m:ℝ)*l)^5)‖ ≤
        2*H^2*B*E m := by
    have hm0 := Nat.cast_pos (α:=ℝ).mpr (mem_Icc.mp hm).1
    have hm1 : 1≤(m:ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
    have hmM := (Nat.le_floor_iff (zero_le_one.trans hM1)).mp (mem_Icc.mp hm).2
    have hmP := hmM.trans hMP
    have hx : 1 ≤ X m := (one_le_div hm0).mpr hmP
    have hxP : X m≤P := div_le_self hp0.le hm1
    let A := ⌊X m⌋₊
    let V := ⌊P'/(m:ℝ)⌋₊
    let L := V-A
    have hAV : A≤V := Nat.floor_mono (div_le_div_of_nonneg_right hPP' hm0.le)
    have hend : A+L=V := by dsimp [L]; omega
    have hV : (V:ℝ)≤2*X m :=
      (Nat.floor_le (div_nonneg (by linarith) hm0.le)).trans ((div_le_div_of_nonneg_right hP' hm0.le).trans_eq (by dsimp [X]; ring))
    have hscale : (m:ℝ)^15≤P^7*1 := by
      apply (pow_le_pow_left₀ hm0.le hmM 15).trans
      dsimp [M]
      rw [←Real.rpow_mul_natCast hp0.le,←Real.rpow_natCast P 7,mul_one]
      exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
    have hE : 0≤E m := by dsimp [E,W]; positivity [w5_nonneg (q/q.gcd (m^5))]
    have hraw (t : ℕ) (ht : t≤L) :
        ‖∑ l ∈ Ioc A (A+t), e (α*((m:ℝ)*l)^5)‖ ≤ B*E m := by
      have htop : ((A+t:ℕ):ℝ)≤2*X m := (Nat.cast_le.mpr (by omega : A+t≤V)).trans hV
      have h := hw hx (mul_nonneg (pow_nonneg hm0.le 5) hα) (Nat.lt_floor_add_one (X m)).le htop
      have hphase (l : ℕ) : α*((m:ℝ)*l)^5=(m:ℝ)^5*α*(l:ℝ)^5 := by ring
      simp only [hphase]
      rcases h with h|⟨b,s,hs,hbs,hnear,h⟩
      · exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by dsimp [W]; positivity [w5_nonneg (q/q.gcd (m^5))])) hB.le)
      · have hlock := (outer_fraction hp0 hm0 (N:=1) one_pos (mem_Icc.mp hm).1 (le_refl _) hscale
             hq hcq hqP he hs hbs (by simpa only [mul_one] using hnear)).2
        have heq : B*w5 s*X m/(1+|(m:ℝ)^5*α-(b:ℝ)/s| *(X m)^5)=B*(P/Z*W m) := by
          rw [show B*w5 s*X m/(1+|(m:ℝ)^5*α-(b:ℝ)/s| *(X m)^5)=
            B*X m*(w5 s/(1+|(m:ℝ)^5*α-(b:ℝ)/s| *(X m)^5)) by ring,hlock]
          dsimp only [X,Z,W]
          rw [Nat.gcd_comm]
          ring
        exact h.trans (heq.le.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (zero_le_one.trans hx) _)) hB.le))
    have hl := log_or_one_interval (P:=P) (A:=A) (L:=L) (by linarith) (by rw [hend]; linarith only [hV,hxP])
      (mul_nonneg hB.le hE) hc hraw
    rw [hend] at hl
    have huu := (hu m hm).trans (add_le_add le_rfl (Real.log_le_log hm0 (show (m:ℝ)≤2*P by linarith)))
    rw [norm_mul]
    apply (mul_le_mul huu hl (norm_nonneg _) hH'.le).trans_eq
    change H*(2*H*(B*E m))=_
    ring
  have herr := short_power_sum hp0 hM1 (t:=1/16) (by norm_num) hδ.le
  rw [show (1:ℝ)-1/16=15/16 by norm_num] at herr
  have hscale : P^(15/16+δ)*M^(1/16:ℝ)=P^(61/64+δ) := by
    dsimp [M]; rw [←Real.rpow_mul hp0.le,←Real.rpow_add hp0]; congr 1; ring
  rw [hscale] at herr
  have herr' := herr.trans (mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hp0.le _))
  have hsum := hg q M hq hM
  have hsum' : (∑ m ∈ Icc 1 ⌊M⌋₊, W m)≤D*(q:ℝ)^ε*w5 q*H := hsum.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hlog]) (by positivity [w5_nonneg q]))
  apply (norm_sum_le _ _).trans ((sum_le_sum each).trans ?_)
  rw [←mul_sum]
  simp only [E,sum_add_distrib,←mul_sum]
  apply (mul_le_mul_of_nonneg_left (add_le_add herr' (mul_le_mul_of_nonneg_left hsum' (div_nonneg hp0.le hZ.le)))
    (by positivity : 0≤2*H^2*B)).trans
  let T := (q:ℝ)^ε*w5 q*P*H^4/Z
  have ht : 0≤T := by dsimp [T]; positivity [w5_nonneg q]
  have hlog3 : H^3≤F*P^δ := (pow_le_pow_right₀ hH (by decide : 3≤4)).trans (hlabs P (by linarith))
  have heq : P^(61/64+δ)*P^δ=P^(61/64+ε) := by rw [←Real.rpow_add hp0]; congr 1; dsimp [δ]; ring
  have h₁ := mul_le_mul_of_nonneg_left hlog3 (Real.rpow_nonneg hp0.le (61/64+δ))
  have h₂ : D*((q:ℝ)^ε*w5 q*P*H^3/Z) ≤ D*T := by
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply div_le_div_of_nonneg_right _ hZ.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by decide : 3≤4)) (by positivity [w5_nonneg q])
  have hb : P^(61/64+δ)*H^3≤F*P^(61/64+ε) := by
    apply h₁.trans_eq; rw [←heq]; ring
  change 2*H^2*B*(_+P/Z*(D*(q:ℝ)^ε*w5 q*H)) ≤ (2*B*(F+D))*(P^(61/64+ε)+T)
  calc _ = 2*B*(P^(61/64+δ)*H^3+D*((q:ℝ)^ε*w5 q*P*H^3/Z)) := by ring
       _ ≤ 2*B*(F*P^(61/64+ε)+D*T) := mul_le_mul_of_nonneg_left (add_le_add hb h₂) (by positivity)
       _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hB.le hD.le) (Real.rpow_nonneg hp0.le (61/64+ε)),mul_nonneg (mul_nonneg hB.le hF.le) ht]

end
end KawadaWooley.QuinticPrimeWeyl
end

section
namespace KawadaWooley.QuinticPrimeWeyl
open KawadaWooley.Vaughan
open Finset AnalyticNumberTheory.ExponentialSums
noncomputable section

/-- Quintic exponential sum with two independent cutoffs and a product in (P,B]. -/
def rectangle (P B X Y U V : ℕ) (α : ℝ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Ioc X Y, ∑ n ∈ Ioc U V, if P < m*n ∧ m*n ≤ B then
    a m*b n*e (α*((m:ℝ)*n)^5) else 0

/-- Orient the sum exactly as the large-factor bilinear form, with natural division endpoints. -/
theorem rectangle_eq_bilinear (P B X Y U V : ℕ) (α : ℝ) (a b : ℕ → ℂ) :
    rectangle P B X Y U V α a b = KawadaWooley.Bilinear.bilinear 5 α X Y (Ioc U V)
      (fun n => P/n) (fun n => B/n) a b := by
  unfold rectangle KawadaWooley.Bilinear.bilinear
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  have hn' : 0 < n := (Nat.zero_le U).trans_lt (mem_Ioc.mp hn).1
  simp only [KawadaWooley.Bilinear.phase,mem_Ioc,Nat.div_lt_iff_lt_mul hn',Nat.le_div_iff_mul_le hn']
  split_ifs <;> simp [mul_assoc]

/-- Interchange row and column weights while retaining both sharp product boundaries. -/
theorem rectangle_transpose (P B X Y U V : ℕ) (α : ℝ) (a b : ℕ → ℂ) :
    rectangle P B X Y U V α a b = rectangle P B U V X Y α b a := by
  unfold rectangle
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  rw [Nat.mul_comm m n,mul_comm (m:ℝ) n,mul_comm (a m) (b n)]

/-- The product bounds force the small variable into P/Y < n ≤ B/(X+1). -/
theorem rectangle_clip (P B X Y U V : ℕ) (α : ℝ) (a b : ℕ → ℂ) :
    rectangle P B X Y U V α a b =
      rectangle P B X Y (max U (P/Y)) (min V (B/(X+1))) α a b := by
  unfold rectangle
  apply sum_congr rfl
  intro m hm
  symm
  apply sum_subset (Ioc_subset_Ioc (le_max_left ..) (min_le_left ..))
  intro n hn hbad
  by_cases h : P < m*n ∧ m*n≤B
  · exfalso
    apply hbad
    have hm' := mem_Ioc.mp hm
    have hn' := mem_Ioc.mp hn
    have hY : 0 < Y := by omega
    apply mem_Ioc.mpr
    constructor
    · apply max_lt hn'.1
      exact (Nat.div_lt_iff_lt_mul hY).2 ((h.1.trans_le (Nat.mul_le_mul_right n hm'.2)).trans_eq (Nat.mul_comm Y n))
    · apply le_min hn'.2
      apply (Nat.le_div_iff_mul_le (by omega)).2
      simpa only [Nat.mul_comm n (X+1)] using (Nat.mul_le_mul_right n hm'.1).trans h.2
  · simp only [if_neg h]

theorem rectangle_split {P B X Y Z U V : ℕ} (hXY : X ≤ Y) (hYZ : Y ≤ Z)
    (α : ℝ) (a b : ℕ → ℂ) : rectangle P B X Z U V α a b =
      rectangle P B X Y U V α a b + rectangle P B Y Z U V α a b :=
  (sum_Ioc_consecutive _ hXY hYZ).symm

/-- Each dyadic rectangle has its natural short-column support N < n ≤ 4N,
where N = P/(2m), without changing the cutoffs in the last rectangle. -/
theorem rectangle_dyadic_bound {P B X Y U V : ℕ} (α : ℝ) (a b : ℕ → ℂ) {E : ℝ}
    (hE : 0 ≤ E) (hX : 0 < X)
    (h : ∀ m u : ℕ, X ≤ m → m < u → u ≤ min Y (2*m) →
      ‖KawadaWooley.Bilinear.bilinear 5 α m u (Ioc (max U (P/u)) (min V (B/(m+1))))
        (fun n => P/n) (fun n => B/n) a b‖ ≤ E) :
    ‖rectangle P B X Y U V α a b‖ ≤ ((Nat.log 2 Y+1:ℕ):ℝ)*E := by
  apply dyadic_window_bound _ hE hX
  intro m u hm hu hcut
  change ‖rectangle P B m u U V α a b‖ ≤ E
  rw [rectangle_clip,rectangle_eq_bilinear]
  exact h m u hm hu hcut

/-- Recover the unmasked short-variable sum using its integer-division endpoints. -/
theorem rectangle_full_inner (P B X Y : ℕ) (α : ℝ) (a b : ℕ → ℂ) :
    rectangle P B X Y 0 B α a b = ∑ m ∈ Ioc X Y, a m*∑ n ∈ Ioc (P/m) (B/m),
      b n*e (α*((m:ℝ)*n)^5) := by
  unfold rectangle
  apply sum_congr rfl
  intro m hm
  have hm' : 0 < m := (Nat.zero_le X).trans_lt (mem_Ioc.mp hm).1
  have hf : (Ioc 0 B).filter (fun n : ℕ => P < m*n ∧ m*n ≤ B) = Ioc (P/m) (B/m) := by
    ext n
    simp only [mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul hm',Nat.le_div_iff_mul_le hm',Nat.mul_comm n m]
    constructor
    · exact fun h => h.2
    · intro h
      have h1 : 0 < n := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at h
      exact ⟨⟨h1,(Nat.le_mul_of_pos_left n hm').trans h.2⟩,h⟩
  rw [mul_sum,←hf,sum_filter]
  apply sum_congr rfl
  intro n _
  split_ifs <;> ring

theorem block_as_rectangle (P B : ℕ) (a b : ℕ → ℝ) (α : ℝ) :
    block P B a b 4 α = rectangle P B 0 B 0 B α (fun n => (a n:ℂ)) (fun n => (b n:ℂ)) := by
  rw [rectangle_full_inner]
  unfold block
  simp only [Finset.mul_sum,oscillation_eq,Nat.cast_mul,show 4+1=5 by rfl,mul_assoc]

theorem rectangle_outer_congr {P B X Y U V : ℕ} {α : ℝ} {a a' b : ℕ → ℂ}
    (h : ∀ m ∈ Ioc X Y, a m = a' m) :
    rectangle P B X Y U V α a b = rectangle P B X Y U V α a' b := by
  apply sum_congr rfl
  intro m hm
  simp only [h m hm]

theorem rectangle_mask_outer {P B X Y U V C D : ℕ} (α : ℝ) (a b : ℕ → ℂ)
    (h : Ioc C D ⊆ Ioc X Y) :
    rectangle P B X Y U V α (fun m => if m ∈ Ioc C D then a m else 0) b =
      rectangle P B C D U V α a b := by
  have hf : (Ioc X Y).filter (fun m => m ∈ Ioc C D) = Ioc C D := by
    ext m
    simp only [mem_filter]
    exact ⟨And.right,fun hm => ⟨h hm,hm⟩⟩
  unfold rectangle
  conv_rhs => rw [←hf,sum_filter]
  apply sum_congr rfl
  intro m hm
  by_cases hi : m ∈ Ioc C D
  · simp only [if_pos hi]
  · simp only [if_neg hi,zero_mul,ite_self,Finset.sum_const_zero]

/-- Restrict a row variable when its weight vanishes off the requested interval. -/
theorem rectangle_support {P B X Y U V C D : ℕ} (α : ℝ) (a b : ℕ → ℂ)
    (h : Ioc C D ⊆ Ioc X Y) (hz : ∀ m ∈ Ioc X Y, m ∉ Ioc C D → a m=0) :
    rectangle P B X Y U V α a b = rectangle P B C D U V α a b := by
  apply (rectangle_outer_congr (a' := fun m => if m ∈ Ioc C D then a m else 0) ?_).trans
    (rectangle_mask_outer α a b h)
  intro m hm
  split_ifs with hi
  · rfl
  · exact hz m hm hi

end
end KawadaWooley.QuinticPrimeWeyl
end

section
namespace KawadaWooley.QuinticPrimeWeyl
open KawadaWooley.Vaughan
open Finset ArithmeticFunction
noncomputable section

abbrev realRectangle (P B X Y U V : ℕ) (α : ℝ) (a b : ℕ → ℝ) :=
  rectangle P B X Y U V α (fun m => (a m:ℂ)) (fun n => (b n:ℂ))

private theorem lambdaZero_support {U V v : ℕ} (hv : U*V < v) : lambdaZero U V v=0 := by
  rw [lambdaZero,ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro d hd
  have hpair := (Nat.mem_divisorsAntidiagonal.mp hd).1
  by_cases h : d.1 ≤ V
  · have h' : ¬ d.2 ≤ U := by
      intro hz
      have hw := Nat.mul_le_mul h hz
      rw [hpair,Nat.mul_comm V U] at hw
      omega
    simp [smallLambda,truncation,h']
  · simp [smallMu_eq,h]

private theorem flip_middle (P B U V : ℕ) (α : ℝ) (a b : ℕ → ℝ) :
    realRectangle P B U V 0 B α a b =
      realRectangle P B (P/V) (B/(U+1)) U V α b a := by
  unfold realRectangle
  rw [rectangle_clip,rectangle_transpose]
  simp only [Nat.zero_max,min_eq_right (Nat.div_le_self B (U+1))]

private theorem truncate_large {P B U V : ℕ} (hPB : P ≤ B) (hV : 1 ≤ V)
    (α : ℝ) (a b : ℕ → ℝ) :
    realRectangle P B V B U B α a b =
      realRectangle P B V (B/(U+1)) U B α a b := by
  unfold realRectangle
  rw [rectangle_transpose,rectangle_clip,rectangle_transpose]
  have hdiv : P/B ≤ V := by
    obtain rfl|hb := Nat.eq_zero_or_pos B
    · simp
    · exact ((Nat.div_le_div_right hPB).trans_eq (Nat.div_self hb)).trans hV
  simp only [max_eq_left hdiv,min_eq_right (Nat.div_le_self B (U+1))]

/-- The three exact equalities used in (3.39)–(3.47). The medium pieces
are transposed, and the Type II longer variable ends at B/(U+1). -/
theorem vaughan_rectangle_dissection {P B U V : ℕ} (hPB : P ≤ B) (hU : 1 ≤ U)
    (hUV : U ≤ V) (hUVB : U*V ≤ B) (α : ℝ) :
    let W := B/(U+1)
    let J := P/V
    let logW := fun n : ℕ => Real.log n
    let oneW := fun _ : ℕ => (1:ℝ)
    (block P B (smallMu V) logW 4 α =
      realRectangle P B 0 U 0 B α (smallMu V) logW +
      realRectangle P B J W U V α logW (smallMu V)) ∧
    (block P B (lambdaZero U V) oneW 4 α =
      (realRectangle P B 0 U 0 B α (lambdaZero U V) oneW +
       realRectangle P B J W U V α oneW (lambdaZero U V)) +
      realRectangle P B V (U*V) 0 B α (lambdaZero U V) oneW) ∧
    (block P B (fun m => if V < m then lambdaOne V m else 0)
        (fun n => if U < n then vonMangoldt n else 0) 4 α =
      realRectangle P B V W U B α (lambdaOne V) vonMangoldt) := by
  dsimp only
  have hV : 1 ≤ V := hU.trans hUV
  have hVV : V ≤ U*V := Nat.le_mul_of_pos_left V hU
  have hVB := hVV.trans hUVB
  have hsub (x y : ℕ) (hy : y ≤ B) : Ioc x y ⊆ Ioc 0 B := Ioc_subset_Ioc (Nat.zero_le x) hy
  constructor
  · rw [block_as_rectangle]
    rw [rectangle_support (C := 0) (D := V) α _ _ (hsub 0 V hVB) (by
      intro m hm hn
      have hh : ¬m ≤ V := fun hv => hn (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,hv⟩)
      simp [smallMu_eq,hh])]
    rw [rectangle_split (Nat.zero_le U) hUV,← flip_middle P B U V α (smallMu V) (fun n => Real.log n)]
  constructor
  · rw [block_as_rectangle]
    rw [rectangle_support (C := 0) (D := U*V) α _ _ (hsub 0 _ hUVB) (by
      intro m hm hn
      have hh : U*V < m := lt_of_not_ge (fun hv => hn (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,hv⟩))
      simp only [lambdaZero_support hh,Complex.ofReal_zero])]
    rw [rectangle_split (Nat.zero_le V) hVV,rectangle_split (Nat.zero_le U) hUV,
      ← flip_middle P B U V α (lambdaZero U V) (fun _ => 1)]
  · let A := fun m : ℕ => (lambdaOne V m:ℂ)
    let G := fun n : ℕ => (vonMangoldt n:ℂ)
    let maskA := fun m : ℕ => if m ∈ Ioc V B then A m else 0
    let maskG := fun n : ℕ => if n ∈ Ioc U B then G n else 0
    rw [block_as_rectangle]
    calc _ = rectangle P B 0 B 0 B α maskA maskG := by
              unfold rectangle
              apply sum_congr rfl
              intro m hm
              apply sum_congr rfl
              intro n hn
              dsimp only [maskA,maskG,A,G]
              by_cases hm' : V < m <;> by_cases hn' : U < n <;>
                simp [mem_Ioc,(mem_Ioc.mp hm).2,(mem_Ioc.mp hn).2,hm',hn']
         _ = rectangle P B V B 0 B α A maskG := rectangle_mask_outer α A maskG (hsub V B le_rfl)
         _ = rectangle P B 0 B V B α maskG A := rectangle_transpose ..
         _ = rectangle P B U B V B α G A := rectangle_mask_outer α G A (hsub U B le_rfl)
         _ = rectangle P B V B U B α A G := rectangle_transpose ..
         _ = _ := truncate_large hPB hV α (lambdaOne V) vonMangoldt

/-- A uniform absolute bound on a clipped Type II bilinear sum in one dyadic interval. -/
def dyadicEstimate (P B X Y U V : ℕ) (α : ℝ) (a b : ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ m u : ℕ, X ≤ m → m < u → u ≤ min Y (2*m) →
    ‖KawadaWooley.Bilinear.bilinear 5 α m u (Ioc (max U (P/u)) (min V (B/(m+1))))
      (fun n => P/n) (fun n => B/n) (fun n => (a n:ℂ)) (fun n => (b n:ℂ))‖ ≤ E

/-- The four dyadic dissections (3.39), (3.41), (3.42), and (3.46), with a common
number of intervals. The two initial short sums are precisely the Type I pieces. -/
theorem vaughan_dyadic_reduction {P B U V : ℕ} (hPB : P ≤ B) (hU : 1 ≤ U)
    (hUV : U ≤ V) (hVP : V ≤ P) (hUVB : U*V ≤ B) (α : ℝ) {I E : ℝ}
    (hE : 0 ≤ E)
    (hI₁ : ‖realRectangle P B 0 U 0 B α (smallMu V) (fun n => Real.log n)‖ ≤ I)
    (hI₂ : ‖realRectangle P B 0 U 0 B α (lambdaZero U V) (fun _ => 1)‖ ≤ I)
    (h₁ : dyadicEstimate P B (P/V) (B/(U+1)) U V α (fun n => Real.log n) (smallMu V) E)
    (h₂ : dyadicEstimate P B (P/V) (B/(U+1)) U V α (fun _ => 1) (lambdaZero U V) E)
    (h₃ : dyadicEstimate P B V (U*V) 0 B α (lambdaZero U V) (fun _ => 1) E)
    (h₄ : dyadicEstimate P B V (B/(U+1)) U B α (lambdaOne V) vonMangoldt E) :
    let J := ((Nat.log 2 B+1:ℕ):ℝ)*E
    (‖block P B (smallMu V) (fun n => Real.log n) 4 α‖ ≤ I+J) ∧
    (‖block P B (lambdaZero U V) (fun _ => 1) 4 α‖ ≤ I+2*J) ∧
    (‖block P B (fun m => if V < m then lambdaOne V m else 0)
       (fun n => if U < n then vonMangoldt n else 0) 4 α‖ ≤ J) := by
  let J := ((Nat.log 2 B+1:ℕ):ℝ)*E
  have hV := hU.trans hUV
  have hJ : 0 < P/V := Nat.div_pos hVP hV
  have hb {X Y U' V' : ℕ} {a b : ℕ → ℝ} (hx : 0 < X) (hy : Y≤B)
      (h : dyadicEstimate P B X Y U' V' α a b E) : ‖realRectangle P B X Y U' V' α a b‖ ≤ J := by
    apply (rectangle_dyadic_bound α _ _ hE hx h).trans
    apply mul_le_mul_of_nonneg_right _ hE
    exact_mod_cast Nat.add_le_add_right (Nat.log_monotone hy) 1
  obtain ⟨h₁',h₂',h₃'⟩ := vaughan_rectangle_dissection hPB hU hUV hUVB α
  rw [h₁',h₂',h₃']
  refine ⟨(norm_add_le ..).trans (add_le_add hI₁ (hb hJ (Nat.div_le_self ..) h₁)),?_,
    hb hV (Nat.div_le_self ..) h₄⟩
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add hI₂ (hb hJ (Nat.div_le_self ..) h₂)))
    (hb hV hUVB h₃)).trans_eq
  ring

end
end KawadaWooley.QuinticPrimeWeyl
end

section
namespace KawadaWooley.QuinticPrimeWeyl
open KawadaWooley.Vaughan
open Finset AnalyticNumberTheory.ExponentialSums KawadaWooley.QuinticWeight
noncomputable section

/-- The small segments S₄(0,U) and S₅(0,U) in (3.43) and (3.47), with U = ⌊P^(1/4)⌋. -/
theorem quintic_small_vaughan {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P P' α : ℝ} {q a V : ℕ},
      256 ≤ P → P ≤ P' → P' ≤ 2*P → 0 ≤ α → 0 < q → a.Coprime q →
      (q:ℝ) ≤ P^(5/2:ℝ) → |(q:ℝ)*α-a| ≤ 1/P^(5/2:ℝ) →
      let U := ⌊P^(1/4:ℝ)⌋₊
      let E := C*(P^(61/64+ε)+(q:ℝ)^ε*w5 q*P*(1+Real.log (2*P))^4/(1+|α-(a:ℝ)/q| *P^5))
      (‖∑ m ∈ Icc 1 U, (lambdaZero U V m : ℂ) *
        ∑ l ∈ Ioc (⌊P⌋₊/m) (⌊P'⌋₊/m), KawadaWooley.oscillation 4 α (m*l:ℕ)‖ ≤ E) ∧
      (‖∑ m ∈ Icc 1 U, (smallMu V m : ℂ) *
        ∑ l ∈ Ioc (⌊P⌋₊/m) (⌊P'⌋₊/m), (Real.log l:ℂ)*KawadaWooley.oscillation 4 α (m*l:ℕ)‖ ≤ E) := by
  obtain ⟨C,hC,hS⟩ := quintic_short_vaughan hε
  refine ⟨C,hC,?_⟩
  intro P P' α q a V hP hPP' hP' hα hq haq hqhi harr
  let U := ⌊P^(1/4:ℝ)⌋₊
  have hp : 0<P := by linarith
  have hcoeff₄ (m : ℕ) (_ : m ∈ Icc 1 U) : ‖(lambdaZero U V m:ℂ)‖ ≤ 1+Real.log m := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [lambdaZero_abs_le U V m]
  have hcoeff₅ (m : ℕ) (hm : m ∈ Icc 1 U) : ‖(smallMu V m:ℂ)‖ ≤ 1+Real.log m := by
    rw [Complex.norm_real,Real.norm_eq_abs,smallMu_eq]
    have hl : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hm).1)
    split_ifs
    · have hb : |(ArithmeticFunction.moebius m:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      linarith only [hl,hb]
    · simp; linarith
  have h4 := hS (fun m => (lambdaZero U V m:ℂ)) (fun _ => 1) hP hPP' hP' hα hq haq hqhi harr
    hcoeff₄ (Or.inl rfl)
  have h5 := hS (fun m => (smallMu V m:ℂ)) (fun l : ℕ => (Real.log l:ℂ)) hP hPP' hP' hα hq haq hqhi harr
    hcoeff₅ (Or.inr rfl)
  simpa only [U,oscillation_eq,Nat.cast_mul,Nat.floor_div_natCast,one_mul,show 4+1=5 by rfl]
    using And.intro h4 h5

end
end KawadaWooley.QuinticPrimeWeyl
end

section
namespace KawadaWooley.QuinticPrimeWeyl
open KawadaWooley.Vaughan
open Finset ArithmeticFunction
noncomputable section

private theorem actual_dyadic_estimate {P α E : ℝ} {B X Y U' V' : ℕ}
    (hP : 256 ≤ P) (hB : (B:ℝ) ≤ 2*P) (hV' : V' ≤ B) (h : dyadicBilinearBound P α E)
    (hl : ⌊Real.sqrt P⌋₊ ≤ X)
    (ht : Y ≤ max (⌊P^(1/4:ℝ)⌋₊ * ⌊Real.sqrt P⌋₊) (B/(⌊P^(1/4:ℝ)⌋₊+1)))
    (htB : Y ≤ B) {a b : ℕ → ℝ}
    (ha : a = (fun n : ℕ => Real.log n) ∨ a = (fun _ => 1) ∨
      a = lambdaZero ⌊P^(1/4:ℝ)⌋₊ ⌊Real.sqrt P⌋₊ ∨ a = lambdaOne ⌊Real.sqrt P⌋₊)
    (hb : b = smallMu ⌊Real.sqrt P⌋₊ ∨ b = lambdaZero ⌊P^(1/4:ℝ)⌋₊ ⌊Real.sqrt P⌋₊ ∨
      b = (fun _ => 1) ∨ b = vonMangoldt) :
    dyadicEstimate ⌊P⌋₊ B X Y U' V' α a b E := by
  intro m u hm hmu hut
  obtain ⟨hm',hscale,hmP,hmm⟩ := vaughan_typeII_range hP hB hl hm hmu hut ht
  have hu := hut.trans (min_le_right ..)
  have hub := (hut.trans (min_le_left ..)).trans htB
  obtain ⟨hrow,hcol⟩ := vaughan_coefficients (by linarith : 1 ≤ P) hmu hu
    ((Nat.cast_le.mpr hub).trans hB) hB _ _ ha hb
  apply h _ _ _ _ _ hm' hmu hu hscale hmP hmm (fun _ hn => vaughan_columns hm' hmu hu hB hn) hrow
  intro n hn
  exact hcol n (mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1,
    ((mem_Ioc.mp hn).2.trans (min_le_left ..)).trans hV'⟩)

set_option maxHeartbeats 900000 in
/-- Fourier sum (3.31) after Vaughan's identity. Only the Type II analytic estimate is
an input; the prime powers, the prime logarithmic weight, and the two small
Vaughan sums all have their actual arithmetic coefficients. -/
theorem prime_quintic_of_dyadic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P P' α E : ℝ} {q a : ℕ},
    256 ≤ P → P ≤ P' → P' ≤ 2*P → 0 ≤ α → 0 < q → a.Coprime q →
    (q:ℝ) ≤ P^(5/2:ℝ) → |(q:ℝ)*α-a| ≤ 1/P^(5/2:ℝ) → 0 ≤ E → dyadicBilinearBound P α E →
    let B := ⌊P'⌋₊
    let I := C*(P^(61/64+ε)+(q:ℝ)^ε*QuinticWeight.w5 q*P*(1+Real.log (2*P))^4/(1+|α-(a:ℝ)/q| *P^5))
    let J := ((Nat.log 2 B+1:ℕ):ℝ)*E
    ‖∑ n ∈ (Ioc ⌊P⌋₊ B).filter Nat.Prime, KawadaWooley.oscillation 4 α n‖ ≤
      (2*I+4*J+2*Real.sqrt B*Real.log B)/Real.log ⌊P⌋₊ := by
  obtain ⟨C,hC,hsmall⟩ := quintic_small_vaughan hε
  refine ⟨C,hC,?_⟩
  intro P P' α E q a hP hPP' hP' hα hq hcop hqP he hE hII
  let U := ⌊P^(1/4:ℝ)⌋₊
  let V := ⌊Real.sqrt P⌋₊
  let F := ⌊P⌋₊
  let B := ⌊P'⌋₊
  let I := C*(P^(61/64+ε)+(q:ℝ)^ε*QuinticWeight.w5 q*P*(1+Real.log (2*P))^4/(1+|α-(a:ℝ)/q| *P^5))
  let J := ((Nat.log 2 B+1:ℕ):ℝ)*E
  change _ ≤ (2*I+4*J+_)/_
  have hF : 2 ≤ F := Nat.le_floor (by push_cast; linarith)
  have hFB : F ≤ B := Nat.floor_mono hPP'
  have hB : (B:ℝ) ≤ 2*P := (Nat.floor_le (by linarith : 0 ≤ P')).trans hP'
  obtain ⟨hU,hUV,hVF,hUVF,hVV,_,_,_⟩ := vaughan_thresholds hP
  have hioc : Ioc 0 U=Icc 1 U := by ext n; simp only [mem_Ioc,mem_Icc]; omega
  have blocks (b : ℕ) (hb : b ∈ Icc F B) :
      ‖block F b (smallMu V) (fun n => Real.log n) 4 α‖ ≤ I+J ∧
      ‖block F b (lambdaZero U V) (fun _ => 1) 4 α‖ ≤ I+2*J ∧
      ‖block F b (fun m => if V < m then lambdaOne V m else 0)
        (fun n => if U < n then vonMangoldt n else 0) 4 α‖ ≤ J := by
    obtain ⟨hFb,hbB⟩ := mem_Icc.mp hb
    have hbb : (b:ℝ) ≤ 2*P := (Nat.cast_le.mpr hbB).trans hB
    have hUVb : U*V ≤ b := hUVF.trans hFb
    have hVb : V ≤ b := hVF.trans hFb
    let t := max P (b:ℝ)
    have ht : t ≤ 2*P := max_le (by linarith) hbb
    have hfloor : ⌊t⌋₊ = b := by
      change ⌊max P (b:ℝ)⌋₊ = b
      rw [(Nat.floor_mono (R := ℝ)).map_max,Nat.floor_natCast,max_eq_right hFb]
    obtain ⟨hI₂,hI₁⟩ := hsmall (V := V) hP (le_max_left P (b:ℝ)) ht hα hq hcop hqP he
    rw [hfloor] at hI₁ hI₂
    have hI₁' : ‖realRectangle F b 0 U 0 b α (smallMu V) (fun n => Real.log n)‖ ≤ I := by
      unfold realRectangle
      rw [rectangle_full_inner,hioc]
      simpa only [oscillation_eq,Nat.cast_mul,show 4+1=5 by rfl] using hI₁
    have hI₂' : ‖realRectangle F b 0 U 0 b α (lambdaZero U V) (fun _ => 1)‖ ≤ I := by
      unfold realRectangle
      rw [rectangle_full_inner,hioc]
      simpa only [Complex.ofReal_one,one_mul,oscillation_eq,Nat.cast_mul,show 4+1=5 by rfl] using hI₂
    have h₂ := actual_dyadic_estimate (U' := U) (α := α) hP hbb hVb hII hVV (le_max_right ..)
      (Nat.div_le_self b _) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    have h₁ := actual_dyadic_estimate (U' := U) (α := α) hP hbb hVb hII hVV (le_max_right ..)
      (Nat.div_le_self b _) (Or.inl rfl) (Or.inl rfl)
    have h₃ := actual_dyadic_estimate (U' := 0) (α := α) hP hbb le_rfl hII le_rfl (le_max_left ..)
      hUVb (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl)))
    have h₄ := actual_dyadic_estimate (U' := U) (α := α) hP hbb le_rfl hII le_rfl (le_max_right ..)
      (Nat.div_le_self b _) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl)))
    obtain ⟨h₁',h₂',h₃'⟩ := vaughan_dyadic_reduction hFb hU hUV hVF hUVb α hE hI₁' hI₂'
      h₁ h₂ h₃ h₄
    have hJ : ((Nat.log 2 b+1:ℕ):ℝ)*E ≤ J := by
      apply mul_le_mul_of_nonneg_right _ hE
      exact_mod_cast Nat.add_le_add_right (Nat.log_monotone hbB) 1
    exact ⟨h₁'.trans (by gcongr),h₂'.trans (by gcongr),h₃'.trans hJ⟩
  apply (prime_bound_of_blocks U V F B 4 (hU.trans hUV) (hUV.trans hVF) hF hFB α (I+J) (I+2*J) J
    (fun b hb => (blocks b hb).1) (fun b hb => (blocks b hb).2.1) (fun b hb => (blocks b hb).2.2)).trans_eq
  ring

/-- The normalized estimate for the unweighted primes on an arbitrary interval
inside (P,2P]. Dyadic summation costs an absolute constant after restoring the prime weight. -/
theorem prime_quintic_dyadic_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P P' α E : ℝ} {q a : ℕ},
    256 ≤ P → P ≤ P' → P' ≤ 2*P → 0 ≤ α → 0 < q → a.Coprime q →
    (q:ℝ) ≤ P^(5/2:ℝ) → |(q:ℝ)*α-a| ≤ 1/P^(5/2:ℝ) → 0 ≤ E → dyadicBilinearBound P α E →
    ‖∑ n ∈ (Ioc ⌊P⌋₊ ⌊P'⌋₊).filter Nat.Prime, KawadaWooley.oscillation 4 α n‖ ≤
      C*(P^(63/64+ε)+(q:ℝ)^ε*QuinticWeight.w5 q*P*(1+Real.log (2*P))^4/(1+|α-(a:ℝ)/q| *P^5))+24*E := by
  obtain ⟨C,hC,h⟩ := prime_quintic_of_dyadic hε
  refine ⟨2*C+8,by linarith,?_⟩
  intro P P' α E q a hP hPP' hP' hα hq hcop hqP he hE hII
  let B := ⌊P'⌋₊
  let F := ⌊P⌋₊
  let X := (q:ℝ)^ε*QuinticWeight.w5 q*P*(1+Real.log (2*P))^4/(1+|α-(a:ℝ)/q| *P^5)
  have hx : 0 ≤ X := by dsimp [X]; have := QuinticWeight.w5_nonneg q; positivity
  have hp : 1 ≤ P := by linarith
  have hFB : F ≤ B := Nat.floor_mono hPP'
  have hB : (B:ℝ) ≤ 2*P := (Nat.floor_le (by linarith : 0 ≤ P')).trans hP'
  obtain ⟨hd,hcount⟩ := Vaughan.dyadic_count_div_log hP hFB hB
  have hF : 4 ≤ F := Nat.le_floor (by push_cast; linarith)
  have hf : (4:ℝ) ≤ F := by exact_mod_cast hF
  have hfpos : 0 < (F:ℝ) := by linarith
  have hBpos : 0 < (B:ℝ) := Nat.cast_pos.mpr (by omega)
  have hfloor : P < (F:ℝ)+1 := Nat.lt_floor_add_one _
  have hlogB : Real.log B ≤ 2*Real.log F := by
    have hh := Real.log_le_log hBpos (by linarith : (B:ℝ) ≤ 4*F)
    rw [Real.log_mul (by norm_num) hfpos.ne'] at hh
    linarith only [hh,Real.log_le_log (by norm_num) hf]
  have hBroot : Real.sqrt B ≤ 2*P^(63/64+ε) := by
    apply (Real.sqrt_le_sqrt hB).trans
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_eq_rpow P]
    exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
      (Real.rpow_le_rpow_of_exponent_le hp (by linarith)) (Real.rpow_nonneg (by linarith) _) (by norm_num)
  have hc' := (div_le_iff₀ (by linarith : 0 < Real.log F)).mp hcount
  have hsmall := Real.rpow_le_rpow_of_exponent_le hp (by linarith : 61/64+ε ≤ 63/64+ε)
  have hmain : 2*C*(P^(61/64+ε)+X) ≤ 2*C*(P^(63/64+ε)+X)*Real.log F :=
    (mul_le_mul_of_nonneg_left (add_le_add hsmall (le_refl X)) (by positivity : 0 ≤ 2*C)).trans
      (le_mul_of_one_le_right (by positivity) hd)
  have hpower := mul_le_mul hBroot hlogB (Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega)))
    (by positivity)
  have hn := h hP hPP' hP' hα hq hcop hqP he hE hII
  apply hn.trans
  apply (div_le_iff₀ (by linarith : 0 < Real.log F)).mpr
  change 2*(C*(P^(61/64+ε)+X))+4*(((Nat.log 2 B+1:ℕ):ℝ)*E)+2*Real.sqrt B*Real.log B ≤
    ((2*C+8)*(P^(63/64+ε)+X)+24*E)*Real.log F
  nlinarith only [hmain,hpower,mul_le_mul_of_nonneg_right hc' hE,
    mul_nonneg hx (by linarith : 0 ≤ Real.log F)]

end
end KawadaWooley.QuinticPrimeWeyl
end

section
namespace KawadaWooley.QuinticPrimeWeyl
open Finset QuinticWeight QuinticShift KawadaQuinticMoments
noncomputable section

private theorem convert_fifth (P α : ℝ) :
    fifth (primeDyadic P) α =
      ∑ n ∈ (Ioc ⌊P⌋₊ ⌊2*P⌋₊).filter Nat.Prime, oscillation 4 α n := by
  unfold fifth AnalyticNumberTheory.AdditiveNumberTheory.genExpSum primeDyadic
  apply sum_congr rfl fun n _ => ?_
  simp only [one_mul,Int.cast_pow,Int.cast_natCast,Vaughan.oscillation_eq,show 4+1=5 by rfl] <;> rfl

/-- Vaughan's identity with its two types bounded at the same Dirichlet approximant. -/
theorem ordinary_rational_bound {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {P α : ℝ} {q a : ℕ}, 1024≤P → 0≤α →
      0<q → a.Coprime q → (q:ℝ)≤P^(5/2:ℝ) → |(q:ℝ)*α-a|≤1/P^(5/2:ℝ) →
      let W := typeIIRationalWeight P α a q
      ‖fifth (primeDyadic P) α‖ ≤ C*(P^(63/64+ε)+(q:ℝ)^ε*P*(1+Real.log (2*P))^4*(W+Real.sqrt W)) := by
  obtain ⟨C,hC,hv⟩ := prime_quintic_dyadic_bound hε
  obtain ⟨D,hD,hd⟩ := quintic_vaughan_typeII hε
  refine ⟨C+24*D,by positivity,?_⟩
  intro P α q a hP hα hq hcop hqP he
  let W := typeIIRationalWeight P α a q
  let S := P^(63/64+ε)
  let B := (q:ℝ)^ε*P*(1+Real.log (2*P))^4
  have hp : 0<P := by linarith
  have hW : 0≤W := div_nonneg (w5_nonneg _) (by positivity)
  have hB : 0≤B := by dsimp [B]; positivity
  have hS : 0≤S := Real.rpow_nonneg hp.le _
  have hpos : 0≤D*(S+B*Real.sqrt W) := by positivity
  have hh := hv (P':=2*P) (by linarith : 256≤P) (by linarith) le_rfl hα hq hcop hqP he hpos (hd hP hα hq hcop hqP he)
  rw [convert_fifth]
  apply hh.trans
  have heq : (q:ℝ)^ε*w5 q*P*(1+Real.log (2*P))^4/(1+|α-(a:ℝ)/q| *P^5)=B*W := by
    dsimp [B,W,typeIIRationalWeight]; rw [mul_comm (P^5)]; ring
  rw [heq]
  change C*(S+B*W)+24*(D*(S+B*Real.sqrt W))≤(C+24*D)*(S+B*(W+Real.sqrt W))
  nlinarith only [mul_nonneg (mul_nonneg hC.le hB) (Real.sqrt_nonneg W),
    mul_nonneg (mul_nonneg hD.le hB) hW]

set_option maxRecDepth 32768 in
/-- Outside heights below P^(5/32), both the linear and the square-root
rational weights yield the classical prime saving of 1/64. -/
theorem ordinary_deep {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {P α : ℝ} {q a : ℕ}, 1024≤P → 0≤α →
      0<q → a.Coprime q → (q:ℝ)≤P^(5/2:ℝ) → |(q:ℝ)*α-a|≤1/P^(5/2:ℝ) →
      P^(5/32:ℝ)≤(q:ℝ)*(1+P^5*|α-(a:ℝ)/q|) →
      ‖fifth (primeDyadic P) α‖ ≤ C*P^(63/64+ε) := by
  let δ := ε/4
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,hw⟩ := ordinary_rational_bound hδ
  obtain ⟨D,hD,hl⟩ := Vaughan.typeI_log_absorb hδ
  let K : ℝ := 5^3125
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨C*(1+D*(K+Real.sqrt K)),by positivity,?_⟩
  intro P α q a hP hα hq hcop hqP he hheight
  have hp : 1≤P := by linarith
  have hp0 := zero_lt_one.trans_le hp
  let W := typeIIRationalWeight P α a q
  have hdec := QuinticPruning.height_decay (L:=P^(5/32:ℝ)) (u:=P^5*|α-(a:ℝ)/q|) (η:=0) (ν:=1/5)
    (Real.rpow_pos_of_pos hp0 _) (by positivity) hq (by norm_num) (by norm_num) (by norm_num) hheight
  rw [Real.rpow_zero,one_mul,←Real.rpow_mul hp0.le,show (5/32:ℝ)*(-(1/5))=-(1/32) by norm_num] at hdec
  have hW : W≤K*P^(-(1/32):ℝ) := hdec
  have hW' : W≤K*P^(-(1/64):ℝ) := hW.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp (by norm_num)) hK.le)
  have hs : Real.sqrt W≤Real.sqrt K*P^(-(1/64):ℝ) := by
    apply (Real.sqrt_le_sqrt hW).trans_eq
    rw [Real.sqrt_mul hK.le,Real.sqrt_eq_rpow (P^(_ : ℝ)),←Real.rpow_mul hp0.le]
    rw [show (-(1/32):ℝ)*(1/2)=-(1/64) by norm_num]
  have hw' : W+Real.sqrt W≤(K+Real.sqrt K)*P^(-(1/64):ℝ) := (add_le_add hW' hs).trans_eq (by ring)
  have hqr : (q:ℝ)^δ≤P^((5/2)*δ) := (Real.rpow_le_rpow (Nat.cast_nonneg q) hqP hδ.le).trans_eq
    (Real.rpow_mul hp0.le _ _).symm
  have hL := hl P (by linarith)
  have hB := mul_le_mul (mul_le_mul_of_nonneg_right hqr hp0.le) hL (by positivity) (by positivity)
  have hnon : 0≤W+Real.sqrt W := add_nonneg (div_nonneg (w5_nonneg _) (by positivity)) (Real.sqrt_nonneg _)
  have hrat := mul_le_mul hB hw' hnon (by positivity)
  have hprod : P^((5/2)*δ)*P*(D*P^δ)*((K+Real.sqrt K)*P^(-(1/64):ℝ)) =
      D*(K+Real.sqrt K)*P^(63/64+(7/2)*δ) := by
    rw [show P^((5/2)*δ)*P*(D*P^δ)*((K+Real.sqrt K)*P^(-(1/64):ℝ))=
      D*(K+Real.sqrt K)*(P^((5/2)*δ)*P^(1:ℝ)*P^δ*P^(-(1/64):ℝ)) by rw [Real.rpow_one]; ring,
      ←Real.rpow_add hp0,←Real.rpow_add hp0,←Real.rpow_add hp0]
    rw [show ((5/2)*δ+1+δ)+(-(1/64):ℝ)=63/64+(7/2)*δ by ring]
  rw [hprod] at hrat
  have hsave := hrat.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp
    (show 63/64+(7/2)*δ≤63/64+ε by dsimp [δ]; linarith)) (by positivity))
  apply (hw hP hα hq hcop hqP he).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow_of_exponent_le hp
    (show 63/64+δ≤63/64+ε by dsimp [δ]; linarith)) hsave) hC.le).trans_eq
  ring

end
end KawadaWooley.QuinticPrimeWeyl
end

section
namespace KawadaWooley.QuinticPrimeWeyl
open Filter QuinticFengLiu KawadaQuinticMoments
noncomputable section

/-- The Ren majorant in the range left by the second-scale height comparison. -/
theorem ren_deep_middle {P H : ℝ} (hP : 1≤P) (hlo : P^(1/32:ℝ)≤H)
    (hhi : H≤P^(5/32:ℝ)) : Real.sqrt (P*H)+P^(31/32:ℝ)+P/Real.sqrt H≤3*P^(63/64:ℝ) := by
  have hp := zero_lt_one.trans_le hP
  have hH := (Real.rpow_pos_of_pos hp (1/32)).trans_le hlo
  have hbase : P*P^(5/32:ℝ)=P^(37/32:ℝ) := by
    nth_rw 1 [←Real.rpow_one P]
    rw [←Real.rpow_add hp];norm_num
  have hsr := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hhi hp.le).trans_eq hbase)
  rw [Real.sqrt_eq_rpow (P^(37/32:ℝ)),←Real.rpow_mul hp.le] at hsr
  have hA := hsr.trans (Real.rpow_le_rpow_of_exponent_le hP (by norm_num : (37/32:ℝ)*(1/2)≤63/64))
  have hB := Real.rpow_le_rpow_of_exponent_le hP (by norm_num : (31/32:ℝ)≤63/64)
  have hC : P/Real.sqrt H ≤ P^(63/64:ℝ) := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hH)).mpr
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlo) (Real.rpow_nonneg hp.le (63/64:ℝ))
    rw [Real.sqrt_eq_rpow (P^(1/32:ℝ)),←Real.rpow_mul hp.le,←Real.rpow_add hp] at h
    norm_num at h
    exact h
  linarith only [hA,hB,hC]

/-- Two full dyadic prime sums on Feng and Liu's common deep minor arcs. Only the
second-scale interval of intermediate heights needs the prime estimate of Ren. -/
theorem simultaneous_deep {ε D : ℝ} (hε : 0<ε) (hD : 0≤D) :
    ∃ C : ℝ, 0<C ∧ ∀ {P α : ℝ}, 1024≤P → 1024≤P^(33/40:ℝ) → 0≤α →
      (∀ a q : ℕ, 0<q → a.Coprime q → P^(15/16:ℝ)<height P q |α-(a:ℝ)/q|) →
      let Q := P^(33/40:ℝ)
      (∀ a q : ℕ, 0<q → a.Coprime q → (q:ℝ)≤Q^(5/2:ℝ) →
        |(q:ℝ)*α-a|≤1/Q^(5/2:ℝ) →
        let H := height Q q |α-(a:ℝ)/q|
        Q^(1/32:ℝ)≤H → H≤Q^(5/32:ℝ) →
        ‖fifth (primeDyadic Q) α‖≤D*Q^ε*(Real.sqrt (Q*H)+Q^(31/32:ℝ)+Q/Real.sqrt H)) →
      ‖fifth (primeDyadic P) α‖≤C*P^(63/64+ε) ∧
        ‖fifth (primeDyadic Q) α‖≤C*Q^(63/64+ε) := by
  obtain ⟨B,hB,hw⟩ := ordinary_deep hε
  refine ⟨B+3*D,by linarith,?_⟩
  intro P α hP hQ hα hdeep
  intro Q hren
  have hp : 1≤P := by linarith
  have hq' : 1≤Q := by dsimp [Q]; linarith only [hQ]
  have approx (X : ℝ) (h : 1≤X) := QuarticShift.approximant hα (Real.one_le_rpow h (by norm_num : (0:ℝ)≤5/2))
  constructor
  · obtain ⟨a,q,hq,hc,hden,he⟩ := approx P hp
    have hH := (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (5/32:ℝ)≤15/16)).trans (hdeep a q hq hc).le
    exact (hw hP hα hq hc hden he hH).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (zero_le_one.trans hp) _))
  · obtain ⟨a,q,hq,hc,hden,he⟩ := approx Q hq'
    let H := height Q q |α-(a:ℝ)/q|
    by_cases h : Q^(5/32:ℝ)≤H
    · exact (hw hQ hα hq hc hden he h).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (zero_le_one.trans hq') _))
    have hlow : Q^(1/32:ℝ)≤H := by
      by_contra! hx
      exact (not_le.mpr (hdeep a q hq hc)) (second_height hp (Nat.cast_nonneg q) (abs_nonneg _) hx.le)
    have hsum := hren a q hq hc hden he hlow (le_of_not_ge h)
    have hr := mul_le_mul_of_nonneg_left (ren_deep_middle hq' hlow (le_of_not_ge h))
      (mul_nonneg hD (Real.rpow_nonneg (zero_le_one.trans hq') ε))
    apply hsum.trans (hr.trans ?_)
    rw [show D*Q^ε*(3*Q^(63/64:ℝ))=3*D*(Q^(63/64:ℝ)*Q^ε) by ring,
      ←Real.rpow_add (zero_lt_one.trans_le hq')]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (zero_le_one.trans hq') _)

end
end KawadaWooley.QuinticPrimeWeyl
end
