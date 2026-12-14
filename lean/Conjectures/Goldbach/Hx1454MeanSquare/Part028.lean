import Conjectures.Goldbach.Hx1454MeanSquare.Part023
import Conjectures.Goldbach.Hx1454MeanSquare.Part025
import Conjectures.Goldbach.Hx1454MeanSquare.Part026
import Conjectures.Goldbach.Hx1454MeanSquare.Part027

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.SampleSieve -/
section
namespace HXMS19.Sample

open AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {β : Type} {E : Finset β} {X S K d : ℕ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {Z A C D B : ℝ}

set_option maxRecDepth 4096 in
theorem screened_bins (f : β → ℕ) (a : ℕ × ℕ → ℂ) (b : β → ℂ)
    (cuts : List ((ℕ × ℕ → ℕ) × (β → ℕ))) (q : ℕ × ℕ → ℕ) (v : β → ℕ → ℝ)
    (hB : 1 ≤ B) (hK : K = ⌈1024*B⌉₊) (hZ : 0 ≤ Z) (hD : 0 ≤ D)
    (hf : ∀ m ∈ E, 0 < f m ∧ (f m:ℝ) ≤ Z ∧ (f m:ℝ) ≤ B)
    (hG : ∀ n ∈ E.image f, ((E.filter fun m => f m = n).card:ℝ) ≤ D)
    (ha : ∀ w ∈ table J S, ‖a w‖ ≤ A) (hb : ∀ m ∈ E, ‖b m‖ ≤ C)
    (hk : ∀ r ∈ cuts, ∀ w ∈ table J S, r.1 w < 2^d) (hq : ∀ w ∈ table J S, q w < 2^d)
    (hw : ∀ m, Antitone (v m) ∧ (∀ n, 0 ≤ v m n) ∧ (∀ n, v m n ≤ 1)) :
    ‖screenedSum (table J S) E X t id f a b cuts q v‖^2 ≤
      32*B*Z*(A*(C*D)*((d:ℝ)+1)^(cuts.length+1))^2 *
        (1024*energy (table J S) (bin X K t) K) := by
  have hm := labelled_mass b f hD hZ (fun m h => ⟨(hf m h).1,(hf m h).2.1⟩) hG hb
  have he := label_sieve (orbitLabel X t) a f b cuts q v hB hD (fun m h => (hf m h).2.2)
    hG ha hk hq hw
  have hc : 0 ≤ closePairs (table J S) (orbitLabel X t) B :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hp := zero_lt_one.trans_le hB
  apply he.trans
  rw [show 2*(cuts.length+1) = (cuts.length+1)*2 by omega,pow_mul]
  apply (mul_le_mul_of_nonneg_right hm (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (close_pairs_bins (table J S) (orbitLabel X t) hB hK) (by positivity))
  exact le_of_eq (by ring)

theorem sample_budget {N V H U F Y M s R W : ℝ}
    (hN : 0 ≤ N*V) (hH : 0 < H) (hU : 0 < U) (hs : 0 < s)
    (hY : 0 < Y) (hM : 0 < M) (hW : 0 ≤ W)
    (hf : 2*(H*U) ≤ F) (hl : N*V ≤ H*R)
    (hu : R^2 ≤ 32*(Y/s)*(2^81*M/s)*U^2*(1024*W)) :
    N^2*V^2*s^2/(32*1024*F^2*2^80*Y*M) ≤ W := by
  have hF : 0 < F := lt_of_lt_of_le (by positivity) hf
  have hc : 2*(H*U)^2 ≤ F^2 := by
    nlinarith only [sq_nonneg (H*U),pow_le_pow_left₀ (by positivity) hf 2]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (H*R)^2*s^2 := by
      rw [← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN hl 2) (sq_nonneg _)
    _ ≤ H^2 * (32*(Y/s)*(2^81*M/s)*U^2*(1024*W)) * s^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) (sq_nonneg _)
    _ = W * (32*1024*(2*(H*U)^2)*2^80*Y*M) := by field_simp
    _ ≤ _ := by gcongr

theorem saved_key {H F T : ℝ} (hH : 0 < H) (hT : 0 < T) (hd : 1 ≤ D) (hd' : 1 ≤ d)
    (hb : H*screenCost T (T^2*D^80) D D d 3 ≤ F) :
    2*(H*(T*(T^2*D^80*D)*((d:ℝ)+1)^3)) ≤ F := by
  have hD : 0 < D := zero_lt_one.trans_le hd
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd'
  have h2 : 2 ≤ D*((d:ℝ)+1) := (by linarith : 2 ≤ (d:ℝ)+1).trans
    (le_mul_of_one_le_left (by positivity) hd)
  apply le_trans _ hb
  apply (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq
  unfold screenCost
  ring

end HXMS19.Sample
end

/- Goldbach19.SampleLower -/
section
namespace HXMS19.Sample

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset Boxes Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P T D F : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

private theorem long_coeff_le (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (hT : 1 + Real.log (4*(X:ℝ)) ≤ T)
    (hD : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D)
    (b : ℕ → ℂ) (hu : ∀ y ∈ Icc 1 (4*X), ‖b y‖ ≤ 1 + Real.log (4*(X:ℝ)))
    (m : ℕ × ℕ) (hm : m ∈ longTable X (2^k) (2^c.2) (length s)) :
    ‖longCoeff s i b m‖ ≤ T^2*D^80 := by
  obtain ⟨hy,hn,_⟩ := long_bounds hb hm
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  have h1 : 1 ≤ (m.2:ℝ) := by exact_mod_cast hn1
  have h2 : (m.2:ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast hn2
  have hlog : 1 + Real.log m.2 ≤ T :=
    (add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le h1) h2)).trans hT
  have hd := pow_le_pow_left₀ (Nat.cast_nonneg _) (hD _ hn) 80
  have hr := rest_coefficient s i hb.five.narrow.flat.product.order hn1
  have hbt := (hu m.1 hy).trans hT
  rw [longCoeff,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ T * (D^80 * T) := mul_le_mul hbt (hr.trans (mul_le_mul hd hlog
      (add_nonneg zero_le_one (Real.log_nonneg h1)) (by positivity)))
      (abs_nonneg _) ((norm_nonneg _).trans hbt)
    _ = _ := by ring

set_option maxRecDepth 4096 in
theorem test_bins (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (hT : 1 + Real.log (4*(X:ℝ)) ≤ T) (hd : 1 ≤ D)
    (hD : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D)
    (a b : ℕ → ℂ) (ha : ∀ x ∈ Icc 1 (4*X), ‖a x‖ ≤ 1 + Real.log (4*(X:ℝ)))
    (hu : ∀ y ∈ Icc 1 (4*X), ‖b y‖ ≤ 1 + Real.log (4*(X:ℝ))) :
    let S := (2:ℕ)^c.2
    let B := 4*(X:ℝ)/S
    let K := ⌈1024*B⌉₊
    ‖primeTest ψ X t J s i k S a b‖^2 ≤
      32*B*(2^81*(length s:ℝ)/S)*(T*(T^2*D^80*D)*((depth (4*X):ℝ)+1)^3)^2 *
        (1024*energy (table J S) (bin X K t) K) := by
  intro S B K
  have hs : 0 < (S:ℝ) := by unfold S; positivity
  have hB : 1 ≤ B := by
    rw [show B = 4*(X:ℝ)/S from rfl,one_le_div hs]
    exact_mod_cast hb.upper.trans ((width_le s i).trans hb.five.narrow.flat.product.upper.le)
  let E := longTable X (2^k) S (length s)
  let cuts := windowKeys (4*X) (width s i) (@Prod.snd ℕ ℕ) (@Prod.fst ℕ ℕ)
  have hp (w) (hw : w ∈ table J S) := band_bounds hb (mem_product.mp hw).2
  have hdepth : 4*X < 2^depth (4*X) := Nat.lt_pow_succ_log_self (by decide) _
  refine screened_bins (E:=E) (X:=X) (t:=t) (d:=depth (4*X)) (A:=T) (C:=T^2*D^80)
    (Z:=2^81*(length s:ℝ)/S) freq (shortCoeff ψ X t a) (longCoeff s i b) cuts Prod.snd
    (fun m => smooth ψ X (freq m)) hB rfl (by positivity) (zero_le_one.trans hd)
    ?_ ?_ ?_ (long_coeff_le hb hT hD b hu) ?_ ?_ (fun m => smooth_bounds hψ hm X _)
  · intro m h
    obtain ⟨_,_,hf,hz⟩ := long_bounds hb h
    refine ⟨(mem_Icc.mp hf).1,(le_div_iff₀ hs).mpr ?_,(le_div_iff₀ hs).mpr ?_⟩
    · exact_mod_cast hz
    · exact_mod_cast (mem_filter.mp h).2.trans (min_le_left _ _)
  · intro u h
    obtain ⟨m,hm',rfl⟩ := mem_image.mp h
    have hf := (long_bounds hb hm').2.2.1
    exact (Nat.cast_le.mpr (screen_long_fibre E _ (mem_Icc.mp hf).1)).trans (hD _ hf)
  · intro w hw
    rw [shortCoeff,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (phaseAt_bound _)).trans
      ((ha w.2 (mem_Icc.mpr (hp w hw))).trans hT)
  · intro r hr w hw
    exact (windowKeys_le (x:=@Prod.snd ℕ ℕ) (s:=w) (hp w hw).2 hr).trans_lt hdepth
  · exact fun w hw => (hp w hw).2.trans_lt hdepth

set_option maxRecDepth 4096 in
theorem prime_energy (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : SliceBlock ψ X δ t J V P j s i l k c) (hc : c.1 = true)
    (hT : 1 + Real.log (4*(X:ℝ)) ≤ T) (hd : 1 ≤ D)
    (hD : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D)
    (hbudget : 4*(depth (4*X):ℝ)*loss (4*X)*screenCost T (T^2*D^80) D D (depth (4*X)) 3 ≤ F) :
    let S := (2:ℕ)^c.2
    let K := ⌈1024 * (4*(X:ℝ)/S)⌉₊
    (J.card:ℝ)^2 * V^2 * (S:ℝ)^2 / (32*1024*F^2*2^80*(4*(X:ℝ))*length s) ≤
      energy (table J S) (bin X K t) K := by
  intro S K
  obtain ⟨a,b,ha,hu,he⟩ := choose_test hψ hx hb hc
  have hy : 1 ≤ 4*(X:ℝ) := by exact_mod_cast (show 1 ≤ 4*X by omega)
  have hT' := (add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg hy)).trans_le hT
  have hD' := zero_lt_one.trans_le hd
  have hd' : 1 ≤ depth (4*X) := Nat.succ_pos _
  have hl := loss_pos (4*X)
  have hH : 0 < 4*(depth (4*X):ℝ)*loss (4*X) := by positivity
  have hf := saved_key hH hT' hd hd' hbudget
  have hv := hb.five.narrow.flat.product.block.2.1
  have hM : 0 < (length s:ℝ) := Nat.cast_pos.mpr (length_pos s)
  exact sample_budget (by positivity) hH (by positivity) (by unfold S; positivity)
    (by positivity) hM (sum_nonneg fun _ _ => sq_nonneg _) hf he (test_bins hψ hm hb hT hd hD a b ha hu)

theorem slice_energy (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (hprime : 2*(X:ℝ)^(3/8:ℝ) < (2:ℝ)^c.2 * width s l)
    (hT : 1 + Real.log (4*(X:ℝ)) ≤ T) (hd : 1 ≤ D)
    (hD : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D)
    (hbudget : 4*(depth (4*X):ℝ)*loss (4*X)*screenCost T (T^2*D^80) D D (depth (4*X)) 3 ≤ F) :
    let S := (2:ℕ)^c.2
    let K := ⌈1024 * (4*(X:ℝ)/S)⌉₊
    (J.card:ℝ)^2 * V^2 * (S:ℝ)^2 / (32*1024*F^2*2^80*(4*(X:ℝ))*length s) ≤
      energy (table J S) (bin X K t) K :=
  prime_energy hψ hm hx hb (prime_flag hb hprime) hT hd hD hbudget

end HXMS19.Sample
end

/- Goldbach19.SampleBase -/
section
namespace HXMS19.Sample

open EndpointPowers

variable {p : Params} {Q S N V P τ F M : ℝ}

theorem sample_base (h : FiniteScales p Q S N (V^2/(4*τ)) P)
    (hF : 0 < F) (hm : 0 < M) (hslack : 2^320*F^2 ≤ τ) (hM : M ≤ Q^2) :
    2^227*N*S^2*Q^(-p.u) ≤ N^2*V^2*S^2/(32*1024*F^2*2^80*(Q^2)*M) := by
  have hq := zero_lt_one.trans h.base
  have hn : 0 < N := by rw [h.count]; positivity
  have ht : 0 < τ := lt_of_lt_of_le (by positivity) hslack
  have hmass : 4*τ * ((Q^2)^2*Q^(-p.u)) = N*V^2 := by
    rw [← h.mass, mul_left_comm, mul_div_cancel₀ _ (by positivity)]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = N*S^2 * (4*(2^320*F^2) * (Q^2*M*Q^(-p.u))) := by
      rw [show (2:ℝ)^320 = 2^227 * 2^93 from pow_add _ 227 93]
      ring
    _ ≤ N*S^2 * (4*τ * (Q^2*Q^2*Q^(-p.u))) := by gcongr
    _ = N^2*V^2*S^2 := by rw [← sq (Q^2), hmass]; ring

theorem sample_multiplicity (h : FiniteScales p Q S N (V^2/(4*τ)) P) :
    2*τ*Q^3/V^2 ≤ Q^(2*p.v) := by
  have hq := zero_lt_one.trans h.base
  have hl : 0 < V^2/(4*τ) := by rw [h.height]; positivity
  obtain ⟨hv, ht⟩ := (div_pos_iff.mp hl).resolve_right (fun hn => (sq_nonneg V).not_gt hn.1)
  have h3 : Q^3 = Q^(2*p.v) * (V^2/(4*τ)) := by
    rw [h.height, ← Real.rpow_add hq, show 2*p.v + (2+p.g) = 3 by
      rw [p.scales.2.1]; ring, Real.rpow_ofNat]
  apply (div_le_iff₀ hv).mpr
  calc
    _ ≤ 4*τ*Q^3 := mul_le_mul_of_nonneg_right (by linarith only [ht]) (by positivity)
    _ = Q^(2*p.v)*V^2 := by rw [h3, mul_left_comm, mul_div_cancel₀ _ ht.ne']

end HXMS19.Sample
end

/- Goldbach19.ExcessTable -/
section
namespace HXMS19.Boxes

open ExtendedModel ArcChoice AddCircle Finset EndpointPowers

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P T D : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem excess_table (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hd : 0 < δ) (h : SliceBudget X δ T D) (hb : FiveBlock ψ X δ t J V P j s)
    (he : (X:ℝ)*(X:ℝ)^(19/8+δ) < (J.card:ℝ)*V^4) :
    ∃ (S : ℕ) (p : Params),
      FiniteScales p (Real.sqrt (4*(X:ℝ))) S J.card (normalized X δ V) P ∧
      let K := ⌈1024 * (4*(X:ℝ)/S)⌉₊
      2^227*J.card*(S:ℝ)^2*(Real.sqrt (4*(X:ℝ)))^(-p.u) ≤
        Sample.energy (Sample.table J S) (Sample.bin X K t) K := by
  obtain ⟨i,l,k,c,hs⟩ := select_five_slice hψ h.pos h.large hb
  obtain ⟨hprime,p,hp,_⟩ := slice_scales hψ hm hd h hs he
  have h0 := h.pos
  have h1 := hb.narrow.flat.product
  have hM : 0 < (length s:ℝ) := Nat.cast_pos.mpr (length_pos s)
  have hu : (length s:ℝ) ≤ (Real.sqrt (4*(X:ℝ)))^2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast h1.upper.le
  refine ⟨2^c.2,p,hp,(Sample.sample_base (V := V) (τ := (X:ℝ)^(δ/4)) hp
    (by positivity) hM h.slack hu).trans ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  exact Sample.slice_energy hψ hm h.pos hs hprime h.log h.one h.divisors h.cost

end HXMS19.Boxes
end

/- Goldbach19.SampleRat -/
section
namespace HXMS19.Sample

open AddCircle Finset Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def ratPoint (q c : ℕ → ℕ) (i : ℕ) : AddCircle (1:ℝ) :=
  ((c i : ℝ) / q i : ℝ)

noncomputable def ratImage (q c : ℕ → ℕ) (w : ℕ × ℕ) : AddCircle (1:ℝ) :=
  w.2 • ratPoint q c w.1

variable {S i j p r p' r' : ℕ} {q c : ℕ → ℕ} {w z : ℕ × ℕ}

theorem ratPoint_order (hq : 0 < q i) (hc : (c i).Coprime (q i)) :
    addOrderOf (ratPoint q c i) = q i := by
  simpa only [ratPoint, mul_one] using
    (AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1:ℝ)) hq hc.gcd_eq_one)

theorem ratImage_order_of_not_dvd (hq : 0 < q w.1) (hc : (c w.1).Coprime (q w.1))
    (hp : w.2.Prime) (hd : ¬ w.2 ∣ q w.1) : addOrderOf (ratImage q c w) = q w.1 := by
  rw [ratImage, addOrderOf_nsmul' _ hp.ne_zero, ratPoint_order hq hc,
    (hp.coprime_iff_not_dvd.mpr hd).symm.gcd_eq_one, Nat.div_one]

theorem ratImage_order_of_dvd (hq : 0 < q w.1) (hc : (c w.1).Coprime (q w.1))
    (hp : 0 < w.2) (hd : w.2 ∣ q w.1) : addOrderOf (ratImage q c w) = q w.1 / w.2 := by
  rw [ratImage, addOrderOf_nsmul' _ hp.ne', ratPoint_order hq hc, Nat.gcd_eq_right hd]

theorem rat_nondiv_den_eq (hw : 0 < q w.1) (hwc : (c w.1).Coprime (q w.1))
    (hz : 0 < q z.1) (hzc : (c z.1).Coprime (q z.1))
    (hp : w.2.Prime) (hr : z.2.Prime) (hd : ¬ w.2 ∣ q w.1) (he : ¬ z.2 ∣ q z.1)
    (h : ratImage q c w = ratImage q c z) : q w.1 = q z.1 := by
  exact (ratImage_order_of_not_dvd hw hwc hp hd).symm.trans
    ((congrArg addOrderOf h).trans (ratImage_order_of_not_dvd hz hzc hr he))

theorem rat_div_den_eq (hw : 0 < q w.1) (hwc : (c w.1).Coprime (q w.1))
    (hz : 0 < q z.1) (hzc : (c z.1).Coprime (q z.1))
    (hp : 0 < w.2) (hd : w.2 ∣ q w.1) (he : z.2 ∣ q z.1)
    (h : ratImage q c w = ratImage q c z) (ht : w.2 = z.2) : q w.1 = q z.1 := by
  calc
    q w.1 = addOrderOf (ratImage q c w) * w.2 := by
      rw [ratImage_order_of_dvd hw hwc hp hd, Nat.div_mul_cancel hd]
    _ = addOrderOf (ratImage q c z) * z.2 := by rw [h, ht]
    _ = q z.1 := by rw [ratImage_order_of_dvd hz hzc (ht ▸ hp) he, Nat.div_mul_cancel he]

theorem rat_nondiv_cancel (hw : 0 < q w.1) (hwc : (c w.1).Coprime (q w.1))
    (hz : 0 < q z.1) (hzc : (c z.1).Coprime (q z.1))
    (hp : w.2.Prime) (hr : z.2.Prime) (hd : ¬ w.2 ∣ q w.1) (he : ¬ z.2 ∣ q z.1)
    (h : ratImage q c w = ratImage q c z) (ht : w.2 = z.2) :
    ratPoint q c w.1 = ratPoint q c z.1 := by
  have hq := rat_nondiv_den_eq hw hwc hz hzc hp hr hd he h
  apply sub_eq_zero.mp
  apply AddMonoid.addOrderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_coprimes (hp.coprime_iff_not_dvd.mpr hd)
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_sub, sub_eq_zero]
    unfold ratImage at h
    rwa [← ht] at h
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_sub, sub_eq_zero]
    exact (addOrderOf_dvd_iff_nsmul_eq_zero.mp (ratPoint_order hw hwc).dvd).trans
      (addOrderOf_dvd_iff_nsmul_eq_zero.mp ((ratPoint_order hz hzc).trans hq.symm).dvd).symm

private theorem rat_cross_lt (hp : p ∈ band S) (hr : r ∈ band S) : p * r < 4*S^2 := by
  have hu := (mem_Ico.mp (mem_filter.mp hp).1).2
  have hv := (mem_Ico.mp (mem_filter.mp hr).1).2
  exact (Nat.mul_lt_mul_of_lt_of_lt hu hv).trans_eq (by ring)

theorem rat_pair_unique (hsize : 4*S^2 < q i) (hc : (c i).Coprime (q i))
    (hp : p ∈ band S) (hr : r ∈ band S) (hp' : p' ∈ band S) (hr' : r' ∈ band S)
    (hne : p ≠ r) (h : ratImage q c (i,p) = ratImage q c (j,r))
    (h' : ratImage q c (i,p') = ratImage q c (j,r')) : p = p' ∧ r = r' := by
  have ho := ratPoint_order (Nat.zero_le _ |>.trans_lt hsize) hc
  change p • ratPoint q c i = r • ratPoint q c j at h
  change p' • ratPoint q c i = r' • ratPoint q c j at h'
  have hmul : (r' * p) • ratPoint q c i = (r * p') • ratPoint q c i := by
    rw [mul_smul, mul_smul, h, h', smul_comm r' r]
  have heq : r' * p = r * p' := by
    refine nsmul_injOn_Iio_addOrderOf ?_ ?_ hmul
    · rw [Set.mem_Iio, ho]
      exact (rat_cross_lt hr' hp).trans hsize
    · rw [Set.mem_Iio, ho]
      exact (rat_cross_lt hr hp').trans hsize
  have hpp := (mem_filter.mp hp).2
  have hrp := (mem_filter.mp hr).2
  have hd : p ∣ r * p' := heq ▸ dvd_mul_left p r'
  have he : p = p' := (Nat.prime_dvd_prime_iff_eq hpp (mem_filter.mp hp').2).mp
    ((hpp.dvd_mul.mp hd).resolve_left fun hpr => hne ((Nat.prime_dvd_prime_iff_eq hpp hrp).mp hpr))
  rw [← he] at heq
  exact ⟨he, (mul_right_cancel₀ hpp.ne_zero heq).symm⟩

theorem rat_nondiv_collision (hsize : 4*S^2 < q w.1) (hwc : (c w.1).Coprime (q w.1))
    (hz : 0 < q z.1) (hzc : (c z.1).Coprime (q z.1))
    (hp : w.2 ∈ band S) (hr : z.2 ∈ band S) (hd : ¬ w.2 ∣ q w.1) (he : ¬ z.2 ∣ q z.1)
    (hne : w ≠ z) (h : ratImage q c w = ratImage q c z) (hinj : w.2 = z.2 → w.1 = z.1) :
    q w.1 = q z.1 ∧ w.2 ≠ z.2 ∧
      ∀ a ∈ band S, ∀ b ∈ band S, ratImage q c (w.1,a) = ratImage q c (z.1,b) →
        w.2 = a ∧ z.2 = b := by
  have ht : w.2 ≠ z.2 := fun e => hne (Prod.ext (hinj e) e)
  refine ⟨rat_nondiv_den_eq ((Nat.zero_le _).trans_lt hsize) hwc hz hzc
    (mem_filter.mp hp).2 (mem_filter.mp hr).2 hd he h, ht, ?_⟩
  exact fun _ ha _ hb h' => rat_pair_unique hsize hwc hp hr ha hb ht h h'

theorem rat_band_dvd_card {d k : ℕ} (hd : 0 < d) (hsize : d < S^(k+1)) :
    ((band S).filter fun p => p ∣ d).card ≤ k := by
  have hS : 0 < S := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hsize
  let T := (band S).filter fun p => p ∣ d
  have hm (p) (hp : p ∈ T) : p ∈ band S := (mem_filter.mp hp).1
  have hprod : ∏ p ∈ T, p ∣ d := Finset.prod_primes_dvd d
    (fun p hp => (mem_filter.mp (hm p hp)).2.prime) (fun _ hp => (mem_filter.mp hp).2)
  have hl : S^T.card ≤ ∏ p ∈ T, p := pow_card_le_prod T (fun p => p) S
    (fun p hp => (mem_Ico.mp (mem_filter.mp (hm p hp)).1).1)
  by_contra! hn
  exact hsize.not_ge ((Nat.pow_le_pow_right hS hn).trans (hl.trans (Nat.le_of_dvd hd hprod)))

theorem rat_band_dvd_card_two {d Q : ℕ} (hd : 0 < d) (hq : d ≤ Q) (hQ : Q < S^3) :
    ((band S).filter fun p => p ∣ d).card ≤ 2 :=
  rat_band_dvd_card hd (hq.trans_lt hQ)

end HXMS19.Sample
end
