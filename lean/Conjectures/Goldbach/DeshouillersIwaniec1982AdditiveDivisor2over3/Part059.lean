import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part058
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part050

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 Filter
noncomputable section

set_option maxHeartbeats 650000 in
theorem physical_Y_square {g d M H K A x : ℝ} (hg : 0 < g) (hd : 0 < d) (hx : 0 < x)
    (hH : 0 < H) (hK : 0 < K) (hA : 0 < A) (hh : g*d=M) :
    let τ := 2*Real.pi*Real.sqrt (d*H*K)/A
    let Y := 8*(Real.sqrt (x/M)*τ)
    Y^2*g*A^2 = (16*Real.pi)^2*x*H*K := by
  dsimp only;rw [←hh,mul_pow,mul_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp [hg.ne',hd.ne',hA.ne'] <;> ring

set_option maxHeartbeats 650000 in
theorem genuine_block_scales {M Δ T H K : ℝ} {g i j : ℕ} {k l : ℤ}
    (hm : 0 < M) (hd : 0 ≤ Δ) (hH : H ≤ |(k:ℝ)|) (hH' : |(k:ℝ)| ≤ 2*H) (hK : K ≤ |(l:ℝ)|)
    (ret : retainedMode M Δ T g (i,j) k l) :
    let A := (2:ℝ)^i
    let R := (2:ℝ)^j
    K*g*R^2 ≤ 128*H*M ∧ Δ*H ≤ 8*g*A*R*T := by
  let R := (2:ℝ)^j
  have b : |(l:ℝ)| *g*R^2 ≤ 64*|(k:ℝ)| *M := (lt_of_not_ge (fun h => ret.1.2 (Or.inr (Or.inl h)))).le
  refine ⟨?_,(mul_le_mul_of_nonneg_left hH hd).trans (lt_of_not_ge ret.2).le⟩
  nlinarith only [b,mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ (g:ℝ)*R^2),mul_le_mul_of_nonneg_right hH' hm.le]

set_option maxHeartbeats 650000 in
/-- Core power saving in the explicit sieve expression. The smoothing scale
limits H and stationarity bounds K. The two physical lengths cancel. -/
theorem stationary_sieve_power {Y M A R g H K Δ T x : ℝ}
    (hY : 0 < Y) (hm : 0 < M) (hA : 0 < A) (hR : 0 < R) (hg : 1 ≤ g) (hH : 0 < H)
    (hK : 0 < K) (hΔ : 0 < Δ) (hT : 0 ≤ T) (hx : x ≤ 4*M)
    (hYsq : Y^2*g*A^2=(16*Real.pi)^2*x*H*K)
    (hbal : K*g*R^2 ≤ 128*H*M) (hcut : Δ*H ≤ 8*g*A*R*T) :
    R*Real.sqrt (Y*K/H) ≤ 1024*Real.sqrt Real.pi*M*Real.sqrt T/Real.sqrt Δ := by
  have hg' := zero_lt_one.trans_le hg
  have b0 : K*R^2 ≤ 128*H*M := le_trans (by nlinarith only [mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ K*R^2)]) hbal
  have y2 : (Y*A*R)^2 ≤ (512*Real.pi*M*H)^2 := by
    calc _ ≤ Y^2*g*A^2*R^2 := by nlinarith only [mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ Y^2*A^2*R^2)]
         _ = (16*Real.pi)^2*x*H*(K*R^2) := by rw [hYsq];ring
         _ ≤ (16*Real.pi)^2*(4*M)*H*(128*H*M) := by
           exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) hH.le) b0 (by positivity) (by positivity)
         _ ≤ _ := by nlinarith only [sq_nonneg (Real.pi*M*H)]
  have y := le_of_sq_le_sq y2 (by positivity)
  have rho := Real.sq_sqrt (show 0 ≤ Y*K/H by positivity)
  have id : (R*Real.sqrt (Y*K/H))^2*H = R^2*Y*K := by rw [mul_pow,rho];field_simp
  have cost : R^2*Y*K*Δ ≤ 524288*Real.pi*M^2*T*H := by
    apply (mul_le_mul_iff_left₀ (mul_pos (mul_pos hg' hA) hR)).mp
    calc _ = (K*g*R^2)*(Y*A*R)*Δ := by ring
         _ ≤ (128*H*M)*(512*Real.pi*M*H)*Δ := mul_le_mul_of_nonneg_right (mul_le_mul hbal y (by positivity) (by positivity)) hΔ.le
         _ = (65536*Real.pi*M^2*H)*(Δ*H) := by ring
         _ ≤ (65536*Real.pi*M^2*H)*(8*g*A*R*T) := mul_le_mul_of_nonneg_left hcut (by positivity)
         _ = _ := by ring
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hΔ)).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hΔ.le]
  have hh := (mul_le_mul_iff_left₀ hH).mp (show ((R*Real.sqrt (Y*K/H))^2*Δ)*H ≤ (524288*Real.pi*M^2*T)*H by
    calc _ = (R*Real.sqrt (Y*K/H))^2*H*Δ := by ring
         _ ≤ _ := by rw [id];exact cost)
  calc _ ≤ 524288*Real.pi*M^2*T := hh
       _ ≤ _ := by
         simp only [mul_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt hT]
         nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg M)) hT]

set_option maxHeartbeats 650000 in
theorem positive_band_card {K : ℝ} (hK : 0 < K) (B : Finset ℕ) (hb : ∀ b ∈ B,0 < b)
    (hB : ∀ b ∈ B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) : (B.card:ℝ) ≤ 2*K := by
  have sub : B ⊆ Finset.Icc 1 ⌊2*K⌋₊ := fun b h => Finset.mem_Icc.mpr ⟨hb b h,Nat.le_floor
    (by linarith [(div_le_iff₀ hK).mp (hB b h).2])⟩
  have h := Finset.card_le_card sub
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (by exact_mod_cast h : (B.card:ℝ) ≤ ⌊2*K⌋₊).trans (Nat.floor_le (by positivity))
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Real
noncomputable section
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

def rectangleForm (F : ι → κ → ℂ) (U : Finset ι) (V : Finset κ) := ∑ i ∈ U,∑ j ∈ V,F i j

def prefixForm (F : ι → κ → ℂ) (cut : ι → ℕ) (rank : κ → ℕ) (U : Finset ι) (V : Finset κ) :=
  ∑ i ∈ U, ∑ j ∈ V, if rank j < cut i then F i j else 0

private theorem two_energy {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √a*√c+√b*√d ≤ √(a+b)*√(c+d) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (add_nonneg ha hb),Real.sq_sqrt (add_nonneg hc hd)]
  nlinarith only [sq_nonneg (√a*√d-√b*√c),Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hc,Real.sq_sqrt hd,
    show (√a*√c)^2=a*c by rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hc],
    show (√a*√d)^2=a*d by rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hd],
    show (√b*√c)^2=b*c by rw [mul_pow,Real.sq_sqrt hb,Real.sq_sqrt hc],
    show (√b*√d)^2=b*d by rw [mul_pow,Real.sq_sqrt hb,Real.sq_sqrt hd]]



theorem prefix_sieve (F : ι → κ → ℂ) (cut : ι → ℕ) (rank : κ → ℕ)
    (e : ι → ℝ) (f : κ → ℝ) (he : ∀ i, 0 ≤ e i) (hf : ∀ j, 0 ≤ f j)
    {C : ℝ} (hC : 0 ≤ C) (D base : ℕ) (I : Finset ι) (J : Finset κ)
    (hr : ∀ j ∈ J, base ≤ rank j ∧ rank j < base+2^D)
    (H : ∀ U ⊆ I, ∀ V ⊆ J, ‖rectangleForm F U V‖ ≤ C*√(∑ i ∈ U,e i)*√(∑ j ∈ V,f j)) :
    ‖prefixForm F cut rank I J‖ ≤ (D+1:ℝ)*C*√(∑ i ∈ I,e i)*√(∑ j ∈ J,f j) := by
  classical
  induction D generalizing base I J with
  | zero =>
    let U := I.filter (fun i => base < cut i)
    have E : prefixForm F cut rank I J = rectangleForm F U J := by
      unfold prefixForm rectangleForm
      rw [show U = I.filter (fun i => base < cut i) from rfl,Finset.sum_filter]
      apply Finset.sum_congr rfl;intro i hi
      have eqj (j : κ) (hj : j ∈ J) : rank j = base := by have := hr j hj;simp only [pow_zero] at this;omega
      split_ifs with h
      · exact Finset.sum_congr rfl (fun j hj => by simp [eqj j hj,h])
      · exact Finset.sum_eq_zero (fun j hj => by simp [eqj j hj,h])
    rw [E];simp only [Nat.cast_zero,zero_add,one_mul]
    apply (H U (Finset.filter_subset ..) J (Finset.Subset.refl _)).trans
    gcongr
    · exact fun i _ _ => he i
    · exact Finset.filter_subset ..
  | succ D ih =>
    let m := base+2^D
    let U := I.filter (fun i => cut i ≤ m)
    let U' := I.filter (fun i => ¬ cut i ≤ m)
    let V := J.filter (fun j => rank j < m)
    let V' := J.filter (fun j => ¬ rank j < m)
    have hu : U ⊆ I := Finset.filter_subset ..
    have hu' : U' ⊆ I := Finset.filter_subset ..
    have hv : V ⊆ J := Finset.filter_subset ..
    have hv' : V' ⊆ J := Finset.filter_subset ..
    have us (z : ι → ℂ) : ∑ i ∈ U,z i + ∑ i ∈ U',z i = ∑ i ∈ I,z i := Finset.sum_filter_add_sum_filter_not ..
    have vs (z : κ → ℂ) : ∑ j ∈ V,z j + ∑ j ∈ V',z j = ∑ j ∈ J,z j := Finset.sum_filter_add_sum_filter_not ..
    have massU : (∑ i ∈ U,e i)+(∑ i ∈ U',e i)=∑ i ∈ I,e i := Finset.sum_filter_add_sum_filter_not ..
    have massV : (∑ j ∈ V,f j)+(∑ j ∈ V',f j)=∑ j ∈ J,f j := Finset.sum_filter_add_sum_filter_not ..
    let G (i : ι) (j : κ) := if rank j < cut i then F i j else 0
    have left (i : ι) (hi : i ∈ U) : ∑ j ∈ J,G i j = ∑ j ∈ V,G i j := by
      rw [← vs (G i),add_eq_left]
      apply Finset.sum_eq_zero;intro j hj
      have u := (Finset.mem_filter.mp hi).2;have v := (Finset.mem_filter.mp hj).2
      simp [G,show ¬ rank j < cut i by omega]
    have right (i : ι) (hi : i ∈ U') : ∑ j ∈ J,G i j = (∑ j ∈ V,F i j)+(∑ j ∈ V',G i j) := by
      rw [← vs (G i)];apply congrArg (fun z : ℂ => z + ∑ j ∈ V',G i j)
      apply Finset.sum_congr rfl;intro j hj
      have u := (Finset.mem_filter.mp hi).2;have v := (Finset.mem_filter.mp hj).2
      simp [G,show rank j < cut i by omega]
    have eq : prefixForm F cut rank I J =
        (prefixForm F cut rank U V + prefixForm F cut rank U' V') + rectangleForm F U' V := by
      change (∑ i ∈ I,∑ j ∈ J,G i j) = _
      rw [← us (fun i => ∑ j ∈ J,G i j),Finset.sum_congr rfl left,Finset.sum_congr rfl right,Finset.sum_add_distrib]
      unfold prefixForm rectangleForm;dsimp [G];abel
    have h₁ := ih base U V (fun j hj => ⟨(hr j (hv hj)).1,(Finset.mem_filter.mp hj).2⟩)
      (fun u h v h' => H u (h.trans hu) v (h'.trans hv))
    have h₂ := ih m U' V' (fun j hj => by
      have h := hr j (hv' hj);have h' := (Finset.mem_filter.mp hj).2
      dsimp only [m] at *;rw [pow_succ] at h;omega)
      (fun u h v h' => H u (h.trans hu') v (h'.trans hv'))
    have edge := H U' hu' V hv
    have eu : (∑ i ∈ U',e i) ≤ ∑ i ∈ I,e i := Finset.sum_le_sum_of_subset_of_nonneg hu' (fun i _ _ => he i)
    have fv : (∑ j ∈ V,f j) ≤ ∑ j ∈ J,f j := Finset.sum_le_sum_of_subset_of_nonneg hv (fun j _ _ => hf j)
    have upper : ‖rectangleForm F U' V‖ ≤ C*√(∑ i ∈ I,e i)*√(∑ j ∈ J,f j) := edge.trans (by gcongr)
    have diag := two_energy (Finset.sum_nonneg (fun i _ => he i) (s:=U)) (Finset.sum_nonneg (fun i _ => he i) (s:=U'))
      (Finset.sum_nonneg (fun j _ => hf j) (s:=V)) (Finset.sum_nonneg (fun j _ => hf j) (s:=V'))
    rw [massU,massV] at diag
    rw [eq]
    apply (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add h₁ h₂)) upper).trans ?_)
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left diag (by positivity : 0 ≤ ((D:ℝ)+1)*C)]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Real
noncomputable section
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Each row may retain a different interval in the ordering of the columns.
The rectangle constant deteriorates only by twice the binary depth. -/
theorem interval_sieve (F : ι → κ → ℂ) (rank : κ → ℕ) (P : ι → κ → Prop) [DecidableRel P]
    (e : ι → ℝ) (f : κ → ℝ) (he : ∀ i, 0 ≤ e i) (hf : ∀ j, 0 ≤ f j)
    {C : ℝ} (hC : 0 ≤ C) (D base : ℕ) (I : Finset ι) (J : Finset κ)
    (hr : ∀ j ∈ J, base ≤ rank j ∧ rank j < base+2^D)
    (conv : ∀ i ∈ I, ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J,
      P i a → P i c → rank a ≤ rank b → rank b ≤ rank c → P i b)
    (H : ∀ U ⊆ I, ∀ V ⊆ J, ‖rectangleForm F U V‖ ≤ C*√(∑ i ∈ U,e i)*√(∑ j ∈ V,f j)) :
    ‖∑ i ∈ I,∑ j ∈ J, if P i j then F i j else 0‖ ≤
      2*(D+1:ℝ)*C*√(∑ i ∈ I,e i)*√(∑ j ∈ J,f j) := by
  classical
  let S (i : ι) := (J.filter (P i)).image rank
  let lo (i : ι) := if h : (S i).Nonempty then (S i).min' h else 0
  let hi (i : ι) := if h : (S i).Nonempty then (S i).max' h+1 else 0
  have eq (i : ι) (hiI : i ∈ I) (j : κ) (hj : j ∈ J) : P i j ↔ lo i ≤ rank j ∧ rank j < hi i := by
    by_cases non : (S i).Nonempty
    · simp only [lo,hi,dif_pos non]
      constructor
      · intro h
        have hj' : rank j ∈ S i := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj,h⟩)
        exact ⟨Finset.min'_le _ _ hj',Nat.lt_succ_of_le (Finset.le_max' _ _ hj')⟩
      · rintro ⟨h₁,h₂⟩
        obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp ((S i).min'_mem non)
        obtain ⟨c,hc,ec⟩ := Finset.mem_image.mp ((S i).max'_mem non)
        exact conv i hiI a (Finset.mem_filter.mp ha).1 j hj c (Finset.mem_filter.mp hc).1
          (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2 (ea.trans_le h₁) (ec ▸ (Nat.le_of_lt_succ h₂))
    · have hp : ¬ P i j := fun h => non ⟨rank j,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj,h⟩)⟩
      simp [hp,lo,hi,non]
  have ord (i : ι) : lo i ≤ hi i := by
    by_cases non : (S i).Nonempty
    · simp only [lo,hi,dif_pos non];exact (Finset.min'_le _ _ ((S i).max'_mem non)).trans (Nat.le_succ _)
    · simp [lo,hi,non]
  have identity : (∑ i ∈ I,∑ j ∈ J, if P i j then F i j else 0) =
      prefixForm F hi rank I J - prefixForm F lo rank I J := by
    unfold prefixForm;rw [← Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro i hiI
    rw [← Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro j hj
    by_cases u : rank j < lo i
    · have v := u.trans_le (ord i)
      simp [eq i hiI j hj,u,v,Nat.not_le_of_lt u]
    · simp [eq i hiI j hj,u,Nat.le_of_not_gt u]
  rw [identity]
  apply (norm_sub_le ..).trans
  apply (add_le_add (prefix_sieve F hi rank e f he hf hC D base I J hr H)
    (prefix_sieve F lo rank e f he hf hC D base I J hr H)).trans_eq
  ring
end
end DiAdditiveResearch.Arithmetic
end
