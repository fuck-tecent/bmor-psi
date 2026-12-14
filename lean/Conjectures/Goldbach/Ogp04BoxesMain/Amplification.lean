import Conjectures.Goldbach.Ogp04BoxesMain.Polar

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma nmul (p w : G) : N (p*w) = N p*N w := by
  simp only [N,Zsqrtd.norm_mul,Int.cast_mul]
lemma npos {z : G} (h : z ≠ 0) : 0 < N z := by
  unfold N
  exact_mod_cast GaussianInt.norm_pos.mpr h
lemma nzN {z : G} (h : 0 < N z) : z ≠ 0 := by
  intro he
  simp [N,he,Zsqrtd.norm_zero] at h

lemma amp_expand (m : ℕ) {y P : ℝ} {S W : Finset G} {a b : G → ℂ}
    (hy : 1 ≤ y) (hP : 1 ≤ P)
    (hS : ∀ p ∈ S, P ≤ N p ∧ N p ≤ 2*P)
    (hW : ∀ w ∈ W, shell y w)
    (ha : ∀ p ∈ S, ‖a p‖ ≤ 1) (hb : ∀ w ∈ W, ‖b w‖ ≤ 2) :
    ∃ (U : Finset G) (c : G → ℂ),
      (∀ z ∈ U, y*P^m/2 ≤ N z ∧ N z ≤ 2^(m+1)*(y*P^m)) ∧
      (∀ z ∈ U, ‖c z‖ ≤ 2*((hits S z).card:ℝ)^m) ∧
      (∀ k, (poly2 S a k)^m * poly2 W b k = poly2 U c k) := by
  induction m with
  | zero => exact ⟨W,b,by simpa only [shell,N,normG,pow_zero,mul_one,Nat.zero_add,pow_one] using hW,by simpa using hb,by simp⟩
  | succ m ih =>
    obtain ⟨A,d,hA,hd,he⟩ := ih
    have hP0 : 0 < P := by linarith
    have hy0 : 0 < y := by linarith
    have hp0 (p : G) (hp : p ∈ S) := nzN (hP0.trans_le (hS p hp).1)
    have hw0 (w : G) (hw : w ∈ A) := nzN ((show 0 < y*P^m/2 by positivity).trans_le (hA w hw).1)
    let f (u : G × G) := u.1*u.2
    let D := S ×ˢ A
    let U := D.image f
    let F z := D.filter (fun u => f u = z)
    let c (z : G) := ∑ u ∈ F z, a u.1 * d u.2
    refine ⟨U,c,?_,?_,?_⟩
    · intro z hz
      obtain ⟨⟨p,w⟩,hu,rfl⟩ := mem_image.mp hz
      obtain ⟨hp,hw⟩ := mem_product.mp hu
      change _ ≤ N (p*w) ∧ N (p*w) ≤ _
      rw [nmul,pow_succ P m,pow_succ (2:ℝ) (m+1)]
      have hw' : 0 < N w := npos (hw0 w hw)
      have hp' : 0 < N p := npos (hp0 p hp)
      exact ⟨le_trans (le_of_eq (by ring))
        (mul_le_mul (hS p hp).1 (hA w hw).1 (by positivity) hp'.le),
        (mul_le_mul (hS p hp).2 (hA w hw).2 hw'.le (by positivity)).trans_eq (by ring)⟩
    · intro z _
      have hF {u : G × G} (hu : u ∈ F z) : u.1 ∈ S ∧ u.2 ∈ A ∧ u.1*u.2 = z := by
        obtain ⟨h1,h2⟩ := mem_filter.mp hu
        obtain ⟨h3,h4⟩ := mem_product.mp h1
        exact ⟨h3,h4,h2⟩
      have hc : (F z).card ≤ (hits S z).card := by
        apply card_le_card_of_injOn Prod.fst
        · intro u hu
          exact mem_filter.mpr ⟨(hF hu).1,⟨u.2,(hF hu).2.2.symm⟩⟩
        · intro u hu v hv huv
          apply Prod.ext huv
          apply mul_left_cancel₀ (hp0 _ (hF hu).1)
          rw [(hF hu).2.2,huv,(hF hv).2.2]
      have ht (u : G × G) (hu : u ∈ F z) :
          ‖a u.1 * d u.2‖ ≤ 2*((hits S z).card:ℝ)^m := by
        obtain ⟨hp,hw,heq⟩ := hF hu
        have hsub : hits S u.2 ⊆ hits S z := by
          intro q hq
          obtain ⟨hqs,hr⟩ := mem_filter.mp hq
          exact mem_filter.mpr ⟨hqs,heq ▸ dvd_mul_of_dvd_right hr _⟩
        rw [norm_mul]
        refine ((mul_le_of_le_one_left (norm_nonneg _) (ha _ hp)).trans (hd _ hw)).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hsub)) _) (by norm_num)
      refine (norm_sum_le (F z) _).trans ((sum_le_sum ht).trans ?_)
      rw [sum_const,nsmul_eq_mul,pow_succ]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans_eq (by ring)
    · intro k
      rw [pow_succ',mul_assoc,he]
      calc
        _ = ∑ u ∈ D, (a u.1 * d u.2) * phase2 (f u) k := by
          unfold poly2
          rw [sum_mul,sum_product]
          simp only [f,mul_sum]
          refine sum_congr rfl fun p hp => sum_congr rfl fun w hw => ?_
          rw [phase2_mul (hp0 p hp) (hw0 w hw)]
          ring
        _ = poly2 U c k := by
          rw [← sum_fiberwise_of_maps_to (g:=f) (t:=U) (fun u hu => mem_image_of_mem f hu)]
          refine sum_congr rfl fun z _ => ?_
          unfold c
          rw [sum_mul]
          exact sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma multiples {V : ℝ} (hv : 0 < V) {d : G} (hd : d ≠ 0) :
    ((((B3.ball √V).erase 0).filter (d ∣ ·)).card:ℝ) ≤ 16*V / N d := by
  have hp := npos hd
  have h0 := (show (0:ℝ)<1 by norm_num).trans_le (one_le_g hd)
  let s := ((B3.ball √V).erase 0).filter (d ∣ ·)
  rcases s.eq_empty_or_nonempty with he|⟨z,hz⟩
  · change (s.card:ℝ) ≤ _
    rw [he,card_empty,Nat.cast_zero]; positivity
  obtain ⟨hz,⟨w,hw⟩⟩ := mem_filter.mp hz
  have hw0 : w ≠ 0 := by
    intro he
    exact (mem_erase.mp hz).1 (by rw [hw,he,mul_zero])
  have hr : ‖g d‖ ≤ √V := by
    refine le_trans ?_ (B3.mem_ball.mp (mem_erase.mp hz).2)
    rw [hw,map_mul,norm_mul]
    exact le_mul_of_one_le_right h0.le (one_le_g hw0)
  have hs : s ⊆ (B3.ball √V).filter (d ∣ ·) := fun _ h =>
    mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  exact (Nat.cast_le.mpr (card_le_card hs)).trans ((mult_count hr h0 le_rfl).trans_eq
    (by rw [N,normG,div_pow,sq_sqrt hv.le]; ring))

lemma extend_hits {S : Finset G} (hS : primeSet S) {p : G} (hp : p ∈ S) (d : G) :
    (hits S (d*p)).card ≤ (hits S d).card+1 := by
  apply le_trans _ (card_insert_le p (hits S d))
  apply card_le_card
  intro q hq
  obtain ⟨h1,h2⟩ := mem_filter.mp hq
  rcases (hS.1 _ h1).dvd_mul.mp h2 with h|h
  · exact mem_insert_of_mem (mem_filter.mpr ⟨h1,h⟩)
  · exact mem_insert.mpr (Or.inl (hS.2 p hp q h1 h))

theorem hit_moment {S : Finset G} (hS : primeSet S) {V : ℝ} (hv : 0 < V)
    (hsum : ∑ p ∈ S, 1/N p ≤ 128) (m : ℕ) :
    ∑ z ∈ (B3.ball √V).erase 0, ((hits S z).card:ℝ)^m ≤ 16*V*(128+(m:ℝ))^m := by
  let Z := (B3.ball √V).erase 0
  let T (n : ℕ) (d : G) := ∑ z ∈ Z.filter (d ∣ ·), ((hits S z).card:ℝ)^n
  let B := 128 + (m:ℝ)
  have hB : 0 < B := by unfold B; positivity
  have recu (n : ℕ) (d : G) : T (n+1) d =
      ∑ p ∈ S, ∑ z ∈ (Z.filter (d ∣ ·)).filter (p ∣ ·), ((hits S z).card:ℝ)^n := by
    simp_rw [sum_filter (p:=fun z => _ ∣ z) (s:=Z.filter (d ∣ ·))]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,pow_succ']
    rfl
  have aux (n : ℕ) : ∀ (d : G), d ≠ 0 → (hits S d).card+n ≤ m →
      T n d ≤ 16*V/N d*B^n := by
    induction n with
    | zero =>
      intro d hd _
      simpa [T,Z] using multiples hv hd
    | succ n ih =>
      intro d hd hdn
      have hD := npos hd
      let C := 16*V/N d*B^n
      have hc : 0 < C := by unfold C; positivity
      have ht (p : G) (hp : p ∈ S) :
          ∑ z ∈ (Z.filter (d ∣ ·)).filter (p ∣ ·), ((hits S z).card:ℝ)^n ≤
          C*((if p ∣ d then 1 else 0) + 1/N p) := by
        have hp0 := (hS.1 _ hp).ne_zero
        have hp' := npos hp0
        by_cases hpd : p ∣ d
        · simp only [hpd,ite_true]
          refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ (Z.filter (d ∣ ·)))
            (fun _ _ _ => by positivity)).trans ((ih d hd (by omega)).trans ?_)
          exact le_mul_of_one_le_right hc.le (le_add_of_nonneg_right (by positivity))
        · simp only [hpd,ite_false,zero_add]
          have hsub : (Z.filter (d ∣ ·)).filter (p ∣ ·) ⊆ Z.filter (d*p ∣ ·) := by
            intro z hz
            obtain ⟨hz,hpz⟩ := mem_filter.mp hz
            obtain ⟨hz,w,rfl⟩ := mem_filter.mp hz
            obtain ⟨r,hr⟩ := ((hS.1 _ hp).dvd_mul.mp hpz).resolve_left hpd
            exact mem_filter.mpr ⟨hz,r,by rw [hr,mul_assoc]⟩
          refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
            ((ih _ (mul_ne_zero hd hp0) (by have := extend_hits hS hp d; omega)).trans_eq ?_)
          unfold C
          rw [nmul]
          ring
      rw [recu]
      refine (sum_le_sum ht).trans ?_
      rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have hcard : ((hits S d).card:ℝ) ≤ m := by exact_mod_cast (show (hits S d).card ≤ m by omega)
      have hbound : ((hits S d).card:ℝ)+(∑ p ∈ S, 1/N p) ≤ B := by unfold B; linarith
      exact (mul_le_mul_of_nonneg_left hbound hc.le).trans_eq (by unfold C; rw [pow_succ,mul_assoc])
  have h1 : hits S 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (hS.1 _ (mem_filter.mp hp).1).not_dvd_one (mem_filter.mp hp).2
  simpa [T,Z,N,Zsqrtd.norm_one,B] using aux m 1 one_ne_zero (by simp [h1])

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma hybrid_broad {y : ℝ} (hy : 1 ≤ y) (m : ℕ) {U : Finset G}
    (hU : ∀ z ∈ U, y/2 ≤ N z ∧ N z ≤ 2^(m+1)*y)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ y) {t : Finset G} (ht : t ⊆ rect n)
    (c : G → ℂ) :
    ∑ k ∈ t, ‖poly2 U c k‖^2 ≤ (24000 * 4^m * y) * ∑ z ∈ U, ‖c z‖^2 := by
  have hy0 : 0 < y := by linarith
  induction m generalizing U with
  | zero =>
    simpa using (hybrid_rect hy (s := U) (fun z hz => by
      unfold shell
      rw [← B3.normG]
      simpa [N] using hU z hz) hn hn' ht c)
  | succ m ih =>
    let v : ℝ := 2^(m+1)*y
    let p : G → Prop := fun z => N z ≤ v
    let V := U.filter p
    let W := U.filter (fun z => ¬p z)
    have hv : y ≤ v := le_mul_of_one_le_left hy0.le (one_le_pow₀ (by norm_num))
    have hV := ih (U := V) (fun z hz =>
      ⟨(hU z (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩)
    have hW := hybrid_rect (hy.trans hv) (s := W) (fun z hz => by
      obtain ⟨hz',hz''⟩ := mem_filter.mp hz
      have hlo : v < N z := lt_of_not_ge hz''
      have hhi := (hU z hz').2
      unfold shell
      rw [← normG]
      change v/2 ≤ N z ∧ N z ≤ 2*v
      exact ⟨by linarith, hhi.trans_eq (by unfold v; rw [pow_succ]; ring)⟩) hn (hn'.trans hv) ht c
    have hv' : v ≤ 2*4^m*y := by
      unfold v
      rw [pow_succ']
      gcongr; norm_num
    have hpt (k : G) : ‖poly2 U c k‖^2 ≤ 2*(‖poly2 V c k‖^2 + ‖poly2 W c k‖^2) := by
      have he : poly2 U c k = poly2 V c k + poly2 W c k :=
        (sum_filter_add_sum_filter_not U p (fun z => c z * phase2 z k)).symm
      rw [he]
      have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (poly2 V c k) (poly2 W c k)) 2
      nlinarith only [hh,sq_nonneg (‖poly2 V c k‖ - ‖poly2 W c k‖)]
    refine (sum_le_sum (s:=t) fun k _ => hpt k).trans ?_
    rw [← mul_sum,sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (add_le_add hV hW) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    have he : ∑ z ∈ U, ‖c z‖^2 = (∑ z ∈ V, ‖c z‖^2) + ∑ z ∈ W, ‖c z‖^2 :=
      (sum_filter_add_sum_filter_not U p _).symm
    rw [he,mul_add,mul_add,← mul_assoc,← mul_assoc 2 (24000*v),pow_succ]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (by linarith only [show 0 ≤ 4^m*y by positivity]) (sum_nonneg fun _ _ => sq_nonneg _))
      (mul_le_mul_of_nonneg_right (by linarith only [hv']) (sum_nonneg fun _ _ => sq_nonneg _))

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def fee (m : ℕ) := (10000000*((m:ℝ)+1))^(1+3*m)

lemma amp_bridge {y : ℝ} (hy : 1 ≤ y) (m : ℕ) {U : Finset G}
    (hU : ∀ z ∈ U, y/2 ≤ N z ∧ N z ≤ 2^(m+1)*y)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ y) {t : Finset G} (ht : t ⊆ rect n)
    (c : G → ℂ) {S : Finset G} (hS : primeSet S)
    (hrec : ∑ p ∈ S, 1/N p ≤ 128)
    (hc : ∀ z ∈ U, ‖c z‖ ≤ 2*((hits S z).card:ℝ)^m) :
    ∑ k ∈ t, ‖poly2 U c k‖^2 ≤ y^2 * fee m := by
  let V := 2^(m+1)*y
  let B := 10000000*((m:ℝ)+1)
  have hy0 : 0 < y := by linarith
  have hV : 0 < V := by unfold V; positivity
  have hBC : (3072000:ℝ) ≤ B := by unfold B; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hB0 : 0 < B := by linarith
  have hUsub : U ⊆ (B3.ball √V).erase 0 := by
    intro z hz
    obtain ⟨hzlo,hzhi⟩ := hU z hz
    refine mem_erase.mpr ⟨nzN (by linarith),B3.mem_ball.mpr ?_⟩
    rw [N,normG] at hzhi
    exact le_sqrt_of_sq_le hzhi
  have hbase : 128 + ((2*m:ℕ):ℝ) ≤ B := by unfold B; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hmoment := hit_moment hS hV hrec (2*m)
  have hcoeff : ∑ z ∈ U, ‖c z‖^2 ≤ 4*(16*V*B^(2*m)) := by
    calc
      _ ≤ ∑ z ∈ U, 4*((hits S z).card:ℝ)^(2*m) := by
        refine sum_le_sum (fun z hz => ?_)
        exact (pow_le_pow_left₀ (norm_nonneg _) (hc z hz) 2).trans_eq
          (by rw [mul_pow, ← pow_mul, Nat.mul_comm m 2]; norm_num)
      _ = 4*(∑ z ∈ U, ((hits S z).card:ℝ)^(2*m)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg hUsub (fun _ _ _ => by positivity)).trans
        (hmoment.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _)
          (by positivity)))) (by norm_num)
  have hfactor : (8:ℝ)^m*B^(2*m) ≤ B^(3*m) := by
    calc
      _ ≤ B^m*B^(2*m) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) (by linarith) _) (pow_nonneg hB0.le _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ (24000*4^m*y)*(∑ z ∈ U, ‖c z‖^2) := hybrid_broad hy m hU hn hn' ht c
    _ ≤ (24000*4^m*y)*(4*(16*V*B^(2*m))) := mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = y^2 * ((3072000:ℝ)*((8:ℝ)^m*B^(2*m))) := by
      unfold V
      rw [pow_succ, show (8:ℝ) = 4*2 by norm_num, mul_pow (4:ℝ) 2 m]
      ring
    _ ≤ y^2*(B*B^(3*m)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hBC hfactor (by positivity) hB0.le) (sq_nonneg _)
    _ = y^2*B^(1+3*m) := by rw [pow_add, pow_one]

theorem amp_bound (m : ℕ) {y P : ℝ} {S W : Finset G} {a b : G → ℂ}
    (hy : 1 ≤ y) (hP : 1 ≤ P)
    (hS : ∀ p ∈ S, P ≤ N p ∧ N p ≤ 2*P)
    (hW : ∀ w ∈ W, shell y w)
    (ha : ∀ p ∈ S, ‖a p‖ ≤ 1) (hb : ∀ w ∈ W, ‖b w‖ ≤ 2)
    (hPrime : primeSet S) (hrec : ∑ p ∈ S, 1/N p ≤ 128)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ y*P^m) {t : Finset G} (ht : t ⊆ rect n) :
    ∑ k ∈ t, ‖(poly2 S a k)^m * poly2 W b k‖^2 ≤
      (y*P^m)^2 * fee m := by
  obtain ⟨U,c,hU,hc,he⟩ := amp_expand m hy hP hS hW ha hb
  have hY := hy.trans (le_mul_of_one_le_right (by linarith : 0 ≤ y) (one_le_pow₀ hP (n:=m)))
  simp only [he]
  exact amp_bridge hY m hU hn hn' ht c hPrime hrec hc

lemma short_size {R : ℝ} (hr : 2 ≤ R) {i : ℕ} {p : G} (hp : p ∈ short R i) :
    start R i ≤ N p ∧ N p ≤ 2*start R i := by
  obtain ⟨hp',rfl⟩ := mem_filter.mp hp
  obtain ⟨h1,h2,h3⟩ := start_bounds hr hp'
  exact ⟨h2,h3.trans (mul_le_mul_of_nonneg_right (by linarith [(small_mesh hr).2]) (by linarith))⟩

lemma short_mass {R : ℝ} (hr : 2 ≤ R) (i : ℕ) :
    ∑ p ∈ short R i, 1/N p ≤ 128 := by
  let P := start R i
  have hP : 1 ≤ P := one_le_exp_iff.mpr (by positivity)
  have h0 : 0 < P := by linarith
  have hs : short R i ⊆ B3.ball (√(2*P)) := by
    intro p hp
    have hh := (short_size hr hp).2
    rw [N,normG] at hh
    exact B3.mem_ball.mpr (le_sqrt_of_sq_le hh)
  have h1 := card_ball (one_le_sqrt.mpr (by linarith : 1 ≤ 2*P))
  rw [sq_sqrt (by positivity : 0 ≤ 2*P)] at h1
  refine (sum_le_sum (s:=short R i) (fun p hp =>
    one_div_le_one_div_of_le h0 (short_size hr hp).1)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ h0]
  exact ((Nat.cast_le.mpr (card_le_card hs)).trans h1).trans (by linarith)

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def rate (R : ℝ) := 0.002 - 1/log R
def toll (R P : ℝ) := exp (rate R*log P)

lemma lgR {R : ℝ} (hr : exp 1000000 ≤ R) : 1000000 ≤ log R := by
  simpa only [log_exp] using log_le_log (exp_pos _) hr

lemma rate_bound {R : ℝ} (hr : exp 1000000 ≤ R) : 0.001 ≤ rate R ∧ rate R ≤ 0.002 := by
  have hd := lgR hr
  have hd' : 0 < log R := by linarith
  have he : 1/log R ≤ 0.001 := (div_le_iff₀ hd').mpr (by linarith)
  unfold rate
  constructor <;> linarith [one_div_pos.mpr hd']

lemma start_log {R : ℝ} (hr : exp 1000000 ≤ R) {i : ℕ} (hi : (short R i).Nonempty) :
    R^(0.05:ℝ)/2 ≤ log (start R i) ∧ log (start R i) ≤ 2*R := by
  have h := large hr
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 < R := by linarith
  obtain ⟨p,hp⟩ := hi
  have hb := band_data (mem_filter.mp hp).1
  have hs := short_size (by linarith) hp
  have ht : 0 < start R i := exp_pos _
  have h2 : 0 < (cut R 0.05:ℝ) := (exp_pos _).trans_le (Nat.le_ceil _)
  have hlo := (cut_log h1 (by norm_num : (0:ℝ) ≤ 0.05)).1.trans
    (log_le_log h2 (hb.2.1.trans hs.2))
  rw [log_mul (by norm_num) ht.ne'] at hlo
  have hhi := (log_le_log ht (hs.1.trans hb.2.2)).trans
    (cut_log h1 (by norm_num : (0:ℝ) ≤ 0.96)).2
  have h3 : R^(0.96:ℝ) ≤ R := by
    simpa using rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.96:ℝ) ≤ 1)
  have h4 : 2 ≤ R^(0.05:ℝ) := by
    rw [rpow_def_of_pos h0]; linarith [lgR hr,add_one_le_exp (log R*0.05)]
  constructor <;> linarith [log_two_lt_d9]

lemma start_huge {R : ℝ} (hr : exp 1000000 ≤ R) {i : ℕ} (hi : (short R i).Nonempty) :
    1000000000000 * (log R)^2 ≤ log (start R i) := by
  have h0 := (exp_pos _).trans_le hr
  have hd := lgR hr
  have h1 : log R ≤ 100*R^(0.01:ℝ) := by
    have h := Real.log_le_rpow_div h0.le (by norm_num : (0:ℝ)<0.01)
    rw [div_eq_mul_inv] at h
    norm_num at h ⊢
    linarith
  have h2 : 20000000000000000 ≤ R^(0.03:ℝ) := by
    have hu : 100 ≤ R^(0.003:ℝ) := by
      rw [rpow_def_of_pos h0]; linarith [add_one_le_exp (log R*0.003)]
    refine (by norm_num : (20000000000000000:ℝ) ≤ 100^10).trans ?_
    have hh := pow_le_pow_left₀ (by norm_num) hu 10
    rw [← rpow_mul_natCast h0.le,show (0.003:ℝ)*(↑(10:ℕ):ℝ) = 0.03 by norm_num] at hh
    exact hh
  refine le_trans ?_ (start_log hr hi).1
  have h3 := pow_le_pow_left₀ (by linarith : 0 ≤ log R) h1 2
  rw [mul_pow,← rpow_mul_natCast h0.le,show (0.01:ℝ)*(↑(2:ℕ):ℝ) = 0.02 by norm_num] at h3
  have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ R^(0.02:ℝ))
  rw [← rpow_add h0,show (0.03:ℝ)+0.02 = 0.05 by norm_num] at h4
  linarith only [h3,h4]

lemma jump_log {R : ℝ} (hr : exp 1000000 ≤ R) {i : ℕ} (hi : (short (R^100) i).Nonempty) :
    R^4 ≤ log (start (R^100) i) ∧ log (start (R^100) i) ≤ R^10000000 := by
  have h := large hr
  have h0 : 0 < R := by linarith
  have h1 : 1 ≤ R := by linarith
  have h2 := start_log (hr.trans (le_self_pow₀ h1 (by norm_num : (100:ℕ) ≠ 0))) hi
  rw [← rpow_natCast_mul h0.le,show (↑(100:ℕ):ℝ)*0.05 = ((5:ℕ):ℝ) by norm_num,
      rpow_natCast] at h2
  constructor
  · refine le_trans ?_ h2.1
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left (show 2 ≤ R by linarith) (by positivity : 0 ≤ R^4)]
  · refine h2.2.trans (le_trans ?_ (pow_le_pow_right₀ h1 (by norm_num : 101 ≤ 10000000)))
    rw [pow_succ' R 100]
    exact mul_le_mul_of_nonneg_right (by linarith only [h]) (by positivity)

lemma amp_indices {R P Q : ℝ} (hr : exp 1000000 ≤ R)
    (hh : 1000000000000*(log R)^2 ≤ log P) (hh' : log P ≤ 2*R)
    (hq : R^4 ≤ log Q) (hq' : log Q ≤ R^10000000) (hP : 0 < P) (hQ : 0 < Q) :
    ∃ m : ℕ, Q ≤ P^m ∧
      R^5000 * fee m * (toll R P ^ m)^2 ≤ (toll (R^100) Q)^2 := by
  have h := large hr
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 < R := by linarith
  have hd := lgR hr
  have hd0 : 0 < log R := by linarith
  have hh1 : 1 ≤ log P := by nlinarith
  have hh0 : 0 < log P := by linarith
  have hq0 : 0 < log Q := (by positivity : 0 < R^4).trans_le hq
  have hbig : 100 * (log R)*log P ≤ log Q := by
    have hdR := Real.log_le_self h0.le
    have hR2 := pow_le_pow_left₀ (by norm_num) h 2
    calc
      _ ≤ 100*R*(2*R) := by gcongr
      _ ≤ R^4 := by nlinarith only [mul_le_mul_of_nonneg_right hR2 (sq_nonneg R)]
      _ ≤ _ := hq
  have hqq : log P ≤ log Q := (le_mul_of_one_le_left hh0.le (by linarith :
    1 ≤ 100*log R)).trans hbig
  let m := ⌈log Q / log P⌉₊
  have hm : log Q ≤ (m:ℝ)*log P := (div_le_iff₀ hh0).mp (Nat.le_ceil _)
  have hm' : (m:ℝ)*log P ≤ log Q + log P := by
    have he : (m:ℝ) ≤ log Q/log P+1 := (Nat.ceil_lt_add_one (by positivity)).le
    apply (mul_le_mul_of_nonneg_right he hh0.le).trans_eq
    rw [add_mul,div_mul_cancel₀ _ hh0.ne',one_mul]
  have hm1 : 1 ≤ (m:ℝ) := (le_mul_iff_one_le_left hh0).mp (hqq.trans hm)
  refine ⟨m,(log_le_log_iff hQ (pow_pos hP _)).mp (by rw [log_pow]; exact hm),?_⟩
  have hmQ : (m:ℝ) ≤ 2*R^10000000 :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hh1).trans (by linarith)
  have hcm : log (10000000*((m:ℝ)+1)) ≤ 10000002*log R := by
    have he : 30000000 ≤ R^2 := by
      have := log_le_self h0.le
      nlinarith
    have hr' : 1 ≤ R^10000000 := one_le_pow₀ h1
    have he' : 10000000*((m:ℝ)+1) ≤ R^2 * R^10000000 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ R^10000000))
      linarith
    refine (log_le_log (by positivity) he').trans ?_
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    linarith
  have hfee : log (fee m) ≤ 50000000*(m:ℝ)*log R := by
    unfold fee
    rw [log_pow]
    push_cast
    refine (mul_le_mul_of_nonneg_left hcm (by positivity : 0 ≤ 1+3*(m:ℝ))).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hm1 hd0.le,hd0]
  have hfee' : (5000*log R + log (fee m))*log R ≤ log Q := by
    have ht := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) m)
    have hv := mul_le_mul_of_nonneg_right hm1 (sq_nonneg (log R))
    have hw := mul_le_mul_of_nonneg_right hfee hd0.le
    linarith only [ht,hv,hw,hm',hqq,sq_nonneg (log R)]
  have hgap : rate (R^100)*log R = rate R*log R + 0.99 := by
    unfold rate
    rw [log_pow]
    push_cast
    field_simp
    ring
  have hr0 := rate_bound hr
  have ham : rate R*((m:ℝ)*log P) ≤ rate R*log Q + log P := by
    have hle := mul_le_mul_of_nonneg_left hm' (by linarith : 0 ≤ rate R)
    nlinarith only [hle,mul_le_mul_of_nonneg_right hr0.2 hh0.le,hh0]
  have hf : 0 < fee m := by unfold fee; positivity
  have ht : 0 < toll R P := exp_pos _
  have ht' : 0 < toll (R^100) Q := exp_pos _
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) hf.ne',log_pow,log_pow,log_pow,log_pow,toll,toll,log_exp,log_exp]
  push_cast
  apply le_of_mul_le_mul_right _ hd0
  linarith only [hfee',mul_le_mul_of_nonneg_right ham hd0.le,hbig,
    congrArg (fun t => t*log Q) hgap,hq0]

end B2.Polar
end

noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def spike {q : G} (χ : GaussianChar q) (f : G → ℂ) (R : ℝ) (i : ℕ) (k : G) :=
  start R i / toll R (start R i) < ‖primeA χ f R i k‖

def noisy {q : G} (χ : GaussianChar q) (f : G → ℂ) (R : ℝ) (k : G) :=
  ∃ i ∈ blocks R, spike χ f R i k

lemma short_ne {q : G} {χ : GaussianChar q} {f : G → ℂ} {R : ℝ} {i : ℕ} {k : G}
    (h : 0 < ‖primeA χ f R i k‖) : (short R i).Nonempty := by
  by_contra! hh
  simp [primeA,poly2,hh] at h

lemma toll_pos (R P : ℝ) : 0 < toll R P := exp_pos _

lemma noisy_of_loud {q : G} {χ : GaussianChar q} {f : G → ℂ} {R : ℝ} {k : G}
    (hr : exp 1000000 ≤ R) (h : loud χ f R k) : noisy χ f R k := by
  have hR := (exp_pos _).trans_le hr
  obtain ⟨i,hi,h⟩ := h
  have hP : 0 < start R i := exp_pos _
  have he := start_huge hr (short_ne ((by positivity : 0 < start R i/R^30).trans h))
  refine ⟨i,hi,lt_of_le_of_lt (div_le_div_of_nonneg_left hP.le (by positivity) ?_) h⟩
  rw [toll,← log_le_iff_le_exp (by positivity),log_pow]
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rate_bound hr).1
    ((by positivity : 0 ≤ 1000000000000 * log R^2).trans he))
  nlinarith only [lgR hr,he]

lemma one_witness {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {R Q y : ℝ} (hr : exp 1000000 ≤ R) (hl : R^4 ≤ log Q) (hu : log Q ≤ R^10000000)
    (hQ : 0 < Q) (hy : 1 ≤ y) {W : Finset G} (hW : ∀ w ∈ W, shell y w)
    {b : G → ℂ} (hb : ∀ w ∈ W, ‖b w‖ ≤ 2)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ y*Q) {t : Finset G} (ht : t ⊆ rect n)
    {i : ℕ} (ht' : ∀ k ∈ t, spike χ f R i k) :
    ∑ k ∈ t, ‖poly2 W b k‖^2 ≤ (y*toll (R^100) Q)^2/R^5000 := by
  have hR := (exp_pos _).trans_le hr
  have h2 : 2 ≤ R := by linarith [large hr]
  have hy' : 0 < y := by linarith
  let P := start R i
  have hP : 0 < P := exp_pos _
  have hP1 : 1 ≤ P := one_le_exp_iff.mpr (by positivity)
  have hT := toll_pos R P
  have hA : 0 < P / toll R P := by positivity
  rcases t.eq_empty_or_nonempty with he|⟨k,hk⟩
  · rw [he,sum_empty]; positivity
  have hs := short_ne (hA.trans (ht' k hk))
  obtain ⟨m,hm,hcost⟩ := amp_indices hr (start_huge hr hs) (start_log hr hs).2 hl hu hP hQ
  have hprime : primeSet (short R i) := by
    have hsub := filter_subset (fun p => bucket R p = i) (band R)
    exact ⟨fun _ hp => (band_primes R).1 _ (hsub hp),
      fun p hp z hz => (band_primes R).2 p (hsub hp) z (hsub hz)⟩
  have ha (p : G) (_ : p ∈ short R i) : ‖gCharEval χ p * f p‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_gCharEval_le_one hq χ p)).trans (hf.2.1 p)
  have hE := amp_bound m hy hP1 (fun _ hp => short_size h2 hp) hW ha hb hprime
    (short_mass h2 i) hn (hn'.trans (mul_le_mul_of_nonneg_left hm hy'.le)) ht
  apply le_of_mul_le_mul_left _ (show 0 < ((P/toll R P)^m)^2 by positivity)
  rw [mul_sum]
  refine le_trans ?_ (hE.trans ?_)
  · refine sum_le_sum fun l hl' => ?_
    rw [norm_mul,norm_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ hA.le (ht' l hl').le m) _) (sq_nonneg _)
  · change (y*P^m)^2 * fee m ≤ _
    rw [div_pow,div_pow]
    have hcost' : R^5000 * fee m * (toll R P ^ m)^2 ≤ (toll (R^100) Q)^2 := hcost
    field_simp
    convert hcost' using 1; ring

lemma blocks_simple {R : ℝ} (hr : exp 1000000 ≤ R) : ((blocks R).card:ℝ) ≤ R^18 := by
  have hh := large hr
  refine (blocks_card (by linarith : 2 ≤ R)).trans ?_
  rw [pow_succ' R 17]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)

theorem amplified {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {R Q y : ℝ} (hr : exp 1000000 ≤ R) (hl : R^4 ≤ log Q) (hu : log Q ≤ R^10000000)
    (hQ : 0 < Q) (hy : 1 ≤ y) {W : Finset G} (hW : ∀ w ∈ W, shell y w)
    {b : G → ℂ} (hb : ∀ w ∈ W, ‖b w‖ ≤ 2)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ y*Q) {t : Finset G} (ht : t ⊆ rect n)
    (ht' : ∀ k ∈ t, noisy χ f R k) :
    ∑ k ∈ t, ‖poly2 W b k‖^2 ≤ (y*toll (R^100) Q)^2/R^4900 := by
  let F (k : G) := ‖poly2 W b k‖^2
  have hs (k : G) (hk : k ∈ t) :
      F k ≤ ∑ i ∈ blocks R, if spike χ f R i k then F k else 0 := by
    obtain ⟨i,hi,h⟩ := ht' k hk
    rw [← sum_filter]
    exact single_le_sum (f:=fun _ => F k) (fun _ _ => sq_nonneg _) (mem_filter.mpr ⟨hi,h⟩)
  refine (sum_le_sum hs).trans ?_
  rw [sum_comm]
  have hstep (i : ℕ) (_ : i ∈ blocks R) :
      ∑ k ∈ t, (if spike χ f R i k then F k else 0) ≤ (y*toll (R^100) Q)^2/R^5000 := by
    rw [← sum_filter]
    exact one_witness hq χ hf hr hl hu hQ hy hW hb hn hn'
      ((filter_subset _ t).trans ht) (i:=i) fun _ h => (mem_filter.mp h).2
  refine (sum_le_sum hstep).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hR := (exp_pos _).trans_le hr
  have h1 : 1 ≤ R := by linarith [large hr]
  have hc := (blocks_simple hr).trans (pow_le_pow_right₀ h1 (by norm_num : 18 ≤ 100))
  refine (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ (y*toll (R^100) Q)^2/R^5000)).trans_eq ?_
  rw [show R^5000 = R^100*R^4900 from pow_add R 100 4900]
  field_simp

end B2.Polar
end
