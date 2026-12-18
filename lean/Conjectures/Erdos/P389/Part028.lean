import Conjectures.Erdos.P389.Part027


                     
section
open Finset Matrix

variable {m j a H : ℕ}

                                                                      
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_vandermonde (hj : 0 < j) (b : Fin (j+1) → ℕ) {u v : ZMod m}
    (h : ∀ i, u * (b i:ZMod m)^j = v) :
    u * ((vandermonde (fun i => (b i:ℤ))).det:ZMod m) = 0 := by
  let W := vandermonde (fun i => (b i:ZMod m))
  let t : Fin (j+1) := Fin.last j
  have ht : (0 : Fin (j+1)) ≠ t := by
    intro he
    have := congrArg Fin.val he
    simp [t] at this
    omega
  have he : u • (fun i => W i t) = v • (fun i => W i 0) := by
    funext i
    simpa only [W,t,vandermonde_apply,Pi.smul_apply,Fin.val_last,Fin.val_zero,
      pow_zero,smul_eq_mul,mul_one] using h i
  have hd : ((vandermonde (fun i => (b i:ℤ))).det:ZMod m) = W.det := by
    simp only [W,det_vandermonde,Int.cast_prod,Int.cast_sub,Int.cast_natCast]
  rw [hd,← updateCol_eq_self W t,← det_updateCol_smul,he,det_updateCol_smul,
    det_updateCol_eq_zero ht,mul_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_vandermonde_upper (b : Fin j → ℕ) (hH : 0 < H)
    (hd : ∀ i k, b i < b k + H) :
    |(vandermonde (fun i => (b i:ℤ))).det| ≤ (H:ℤ)^(j^2) := by
  rw [det_vandermonde,Finset.abs_prod,sq,pow_mul]
  have he : ∀ i k, |(b k:ℤ)-b i| ≤ (H:ℤ) := by
    intro i k
    have := hd i k
    have := hd k i
    rw [abs_le]
    omega
  refine le_trans (Finset.prod_le_prod₀ (s := univ) (g := fun _ => (H:ℤ)^j)
    (fun _ _ => abs_nonneg _) ?_) ?_
  · intro i _
    rw [Finset.abs_prod]
    refine le_trans (Finset.prod_le_prod₀ (s := Ioi i) (g := fun _ => (H:ℤ))
      (fun _ _ => abs_nonneg _) (fun k _ => he i k)) ?_
    rw [prod_const]
    apply pow_le_pow_right₀ (by omega)
    simpa using card_le_univ (Ioi i)
  · rw [prod_const,card_univ,Fintype.card_fin]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_mod_count (S : Finset ℕ) (hj : 0 < j) (ha : 0 < a) (hH : 0 < H)
    (hsize : a * H^((j+1)^2) < m) {v : ZMod m}
    (h : ∀ b ∈ S, (a:ZMod m) * (b:ZMod m)^j = v)
    (hd : ∀ b ∈ S, ∀ c ∈ S, b < c + H) : S.card ≤ j := by
  by_contra! hcard
  have hc : Fintype.card (Fin (j+1)) ≤ Fintype.card S := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact hcard
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let b (i : Fin (j+1)) := (f i).val
  let B := vandermonde (fun i => (b i:ℤ))
  have hi : B.det ≠ 0 := by
    apply det_vandermonde_ne_zero_iff.mpr
    intro i k he
    have he' : b i = b k := Int.ofNat_injective he
    exact f.injective (Subtype.ext he')
  have hx : (m:ℤ) ∣ a * B.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,Int.cast_natCast]
    exact e396_lift_vandermonde hj b (fun i => h _ (f i).property)
  have he := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero
    (by positivity : (a:ℤ) ≠ 0) hi)) (Int.natAbs_dvd_natAbs.mpr hx)
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast] at he
  have hu : B.det.natAbs ≤ H^((j+1)^2) := by
    have hu := e396_lift_vandermonde_upper b hH (fun i k => hd _ (f i).property _ (f k).property)
    rw [← Int.natCast_natAbs] at hu
    exact_mod_cast hu
  exact hsize.not_ge (he.trans (Nat.mul_le_mul_left _ hu))


                      
end

                  
section
open Finset

variable {m j a H W : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_mod_interval (S : Finset ℕ) (hj : 0 < j) (ha : 0 < a) (hH : 0 < H)
    (hsize : a * H^((j+1)^2) < m) {v : ZMod m}
    (h : ∀ b ∈ S, (a:ZMod m) * (b:ZMod m)^j = v)
    (hd : ∀ b ∈ S, ∀ c ∈ S, b ≤ c + W) :
    S.card ≤ (W / H + 1) * j := by
  rcases S.eq_empty_or_nonempty with h0|hne
  · simp [h0]
  let b₀ := S.min' hne
  let k (b : ℕ) := (b - b₀) / H
  have hm (b : ℕ) (hb : b ∈ S) : b₀ ≤ b := S.min'_le b hb
  rw [← card_range (W/H+1)]
  refine e396_scarce_fibers S _ k j ?_ ?_
  · intro b hb
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_iff_le_add'.mpr
      (hd b hb b₀ (S.min'_mem hne))))
  · intro T ht _ he
    refine e396_lift_mod_count T hj ha hH hsize (fun b hb => h b (ht hb)) ?_
    intro b hb c hc
    have hu : b - b₀ < (k b + 1) * H := Nat.lt_mul_div_succ _ hH |>.trans_eq (mul_comm _ _)
    have hl : k c * H ≤ c - b₀ := Nat.div_mul_le_self _ _
    rw [he b hb c hc,add_mul,one_mul] at hu
    have := hm b (ht hb)
    have := hm c (ht hc)
    omega


variable {A J : Type} {t : ℕ} {π : A → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396LiftTop (π : A → ℕ) (w : E396LiftList A J) :=
  e396LiftPrimeProd π (w.map (fun b => b.2.1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396LiftBottom (π : A → ℕ) (w : E396LiftList A J) :=
  e396LiftPrimeProd π (w.map Prod.fst)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftRational_eq (π : A → ℕ) (w : E396LiftList A J) :
    e396LiftRational π w = (e396LiftTop π w:ℚ) / e396LiftBottom π w := rfl

variable [Fintype J]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_mod_fiber (S : Finset (E396LiftWord A J t))
    (hp : ∀ a, (π a).Prime) (hi : Function.Injective π)
    (hf : ∀ w ∈ S, (e396LiftLetters (List.ofFn w)).Nodup)
    (hb : ∀ w ∈ S, ∀ v ∈ S, e396LiftBottom π (List.ofFn w) = e396LiftBottom π (List.ofFn v))
    (hj : 0 < j) (ha : 0 < a) (hH : 0 < H) (hsize : a * H^((j+1)^2) < m) {v : ZMod m}
    (h : ∀ w ∈ S, (a:ZMod m) * (e396LiftTop π (List.ofFn w):ZMod m)^j = v)
    (hd : ∀ w ∈ S, ∀ z ∈ S, e396LiftTop π (List.ofFn w) ≤ e396LiftTop π (List.ofFn z) + W) :
    S.card ≤ ((W / H + 1) * j) * (t.factorial^2 * Fintype.card J ^ t) := by
  let f (w : E396LiftWord A J t) := e396LiftTop π (List.ofFn w)
  have hc : (S.image f).card ≤ (W / H + 1) * j := by
    refine e396_lift_mod_interval _ hj ha hH hsize (v := v) ?_ ?_
    · intro b h'
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h'
      exact h _ hw
    · intro b h' c h''
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h''
      exact hd _ hw _ hz
  refine le_trans (e396_scarce_fibers S _ f _ (fun w hw => mem_image_of_mem f hw) ?_)
    (Nat.mul_le_mul_right _ hc)
  intro U hu hn he
  obtain ⟨w,hw⟩ := hn
  refine e396LiftRatio_bound U w ?_
  intro z hz
  by_contra hne
  apply e396LiftRational_ne hp hi (hf z (hu hz)) (hf w (hu hw)) hne
  have hh : e396LiftTop π (List.ofFn z) = e396LiftTop π (List.ofFn w) := he z hz w hw
  rw [e396LiftRational_eq,e396LiftRational_eq,hh,hb z (hu hz) w (hu hw)]


variable {E : Type} {L Z : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_mod_total (S : Finset (E396LiftWord A J t)) (T : Finset E)
    (tag : E396LiftList A J → E)
    (hp : ∀ a, (π a).Prime) (hi : Function.Injective π)
    (hf : ∀ w ∈ S, (e396LiftLetters (List.ofFn w)).Nodup)
    (ht : ∀ w ∈ S, tag (List.ofFn w) ∈ T)
    (hb : ∀ w ∈ S, e396LiftBottom π (List.ofFn w) ≤ L)
    (hj : 0 < j) (hH : 0 < H) (hsize : Z * H^((j+1)^2) < m)
    (h : ∀ w ∈ S, ∃ a : ℕ, 0 < a ∧ a ≤ Z ∧ ∃ v : ZMod m,
      ∀ z ∈ S, tag (List.ofFn z) = tag (List.ofFn w) →
        e396LiftBottom π (List.ofFn z) = e396LiftBottom π (List.ofFn w) →
        (a:ZMod m) * (e396LiftTop π (List.ofFn z):ZMod m)^j = v)
    (hd : ∀ w ∈ S, ∀ z ∈ S, tag (List.ofFn w) = tag (List.ofFn z) →
      e396LiftBottom π (List.ofFn w) = e396LiftBottom π (List.ofFn z) →
      e396LiftTop π (List.ofFn w) ≤ e396LiftTop π (List.ofFn z) + W) :
    S.card ≤ T.card * L * (((W / H + 1) * j) * (t.factorial^2 * Fintype.card J ^ t)) := by
  classical
  let f (w : E396LiftWord A J t) := (tag (List.ofFn w),e396LiftBottom π (List.ofFn w))
  have hc : (T ×ˢ Icc 1 L).card = T.card * L := by simp
  rw [← hc]
  refine e396_scarce_fibers S _ f _ ?_ ?_
  · intro w hw
    exact mem_product.mpr ⟨ht _ hw,mem_Icc.mpr ⟨e396LiftPrimeProd_pos hp _,hb _ hw⟩⟩
  intro U hu hn he
  obtain ⟨w,hw⟩ := hn
  obtain ⟨a,ha,ha',v,hv⟩ := h w (hu hw)
  refine e396_lift_mod_fiber U hp hi (fun z hz => hf _ (hu hz))
    (fun z hz u hu' => congrArg Prod.snd (he z hz u hu')) hj ha hH
    ((Nat.mul_le_mul_right _ ha').trans_lt hsize) (v := v) ?_ ?_
  · intro z hz
    exact hv z (hu hz) (congrArg Prod.fst (he z hz w hw)) (congrArg Prod.snd (he z hz w hw))
  · intro z hz u hu'
    exact hd z (hu hz) u (hu hu') (congrArg Prod.fst (he z hz u hu'))
      (congrArg Prod.snd (he z hz u hu'))


                      
end

                  
section
open Finset

variable {ι : Type} {A B C j a : ℕ} {x y : ℚ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_den_mul {u z : ℤ} (h : (u:ℚ) * x = z) : (x.den:ℤ) ∣ u := by
  by_cases hu : u = 0
  · rw [hu]
    exact dvd_zero _
  have hx : x = Rat.divInt z u := by
    rw [Rat.divInt_eq_div,eq_div_iff (by exact_mod_cast hu),mul_comm]
    exact h
  rw [hx]
  exact Rat.den_dvd _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_congruent (A B j a : ℕ) (x y : ℚ) : Prop :=
  ∃ (s : ℕ) (z : ℤ), (z:ℚ) = (a:ℚ) * A^s * (((B:ℚ)/A)^j * y - x)

                                                                    
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_congruent.dvd (hB : e396_lift_congruent A B j a x y)
    (hC : e396_lift_congruent A C j a x y) (hA : x.den.Coprime A) :
    (x.den:ℤ) ∣ (a:ℤ) * ((B:ℤ)^j - (C:ℤ)^j) := by
  obtain ⟨s,z,hz⟩ := hB
  obtain ⟨t,w,hw⟩ := hC
  let d : ℤ := (a:ℤ) * ((B:ℤ)^j - (C:ℤ)^j)
  have he : (((A:ℤ)^(s+t) * d:ℤ):ℚ) * x =
      ((z * (A:ℤ)^t * C^j - w * (A:ℤ)^s * B^j : ℤ):ℚ) := by
    unfold d
    push_cast
    rw [hz,hw,div_pow,div_pow,pow_add]
    ring
  have hd := Int.natAbs_dvd_natAbs.mpr (e396_lift_den_mul he)
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hd
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  exact (hA.pow_right _).dvd_of_dvd_mul_left hd

variable [Fintype ι] {θ ψ : ι → ℚ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396LiftDen (θ : ι → ℚ) : ℕ := univ.lcm (fun i => (θ i).den)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftDen_pos (θ : ι → ℚ) : 0 < e396LiftDen θ :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun i _ => (θ i).den_pos.ne'))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftDen_dvd (θ : ι → ℚ) (i : ι) : (θ i).den ∣ e396LiftDen θ :=
  dvd_lcm (mem_univ i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftDen_mod (hB : ∀ i, e396_lift_congruent A B j a (θ i) (ψ i))
    (hC : ∀ i, e396_lift_congruent A C j a (θ i) (ψ i))
    (hA : (e396LiftDen θ).Coprime A) :
    (a:ZMod (e396LiftDen θ)) * (B:ZMod (e396LiftDen θ))^j =
      (a:ZMod (e396LiftDen θ)) * (C:ZMod (e396LiftDen θ))^j := by
  let d := (a:ℤ) * ((B:ℤ)^j - (C:ℤ)^j)
  have he : e396LiftDen θ ∣ d.natAbs := by
    refine lcm_dvd (fun i _ => ?_)
    have hd := (hB i).dvd (hC i) (Nat.Coprime.of_dvd_left (e396LiftDen_dvd θ i) hA)
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  have hd : (e396LiftDen θ:ℤ) ∣ d :=
    Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact he)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  rw [← sub_eq_zero,← mul_sub]
  simpa only [d,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_pow] using hd


                      
end

                     
section
open Finset

variable {V A J : Type} [Fintype A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396LiftDivisors (π : A → ℕ) (q : ℕ) : Finset A :=
  univ.filter fun a => π a ∣ q

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftDivisors_mem {π : A → ℕ} {a : A} {q : ℕ} :
    a ∈ e396LiftDivisors π q ↔ π a ∣ q := by
  simp [e396LiftDivisors]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftDivisors_log_base {π : A → ℕ} {q b : ℕ}
    (hπ : ∀ a, (π a).Prime) (hi : Function.Injective π) (hq : 0 < q)
    (hb : 1 < b) (hlo : ∀ a, b ≤ π a) :
    (e396LiftDivisors π q).card ≤ Nat.log b q := by
  let D := (e396LiftDivisors π q).image π
  have hd : D ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hπ a,e396LiftDivisors_mem.mp ha,hq.ne'⟩
  have hdiv : (∏ p ∈ D, p) ∣ q :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) hd).trans (Nat.prod_primeFactors_dvd q)
  have he : D.card = (e396LiftDivisors π q).card := card_image_of_injective _ hi
  rw [← he]
  apply Nat.le_log_of_pow_le hb
  rw [← prod_const]
  refine le_trans (prod_le_prod ?_) (Nat.le_of_dvd hq hdiv)
  intro p hp
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  exact hlo a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftDivisors_log {π : A → ℕ} {q : ℕ}
    (hπ : ∀ a, (π a).Prime) (hi : Function.Injective π) (hq : 0 < q) :
    (e396LiftDivisors π q).card ≤ Nat.log 2 q :=
  e396LiftDivisors_log_base hπ hi hq (by decide) fun a => (hπ a).two_le

variable [Fintype J] (G : E396LiftGraph V (E396LiftLabel A J))
  (P : V → E396LiftLabel A J → Prop) (π : A → ℕ) (q : V → ℕ)

                                                                     
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.periodEdges (U : Finset V) :
    Finset (V × E396LiftLabel A J) :=
  G.kept (fun x a => P x a ∧ ¬π a.1 ∣ q x ∧ ¬π a.2.1 ∣ q (G.step x a)) U

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.mem_periodEdges {U : Finset V} {x : V} {a : E396LiftLabel A J} :
    (x,a) ∈ G.periodEdges P π q U ↔ x ∈ U ∧ G.ok x a ∧ G.step x a ∈ U ∧
      P x a ∧ ¬π a.1 ∣ q x ∧ ¬π a.2.1 ∣ q (G.step x a) :=
  G.mem_kept _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.periodEdges_eq_guarded (U : Finset V)
    (hr : ∀ a, (G.rev a).1 = a.2.1) :
    G.periodEdges P π q U =
      G.kept (G.guarded P (fun x => e396LiftDivisors π (q x) ×ˢ univ)) U := by
  ext ⟨x,a⟩
  simp only [G.mem_periodEdges,G.mem_kept,guarded,mem_product,hr,e396LiftDivisors_mem,
    mem_univ,and_true]

variable {G P π q} [Nonempty A] [Nonempty J] [Fintype V] {U : Finset V}
  {T : ℕ} {c z κ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.budget.period_edges_loss (hb : G.budget T c U z)
    (hc : 0 ≤ c) (hT : 0 < T) (P : V → E396LiftLabel A J → Prop) (hκ : 0 ≤ κ)
    (hP : ∀ x ∈ U, ((G.blocked P U x).card:ℝ) ≤ κ * Fintype.card (E396LiftLabel A J))
    (hr : ∀ a, (G.rev a).1 = a.2.1)
    (hπ : ∀ a, (π a).Prime) (hi : Function.Injective π) {Q : ℕ}
    (hq : ∀ x ∈ U, 0 < q x ∧ q x ≤ Q) :
    (Fintype.card V:ℝ) * Fintype.card (E396LiftLabel A J) - (G.periodEdges P π q U).card ≤
      (2*(T:ℝ)*G.missing + (2*(T:ℝ)+1)*(c*(Fintype.card V:ℝ)+z) +
        (κ + 2*((Nat.log 2 Q:ℝ) / Fintype.card A)) * Fintype.card V) *
          Fintype.card (E396LiftLabel A J) := by
  rw [G.periodEdges_eq_guarded P π q U hr]
  apply hb.guarded_loss hc hT P hκ hP _ (by positivity)
  intro x hx
  have h := (e396LiftDivisors_log hπ hi (hq x hx).1).trans (Nat.log_mono_right (hq x hx).2)
  rw [card_product,card_univ,Nat.cast_mul]
  change _ ≤ _ * (Fintype.card (A × A × J):ℝ)
  conv_rhs => rw [Fintype.card_prod,Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
end

                  
section
open Finset

variable {ι A J V K : Type} {t M j Z W H : ℕ} {π : A → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftPrimeProd_le (hπ : ∀ a, π a ≤ M) (l : List A) :
    e396LiftPrimeProd π l ≤ M^l.length := by
  induction l with
  | nil => simp [e396LiftPrimeProd]
  | cons a u ih =>
    rw [List.length_cons,pow_succ']
    exact Nat.mul_le_mul (hπ a) ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftPrimeProd_coprime (hp : ∀ a, (π a).Prime) (l : List A) (m : ℕ)
    (h : ∀ a ∈ l, ¬π a ∣ m) : m.Coprime (e396LiftPrimeProd π l) := by
  induction l with
  | nil => simp [e396LiftPrimeProd]
  | cons a u ih =>
    exact ((hp a).coprime_iff_not_dvd.mpr (h a List.mem_cons_self)).symm.mul_right
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

variable [Fintype A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftFresh.coprime (hp : ∀ a, (π a).Prime) {w : E396LiftList A J} {m : ℕ}
    (h : e396LiftFresh (e396LiftDivisors π m) w) :
    m.Coprime (e396LiftBottom π w) := by
  apply e396LiftPrimeProd_coprime hp
  intro a ha hd
  exact h.2 a ((e396LiftLetters_perm _).mem_iff.mpr (List.mem_append_left _ ha))
    (e396LiftDivisors_mem.mpr hd)

variable [Fintype ι] [Fintype J] {G : E396LiftGraph V (E396LiftLabel A J)}
  {P : V → E396LiftLabel A J → Prop} {U : Finset V}

                                                                        
                                                                    
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftGraph.DenSlice (G : E396LiftGraph V (E396LiftLabel A J))
    (P : V → E396LiftLabel A J → Prop) (U : Finset V) (x : V)
    (π : A → ℕ) (θ : ι → ℚ) (K : Type) (t j Z W : ℕ) where
  tag : E396LiftList A J → K
  targets : Finset K
  scale : K → ℕ
  image : K → ι → ℚ
  hits : ∀ w, List.length w = t → G.walk U x w → G.permits P x w → tag w ∈ targets
  bound : ∀ k ∈ targets, 0 < scale k ∧ scale k ≤ Z
  relation : ∀ w, List.length w = t → G.walk U x w → G.permits P x w → ∀ i,
    e396_lift_congruent (e396LiftBottom π w) (e396LiftTop π w) j (scale (tag w))
      (θ i) (image (tag w) i)
  width : ∀ w z, List.length w = t → List.length z = t →
    G.walk U x w → G.walk U x z → G.permits P x w → G.permits P x z →
    tag w = tag z → e396LiftBottom π w = e396LiftBottom π z →
    e396LiftTop π w ≤ e396LiftTop π z + W

variable {x : V} {θ : ι → ℚ} (B : G.DenSlice P U x π θ K t j Z W)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.DenSlice.card
    (hp : ∀ a, (π a).Prime) (hi : Function.Injective π) (hu : ∀ a, π a ≤ M)
    (hj : 0 < j) (hH : 0 < H) (hsize : Z * H^((j+1)^2) < e396LiftDen θ) :
    (G.freshPaths P U x (e396LiftDivisors π (e396LiftDen θ)) t).card ≤
      B.targets.card * M^t * (((W/H+1)*j) * (t.factorial^2 * Fintype.card J^t)) := by
  let S := G.freshPaths P U x (e396LiftDivisors π (e396LiftDen θ)) t
  have hw (w) (h : w ∈ S) := (G.mem_freshPaths _).mp h
  have ht (w) (h : w ∈ S) := B.hits _ List.length_ofFn (hw w h).1 (hw w h).2.1
  refine e396_lift_mod_total S B.targets B.tag hp hi
    (fun w h => (hw w h).2.2.1) ht ?_ hj hH hsize ?_ ?_
  · intro w _
    unfold e396LiftBottom
    exact (e396LiftPrimeProd_le hu _).trans (by rw [List.length_map,List.length_ofFn])
  · intro w h
    obtain ⟨hl,hh⟩ := B.bound _ (ht w h)
    let a := B.scale (B.tag (List.ofFn w))
    let m := e396LiftDen θ
    refine ⟨_,hl,hh,(a:ZMod m) * (e396LiftTop π (List.ofFn w):ZMod m)^j,?_⟩
    intro z hz htag hbot
    have hc := B.relation _ List.length_ofFn (hw z hz).1 (hw z hz).2.1
    rw [htag,hbot] at hc
    exact e396LiftDen_mod hc (B.relation _ List.length_ofFn (hw w h).1 (hw w h).2.1)
      ((hw w h).2.2.coprime hp)
  · intro w h z hz
    exact B.width _ _ List.length_ofFn List.length_ofFn (hw w h).1 (hw z hz).1
      (hw w h).2.1 (hw z hz).2.1


variable {σ κ c : ℝ} {T : ℕ} [Nonempty A] [Nonempty J]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.DenSlice.den_le (hp : ∀ a, (π a).Prime)
    (hi : Function.Injective π) (hu : ∀ a, π a ≤ M)
    (hj : 0 < j) (hH : 0 < H)
    (hcore : G.core T c U) (hκ : 0 ≤ κ)
    (hP : ∀ y ∈ U, ((G.blocked P U y).card:ℝ) ≤ κ * Fintype.card (E396LiftLabel A J))
    (ht : T ∣ t) (hx : x ∈ U)
    (hO : 2*(T:ℝ)*((Nat.log 2 (e396LiftDen θ):ℝ) + 2*(t:ℝ)) ≤
      (c - (T:ℝ)*κ - e396_lift_eta σ T)*(Fintype.card A:ℝ))
    (hcost : (B.targets.card:ℝ) * (M:ℝ)^t * ((((W/H:ℕ):ℝ)+1)*j *
        ((t.factorial:ℝ)^2 * (Fintype.card J:ℝ)^t)) <
      e396_lift_eta σ t * (Fintype.card (E396LiftLabel A J):ℝ)^t) :
    e396LiftDen θ ≤ Z * H^((j+1)^2) := by
  by_contra! hsize
  have hh := B.card hp hi hu hj hH hsize
  have hmass := hcore.fresh_divisible P hκ hP σ ht (e396LiftDivisors π (e396LiftDen θ))
    (le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (Nat.cast_le.mpr (e396LiftDivisors_log hp hi (e396LiftDen_pos θ))) le_rfl)
      (by positivity)) hO) x hx
  exact hcost.not_ge (hmass.trans (by exact_mod_cast hh))


                      
end

                 
section
open Finset

variable {N X S U H W M P Z D j J : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_resolution (S Z D : ℕ) := S^2 * (Z^D)^30

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_mod_width (hS : 0 < S) (hN : N ≤ X*S)
    (hW : W*X ≤ U*S) (hU : X^2 ≤ U) (hH : H ≤ X) :
    H*N*(W/H+1) ≤ 2*S^2*U := by
  calc
    _ = N * (H * (W / H) + H) := by ring
    _ ≤ (X*S) * (W + H) := Nat.mul_le_mul hN (Nat.add_le_add_right (Nat.mul_div_le W H) _)
    _ = S * (W*X + H*X) := by ring
    _ ≤ S * (U*S + U*S) := by
      have hh := Nat.mul_le_mul_right X hH
      rw [← sq] at hh
      exact Nat.mul_le_mul_left _ (Nat.add_le_add hW
        (hh.trans (hU.trans (Nat.le_mul_of_pos_right _ hS))))
    _ = _ := by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_mod_key (hZ : 2 ≤ Z) (hM : 0 < M) (hP : P ≤ M*Z^10)
    (hD : 0 < D) (hd : D ≤ Z^2) (hj : j ≤ Z) :
    2 * ((2*P)^D)^2 * j * D.factorial^2 * (Z^D) < (Z^D)^30 * (M^D)^2 := by
  have hz : 2 ≤ Z^D := hZ.trans (Nat.le_self_pow hD.ne' _)
  have hj' : j ≤ Z^D := hj.trans (Nat.le_self_pow hD.ne' _)
  have hp : (2*P)^D ≤ M^D * (Z^D)^11 := by
    refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul hZ hP) D) ?_
    rw [mul_pow,mul_pow,← pow_mul Z 10, mul_comm 10, pow_mul]
    exact le_of_eq (by ring)
  have hf : D.factorial ≤ (Z^D)^2 := by
    refine (Nat.factorial_le_pow D).trans ((Nat.pow_le_pow_left hd D).trans ?_)
    rw [←pow_mul,mul_comm 2,pow_mul]
  calc
    _ ≤ Z^D * (M^D * (Z^D)^11)^2 * (Z^D) * ((Z^D)^2)^2 * (Z^D) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hz (Nat.pow_le_pow_left hp _)) hj') (Nat.pow_le_pow_left hf _))
    _ = (Z^D)^29 * (M^D)^2 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right hz (by decide : 29 < 30)) (by positivity)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_mod_cost_nat (hZ : 2 ≤ Z) (hM : 0 < M) (hP : P ≤ M*Z^10)
    (hD : 0 < D) (hd : D ≤ Z^2) (hj : j ≤ Z)
    (hS : 0 < S) (hN : N ≤ X*S) (hW : W*X ≤ (2*P)^D * S)
    (hU : X^2 ≤ (2*P)^D) (he : H = e396_lift_resolution S Z D) (hH : H ≤ X) :
    N * (2*P)^D * (((W/H+1)*j) * D.factorial^2) * (Z^D) < (M^D)^2 := by
  have ha := e396_lift_mod_width hS hN hW hU hH
  have hb := e396_lift_mod_key hZ hM hP hD hd hj
  refine lt_of_mul_lt_mul_left ?_ (Nat.zero_le H)
  calc
    _ = H*N*(W/H+1) * (2*P)^D * j * D.factorial^2 * (Z^D) := by ring
    _ ≤ 2*S^2*(2*P)^D * (2*P)^D * j * D.factorial^2 * (Z^D) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)))
    _ = S^2 * (2 * ((2*P)^D)^2 * j * D.factorial^2 * (Z^D)) := by ring
    _ < S^2 * ((Z^D)^30 * (M^D)^2) := Nat.mul_lt_mul_of_pos_left hb (by positivity)
    _ = _ := by rw [he,e396_lift_resolution,mul_assoc]

variable {σ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_mod_cost (hZ : 2 ≤ Z) (hM : 0 < M) (hP : P ≤ M*Z^10)
    (hD : 0 < D) (hd : D ≤ Z^2) (hj : j ≤ Z)
    (hS : 0 < S) (hN : N ≤ X*S) (hW : W*X ≤ (2*P)^D * S)
    (hU : X^2 ≤ (2*P)^D) (he : H = e396_lift_resolution S Z D) (hH : H ≤ X)
    (hs : Real.exp σ ≤ Z) (hJ : 0 < J) :
    (N:ℝ) * ((2*P:ℕ):ℝ)^D * ((((W/H:ℕ):ℝ)+1)*j * ((D.factorial:ℝ)^2 * (J:ℝ)^D)) <
      e396_lift_eta σ D * ((M * (M * J):ℕ):ℝ)^D := by
  have ha := e396_lift_mod_cost_nat hZ hM hP hD hd hj hS hN hW hU he hH
  rw [e396_lift_eta,neg_mul,Real.exp_neg,mul_comm σ _,Real.exp_nat_mul,
    lt_inv_mul_iff₀ (by positivity)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le hs D) (by positivity)) ?_
  have hb : ((N * (2*P)^D * (((W/H+1)*j) * D.factorial^2) * (Z^D) * J^D:ℕ):ℝ) <
      (((M^D)^2 * J^D:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_lt_mul_of_pos_right ha (pow_pos hJ D)
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_pow,Nat.cast_pow,sq,
    mul_comm,mul_left_comm,mul_assoc] using hb


                                                                       
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_mod_budget {k : ℕ} (hS : 0 < S) (hz : 2 ≤ Z) (hk : 0 < k)
    (hs : S^(2*k*(1+2*(j+1)^2)) ≤ X) (hq : (Z^D)^(60*k*(j+1)^2) ≤ X) :
    let H := e396_lift_resolution S Z D
    0 < H ∧ H ≤ X ∧ (S*H^((j+1)^2))^k ≤ X := by
  intro H
  have hh : 0 < H := by unfold H e396_lift_resolution; positivity
  have hu : (S*H^((j+1)^2))^k ≤ X := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
    rw [sq X]
    refine le_trans ?_ (Nat.mul_le_mul hs hq)
    unfold H e396_lift_resolution
    simp only [mul_pow,← pow_mul,← mul_assoc,← pow_add]
    exact le_of_eq (by congr 2 <;> ring)
  refine ⟨hh,?_,hu⟩
  have hh' : H ≤ S*H^((j+1)^2) := (Nat.le_self_pow (by positivity : (j+1)^2 ≠ 0) H).trans
    (Nat.le_mul_of_pos_left _ hS)
  exact hh'.trans ((Nat.le_self_pow hk.ne' _).trans hu)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_mod_fresh {q T : ℕ} {κ c : ℝ} (hc : 0 < c)
    (hM : Z^4 ≤ M) (hd : D ≤ Z^2) (hq : Nat.log 2 q ≤ Z^2)
    (hcost : 12*T ≤ c*(Z:ℝ)^2) (hκ : (T:ℝ)*κ ≤ c/4) (hη : e396_lift_eta σ T ≤ c/4) :
    2*(T:ℝ)*((Nat.log 2 q:ℝ) + 2*(D:ℝ)) ≤
      (c - (T:ℝ)*κ - e396_lift_eta σ T)*(M:ℝ) := by
  have hd' : (D:ℝ) ≤ (Z:ℝ)^2 := by exact_mod_cast hd
  have hq' : (Nat.log 2 q:ℝ) ≤ (Z:ℝ)^2 := by exact_mod_cast hq
  calc
    _ ≤ 2*(T:ℝ)*((Z:ℝ)^2+2*(Z:ℝ)^2) := by gcongr
    _ = 12*T*((Z:ℝ)^2/2) := by ring
    _ ≤ c*(Z:ℝ)^2*((Z:ℝ)^2/2) := mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = c/2*(Z:ℝ)^4 := by ring
    _ ≤ _ := mul_le_mul (by linarith) (by exact_mod_cast hM) (by positivity) (by linarith)


                      
end

                   
section
open Finset Filter Topology

variable {ι A J V K : Type} [Fintype ι] [Fintype A] [Fintype J] [Nonempty A] [Nonempty J]
  {π : A → ℕ} {G : E396LiftGraph V (E396LiftLabel A J)}
  {P : V → E396LiftLabel A J → Prop} {U : Finset V} {x : V} {θ : ι → ℚ}
  {D j k T X W S Z R : ℕ} {σ κ c : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.DenSlice.den_power
    (B : G.DenSlice P U x π θ K D j S W)
    (hp : ∀ a, (π a).Prime) (hi : Function.Injective π) (hu : ∀ a, π a ≤ 2*R)
    (hj : 0 < j) (hk : 0 < k)
    (hcore : G.core T c U) (hκ : 0 ≤ κ)
    (hP : ∀ y ∈ U, ((G.blocked P U y).card:ℝ) ≤ κ * Fintype.card (E396LiftLabel A J))
    (ht : T ∣ D) (hx : x ∈ U)
    (hc : 0 < c) (hM : Z^4 ≤ Fintype.card A) (hD : 0 < D) (hd : D ≤ Z^2)
    (hq : Nat.log 2 (e396LiftDen θ) ≤ Z^2)
    (hcost : 12*T ≤ c*(Z:ℝ)^2) (hκ' : (T:ℝ)*κ ≤ c/4) (hη : e396_lift_eta σ T ≤ c/4)
    (hZ : 2 ≤ Z) (hR : R ≤ Fintype.card A * Z^10)
    (hj' : j ≤ Z) (hS : 0 < S) (hN : B.targets.card ≤ X*S)
    (hW : W*X ≤ (2*R)^D * S) (hU : X^2 ≤ (2*R)^D) (he : Real.exp σ ≤ Z)
    (hs : S^(2*k*(1+2*(j+1)^2)) ≤ X) (hr : (Z^D)^(60*k*(j+1)^2) ≤ X) :
    (e396LiftDen θ)^k ≤ X := by
  have ha := e396_lift_mod_fresh hc hM hd hq hcost hκ' hη
  obtain ⟨hl,hh,hX⟩ := e396_lift_mod_budget hS hZ hk hs hr
  have hb := e396_lift_mod_cost hZ (Fintype.card_pos (α := A)) hR hD hd hj' hS
    hN hW hU rfl hh he (Fintype.card_pos (α := J))
  simp only [← Fintype.card_prod] at hb
  exact (Nat.pow_le_pow_left (B.den_le hp hi hu hj hl hcore hκ hP ht hx ha hb) k).trans hX


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_den_log {m q : ℕ} (hm : 2*m ≤ Z) (hz : 1 ≤ Z)
    (hX : X < 2^(Z+1)) (h : q ≤ X^m) : Nat.log 2 q ≤ Z^2 := by
  have he : (Z+1)*m ≤ Z^2 := by
    calc
      _ ≤ (2*Z)*m := Nat.mul_le_mul_right _ (by omega)
      _ = Z*(2*m) := by ring
      _ ≤ Z*Z := Nat.mul_le_mul_left _ hm
      _ = _ := (sq _).symm
  have hs : q ≤ 2^(Z^2) := by
    refine h.trans ((Nat.pow_le_pow_left hX.le _).trans ?_)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) he
  exact (Nat.log_mono_right hs).trans_eq (Nat.log_pow (by decide) _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_resolution_pow {m : ℕ} (hz : Z^(m*4) ≤ R)
    (hR : R^D ≤ X^4) : (Z^D)^m ≤ X := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Nat.zero_le _)
  rw [←pow_mul,←pow_mul,mul_comm D,pow_mul Z]
  exact (Nat.pow_le_pow_left hz D).trans hR


variable {w : E396Window} {F : w.A} {L R₀ : ℕ → ℕ} {Q : ℕ → Finset ℕ}

                                                                   
                                                                   
                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_den (hQ : w.StableBand F L R₀ Q)
    (hL : w.superScale L) (T : ℕ) (hT : 0 < T)
    (j k m : ℕ) (hj : 0 < j) (hk : 0 < k)
    (hc : 0 < c) (hη : e396_lift_eta σ T ≤ c/4) :
    ∀ᶠ X in w.base, let D := e396_lift_D T (R₀ X) X
      ∀ (V J ι K : Type) [Fintype ι] [Fintype J] [Nonempty J]
      (G : E396LiftGraph V (E396LiftLabel (Q X) J))
      (P : V → E396LiftLabel (Q X) J → Prop) (U : Finset V) (x : V)
      (θ : ι → ℚ) (S W : ℕ)
      (B : G.DenSlice P U x Subtype.val θ K D j S W) (κ : ℝ),
      G.core T c U → 0 ≤ κ → (T:ℝ)*κ ≤ c/4 →
      (∀ y ∈ U, ((G.blocked P U y).card:ℝ) ≤ κ * Fintype.card (E396LiftLabel (Q X) J)) →
      x ∈ U → e396LiftDen θ ≤ X^m →
      0 < S → B.targets.card ≤ X*S → W*X ≤ (2*R₀ X)^D * S →
      S^(2*k*(1+2*(j+1)^2)) ≤ X → (e396LiftDen θ)^k ≤ X := by
  have ht : Tendsto (fun X => (Nat.log 2 X : ℝ)) w.base atTop :=
    (tendsto_natCast_atTop_atTop.comp e396_tendsto_log).mono_left w.cofinal
  filter_upwards [hQ.lift_growth 4,hQ.lift_growth (60*k*(j+1)^2*4),
    hQ.lift_length hL T hT, ht.eventually_ge_atTop (12*T/c),
    ht.eventually_ge_atTop (Real.exp σ),
    w.cofinal (e396_tendsto_log.eventually_ge_atTop (2*m+j))]
    with X hg hg' hlen hT' he hZ
  intro D V J ι K _ _ _ G P U x θ S W B κ hcore hκ hκ' hP hx hd hS hN hW hs
  obtain ⟨_,hz,_,hM,_,hr,_,hπ⟩ := hg
  obtain ⟨_,_,hq,_⟩ := hg'
  obtain ⟨htD,_,hX,hR,hD⟩ := hlen
  have hM' : (Nat.log 2 X)^4 ≤ Fintype.card (Q X) := by simpa only [Fintype.card_coe] using hM
  have : Nonempty ↥(Q X) := Fintype.card_pos_iff.mp
    ((by positivity : 0 < (Nat.log 2 X)^4).trans_le hM')
  have hp (a : Q X) : Nat.Prime a.val := (hπ a.val a.property).1
  have hu (a : Q X) : a.val ≤ 2*R₀ X := (hπ a.val a.property).2.2
  have hcost : 12*T ≤ c*(Nat.log 2 X:ℝ)^2 := by
    rw [mul_comm c,← div_le_iff₀ hc]
    exact hT'.trans (le_self_pow₀ (by exact_mod_cast (show 1 ≤ Nat.log 2 X by omega)) (by decide))
  have hdiv : T ∣ D := dvd_mul_right _ _
  have hx' : X^2 ≤ (2 * R₀ X)^D := hX.le.trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _)
  exact B.den_power hp Subtype.val_injective hu hj hk hcore hκ hP hdiv hx hc hM'
    (hT.trans_le htD) hD (e396_lift_den_log (by omega) (by omega)
      (Nat.lt_pow_succ_log_self (by decide) _) hd)
    hcost hκ' hη hz (by simpa only [Fintype.card_coe] using hr)
    (by omega) hS hN hW hx' he hs (e396_lift_resolution_pow hq hR)


                      
end

                     
section
open Finset

variable {A J V : Type} {G : E396LiftGraph V (E396LiftLabel A J)}
  {π : A → ℕ} {R X S D : ℕ} {U : Finset V} {x : V} {w v : E396LiftList A J}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396LiftReal (π : A → ℕ) (w : E396LiftList A J) : ℝ :=
  (e396LiftTop π w:ℝ) / e396LiftBottom π w

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftReal_cons (π : A → ℕ) (a : E396LiftLabel A J) (w : E396LiftList A J) :
    e396LiftReal π (a :: w) =
      ((π a.2.1:ℝ)/π a.1) * e396LiftReal π w := by
  simp only [e396LiftReal,e396LiftTop,e396LiftBottom,e396LiftPrimeProd,List.map_cons,
    List.prod_cons,Nat.cast_mul,mul_div_mul_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftReal_le (hπ : ∀ a, π a ≤ 2*R) (hl : ∀ a, R ≤ π a)
    (hp : ∀ a, (π a).Prime) (w : E396LiftList A J) :
    |e396LiftReal π w| ≤ (2:ℝ)^w.length := by
  induction w with
  | nil => simp [e396LiftReal,e396LiftTop,e396LiftBottom,e396LiftPrimeProd]
  | cons a w ih =>
    rw [e396LiftReal_cons,abs_mul,List.length_cons,pow_succ']
    refine mul_le_mul ?_ ih (abs_nonneg _) (by norm_num)
    rw [abs_div,Nat.abs_cast,Nat.abs_cast]
    apply (div_le_iff₀ (by exact_mod_cast (hp _).pos)).mpr
    exact_mod_cast (hπ a.2.1).trans (Nat.mul_le_mul_left 2 (hl a.1))

variable {ξ : V → ℝ} {E : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.geometric (G : E396LiftGraph V (E396LiftLabel A J))
    (U : Finset V) (π : A → ℕ) (ξ : V → ℝ) (E : ℝ) : Prop :=
  ∀ x ∈ U, ∀ a, G.ok x a → G.step x a ∈ U →
    |ξ (G.step x a) - ξ x * ((π a.2.1:ℝ)/π a.1)| ≤ E

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.geometric.walk (hg : G.geometric U π ξ E)
    (hπ : ∀ a, π a ≤ 2*R) (hl : ∀ a, R ≤ π a) (hp : ∀ a, (π a).Prime)
    (he : 0 ≤ E) (hw : G.walk U x w) :
    |ξ (G.finish x w) - ξ x * e396LiftReal π w| ≤ E * ((2:ℝ)^w.length - 1) := by
  induction w generalizing x with
  | nil => simp [G.finish_nil,e396LiftReal,e396LiftTop,e396LiftBottom,e396LiftPrimeProd]
  | cons a w ih =>
    obtain ⟨hx,ha,hv⟩ := (G.walk_cons _ _ _ _).mp hw
    have hu := hg x hx a ha (G.walk_start hv)
    have ht := mul_le_mul hu (e396LiftReal_le hπ hl hp w) (abs_nonneg _) he
    rw [← abs_mul,sub_mul,mul_assoc (ξ x)] at ht
    rw [G.finish_cons,e396LiftReal_cons,List.length_cons,pow_succ]
    have hd := abs_add_le (ξ (G.finish (G.step x a) w) - ξ (G.step x a) * e396LiftReal π w)
      ((ξ (G.step x a) - ξ x * ((π a.2.1:ℝ)/π a.1)) * e396LiftReal π w)
    rw [sub_mul,sub_add_sub_cancel,mul_assoc] at hd
    exact (hd.trans (add_le_add (ih hv) ht)).trans_eq (by ring)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_width {A B C M S X : ℕ} {u : ℝ} (hX : 0 < X)
    (hu : (X:ℝ) ≤ u) (ha : 0 < A) (ha' : A ≤ M)
    (h : u * ((B:ℝ)/A) - u * ((C:ℝ)/A) ≤ S) :
    B ≤ C + M*S/X := by
  by_cases hb : B ≤ C
  · exact hb.trans (Nat.le_add_right _ _)
  have hc : (C:ℝ) ≤ B := by exact_mod_cast (not_le.mp hb).le
  have hd : (B-C:ℝ) * X ≤ (M:ℝ)*S := by
    calc
      _ ≤ ((B:ℝ)-C)*u := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hc)
      _ = (u*((B:ℝ)/A) - u*((C:ℝ)/A))*A := by field_simp
      _ ≤ (S:ℝ)*M := mul_le_mul h (by exact_mod_cast ha') (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  rw [← Nat.cast_sub (not_le.mp hb).le] at hd
  exact Nat.sub_le_iff_le_add'.mp ((Nat.le_div_iff_mul_le hX).mpr (by exact_mod_cast hd))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.geometric.width (hg : G.geometric U π ξ E)
    (hπ : ∀ a, π a ≤ 2*R) (hl : ∀ a, R ≤ π a) (hp : ∀ a, (π a).Prime)
    (he : 0 ≤ E) (hX : 0 < X) (hx : (X:ℝ) ≤ ξ x) (hS : 2*E*2^D ≤ S)
    (hw : G.walk U x w) (hv : G.walk U x v) (hw' : w.length = D) (hv' : v.length = D)
    (hf : G.finish x w = G.finish x v) (hb : e396LiftBottom π w = e396LiftBottom π v) :
    e396LiftTop π w ≤ e396LiftTop π v + (2*R)^D * S / X := by
  have ha : e396LiftBottom π w ≤ (2*R)^D :=
    (e396LiftPrimeProd_le hπ _).trans (by rw [List.length_map,hw'])
  refine e396_lift_width (A := e396LiftBottom π w) hX hx (e396LiftPrimeProd_pos hp _) ha ?_
  have h1 := hg.walk hπ hl hp he hw
  have h2 := hg.walk hπ hl hp he hv
  rw [e396LiftReal,hw',hf] at h1
  rw [e396LiftReal,hv',←hb] at h2
  linarith only [hS,(abs_le.mp h1).1,(abs_le.mp h2).2,he]


variable {K ι : Type} [Fintype K] {θ : ι → ℚ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.geometric.slice (hg : G.geometric U π ξ E)
    (hπ : ∀ a, π a ≤ 2*R) (hl : ∀ a, R ≤ π a) (hp : ∀ a, (π a).Prime)
    (he : 0 ≤ E) (hX : 0 < X) (hx : (X:ℝ) ≤ ξ x) (hS : 2*E*2^D ≤ S)
    (P : V → E396LiftLabel A J → Prop) (j : ℕ) (tag : E396LiftList A J → K)
    (a : V → K → ℕ) (ψ : V → K → ι → ℚ)
    (ha : ∀ y ∈ U, ∀ k, 0 < a y k ∧ a y k ≤ S)
    (hr : ∀ w, List.length w = D → G.walk U x w → G.permits P x w → ∀ i,
      e396_lift_congruent (e396LiftBottom π w) (e396LiftTop π w) j (a (G.finish x w) (tag w))
        (θ i) (ψ (G.finish x w) (tag w) i)) :
    G.DenSlice P U x π θ (V × K) D j S ((2*R)^D * S / X) where
  tag w := (G.finish x w,tag w)
  targets := U ×ˢ univ
  scale k := a k.1 k.2
  image k := ψ k.1 k.2
  hits _ _ hw _ := mem_product.mpr ⟨G.walk_end hw,mem_univ _⟩
  bound _ hk := ha _ (mem_product.mp hk).1 _
  relation := hr
  width _ _ hw hv hw' hv' _ _ ht hb :=
    hg.width hπ hl hp he hX hx hS hw' hv' hw hv (congrArg Prod.fst ht) hb


                      
end

                   
section
open Finset

variable {A J : Type} [Fintype A] {π : A → ℕ} {m : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftFresh.coprime_letter {w : E396LiftList A J}
    (h : e396LiftFresh (e396LiftDivisors π m) w) (hπ : ∀ a, (π a).Prime)
    {a : A} (ha : a ∈ e396LiftLetters w) : Nat.Coprime (π a) m :=
  (hπ a).coprime_iff_not_dvd.mpr fun hd => h.2 _ ha (e396LiftDivisors_mem.mpr hd)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftFresh.coprime_map {w : E396LiftList A J}
    (h : e396LiftFresh (e396LiftDivisors π m) w) (hπ : ∀ a, (π a).Prime)
    (f : E396LiftLabel A J → A) (hf : ∀ a, f a = a.1 ∨ f a = a.2.1) :
    Nat.Coprime ((w.map f).map π).prod m := by
  refine Nat.coprime_list_prod_left_iff.mpr fun p hp => ?_
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  exact h.coprime_letter hπ (List.mem_flatMap.mpr ⟨u,hu,by simpa using hf u⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftFresh.coprime_bottom {w : E396LiftList A J}
    (h : e396LiftFresh (e396LiftDivisors π m) w) (hπ : ∀ a, (π a).Prime) :
    Nat.Coprime ((w.map Prod.fst).map π).prod m :=
  h.coprime_map hπ _ fun _ => Or.inl rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftFresh.coprime_top {w : E396LiftList A J}
    (h : e396LiftFresh (e396LiftDivisors π m) w) (hπ : ∀ a, (π a).Prime) :
    Nat.Coprime ((w.map (fun a => a.2.1)).map π).prod m :=
  h.coprime_map hπ _ fun _ => Or.inr rfl

variable {V C Y : Type} [Fintype V] [Fintype J] {G : E396LiftGraph V (E396LiftLabel A J)}
  {R : E396LiftLaw G C} {Z T D r : ℕ} {H : R.Terminal Y D r}
  {σ η δ : ℝ} {U : Finset V} {d : V → Y}

                                                                    
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Terminal.Fit.paths_avoiding (h : H.Fit Z T σ η δ U d)
    (hπ : ∀ a, (π a).Prime) (hi : Function.Injective π)
    (hm : 0 < m) (hmZ : Nat.log 2 m ≤ Z^2)
    (t : ℕ) (ht : T ∣ t) (htZ : t ≤ Z^2) :
    ∀ x ∈ U, e396_lift_eta σ t * (Fintype.card (E396LiftLabel A J):ℝ)^t ≤
      (G.freshPaths (H.satisfies d) U x (e396LiftDivisors π m) t).card :=
  h.paths t ht htZ _ ((e396LiftDivisors_log hπ hi hm).trans hmZ)

                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Terminal.Fit.period_edges (h : H.Fit Z T σ η δ U d)
    (hr : ∀ a, (G.rev a).1 = a.2.1)
    (hπ : ∀ a, (π a).Prime) (hi : Function.Injective π)
    {q : V → ℕ} (hq : ∀ x ∈ U, 0 < q x ∧ (Nat.log 2 (q x):ℝ) ≤ η * Fintype.card A) :
    (Fintype.card V:ℝ) * Fintype.card (E396LiftLabel A J) -
      (G.periodEdges (H.satisfies d) π q U).card ≤
      δ * Fintype.card V * Fintype.card (E396LiftLabel A J) := by
  rw [G.periodEdges_eq_guarded _ _ _ _ hr]
  apply h.edge
  intro x hx
  have hc : ((e396LiftDivisors π (q x)).card:ℝ) ≤ η * Fintype.card A :=
    (Nat.cast_le.mpr (e396LiftDivisors_log hπ hi (hq x hx).1)).trans (hq x hx).2
  rw [card_product,card_univ,Nat.cast_mul]
  change _ ≤ η * (Fintype.card (A × A × J):ℝ)
  conv_rhs => rw [Fintype.card_prod,Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)
end

                
section
open Finset Filter Topology

variable {ι μ : Type} [Fintype ι] {z : E396Jet μ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jet.den_dvd (z : E396Jet μ) (e : ι → μ) :
    e396LiftDen (fun i => z.coeff (e i)) ∣ z.den.natAbs := by
  refine lcm_dvd (fun i _ => ?_)
  have h := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd (z.num (e i)) z.den)
  simpa only [Int.natAbs_natCast,Rat.divInt_eq_div,E396Jet.coeff] using h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jet.den_le {C : ℤ} {N : ℕ} (e : ι → μ)
    (hz : z.den ≠ 0) (h : z.bound C) (hC : C ≤ (N:ℤ)) :
    e396LiftDen (fun i => z.coeff (e i)) ≤ N := by
  have hh := h.1.trans hC
  rw [← Int.natCast_natAbs] at hh
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (z.den_dvd e)).trans (by exact_mod_cast hh)

variable {A J V K C Y : Type} [Fintype V] [Fintype A] [Fintype J] [Nonempty A] [Nonempty J]
  {π : A → ℕ} {G : E396LiftGraph V (E396LiftLabel A J)}
  {R : E396LiftLaw G C} {U : Finset V} {x : V} {θ : ι → ℚ}
  {D j k T X W S Z P r : ℕ} {σ η δ : ℝ} {H : R.Terminal Y D r} {d : V → Y}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftLaw.Terminal.Fit.den_power (h : H.Fit Z T σ η δ U d)
    (B : G.DenSlice (H.satisfies d) U x π θ K D j S W)
    (hp : ∀ a, (π a).Prime) (hi : Function.Injective π) (hu : ∀ a, π a ≤ 2*P)
    (hj : 0 < j) (hk : 0 < k)
    (ht : T ∣ D) (hx : x ∈ U) (hD : 0 < D) (hd : D ≤ Z^2)
    (hq : Nat.log 2 (e396LiftDen θ) ≤ Z^2)
    (hZ : 2 ≤ Z) (hP : P ≤ Fintype.card A * Z^10)
    (hj' : j ≤ Z) (hS : 0 < S) (hN : B.targets.card ≤ X*S)
    (hW : W*X ≤ (2*P)^D * S) (hU : X^2 ≤ (2*P)^D) (he : Real.exp σ ≤ Z)
    (hs : S^(2*k*(1+2*(j+1)^2)) ≤ X) (hr : (Z^D)^(60*k*(j+1)^2) ≤ X) :
    (e396LiftDen θ)^k ≤ X := by
  obtain ⟨hl,hh,hX⟩ := e396_lift_mod_budget hS hZ hk hs hr
  have hb := e396_lift_mod_cost hZ (Fintype.card_pos (α := A)) hP hD hd hj' hS
    hN hW hU rfl hh he (Fintype.card_pos (α := J))
  simp only [← Fintype.card_prod] at hb
  apply le_trans _ hX
  apply Nat.pow_le_pow_left
  by_contra! hsize
  have hc := B.card hp hi hu hj hl hsize
  have hmass := h.paths_avoiding hp hi (e396LiftDen_pos θ) hq D ht hd x hx
  exact hb.not_ge (hmass.trans (by exact_mod_cast hc))


                      
end

               
section
open Finset Matrix
open scoped Matrix

                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396Clear (M : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, (z:ℚ) = M*x

variable {M N j : ℕ} {u v : ℚ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Clear.mul (hu : e396Clear M u) (hv : e396Clear N v) :
    e396Clear (M*N) (u*v) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  exact ⟨a*b,by rw [Int.cast_mul,ha,hb,Nat.cast_mul];ring⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Clear.add (hu : e396Clear M u) (hv : e396Clear M v) :
    e396Clear M (u+v) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  exact ⟨a+b,by rw [Int.cast_add,ha,hb,mul_add]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Clear.neg (hu : e396Clear M u) : e396Clear M (-u) := by
  obtain ⟨a,ha⟩ := hu
  exact ⟨-a,by rw [Int.cast_neg,ha,mul_neg]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Clear.of_dvd (hu : e396Clear M u) (h : M ∣ N) : e396Clear N u := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,rfl⟩ := h
  exact ⟨a*b,by rw [Int.cast_mul,ha,Int.cast_natCast,Nat.cast_mul];ring⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Clear.nat_mul (hu : e396Clear M u) (n : ℕ) : e396Clear M (n*u) := by
  obtain ⟨a,ha⟩ := hu
  exact ⟨n*a,by rw [Int.cast_mul,ha,Int.cast_natCast];ring⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Clear.sum {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, e396Clear M (f i)) : e396Clear M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun l hl => h _ (mem_insert_of_mem hl)))

                                                                 
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Clear.pass {q L : ℕ} (hj : 0 < j) (hu : e396Clear L u)
    (hv : e396Clear ((M*q)^j) v) : e396Clear ((M*L)^j) ((q:ℚ)^j * (u*v)) := by
  obtain ⟨z,hz⟩ := hu.mul hv
  have hc : e396Clear (M^j*L) ((q:ℚ)^j * (u*v)) :=
    ⟨z,by rw [hz]; push_cast;rw [mul_pow];ring⟩
  apply hc.of_dvd
  rw [mul_pow]
  exact Nat.mul_dvd_mul_left _ (dvd_pow_self _ hj.ne')

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Clear.congruent {A B : ℕ} (hA : 0 < A)
    (h : e396Clear M ((A:ℚ)^j*u - (B:ℚ)^j*v)) : e396_lift_congruent A B j M u v := by
  obtain ⟨z,hz⟩ := h.neg
  refine ⟨j,z,?_⟩
  rw [hz,div_pow]
  field_simp
  ring

variable {A J V K ι : Type} [Fintype ι] {G : E396LiftGraph V (E396LiftLabel A J)}
  {U : Finset V} {P : V → E396LiftLabel A J → Prop} {π : A → ℕ}
  {θ : V → ι → ℚ} {L : ℕ}

                                                                      
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftGraph.Layer (G : E396LiftGraph V (E396LiftLabel A J)) (U : Finset V)
    (P : V → E396LiftLabel A J → Prop) (π : A → ℕ) (θ : V → ι → ℚ) (K : Type) (j L : ℕ) where
  valid : V → ℕ → Prop
  tag : V → E396LiftLabel A J → K
  mat : K → Matrix ι ι ℚ
  clear : ∀ k i l, e396Clear L (mat k i l)
  propagate : ∀ x ∈ U, ∀ a, G.ok x a → G.step x a ∈ U → P x a →
    ∀ m, valid x m → valid (G.step x a) (m * L * π a.2.1)
  diff : ∀ x ∈ U, ∀ a, G.ok x a → G.step x a ∈ U → P x a →
    ∀ m, valid x m → ∀ i, e396Clear ((m*L)^j)
      ((π a.1:ℚ)^j*θ x i -
        (π a.2.1:ℚ)^j*((mat (tag x a)) *ᵥ θ (G.step x a)) i)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Clear.matrix {q : ℕ} (hj : 0 < j) {B : Matrix ι ι ℚ}
    (hu : ∀ i l, e396Clear L (B i l)) {v : ι → ℚ}
    (hv : ∀ i, e396Clear ((M*q)^j) (v i)) (i : ι) :
    e396Clear ((M*L)^j) ((q:ℚ)^j * (B *ᵥ v) i) := by
  rw [Matrix.mulVec,dotProduct,mul_sum]
  exact e396Clear.sum univ _ (fun l _ => e396Clear.pass hj (hu i l) (hv l))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftBottom_cons (π : A → ℕ) (a : E396LiftLabel A J) (w : E396LiftList A J) :
    e396LiftBottom π (a :: w) = π a.1 * e396LiftBottom π w := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftTop_cons (π : A → ℕ) (a : E396LiftLabel A J) (w : E396LiftList A J) :
    e396LiftTop π (a :: w) = π a.2.1 * e396LiftTop π w := rfl

variable (B : G.Layer U P π θ K j L)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.Layer.keys : V → E396LiftList A J → List K
  | _, [] => []
  | x, a :: w => B.tag x a :: E396LiftGraph.Layer.keys (G.step x a) w

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Layer.length_keys (x : V) (w : E396LiftList A J) :
    (B.keys x w).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => rw [E396LiftGraph.Layer.keys,List.length_cons,ih,List.length_cons]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.Layer.chain : List K → (ι → ℚ) → ι → ℚ
  | [], v => v
  | k :: w, v => B.mat k *ᵥ E396LiftGraph.Layer.chain w v

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_combine (p q a b j : ℕ) (u v z : ι → ℚ) (C : Matrix ι ι ℚ) (i : ι) :
    ((p*a:ℕ):ℚ)^j * u i - ((q*b:ℕ):ℚ)^j * (C *ᵥ z) i =
      ((a^j:ℕ):ℚ) * ((p:ℚ)^j * u i - (q:ℚ)^j * (C *ᵥ v) i) +
      (q:ℚ)^j * (C *ᵥ ((a:ℚ)^j • v - (b:ℚ)^j • z)) i := by
  rw [mulVec_sub,mulVec_smul,mulVec_smul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_pow,mul_pow]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Layer.iterate (hj : 0 < j) {x : V} {w : E396LiftList A J}
    (hw : G.walk U x w) (ha : G.permits P x w) (hm : B.valid x M) (i : ι) :
    e396Clear ((M*L^(2*w.length))^j) ((e396LiftBottom π w:ℚ)^j*θ x i -
      (e396LiftTop π w:ℚ)^j * B.chain (B.keys x w) (θ (G.finish x w)) i) := by
  induction w generalizing M x i with
  | nil =>
    exact ⟨0,by simp [e396LiftBottom,e396LiftTop,e396LiftPrimeProd,G.finish_nil,
      E396LiftGraph.Layer.keys,E396LiftGraph.Layer.chain]⟩
  | cons a w ih =>
    obtain ⟨hx,hok,hv⟩ := (G.walk_cons _ _ _ _).mp hw
    obtain ⟨hp,hp'⟩ := (G.permits_cons _ _ _ _).mp ha
    have hm' := B.propagate x hx a hok (G.walk_start hv) hp M hm
    have he := B.diff x hx a hok (G.walk_start hv) hp M hm i
    let N := M*L*L^(2*w.length)
    let v := θ (G.step x a)
    let z := B.chain (B.keys (G.step x a) w) (θ (G.finish (G.step x a) w))
    let g : ι → ℚ := (e396LiftBottom π w:ℚ)^j • v - (e396LiftTop π w:ℚ)^j • z
    have hg (l : ι) : e396Clear ((N*π a.2.1)^j) (g l) := by
      rw [show N*π a.2.1 = M*L*π a.2.1*L^(2*w.length) by unfold N; ring]
      exact ih hv hp' hm' l
    have hvv := e396Clear.matrix hj (B.clear (B.tag x a)) hg i
    have hdiv : (M*L)^j ∣ (N*L)^j := by
      apply pow_dvd_pow_of_dvd
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [e396LiftBottom_cons,e396LiftTop_cons,E396LiftGraph.Layer.keys,E396LiftGraph.Layer.chain,
      G.finish_cons,List.length_cons,
      show M*L^(2*(w.length+1)) = N*L by unfold N;rw [mul_add,pow_add];ring,
      e396_lift_combine _ _ _ _ _ _ v]
    exact ((he.of_dvd hdiv).nat_mul _).add hvv


                      
end

                  
section
open Finset Matrix Filter Topology
open scoped Matrix

variable {ι A J V K : Type} [Fintype ι] {G : E396LiftGraph V (E396LiftLabel A J)}
  {U : Finset V} {P : V → E396LiftLabel A J → Prop} {π : A → ℕ}
  {θ : V → ι → ℚ} {L j T R D S X : ℕ} (B : G.Layer U P π θ K j L)
  {ξ : V → ℝ} {E : ℝ} {x : V} [Nonempty K]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.Layer.record (x : V) (w : E396LiftList A J) (i : Fin D) : K :=
  if h : i.val < (B.keys x w).length then (B.keys x w).get ⟨i.val,h⟩
  else Classical.choice inferInstance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Layer.record_ofFn (x : V) (w : E396LiftList A J) (hw : w.length = D) :
    List.ofFn (B.record (D := D) x w) = B.keys x w := by
  apply List.ext_getElem
  · rw [List.length_ofFn,B.length_keys,hw]
  intro i hi hi'
  rw [List.getElem_ofFn,E396LiftGraph.Layer.record,dite_eq_left hi']
  rfl

variable [Fintype K] {M : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftGraph.Layer.slice (hg : G.geometric U π ξ E)
    (hπ : ∀ a, π a ≤ 2*R) (hl : ∀ a, R ≤ π a) (hp : ∀ a, (π a).Prime)
    (he : 0 ≤ E) (hX : 0 < X) (hx : (X:ℝ) ≤ ξ x) (hS : 2*E*2^D ≤ S)
    (hj : 0 < j) (hM : 0 < M) (hL : 0 < L)
    (hm : B.valid x M) (hc : (M*L^(2*D))^j ≤ S) :
    G.DenSlice P U x π (θ x) (V × (Fin D → K)) D j S ((2*R)^D * S / X) :=
  hg.slice hπ hl hp he hX hx hS P j (B.record x)
    (fun _ _ => (M*L^(2*D))^j)
    (fun y k => B.chain (List.ofFn k) (θ y))
    (fun _ _ _ => ⟨by positivity,hc⟩) (by
      intro w hw hw' ha i
      rw [B.record_ofFn _ _ hw]
      have hd := B.iterate hj hw' ha hm i
      rw [hw] at hd
      exact e396Clear.congruent (A := e396LiftBottom π w) (e396LiftPrimeProd_pos hp _) hd)


                      
end

                  
section
open Finset Filter Topology

variable {w : E396Window} {F : w.A} {L R : ℕ → ℕ} {Q : ℕ → Finset ℕ}

                                                                     
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_layer (hQ : w.StableBand F L R Q)
    (hL : w.superScale L) (T : ℕ) (hT : 0 < T) (σ : ℝ)
    (j k m : ℕ) (hj : 0 < j) (hk : 0 < k) :
    ∀ᶠ X in w.base, let D := e396_lift_D T (R X) X
      ∀ (V J ι K C Y : Type) [Fintype V] [Fintype ι] [Fintype J] [Nonempty J]
      [Fintype K] [Nonempty K]
      (G : E396LiftGraph V (E396LiftLabel (Q X) J))
      (R₀ : E396LiftLaw G C) (r : ℕ) (H : R₀.Terminal Y D r)
      (U : Finset V) (d : V → Y) (η δ : ℝ),
      H.Fit (Nat.log 2 X) T σ η δ U d →
      ∀ (θ : V → ι → ℚ) (S N : ℕ)
      (B : G.Layer U (H.satisfies d) Subtype.val θ K j N) (ξ : V → ℝ) (E : ℝ),
      G.geometric U Subtype.val ξ E → 0 ≤ E →
      2*E*2^D ≤ S → 0 < N → 0 < S →
      U.card * Fintype.card K^D ≤ X*S →
      S^(2*k*(1+2*(j+1)^2)) ≤ X →
      ∀ x ∈ U, (X:ℝ) ≤ ξ x → e396LiftDen (θ x) ≤ X^m →
      ∀ M : ℕ, 0 < M → B.valid x M → (M*N^(2*D))^j ≤ S →
      (e396LiftDen (θ x))^k ≤ X := by
  have ht : Tendsto (fun X => (Nat.log 2 X : ℝ)) w.base atTop :=
    (tendsto_natCast_atTop_atTop.comp e396_tendsto_log).mono_left w.cofinal
  filter_upwards [hQ.lift_growth 4,hQ.lift_growth (60*k*(j+1)^2*4),
    hQ.lift_length hL T hT, ht.eventually_ge_atTop (Real.exp σ),
    w.cofinal (e396_tendsto_log.eventually_ge_atTop (2*m+j)),
    w.cofinal (eventually_gt_atTop 0)]
    with X hg hg' hlen he hZ hX
  intro D V J ι K C Y _ _ _ _ _ _ G R₀ r H U d η δ hfit θ S N B ξ E hgeo
    hE hs hN hS hu hsmall x hx hξ hd M hM hm hc
  obtain ⟨_,hz,_,hA,_,hr,_,hπ⟩ := hg
  obtain ⟨_,_,hq,_⟩ := hg'
  obtain ⟨htD,_,hv,hR,hD⟩ := hlen
  have hA' : (Nat.log 2 X)^4 ≤ Fintype.card (Q X) := by simpa only [Fintype.card_coe] using hA
  have : Nonempty ↥(Q X) := Fintype.card_pos_iff.mp
    ((by positivity : 0 < (Nat.log 2 X)^4).trans_le hA')
  have hp (a : Q X) : Nat.Prime a.val := (hπ a.val a.property).1
  have hlo (a : Q X) : R X ≤ a.val := (hπ a.val a.property).2.1
  have hhi (a : Q X) : a.val ≤ 2*R X := (hπ a.val a.property).2.2
  let B' := B.slice hgeo hhi hlo hp hE hX hξ hs hj hM hN hm hc
  have hn : B'.targets.card ≤ X*S := by
    change (U ×ˢ (univ : Finset (Fin D → K))).card ≤ _
    simpa only [card_product,card_univ,Fintype.card_fun,Fintype.card_fin] using hu
  have hdiv : T ∣ D := dvd_mul_right _ _
  have hx' : X^2 ≤ (2 * R X)^D := hv.le.trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _)
  exact hfit.den_power B' hp Subtype.val_injective hhi hj hk hdiv hx
    (hT.trans_le htD) hD (e396_lift_den_log (by omega) (by omega)
      (Nat.lt_pow_succ_log_self (by decide) _) hd)
    hz (by simpa only [Fintype.card_coe] using hr)
    (by omega) hS hn (Nat.div_mul_le_self _ _) hx' he hsmall (e396_lift_resolution_pow hq hR)


                      
end

                   
section
open Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396RealClear (M : ℕ) (u : ℝ) : Prop := ∃ z : ℤ, (z:ℝ) = M*u

variable {M N : ℕ} {u v : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396RealClear_rat (M : ℕ) (q : ℚ) : e396RealClear M (q:ℝ) ↔ e396Clear M q := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,by exact_mod_cast hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,by exact_mod_cast hz⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396RealClear.mul (hu : e396RealClear M u) (hv : e396RealClear N v) :
    e396RealClear (M*N) (u*v) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  exact ⟨a*b,by rw [Int.cast_mul,ha,hb,Nat.cast_mul];ring⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396RealClear.add (hu : e396RealClear M u) (hv : e396RealClear M v) :
    e396RealClear M (u+v) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  exact ⟨a+b,by rw [Int.cast_add,ha,hb,mul_add]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396RealClear.of_dvd (hu : e396RealClear M u) (h : M ∣ N) : e396RealClear N u := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,rfl⟩ := h
  exact ⟨a*b,by rw [Int.cast_mul,ha,Int.cast_natCast,Nat.cast_mul];ring⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Clear.den (q : ℚ) : e396Clear q.den q := by
  refine ⟨q.num,?_⟩
  rw [mul_comm,←div_eq_iff (by exact_mod_cast q.den_pos.ne')]
  exact q.num_div_den

variable {ι : Type} {w : ι → ℕ} {d : ℕ} {f : (ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396WClear (w : ι → ℕ) (d : ℕ) (L : ℕ) (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ (m : ℕ) (x : ι → ℝ), (∀ i, e396RealClear (m^w i) (x i)) →
    e396RealClear (L*m^d) (f x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396WClear.of_dvd (hf : e396WClear w d M f) (h : M ∣ N) : e396WClear w d N f :=
  fun m x hx => (hf m x hx).of_dvd (Nat.mul_dvd_mul_right h _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.clear (hf : E396WPoly true w d f) :
    ∃ L : ℕ, 0 < L ∧ e396WClear w d L f := by
  induction hf with
  | const a ha =>
    obtain ⟨q,rfl⟩ := ha rfl
    refine ⟨q.den,q.den_pos,fun m x hx => ?_⟩
    rw [pow_zero,mul_one]
    exact (e396RealClear_rat _ _).mpr (e396Clear.den q)
  | var i =>
    refine ⟨1,by decide,fun m x hx => ?_⟩
    rw [one_mul]
    exact hx i
  | add _ _ h1 h2 =>
    obtain ⟨L,hL,hf⟩ := h1
    obtain ⟨N,hN,hg⟩ := h2
    exact ⟨L*N,by positivity,fun m x hx =>
      (hf.of_dvd (dvd_mul_right _ _) m x hx).add (hg.of_dvd (dvd_mul_left _ _) m x hx)⟩
  | mul _ _ h1 h2 =>
    obtain ⟨L,hL,hf⟩ := h1
    obtain ⟨N,hN,hg⟩ := h2
    refine ⟨L*N,by positivity,fun m x hx => ?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact (hf m x hx).mul (hg m x hx)
  | mono _ he h =>
    obtain ⟨L,hL,hf⟩ := h
    exact ⟨L,hL,fun m x hx => (hf m x hx).of_dvd
      (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ he))⟩


variable {K μ : Type} [Fintype K] [Fintype μ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396WMap_clear {v : μ → ℕ} (f : K → (ι → ℝ) → μ → ℝ)
    (hf : ∀ k, E396WMap true w v (f k)) :
    ∃ L : ℕ, 0 < L ∧ ∀ k i, e396WClear w (v i) L (fun x => f k x i) := by
  choose D hD hd using (fun k i => (hf k i).clear)
  let d (u : K × μ) := D u.1 u.2
  refine ⟨∏ p, d p,prod_pos (fun p _ => hD _ _),fun k i => ?_⟩
  exact (hd k i).of_dvd (dvd_prod_of_mem d (mem_univ (k,i)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_matrix_clear (M : K → Matrix μ μ ℚ) :
    ∃ L : ℕ, 0 < L ∧ ∀ k i j, e396Clear L (M k i j) := by
  let d (u : K × μ × μ) := (M u.1 u.2.1 u.2.2).den
  refine ⟨∏ p, d p,prod_pos (fun p _ => Rat.den_pos _),fun k i j => ?_⟩
  exact (e396Clear.den _).of_dvd (dvd_prod_of_mem d (mem_univ (k,i,j)))


                      
end

                   
section
open Finset Matrix
open scoped Matrix

                                                                     
                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftOps (μ ι τ K : Type) (j : ℕ) where
  wt : μ → ℕ
  positive : ∀ i, 0 < wt i
  mat : K → Matrix ι ι ℚ
  advance : K → (μ ⊕ τ → ℝ) → μ → ℝ
  error : K → (μ ⊕ τ → ℝ) → ι → ℝ
  next_poly : ∀ k, E396WMap true (Sum.elim wt (fun _ => 0)) wt (advance k)
  err_poly : ∀ k, E396WMap true (Sum.elim wt (fun _ => 0)) (fun _ => j) (error k)

variable {μ ι τ K : Type} {j L N : ℕ} (B : E396LiftOps μ ι τ K j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftOps.valid (b : μ → ℚ) (m : ℕ) : Prop :=
  ∀ i, e396Clear (m ^ B.wt i) (b i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftOps.input (b : μ → ℚ) (z : τ → ℤ) (p : ℕ) : μ ⊕ τ → ℝ :=
  Sum.elim (fun i => (p:ℝ)^(B.wt i)*(b i:ℝ)) (fun i => (z i:ℝ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftOps.Clear (L : ℕ) : Prop where
  mat : ∀ k i l, e396Clear L (B.mat k i l)
  advance : ∀ k i, e396WClear (Sum.elim B.wt (fun _ => 0))
    (B.wt i) L (fun x => B.advance k x i)
  error : ∀ k i, e396WClear (Sum.elim B.wt (fun _ => 0))
    j L (fun x => B.error k x i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftOps.exists_clear [Fintype K] [Fintype μ] [Fintype ι] :
    ∃ L, 0 < L ∧ B.Clear L := by
  obtain ⟨m,hm,hm'⟩ := e396_matrix_clear B.mat
  obtain ⟨n,hn,hn'⟩ := e396WMap_clear B.advance B.next_poly
  obtain ⟨r,hr,hr'⟩ := e396WMap_clear B.error B.err_poly
  refine ⟨m*n*r,by positivity,?_,?_,?_⟩
  · exact fun k i l => (hm' k i l).of_dvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · exact fun k i => (hn' k i).of_dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  exact fun k i => (hr' k i).of_dvd (dvd_mul_left _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftOps.valid_den [Fintype μ] (b : μ → ℚ) : B.valid b (e396LiftDen b) :=
  fun i => (e396Clear.den (b i)).of_dvd
    ((e396LiftDen_dvd b i).trans (dvd_pow_self _ (B.positive i).ne'))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftOps.input_clear {b : μ → ℚ} (h : B.valid b N) (z : τ → ℤ) (p : ℕ) :
    ∀ i, e396RealClear (N ^ Sum.elim B.wt (fun _ => 0) i) (B.input b z p i) := by
  rintro (i|i)
  · have hh := (h i).nat_mul (p^B.wt i)
    simpa only [E396LiftOps.input,Sum.elim_inl,Rat.cast_mul,Rat.cast_natCast,Nat.cast_pow,Rat.cast_pow]
      using (e396RealClear_rat _ _).mpr hh
  · exact ⟨z i,by simp [E396LiftOps.input]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Clear.scale_pow {x : ℚ} {q : ℕ} (hj : 0 < j)
    (h : e396RealClear (L*N^j) ((q:ℝ)^j*(x:ℝ))) :
    e396Clear ((N*L*q)^j) x := by
  obtain ⟨z,hz⟩ := h
  have hc : e396RealClear (L*N^j*q^j) (x:ℝ) :=
    ⟨z,by rw [hz]; push_cast;ring⟩
  apply (e396RealClear_rat _ _).mp
  apply hc.of_dvd
  rw [mul_pow,mul_pow,mul_comm L]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ (dvd_pow_self _ hj.ne')) _


variable {A J V : Type} [Fintype ι] {G : E396LiftGraph V (E396LiftLabel A J)}
  {U : Finset V} {P : V → E396LiftLabel A J → Prop} {π : A → ℕ}
  {θ : V → ι → ℚ} {b : V → μ → ℚ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftOps.Steps (G : E396LiftGraph V (E396LiftLabel A J)) (U : Finset V)
    (P : V → E396LiftLabel A J → Prop) (π : A → ℕ) (θ : V → ι → ℚ) (b : V → μ → ℚ) where
  tag : V → E396LiftLabel A J → K
  data : V → E396LiftLabel A J → τ → ℤ
  advance : ∀ x ∈ U, ∀ a, G.ok x a → G.step x a ∈ U → P x a → ∀ i,
    B.advance (tag x a) (B.input (b x) (data x a) (π a.1)) i =
      (π a.2.1:ℝ)^(B.wt i) * (b (G.step x a) i:ℝ)
  error : ∀ x ∈ U, ∀ a, G.ok x a → G.step x a ∈ U → P x a → ∀ i,
    B.error (tag x a) (B.input (b x) (data x a) (π a.1)) i =
      (((π a.1:ℚ)^j*θ x i -
        (π a.2.1:ℚ)^j*((B.mat (tag x a)) *ᵥ θ (G.step x a)) i:ℚ):ℝ)

variable {B : E396LiftOps μ ι τ K j}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftOps.Steps.layer (h : B.Steps G U P π θ b) (hc : B.Clear L) (hj : 0 < j) :
    G.Layer U P π θ K j L where
  valid x := B.valid (b x)
  tag := h.tag
  mat := B.mat
  clear := hc.mat
  propagate := by
    intro x hx a ha hy hp m hm i
    have hu := hc.advance (h.tag x a) i m _ (B.input_clear hm (h.data x a) (π a.1))
    dsimp only at hu
    rw [h.advance x hx a ha hy hp i] at hu
    exact e396Clear.scale_pow (B.positive i) hu
  diff := by
    intro x hx a ha hy hp m hm i
    have hu := hc.error (h.tag x a) i m _ (B.input_clear hm (h.data x a) (π a.1))
    dsimp only at hu
    rw [h.error x hx a ha hy hp i] at hu
    apply ((e396RealClear_rat _ _).mp hu).of_dvd
    rw [mul_pow,mul_comm L]
    exact Nat.mul_dvd_mul_left _ (dvd_pow_self _ hj.ne')


                      
end

                 
section
open Finset Filter Topology

variable {X N S C D j k q m a : ℕ} {E : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_ops_budget (hj : 0 < j) (hD : 0 < D) (hC : 4 ≤ C)
    (hN : N^(2*j) ≤ C) (ha : a ≤ C)
    (hs : 0 < S) (hx : S^(2*j*q) ≤ X) (hc : (C^D)^(2*q) ≤ X)
    (he : E ≤ S) (hm : m ≤ X*S) :
    let U := S^j * C^D
    0 < U ∧ 2*E*2^D ≤ (U:ℝ) ∧ m*a^D ≤ X*U ∧ U^q ≤ X ∧ (S*N^(2*D))^j ≤ U := by
  intro U
  have hh : S ≤ S^j := Nat.le_self_pow hj.ne' _
  refine ⟨by unfold U; positivity,?_,?_,?_,?_⟩
  · have h : 2*S*2^D ≤ U := by
      have h₂ : 2*2^D ≤ C^D := by
        refine (Nat.mul_le_mul_right _ (Nat.le_self_pow hD.ne' 2)).trans ?_
        rw [← mul_pow]
        exact Nat.pow_le_pow_left hC _
      rw [mul_comm 2 S,mul_assoc]
      exact Nat.mul_le_mul hh h₂
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans (by exact_mod_cast h)
  · unfold U
    rw [←mul_assoc]
    exact Nat.mul_le_mul (hm.trans (Nat.mul_le_mul_left _ hh)) (Nat.pow_le_pow_left ha _)
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
    rw [sq X]
    refine le_trans ?_ (Nat.mul_le_mul hx hc)
    unfold U
    simp only [mul_pow,←pow_mul]
    exact le_of_eq (by congr 2 <;> ring)
  · unfold U
    rw [mul_pow]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.pow_le_pow_left hN D))
    rw [←pow_mul,←pow_mul,mul_right_comm]

variable {w : E396Window} {F : w.A} {L R : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    {μ ι τ K : Type} [Fintype μ] [Fintype ι] [Fintype K] [Nonempty K]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_ops_loss (j k : ℕ) := 2*j*(2*k*(1+2*(j+1)^2))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_ops (hQ : w.StableBand F L R Q)
    (hL : w.superScale L) (T : ℕ) (hT : 0 < T) (σ : ℝ)
    (j k m : ℕ) (hj : 0 < j) (hk : 0 < k) (B : E396LiftOps μ ι τ K j) :
    ∀ᶠ X in w.base, let D := e396_lift_D T (R X) X
      ∀ (V J C Y : Type) [Fintype V] [Fintype J] [Nonempty J]
      (G : E396LiftGraph V (E396LiftLabel (Q X) J))
      (R₀ : E396LiftLaw G C) (r : ℕ) (H : R₀.Terminal Y D r)
      (U : Finset V) (d : V → Y) (η δ : ℝ),
      H.Fit (Nat.log 2 X) T σ η δ U d →
      ∀ (θ : V → ι → ℚ) (b : V → μ → ℚ) (S : ℕ) (ξ : V → ℝ) (E : ℝ),
      Nonempty (B.Steps G U (H.satisfies d) Subtype.val θ b) →
      G.geometric U Subtype.val ξ E → 0 ≤ E → E ≤ S → 0 < S →
      U.card ≤ X*S → S^(e396_lift_ops_loss j k) ≤ X →
      ∀ x ∈ U, (X:ℝ) ≤ ξ x → e396LiftDen (θ x) ≤ X^m →
      e396LiftDen (b x) ≤ S → (e396LiftDen (θ x))^k ≤ X := by
  obtain ⟨N,hN,hc⟩ := B.exists_clear
  let c := max 4 (max (Fintype.card K) (N^(2*j)))
  let q := 2*k*(1+2*(j+1)^2)
  filter_upwards [hQ.lift_layer hL T hT σ j k m hj hk,
    hQ.lift_height hL T hT c (2*q),
    hQ.lift_length hL T hT] with X he hs hl
  intro D V J C Y _ _ _ G R₀ r H U d η δ hfit θ b S ξ E hB hgeo hE hE' hS hu hsmall x hx hξ hd hb
  obtain ⟨t⟩ := hB
  have hD : 0 < D := hT.trans_le hl.1
  obtain ⟨hs',h1,h2,h3,h4⟩ := e396_lift_ops_budget (N := N) (a := Fintype.card K) hj hD
    (le_max_left 4 _) ((le_max_right _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) hS hsmall hs.2 hE' hu
  exact he V J ι K C Y G R₀ r H U d η δ hfit θ _ N (t.layer hc hj) ξ E hgeo hE
    h1 hN hs' h2 h3 x hx hξ hd _ (e396LiftDen_pos (b x)) (B.valid_den (b x))
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hb) j).trans h4)


                      
end

                  
section
open Finset Filter Topology

variable {α ν β : Type} [Fintype α] [Fintype ν]
  {n k X : ℕ} {ι μ : Fin n → Type} [∀ i, Fintype (ι i)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftDen_project (θ : ν → ℚ) (e : α → ν) :
    e396LiftDen (θ ∘ e) ∣ e396LiftDen θ :=
  lcm_dvd (fun i _ => e396LiftDen_dvd θ (e i))

omit [Fintype ν] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396LiftDen_cover (θ : ν → ℚ) (e : α → ν) (f : ∀ i, ι i → ν)
    (T : Finset (Fin n)) (ht : ∀ a, ∃ i ∈ T, ∃ b, e a = f i b)
    (hX : 0 < X) (h : ∀ i ∈ T, e396LiftDen (θ ∘ f i) ^ (k*(n+1)) ≤ X) :
    e396LiftDen (θ ∘ e)^k ≤ X := by
  let m (i : Fin n) := e396LiftDen (θ ∘ f i)
  have hd : e396LiftDen (θ ∘ e) ∣ ∏ i ∈ T, m i := by
    refine lcm_dvd (fun a _ => ?_)
    obtain ⟨i,hi,b,hb⟩ := ht a
    change (θ (e a)).den ∣ _
    rw [hb]
    exact (e396LiftDen_dvd (θ ∘ f i) b).trans (dvd_prod_of_mem m hi)
  have hm : 0 < ∏ i ∈ T, m i := prod_pos (fun i _ => e396LiftDen_pos _)
  refine (Nat.pow_le_pow_left (Nat.le_of_dvd hm hd) k).trans ?_
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) (Nat.zero_le _)
  rw [←pow_mul,←prod_pow]
  refine le_trans (prod_le_prod (s := T) (g := fun _ => X) h) ?_
  rw [prod_const]
  apply Nat.pow_le_pow_right hX
  exact (card_le_univ T).trans (by rw [Fintype.card_fin];omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_ops_growth (j : Fin n → ℕ) :=
  (n+1)*(1 + ∑ i, e396_lift_ops_loss (j i) 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_lift_ops_power (j : Fin n → ℕ) (k s : ℕ) :=
  k*(n+1) * (e396_lift_ops_growth j)^(n-s)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_ops_growth_pos (j : Fin n → ℕ) : 0 < e396_lift_ops_growth j := by
  unfold e396_lift_ops_growth
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_ops_power_pos (j : Fin n → ℕ) (hk : 0 < k) (s : ℕ) :
    0 < e396_lift_ops_power j k s := by
  have := e396_lift_ops_growth_pos j
  unfold e396_lift_ops_power
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_ops_power_mono (j : Fin n → ℕ) (k : ℕ) {s t : ℕ} (h : s ≤ t) :
    e396_lift_ops_power j k t ≤ e396_lift_ops_power j k s :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (e396_lift_ops_growth_pos j) (by omega))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_ops_power_prev (j : Fin n → ℕ) (k : ℕ) (i : Fin n) :
    e396_lift_ops_loss (j i) (e396_lift_ops_power j k (i.val+1)) * (n+1) ≤
      e396_lift_ops_power j k i.val := by
  have he : e396_lift_ops_power j k i.val =
      e396_lift_ops_power j k (i.val+1) * e396_lift_ops_growth j := by
    unfold e396_lift_ops_power
    rw [show n-i.val = n-(i.val+1)+1 by omega,pow_succ,← mul_assoc]
  have hs : e396_lift_ops_loss (j i) 1 ≤ 1 + ∑ l, e396_lift_ops_loss (j l) 1 :=
    (single_le_sum (f := fun l => e396_lift_ops_loss (j l) 1)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ _)
  rw [he,e396_lift_ops_growth]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs))
  exact le_of_eq (by unfold e396_lift_ops_loss;ring)


variable [∀ i, Fintype (μ i)] {S : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_tower (θ : ν → ℚ) (j : Fin n → ℕ)
    (f : ∀ i, ι i → ν) (e : ∀ i, μ i → ν)
    (hcover : ∀ a, ∃ i, ∃ b, a = f i b)
    (hlower : ∀ i a, ∃ l < i, ∃ b, e i a = f l b)
    (hX : 0 < X) (hS : 0 < S) (hs : S^(e396_lift_ops_power j k 0) ≤ X)
    (h : ∀ i, let p := e396_lift_ops_power j k (i.val+1)
      ∀ s ≥ S, s^(e396_lift_ops_loss (j i) p) ≤ X →
      e396LiftDen (θ ∘ e i) ≤ s → e396LiftDen (θ ∘ f i)^p ≤ X) :
    e396LiftDen θ ^ k ≤ X := by
  have he (i : Fin n) : e396LiftDen (θ ∘ f i)^(e396_lift_ops_power j k (i.val+1)) ≤ X := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      let p := e396_lift_ops_power j k (i.val+1)
      let r := e396_lift_ops_loss (j i) p
      have hr : r*(n+1) ≤ e396_lift_ops_power j k i.val := e396_lift_ops_power_prev j k i
      have h₁ : S^r ≤ X := by
        have hle : r ≤ e396_lift_ops_power j k 0 :=
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)).trans
            (hr.trans (e396_lift_ops_power_mono _ _ (Nat.zero_le _)))
        exact (Nat.pow_le_pow_right hS hle).trans hs
      have h₂ : e396LiftDen (θ ∘ e i)^r ≤ X := by
        refine e396LiftDen_cover θ (e i) f (Iio i) ?_ hX ?_
        · intro a
          obtain ⟨l,hl,b,hb⟩ := hlower i a
          exact ⟨l,mem_Iio.mpr hl,b,hb⟩
        intro l hl
        have hlt : l.val + 1 ≤ i.val := mem_Iio.mp hl
        exact (Nat.pow_le_pow_right (e396LiftDen_pos _)
          (hr.trans (e396_lift_ops_power_mono j k hlt))).trans (ih l (mem_Iio.mp hl))
      refine h i (max S (e396LiftDen (θ ∘ e i))) (le_max_left _ _) ?_ (le_max_right _ _)
      rcases le_total S (e396LiftDen (θ ∘ e i)) with hl|hl
      · rw [max_eq_right hl]
        exact h₂
      rw [max_eq_left hl]
      exact h₁
  refine e396LiftDen_cover θ id f univ ?_ hX ?_
  · intro a
    obtain ⟨i,b,hb⟩ := hcover a
    exact ⟨i,mem_univ i,b,hb⟩
  intro i _
  have hx : k*(n+1) ≤ e396_lift_ops_power j k (i.val+1) := by
    exact Nat.le_mul_of_pos_right _ (pow_pos (e396_lift_ops_growth_pos j) _)
  exact (Nat.pow_le_pow_right (e396LiftDen_pos _) hx).trans (he i)


                      
end

                  
section
open Finset Filter Topology

variable {w : E396Window} {F : w.A} {L R : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    {ν : Type} [Fintype ν] {n : ℕ} {μ ι τ K : Fin n → Type}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ι i)] [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_tower (hQ : w.StableBand F L R Q)
    (hL : w.superScale L) (T : ℕ) (hT : 0 < T) (σ : ℝ)
    (k m : ℕ) (hk : 0 < k) (j : Fin n → ℕ) (hj : ∀ i, 0 < j i)
    (f : ∀ i, ι i → ν) (e : ∀ i, μ i → ν)
    (hcover : ∀ a, ∃ i, ∃ b, a = f i b)
    (hlower : ∀ i a, ∃ l < i, ∃ b, e i a = f l b)
    (B : ∀ i, E396LiftOps (μ i) (ι i) (τ i) (K i) (j i)) :
    ∀ᶠ X in w.base, let D := e396_lift_D T (R X) X
      ∀ (V J C Y : Type) [Fintype V] [Fintype J] [Nonempty J]
      (G : E396LiftGraph V (E396LiftLabel (Q X) J))
      (R₀ : E396LiftLaw G C) (r : ℕ) (H : R₀.Terminal Y D r)
      (U : Finset V) (d : V → Y) (η δ : ℝ),
      H.Fit (Nat.log 2 X) T σ η δ U d →
      ∀ (θ : V → ν → ℚ) (S : ℕ) (ξ : V → ℝ) (E : ℝ),
      (∀ i, Nonempty ((B i).Steps G U (H.satisfies d) Subtype.val
        (fun x => θ x ∘ f i) (fun x => θ x ∘ e i))) →
      G.geometric U Subtype.val ξ E → 0 ≤ E → E ≤ S → 0 < S →
      U.card ≤ X*S → S^(e396_lift_ops_power j k 0) ≤ X →
      ∀ x ∈ U, (X:ℝ) ≤ ξ x → e396LiftDen (θ x) ≤ X^m →
      (e396LiftDen (θ x))^k ≤ X := by

  have he (i : Fin n) := hQ.lift_ops hL T hT σ (j i)
    (e396_lift_ops_power j k (i.val+1)) m (hj i) (e396_lift_ops_power_pos j hk _) (B i)
  filter_upwards [Filter.eventually_all.mpr he,w.cofinal (eventually_gt_atTop 0)] with X hh hX
  intro D V J C Y _ _ _ G R₀ r H U d η δ hfit θ S ξ E hB hgeo hE hE' hS hu hs x hx hξ hd
  refine e396_lift_tower (θ x) j f e hcover hlower hX hS hs ?_
  intro i p s hle hcost hb
  have hd' := (Nat.le_of_dvd (e396LiftDen_pos (θ x)) (e396LiftDen_project (θ x) (f i))).trans hd
  exact hh i V J C Y G R₀ r H U d η δ hfit (fun x => θ x ∘ f i) (fun x => θ x ∘ e i)
    s ξ E (hB i) hgeo hE (hE'.trans (by exact_mod_cast hle)) (hS.trans_le hle)
    (hu.trans (Nat.mul_le_mul_left _ hle)) hcost x hx hξ hd' hb


variable [DecidableEq ν]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_jet_den (hQ : w.StableBand F L R Q)
    (hL : w.superScale L) (T : ℕ) (hT : 0 < T) (σ : ℝ)
    (k m : ℕ) (hk : 0 < k) (j : Fin n → ℕ) (hj : ∀ i, 0 < j i)
    (f : ∀ i, ι i → ν) (e : ∀ i, μ i → ν)
    (hcover : ∀ a, ∃ i, ∃ b, a = f i b)
    (hlower : ∀ i a, ∃ l < i, ∃ b, e i a = f l b)
    (B : ∀ i, E396LiftOps (μ i) (ι i) (τ i) (K i) (j i)) :
    ∀ᶠ X in w.base, let D := e396_lift_D T (R X) X
      ∀ (V J C κ : Type) [Fintype V] [Fintype J] [Nonempty J]
      (G : E396LiftGraph V (E396LiftLabel (Q X) J))
      (R₀ : E396LiftLaw G C) (r : ℕ) (H : R₀.JetSystems ν κ D r)
      (U : Finset V) (d : V → E396Jet ν) (η δ : ℝ),
      H.terminal.Fit (Nat.log 2 X) T σ η δ U d →
      e396_jet_height (Fintype.card ν) H.size ≤ ((X^m : ℕ):ℤ) →
      ∀ (S : ℕ) (ξ : V → ℝ) (E : ℝ),
      (∀ i, Nonempty ((B i).Steps G U (H.terminal.satisfies d) Subtype.val
        (fun x => (d x).coeff ∘ f i) (fun x => (d x).coeff ∘ e i))) →
      G.geometric U Subtype.val ξ E → 0 ≤ E → E ≤ S → 0 < S →
      U.card ≤ X*S → S^(e396_lift_ops_power j k 0) ≤ X →
      ∀ x ∈ U, (X:ℝ) ≤ ξ x →
      (e396LiftDen (d x).coeff)^k ≤ X := by

  filter_upwards [hQ.lift_tower hL T hT σ k m hk j hj f e hcover hlower B] with X he
  intro D V J C κ _ _ _ G R₀ r H U d η δ hfit hsize S ξ E hB hgeo hE hE' hS hu hs x hx hξ
  have hd : (d x).den ≠ 0 ∧ (d x).bound (e396_jet_height (Fintype.card ν) H.size) :=
    hfit.legal x hx
  exact he V J C (E396Jet ν) G R₀ r H.terminal U d η δ hfit (fun x => (d x).coeff) S ξ E
    hB hgeo hE hE' hS hu hs x hx hξ (E396Jet.den_le id hd.1 hd.2 hsize)


                      
end

                  
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {w : E396Window} {d : ℕ} [Nontrivial (Fin d)] {H M B : ℕ → ℕ}
    {P : ℕ → Finset ℕ} {F : w.A}

                                                                     
                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.grid_sampled_limit
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hmass : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (hH : Tendsto H w.base atTop)
    (hF : F ∈ w.tests d (fun L => L=H)) :
    Tendsto (fun X => ∑ p ∈ P X, (p:ℝ)⁻¹ *
      w.avg X (fun n => F.val X (p*n))) w.base
        (𝓝 (w.E (hp.array hw h) * w.E F)) := by
  have : NeZero d := ⟨(Nat.zero_le _ |>.trans_lt (Classical.arbitrary (Fin d)).isLt).ne'⟩
  let T (p X : ℕ) (n : ℤ) := F.val X (p*n)
  obtain ⟨C,hC⟩ := hF.1
  have hc := hp.sample_change hw h T ((abs_nonneg _).trans (hC 0 0))
    (Eventually.of_forall (fun X p _ n => hC X _)) hsize hM
  have ht := (w.limit (hp.array hw h * F)).sub hc
  rw [hp.array_test hw h hmass hH hF,sub_zero] at ht
  refine ht.congr (fun X => ?_)
  have he : (hp.array hw h * F).val X =
      fun n => ∑ p ∈ P X, if (p:ℤ) ∣ n then T p X (n / (p:ℤ)) else 0 := by
    funext n
    change (e396_pcount P X n:ℝ) * F.val X n = _
    have hu : (e396_pcount P X n : ℝ) = ∑ p ∈ P X, if (p:ℤ) ∣ n then (1:ℝ) else 0 :=
      (sum_boole _ _).symm
    rw [hu,sum_mul]
    refine sum_congr rfl fun p _ => ?_
    unfold T
    split
    · rename_i h; rw [one_mul,Int.mul_ediv_cancel' h]
    · rw [zero_mul]
  rw [he,sub_sub_cancel]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.grid_sample_cost (w : E396Window) (F G : w.A) (X p : ℕ) : ℝ :=
  w.avg X (fun n => (F.val X (p*n) - G.val X (p*n))^2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.grid_sample_cost_nonneg (w : E396Window) (F G : w.A) (X p : ℕ) :
    0 ≤ w.grid_sample_cost F G X p :=
  (map_zero (w.avg X)).ge.trans (w.mono X (fun _ => Erdos389Aux.rootSqNonnegative _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.grid_prefix_cost (w : E396Window) (F : w.A)
    (G : ℕ → w.A) (k X p : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), (2:ℝ)^i * w.grid_sample_cost F (G i) X p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.grid_prefix_nonneg (w : E396Window) (F : w.A)
    (G : ℕ → w.A) (k X p : ℕ) : 0 ≤ w.grid_prefix_cost F G k X p :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (w.grid_sample_cost_nonneg _ _ _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.grid_prefix_le (w : E396Window) (F : w.A)
    (G : ℕ → w.A) (k X p i : ℕ) (hi : i ≤ k) :
    (2:ℝ)^i * w.grid_sample_cost F (G i) X p ≤ w.grid_prefix_cost F G k X p :=
  single_le_sum (f := fun j => (2:ℝ)^j * w.grid_sample_cost F (G j) X p)
    (fun _ _ => mul_nonneg (by positivity) (w.grid_sample_cost_nonneg _ _ _ _))
      (mem_range.mpr (Nat.lt_succ_of_le hi))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.PrimeBand.grid_prefix_limit
    (hp : w.PrimeBand P) (hw : w.harmonic B) (h : lowDigitLong id B)
    (hmass : 0 < w.E (hp.array hw h))
    (hsize : Tendsto (fun X => Real.log ((M X:ℝ)+1) / lowDigitHarm X (B X)) w.base (𝓝 0))
    (hM : ∀ᶠ X in w.base, ∀ p ∈ P X, p ≤ M X)
    (hH : Tendsto H w.base atTop) {G : ℕ → w.A}
    (hF : ∀ i : ℕ, F ∈ w.tests d (fun L => L=(fun X => H X^(i+1))))
    (hG : ∀ i : ℕ, G i ∈ w.duals d (fun L => L=(fun X => H X^(i+1)))) (k : ℕ) :
    Tendsto (fun X => ∑ p ∈ P X, (p:ℝ)⁻¹ * w.grid_prefix_cost F G k X p) w.base
      (𝓝 (w.E (hp.array hw h) * ∑ i ∈ range (k+1), (2:ℝ)^i * w.E ((F-G i)^2))) := by
  have he (i : ℕ) := hp.grid_sampled_limit hw h hmass hsize hM
    (tendsto_atTop_mono (fun X => Nat.le_self_pow (Nat.succ_ne_zero i) (H X)) hH)
    (d := d) ((w.tests d _).pow_mem ((w.tests d _).sub_mem (hF i)
      (show G i ∈ w.tests d _ from ⟨w.duals_bdd _ _ _ (hG i),E396Window.approx.mem (hG i)⟩)) 2)
  have ht := tendsto_finsetSum (range (k+1)) (fun i _ => (he i).const_mul ((2:ℝ)^i))
  rw [mul_sum]
  have hl : (∑ i ∈ range (k+1), w.E (hp.array hw h) * ((2:ℝ)^i * w.E ((F-G i)^2))) =
      ∑ i ∈ range (k+1), (2:ℝ)^i * (w.E (hp.array hw h) * w.E ((F-G i)^2)) :=
    sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hl]
  refine ht.congr (fun X => ?_)
  simp only [grid_prefix_cost,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end
end

                
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_prefix_budget (a : ℕ → ℝ)
    (ha : ∀ i, a i < ((1/2:ℝ)^i / 128) / 2^i) (k : ℕ) :
    (∑ i ∈ range (k+1), (2:ℝ)^i * a i) ≤ 1/64 := by
  refine le_trans (sum_le_sum (g := fun i => (1/2:ℝ)^i / 128)
    (fun i _ => (le_div_iff₀' (by positivity)).mp (ha i).le)) ?_
  rw [← sum_div,geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  rw [show (1/2:ℝ)-1 = -(1/2) by norm_num,div_neg,div_div_eq_mul_div,div_one]
  linarith only [show (0:ℝ) ≤ (1/2:ℝ)^(k+1) by positivity]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_prefix_total {A B C m : ℝ} (hm : 0 < m) (hA : 0 < A)
    (hB : B ≤ 2*Real.sqrt A) (hC : C ≤ 1/64) (hu : A ≤ 256*m^2) :
    B + A*C/m < 3*Real.sqrt A := by
  have hh : Real.sqrt A ≤ 16*m := (Real.sqrt_le_iff).mpr ⟨by positivity,by linarith⟩
  have ha : A ≤ Real.sqrt A * (16*m) :=
    (Real.mul_self_sqrt hA.le).ge.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  have he : A*C/m ≤ Real.sqrt A/4 := by
    rw [div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_left hC hA.le,ha]
  linarith only [he,hB,Real.sqrt_pos.mpr hA]

variable {w : E396Window} {d u : ℕ} [Nontrivial (Fin d)] {H : ℕ → ℕ}
    {F : w.A} {G : ℕ → w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Window.grid_total_cost (w : E396Window) (F : w.A)
    (G : ℕ → w.A) (k X p : ℕ) : ℝ :=
  w.dilationLoss F X p + w.grid_prefix_cost F G k X p / ((k:ℝ)+1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.grid_total_nonneg (w : E396Window) (F : w.A)
    (G : ℕ → w.A) (k X p : ℕ) : 0 ≤ w.grid_total_cost F G k X p :=
  (add_nonneg) (w.dilationLoss_nonneg _ _ _) (div_nonneg (w.grid_prefix_nonneg _ _ _ _ _) (by positivity))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.grid_total_small {k X p : ℕ}
    (h : w.grid_total_cost F G k X p ≤ 16/((k:ℝ)+1)) :
    w.dilationLoss F X p ≤ 16/((k:ℝ)+1) ∧
      ∀ i ≤ k, w.grid_sample_cost F (G i) X p ≤ 16 / (2:ℝ)^i := by
  refine ⟨(le_add_of_nonneg_right (div_nonneg (w.grid_prefix_nonneg _ _ _ _ _)
    (by positivity : 0 ≤ (k:ℝ)+1))).trans h,?_⟩
  have hc : w.grid_prefix_cost F G k X p / ((k:ℝ)+1) ≤ 16/((k:ℝ)+1) :=
    (le_add_of_nonneg_left (w.dilationLoss_nonneg _ _ _)).trans h
  have hh := (div_le_div_iff_of_pos_right (by positivity : 0 < (k:ℝ)+1)).mp hc
  intro i hi
  exact (le_div_iff₀' (by positivity)).mpr ((w.grid_prefix_le _ _ _ _ _ i hi).trans hh)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.grid_stage_cost
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B)
    (hG : ∀ i : ℕ, G i ∈ w.duals d (fun L => L=(fun X => H X^(i+1))))
    (he : ∀ i : ℕ, w.E ((F-G i)^2) < ((1/2:ℝ)^i / 128) / 2^i)
    {k a : ℕ} {P : ℕ → Finset ℕ} (hP : w.SuperBand H k a P)
    (hM : ∀ᶠ X in w.base, e396_pmass P X ≤ 256 * ((k:ℝ)+1)^2) :
    ∀ᶠ X in w.base, (∑ p ∈ P X, (p:ℝ)⁻¹ * w.grid_total_cost F G k X p) ≤
      3 * Real.sqrt (w.E (hP.band.array hw e396_B_long)) := by
  have hp := hP.array_pos hw e396_B_long
  have hu := le_of_tendsto (hP.band.mass_tendsto hw e396_B_long) hM
  have hb := hP.band.grid_prefix_limit hw e396_B_long hp hP.size hP.top
    hf.scale.tendsto (fun i => hf.local_mem (i+1) (Nat.succ_pos i)) hG k
  obtain ⟨c,hc,ht⟩ := hP.band.super_stationary_limit hw e396_B_long hp hP.size
    hP.top hf.scale hP.four d u hf.unit hf.mem hf.orth
  have hm := (ht.add (hb.div_const ((k:ℝ)+1))).eventually
    (ge_mem_nhds (e396_grid_prefix_total (by positivity) hp hc
      (e396_grid_prefix_budget (fun i => w.E ((F-G i)^2)) he k) hu))
  simpa only [grid_total_cost,dilationLoss,mul_add,sum_add_distrib,← mul_div_assoc,← sum_div] using hm

end
end

                
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {w : E396Window} {d u : ℕ} [Nontrivial (Fin d)] {H R : ℕ → ℕ}
    {F : w.A} {G : ℕ → w.A} {Q : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.grid_stable_stage
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B)
    (hG : ∀ i : ℕ, G i ∈ w.duals d (fun L => L=(fun X => H X^(i+1))))
    (he : ∀ i : ℕ, w.E ((F-G i)^2) < ((1/2:ℝ)^i / 128) / 2^i) (k : ℕ) :
    ∀ᶠ X in w.base, ∃ R : ℕ, ∃ Q : Finset ℕ, w.StableBandAt F H k X R Q ∧
      ∀ p ∈ Q, ∀ i ≤ k, w.grid_sample_cost F (G i) X p ≤ 16 / (2:ℝ)^i := by
  have hP := hf.scale.select_band k 1 (fun _ => 0)
  have hc := hf.grid_stage_cost hw hG he hP
    (by filter_upwards [w.cofinal (e396_super_primes_mass k)] with X h; exact (h 0).2)
  have h := hP.narrow hw e396_B_long (w.grid_total_cost F G k)
    (w.grid_total_nonneg F G k) hc
  filter_upwards [h,hP.band.prime,hP.powers] with X hu hp hh
  obtain ⟨R,Q,hQ,h1,h2,_,h3,h4⟩ := hu
  have ht (p : ℕ) (hq : p ∈ Q) := E396Window.grid_total_small (h3 p hq).2.2
  exact ⟨R,Q,⟨h1,h2,fun p hq => hp p (hQ hq),fun p hq => (h3 p hq).1,
    fun p hq => (h3 p hq).2.1,fun p hq => hh p (hQ hq),fun p hq => (ht p hq).1,h4⟩,
    fun p hq => (ht p hq).2⟩

                                                                           
                                                                    
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Window.GridStable (w : E396Window) (d : ℕ) (F : w.A)
    (H R : ℕ → ℕ) (Q : ℕ → Finset ℕ) (G : ℕ → w.A) : Prop where
  band : w.StableBand F H R Q
  duals : ∀ i : ℕ, G i ∈ w.duals d (fun L => L=(fun X => H X^(i+1)))
  unit : ∀ i : ℕ, 0 ≤ G i ∧ G i ≤ 1
  close : ∀ i : ℕ, w.E ((F-G i)^2) < ((1/2:ℝ)^i / 128) / 2^i
  sampled : ∀ i : ℕ, ∀ᶠ X in w.base, ∀ p ∈ Q X, w.grid_sample_cost F (G i) X p ≤ 16 / (2:ℝ)^i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.grid_stable
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B) :
    ∃ (R : ℕ → ℕ) (Q : ℕ → Finset ℕ) (G : ℕ → w.A), w.GridStable d F H R Q G := by
  let r (i : ℕ) := ((1/2:ℝ)^i / 128) / 2^i
  have hr (i : ℕ) : 0 < r i / 10 := by unfold r; positivity
  choose G hGe he' using fun i : ℕ => (hf.local_mem (i+1) (Nat.succ_pos i)).2.unit
    (w.duals_bdd d _) hf.unit (Real.sqrt_pos.mpr (hr i))
  have hG (i : ℕ) := (hGe i).1
  have he (i : ℕ) : w.E ((F-G i)^2) < ((1/2:ℝ)^i / 128) / 2^i := by
    refine (he' i).trans_eq ?_
    rw [Real.sq_sqrt (hr i).le]
    unfold r; ring
  let A (k X R : ℕ) (Q : Finset ℕ) := w.StableBandAt F H k X R Q ∧
      ∀ p ∈ Q, ∀ i ≤ k, w.grid_sample_cost F (G i) X p ≤ 16 / (2:ℝ)^i
  obtain ⟨k,hk,h⟩ := w.diagonal (fun k X => ∃ R Q, A k X R Q)
    (hf.grid_stable_stage hw hG he)
  have ht (X : ℕ) : ∃ R Q, (∃ i j, A (k X) X i j) → A (k X) X R Q := by
    by_cases hh : ∃ R Q, A (k X) X R Q
    · obtain ⟨R,Q,hQ⟩ := hh
      exact ⟨R,Q,fun _ => hQ⟩
    exact ⟨0,∅,fun he => (hh he).elim⟩
  choose R Q hr using ht
  have hu := h.mono hr
  refine ⟨R,Q,G,⟨k,hk,hu.mono (fun _ h => h.1)⟩,hG,fun i => (hGe i).2,he,?_⟩
  intro i
  filter_upwards [hu,hk.eventually_ge_atTop i] with X hx hi p hp
  exact hx.2 p hp i hi

end
end

                      
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_affine_stride {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ {P : Finset ℕ} {M L : ℕ},
      N ≤ P.card → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p^(2^Fintype.card ι+2) ≤ M) → M ≤ L →
      ∀ (c b : κ → ℤ), (∀ j, (c j).natAbs * M ≤ L) →
      ∀ (s : κ → Finset ι) (f : κ → Finset ι → ℤ → ℝ),
      (∀ j T n, |f j T n| ≤ 1) → ∀ (n : ℤ) (r : ℕ → ℤ),
      (𝔼 p ∈ P, |e396_grid_stride M p n (r p) (fun x =>
          ∏ j, e396_interval_dual (s j) L (f j) (b j+c j*x))|) < ε := by
  obtain ⟨δ,hδ,T⟩ := e396_grid_product_uniform ι κ Unit hε
  obtain ⟨N,hN⟩ := exists_nat_gt (((Fintype.card ι + 2:ℕ):ℝ)/δ)
  have hn := (div_lt_iff₀' hδ).mp hN
  have hn₀ : 0 < N := by
    exact_mod_cast (show (0:ℝ) < N from lt_trans (by positivity) hN)
  refine ⟨N,hn₀,?_⟩
  intro P M L hP hp hM hL c b hcL s f hf n r
  let Q := P.max' (card_pos.mp (hn₀.trans_le hP))
  have hQ : Q ∈ P := max'_mem _ _
  have hmax : ∀ p ∈ P, p ≤ Q := fun p h => le_max' _ _ h
  have hc : P.card ≤ Q := by
    have hu : P ⊆ Icc 1 Q := fun p h => mem_Icc.mpr ⟨(hp p h).pos,hmax p h⟩
    exact (card_le_card hu).trans (by rw [Nat.card_Icc]; omega)
  have hq := (hp Q hQ).pos
  have hm := (pow_pos hq _).trans_le (hM Q hQ)
  let : NeZero M := ⟨hm.ne'⟩
  let : NeZero L := ⟨(hm.trans_le hL).ne'⟩
  let : ∀ q : P, NeZero q.val := fun q => ⟨(hp q.val q.property).ne_zero⟩
  have hk := hn.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hP.trans hc)) hδ.le)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := e396_grid_stride_params hq (hM Q hQ) le_rfl hδ hk
  let K := Q^(2^Fintype.card ι + 1)
  let : NeZero K := ⟨(by unfold K; positivity : 0 < K).ne'⟩
  let w (q : P) := (P.card:ℝ)⁻¹
  have hc' := hn₀.trans_le hP
  have hs : ∑ q, w q = 1 := by
    simp only [w,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hw (q : P) : w q ≤ δ := by
    unfold w
    rw [inv_le_iff_one_le_mul₀' (by positivity), mul_comm (P.card:ℝ)]
    exact le_trans (by exact_mod_cast (show 1 ≤ Fintype.card ι+2 by omega))
      (hn.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hP) hδ.le))
  have h₅ (j : κ) : ((2*((c j).natAbs*K):ℕ):ℝ) ≤ δ*L := by
    calc
      _ = ((2*K:ℕ):ℝ) * (c j).natAbs := by push_cast; ring
      _ ≤ δ*M*(c j).natAbs := mul_le_mul_of_nonneg_right h₄ (by positivity)
      _ ≤ δ*L := by
        rw [mul_assoc, mul_comm (M:ℝ), ← Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcL j)) hδ.le
  let A (j : κ) : (Unit → ℤ) →+ ℤ :=
    ⟨⟨fun z => c j * z (), by simp⟩, by intros; simp [mul_add]⟩
  have h := T (Q := ↥P) (d := Subtype.val) (L := fun _ => L) (C := fun j => (c j).natAbs * K)
    w (fun _ => by unfold w; positivity) hs hw
    (fun q _ => ((r q.val-n:ℤ):ZMod q.val)) (fun q => hp q.val q.property)
    Subtype.val_injective hq (fun q => hmax q.val q.property) h₁ h₂ h₃ h₅
    s A (fun j => b j + c j * n) f (fun j t _ y => hf j t y)
    (fun j z => by
      change |c j * ((z ()).val:ℤ)| ≤ (((c j).natAbs*K:ℕ):ℤ)
      rw [abs_mul, Nat.abs_cast, Nat.cast_mul, Int.natCast_natAbs]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (z ()).isLt.le) (abs_nonneg _))
  rw [Finset.expect_eq_sum_div_card,← Finset.sum_coe_sort P,div_eq_inv_mul,mul_sum]
  have he (j : κ) (z : Unit → ℤ) :
      b j + c j * (n + e396_grid_take_one z) = b j + c j * n + A j z := by
    rw [mul_add, ← add_assoc]
    rfl
  simp only [e396_grid_stride_eq,he]
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_affine_interval {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ {P : Finset ℕ} {M L : ℕ},
      N ≤ P.card → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p^(2^Fintype.card ι+2) ≤ M) → M ≤ L →
      ∀ (c b : κ → ℤ), (∀ j, (c j).natAbs * M ≤ L) →
      ∀ (s : κ → Finset ι) (f : κ → Finset ι → ℤ → ℝ),
      (∀ j T n, |f j T n| ≤ 1) → ∀ (n : ℤ) (r : ℕ → ℤ),
      (𝔼 p ∈ P, |e396_grid_interval_diff M p n (r p) (fun x =>
          ∏ j, e396_interval_dual (s j) L (f j) (b j+c j*x))|) < ε := by
  obtain ⟨N,hn,T⟩ := e396_grid_affine_stride ι κ (half_pos hε)
  refine ⟨N,hn,?_⟩
  intro P M L hP hp hM hL c b hcL s f hf n r
  obtain ⟨q,hq⟩ := card_pos.mp (hn.trans_le hP)
  have hm := (pow_pos (hp q hq).pos _).trans_le (hM q hq)
  let : NeZero M := ⟨hm.ne'⟩
  have h₁ := T hP hp hM hL c b hcL s f hf n r
  have h₂ := T hP hp hM hL c b hcL (fun _ => ∅) (fun _ _ _ => 0) (by simp) n r
  simp only [e396_grid_empty_test (hm.trans_le hL), prod_const_one] at h₂
  refine lt_of_le_of_lt ?_ ((add_lt_add h₁ h₂).trans_eq (add_halves ε))
  rw [← expect_add_distrib]
  refine expect_le_expect fun p h => ?_
  let : NeZero p := ⟨(hp p h).ne_zero⟩
  refine e396_grid_interval_diff_le _ _ _ _ _ (fun b => ?_)
  rw [Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => e396_dual_le_one _ _ _ (hf j) _)

end
end

                       
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {w : E396Window} {d : ℕ} [Nonempty (Fin d)] {L : ℕ → ℕ} {F : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.grid_pattern_uniform (hF : F ∈ w.duals d (fun a => a=L))
    (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ (X M : ℕ) (P : Finset ℕ),
      N ≤ P.card → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p^(2^d+2) ≤ M) → M ≤ L X →
      ∀ (c b : Fin t → ℤ), (∀ j, (c j).natAbs * M ≤ L X) →
      ∀ (n : ℤ) (r : ℕ → ℤ),
      (𝔼 p ∈ P, e396_grid_gap M p n (r p) (fun y => ∏ i, F.val X (b i + c i * y))) < ε := by
  obtain ⟨J,κ,fJ,fκ,nκ,a,s,f,hf,he⟩ := E396Window.grid_represented hF
  let A (j : Fin t → J) := ∏ i, a (j i)
  let C := ∑ j, |A j|
  have hC : 0 ≤ C := by unfold C; positivity
  let η := ε/(2*(C+1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,hN,T⟩ := e396_grid_affine_stride (Fin d) (Fin t × κ) hη
  obtain ⟨N',hN',T'⟩ := e396_grid_affine_interval (Fin d) (Fin t × κ) hη
  refine ⟨N+N',by omega,?_⟩
  intro X M P hP hp hM hL c b hcL n r
  have hn : N ≤ P.card := by omega
  have hn' : N' ≤ P.card := by omega
  obtain ⟨q,hq⟩ := card_pos.mp (hN.trans_le hn)
  have hl := ((pow_pos (hp q hq).pos _).trans_le (hM q hq)).trans_le hL
  let S (j : Fin t → J) (i : Fin t × κ) := s (j i.1) i.2
  let W (j : Fin t → J) (i : Fin t × κ) := f X (j i.1) i.2
  let G (j : Fin t → J) (y : ℤ) := ∏ i, e396_interval_dual (S j i) (L X) (W j i) (b i.1+c i.1*y)
  have he' : (fun y : ℤ => ∏ i, F.val X (b i + c i * y)) = fun y => ∑ j, A j * G j y := by
    funext y
    simp only [he X hl]
    rw [Finset.prod_univ_sum,Fintype.piFinset_univ]
    refine sum_congr rfl fun j _ => ?_
    rw [prod_mul_distrib]
    simp only [A,G,S,W,Fintype.prod_prod_type]
  have hu : ∀ p ∈ P, p^(2^Fintype.card (Fin d)+2) ≤ M := by simpa using hM
  have hg (j : Fin t → J) : (𝔼 p ∈ P, e396_grid_gap M p n (r p) (G j)) ≤ 2*η := by
    unfold e396_grid_gap
    rw [expect_add_distrib,two_mul]
    exact add_le_add (T hn hp hu hL (fun i => c i.1) (fun i => b i.1)
      (fun i => hcL i.1) (S j) (W j) (fun i => hf X (j i.1) i.2) n r).le
      (T' hn' hp hu hL (fun i => c i.1) (fun i => b i.1)
      (fun i => hcL i.1) (S j) (W j) (fun i => hf X (j i.1) i.2) n r).le
  rw [he']
  refine lt_of_le_of_lt (expect_le_expect (fun p _ => e396_grid_gap_linear M p n (r p) A G)) ?_
  rw [expect_sum_comm]
  simp only [← Finset.mul_expect]
  refine lt_of_le_of_lt (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hg j) (abs_nonneg _))) ?_
  rw [← sum_mul]
  change C * (2*η) < ε
  calc
    _ < (C+1)*(2*η) := mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    _ = ε := by unfold η; field_simp

end
end

                  
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {w : E396Window} {d : ℕ} [Nonempty (Fin d)] {H R : ℕ → ℕ}
    {F V : w.A} {G : ℕ → w.A} {Q : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.grid_dilationLoss_bound (w : E396Window) (F V : w.A) (X p : ℕ) :
    w.dilationLoss V X p ≤ 3 * (w.dilationLoss F X p + w.grid_sample_cost F V X p +
      w.avg X (((F-V)^2 : w.A).val X)) := by
  unfold dilationLoss grid_sample_cost
  rw [← map_add, ← map_add, ← smul_eq_mul, ← map_smul]
  apply w.mono
  intro n
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.pow_apply, Pi.sub_apply,
    Subalgebra.coe_sub, Subalgebra.coe_pow]
  generalize V.val X (↑p*n) = a
  generalize V.val X n = b
  generalize F.val X (↑p*n) = c
  generalize F.val X n = d
  nlinarith only [Erdos389Aux.rootSqNonnegative ((a-c)-(c-d)),Erdos389Aux.rootSqNonnegative ((a-c)-(d-b)),Erdos389Aux.rootSqNonnegative ((c-d)-(d-b))]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBandAt.grid_rep {k j X S : ℕ} {P : Finset ℕ}
    (h : w.StableBandAt F H k X S P) (hX : 0 < Nat.log 2 X) (hk : 8*(j+1) ≤ k)
    (hv : w.avg X (((F-V)^2 : w.A).val X) ≤ 1 / ((j:ℝ)+1))
    (hs : ∀ p ∈ P, w.grid_sample_cost F V X p ≤ 1 / ((j:ℝ)+1)) :
    w.StableBandAt V H j X S P := by
  have hS := (pow_pos hX _).trans_le h.low
  refine ⟨(Nat.pow_le_pow_right hX (by omega)).trans h.low,
    (Nat.pow_le_pow_right hS (by omega)).trans h.power,h.prime,h.level,h.close,
    fun p hp => (Nat.pow_le_pow_right (h.prime p hp).pos (by omega)).trans (h.top p hp),
    fun p hp => ?_,h.many⟩
  have h₀ : 16/((k:ℝ)+1) ≤ 2/((j:ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hk' : (8:ℝ)*(j+1) ≤ k := by exact_mod_cast hk
    linarith
  refine (w.grid_dilationLoss_bound F V X p).trans ?_
  have h₁ := (h.cost p hp).trans h₀
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ (hs p hp)) hv)
    (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [← add_div,← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_rate (j : ℕ) :
    16 / (2:ℝ)^(j+4) ≤ 1 / ((j:ℝ)+1) ∧
      ((1/2:ℝ)^(j+4)/128)/2^(j+4) ≤ 1/((j:ℝ)+1) := by
  have h : (j:ℝ)+1 ≤ (2:ℝ)^j := by exact_mod_cast (Nat.lt_two_pow_self (n := j))
  have hs : 16 / (2:ℝ)^(j+4) ≤ 1 / ((j:ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    linarith
  refine ⟨hs,le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hs⟩
  have h' := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := j+4)
  linarith

end
end

               
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

                                                                            
                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_affine_law (d U L t : ℕ) (ε : ℝ) (V : ℤ → ℝ) : Prop :=
  ∀ (M : ℕ) (P : Finset ℕ),
      U ≤ P.card → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p^(2^d+2) ≤ M) → M ≤ L →
      ∀ (c b : Fin t → ℤ), (∀ j, (c j).natAbs * M ≤ L) →
      ∀ (n : ℤ) (r : ℕ → ℤ),
      (𝔼 p ∈ P, e396_grid_gap M p n (r p) (fun y => ∏ i, V (b i + c i * y))) < ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_affine_law.mono {d U U' L L' t : ℕ} {ε ε' : ℝ} {V : ℤ → ℝ}
    (h : e396_grid_affine_law d U L t ε V) (hu : U ≤ U') (hl : L' ≤ L) (he : ε ≤ ε') :
    e396_grid_affine_law d U' L' t ε' V := by
  intro M P hP hp hM hL c b hc n r
  exact lt_of_lt_of_le (h M P (hu.trans hP) hp hM (hL.trans hl) c b
    (fun j => (hc j).trans hl) n r) he

variable {w : E396Window} {d : ℕ} [Nonempty (Fin d)] {H R U : ℕ → ℕ}
    {F V : w.A} {G : ℕ → w.A} {Q : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.GridStable.stage (h : w.GridStable d F H R Q G)
    (hu : Tendsto U w.base atTop) (j : ℕ) :
    ∀ᶠ X in w.base, w.StableBandAt (G (j+4)) H j X (R X) (Q X) ∧
      w.avg X (((F-G (j+4))^2 : w.A).val X) < 1 / ((j:ℝ)+1) ∧
      ∀ t ∈ range (j+1), e396_grid_affine_law d (U X) (H X^(j+4+1)) t
        (1/((j:ℝ)+1)) ((G (j+4)).val X) := by
  obtain ⟨k,hk,hb⟩ := h.band.good
  have hd := (h.close (j+4)).trans_le (e396_grid_rate j).2
  have hL : ∀ t ∈ range (j+1), ∀ᶠ X in w.base,
      e396_grid_affine_law d (U X) (H X^(j+4+1)) t (1/((j:ℝ)+1)) ((G (j+4)).val X) := by
    intro t _
    obtain ⟨N,_,hN⟩ := E396Window.grid_pattern_uniform (h.duals (j+4)) t
      (show 0 < 1/((j:ℝ)+1) by positivity)
    filter_upwards [hu.eventually_ge_atTop N] with X hn M P hP
    exact hN X M P (hn.trans hP)
  filter_upwards [hb,hk.eventually_ge_atTop (8*(j+1)),
    w.cofinal (e396_tendsto_log.eventually_gt_atTop 0),
    (w.limit _).eventually (gt_mem_nhds hd),h.sampled (j+4),
    (Finset.eventually_all (range (j+1))).mpr hL] with X hs ht hx hv hp hl
  exact ⟨hs.grid_rep hx ht hv.le (fun p hh => (hp p hh).trans (e396_grid_rate j).1),hv,hl⟩

end
end

                        
section
open Finset Function Filter Topology
open scoped BigOperators Classical

section

variable {w : E396Window} {d u : ℕ} [Nonempty (Fin d)] {H R U : ℕ → ℕ}
    {F V : w.A} {G : ℕ → w.A} {Q : ℕ → Finset ℕ}

omit [Nonempty (Fin d)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.grid_change
    (hf : w.SuperProjection d u H F) (hv : 0 ≤ V ∧ V ≤ 1) (he : w.E ((F-V)^2) = 0) :
    w.SuperProjection d u H V := by
  refine ⟨hf.scale,hf.slow,hv,fun a ha => (E396Window.isEstimator.of_null
    (w.test_closed _ (w.duals_bdd d _)) (hf.local_mem a ha) hv he).1,?_,?_⟩
  · intro z hz
    have hu := hf.orth z hz
    rw [sub_mul,map_sub,E396Window.null_pair he] at hu
    rwa [sub_mul,map_sub]
  · have hu := hf.positive
    rw [mul_comm _ F,E396Window.null_pair he,mul_comm V] at hu
    exact hu

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.GridPatterns (w : E396Window) (d : ℕ) (H U : ℕ → ℕ) (V : w.A) : Prop :=
  ∀ (a t : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ X in w.base,
    e396_grid_affine_law d (U X) (H X^a) t ε (V.val X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.GridStable.representative (h : w.GridStable d F H R Q G)
    (hf : w.SuperProjection d u H F) (hu : Tendsto U w.base atTop) :
    ∃ V : w.A, w.E ((F-V)^2) = 0 ∧ w.SuperProjection d u H V ∧ w.StableBand V H R Q ∧
      w.GridPatterns d H U V := by
  obtain ⟨k,hk,hg⟩ := w.diagonal _ (h.stage hu)
  let A (j : ℕ) := G (j+4)
  have ha (j : ℕ) : 0 ≤ A j ∧ A j ≤ 1 := h.unit (j+4)
  let V := w.piece A ha k
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn : w.E ((F-V)^2) = 0 :=
    w.piece_eq F A ha k e he hk (hg.mono fun _ hx => hx.2.1)
  refine ⟨V,hn,hf.grid_change (w.piece_unit A ha k) hn,⟨k,hk,?_⟩,?_⟩
  · filter_upwards [hg] with X hx
    have hh := hx.1
    exact ⟨hh.low,hh.power,hh.prime,hh.level,hh.close,hh.top,hh.cost,hh.many⟩
  intro a t ε hε
  filter_upwards [hg,hk.eventually_ge_atTop a,hk.eventually_ge_atTop t,
    (he.comp hk).eventually (gt_mem_nhds hε),hf.scale.tendsto.eventually_gt_atTop 0]
    with X hx ha ht he' hH
  exact (hx.2.2 t (mem_range.mpr (Nat.lt_succ_of_le ht))).mono le_rfl
    (Nat.pow_le_pow_right hH (by omega)) he'.le

end

section

variable {w : E396Window} {d u : ℕ} [Nontrivial (Fin d)] {H U : ℕ → ℕ} {F : w.A}

                                                                     
                                                                   
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.grid_representative
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B)
    (hu : Tendsto U w.base atTop) :
    ∃ (R : ℕ → ℕ) (Q : ℕ → Finset ℕ) (V : w.A), w.E ((F-V)^2) = 0 ∧
      w.SuperProjection d u H V ∧ w.StableBand V H R Q ∧ w.GridPatterns d H U V := by
  obtain ⟨R,Q,G,h⟩ := hf.grid_stable hw
  exact ⟨R,Q,h.representative hf hu⟩

end
end
