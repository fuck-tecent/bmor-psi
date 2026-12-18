import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridCheck

section
open PrimeGap186
namespace Physical186.SourceCertificate.Symbols
open Jets
noncomputable section

variable {p : RankData} {b : Fin 6} {q : ℕ} {xs : List Piece} {limit : ℕ}

theorem low_inner_coarse (ctx : LowSetup b q) (hi : 2≤b.val)
    (hs : Schedule (endRadial b q) [1] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, Physical186.Coarse.checkJetQuote (lowFamily b q) (group (lowFace b q)) x=true)
    (hc : rankInnerUnit (totalBound xs) ≤ limit) :
    innerAmount b q/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts ((lowFamily b q).views N) (endRadial b q)
      (price (faceV (lowW b q 39) 2)) 108 xs :=
    fun x h => Physical186.Coarse.jetVerifiedQuote (low_bounded ctx.hk ctx.he)
      (lowFace_valid (ctx.rad39 hi) ctx.hn) (hx x h)
  refine jetInnerUnits ((low_inner_bound ctx.hk hi ctx.he).trans ?_) hc
  rw [jet_inner_eq (lowFamily b q) (by decide : 1<4) b hi ctx.hn (low_supported b q 39 (ctx.rad39 hi) le_rfl)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ht.bound hs) (sq_nonneg _))
    (div_nonneg (by norm_num) (mul_nonneg mesh_pos.le zLower_pos.le))

theorem low_root_coarse (ctx : LowSetup b q) (ho : b.val<2)
    (hs : Schedule (endRadial b q) [1] (jetTarget 40) xs)
    (hx : ∀ x ∈ xs, Physical186.Coarse.checkJetQuote (lowFamily b q) (group (lowRoot b q)) x=true)
    (hc : rankRootUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).1/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts ((lowFamily b q).views N) (endRadial b q)
      (price (plainPrice (lowW b q 40) outerTable)) 144 xs :=
    fun x h => Physical186.Coarse.jetVerifiedQuote (low_bounded ctx.hk ctx.he)
      (lowRoot_valid (ctx.rad40 ho) ctx.hn) (hx x h)
  refine jetRootUnits ((low_outer_bound ctx.hk ho ctx.he).1.trans ?_) hc
  rw [jet_root_eq (lowFamily b q) (by decide : 1<4) ctx.hn (low_supported b q 40 (ctx.rad40 ho) le_rfl)]
  exact mul_le_mul_of_nonneg_left (ht.bound hs) (by norm_num)

theorem low_outer_coarse (ctx : LowSetup b q) (ho : b.val<2)
    (hs : Schedule (endRadial b q) [0,1] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, Physical186.Coarse.checkJetQuote (lowFamily b q)
      (group (erasedJets (lowFamily b q) b (radialInput b q 40))) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  have hf := low_bounded ctx.hk ctx.he
  have ht : Receipts ((lowFamily b q).views N) (endRadial b q)
      (fun y r => 10^10*price
        (combined (erasedV (jetDensity (lowFamily b q) (lowW b q 40))) b) y r) 164 xs :=
    fun x h => Physical186.Coarse.jetVerifiedQuote hf
      (erasedJets_valid hf (lowTable (ctx.rad40 ho)) b ctx.hn) (hx x h)
  refine jetOuterUnits ((low_outer_bound ctx.hk ho ctx.he).2.trans ?_) hc
  rw [jet_outer_eq (lowFamily b q) (by decide : 1<4) b ctx.hn (low_supported b q 40 (ctx.rad40 ho) le_rfl)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (required_descaled (ht.bound hs)) (sq_nonneg _)) (div_nonneg (by norm_num) zLower_pos.le)

theorem high_inner_coarse (ctx : HighSetup b q) (hi : 2≤b.val)
    (hl : rankMaskFirst b 39≤rankMaskEnd b)
    (hs : Schedule (rankMaskEnd b) [3] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, Physical186.Coarse.checkJetQuote (highFamily b) (group (binaryFace b)) x=true)
    (hc : rankInnerUnit (totalBound xs) ≤ limit) :
    innerAmount b q/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts ((highFamily b).views N) (rankMaskEnd b)
      (price (faceV (physicalSourceRadialMask b q 39) 2)) 108 xs :=
    fun x h => Physical186.Coarse.jetVerifiedQuote (high_bounded b ctx.he)
      (binaryFace_valid ctx.hq ctx.nonlow ctx.hn hl) (hx x h)
  refine jetInnerUnits ((high_inner_bound ctx.hk ctx.he).trans ?_) hc
  rw [jet_inner_eq (highFamily b) (by decide : 3<4) b hi ctx.hn (mask_supported b q 39 le_rfl)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ht.bound hs) (sq_nonneg _))
    (div_nonneg (by norm_num) (mul_nonneg mesh_pos.le zLower_pos.le))

theorem high_root_coarse (ctx : HighSetup b q) (hl : rankMaskFirst b 40≤rankMaskEnd b)
    (hs : Schedule (rankMaskEnd b) [3] (jetTarget 40) xs)
    (hx : ∀ x ∈ xs, Physical186.Coarse.checkJetQuote (highFamily b) (group (binaryRoot b)) x=true)
    (hc : rankRootUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).1/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts ((highFamily b).views N) (rankMaskEnd b)
      (price (plainPrice (physicalSourceRadialMask b q 40) outerTable)) 144 xs :=
    fun x h => Physical186.Coarse.jetVerifiedQuote (high_bounded b ctx.he)
      (binaryRoot_valid ctx.hq ctx.nonlow ctx.hn hl) (hx x h)
  refine jetRootUnits ((high_outer_bound ctx.hk ctx.he).1.trans ?_) hc
  rw [jet_root_eq (highFamily b) (by decide : 3<4) ctx.hn (mask_supported b q 40 le_rfl)]
  exact mul_le_mul_of_nonneg_left (ht.bound hs) (by norm_num)

theorem high_outer_coarse (ctx : HighSetup b q)
    (hs : Schedule (rankMaskEnd b) [0,1,2,3] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, Physical186.Coarse.checkJetQuote (highFamily b)
      (group (erasedJets (highFamily b) b (highWindow b))) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  have hf := high_bounded b ctx.he
  have ht : Receipts ((highFamily b).views N) (rankMaskEnd b)
      (fun y r => 10^10*price (combined (erasedV (jetDensity (highFamily b)
        (physicalSourceRadialMask b q 40))) b) y r) 164 xs :=
    fun x h => Physical186.Coarse.jetVerifiedQuote hf
      (erasedJets_valid hf (highTable ctx.hq ctx.nonlow) b ctx.hn) (hx x h)
  refine jetOuterUnits ((high_outer_bound ctx.hk ctx.he).2.trans ?_) hc
  rw [jet_outer_eq (highFamily b) (by decide : 3<4) b ctx.hn (mask_supported b q 40 le_rfl)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (required_descaled (ht.bound hs)) (sq_nonneg _)) (div_nonneg (by norm_num) zLower_pos.le)

theorem palm_inner_coarse (ctx : PalmSetup p b q)
    (hi : 2≤b.val) (hl : rankMaskFirst b 39≤rankMaskEnd b)
    (hs : Schedule (rankMaskEnd b) [3] (palmTarget 39) xs)
    (hx : ∀ x ∈ xs, Physical186.Coarse.checkPalmQuote p (group (binaryFace b)) x=true)
    (hc : rankInnerUnit (totalBound xs) ≤ limit) :
    innerAmount b q/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts p.fullFeed (rankMaskEnd b)
      (price (faceV (physicalSourceRadialMask b q 39) 2)) 108 xs :=
    fun x h => Physical186.Coarse.palmVerifiedQuote ctx.hr ctx.ho ctx.hb ctx.ha
      (binaryFace_valid ctx.hq ctx.nonlow ctx.hn hl) (hx x h)
  refine rankInnerUnits ctx.hk ctx.hr ctx.ho ?_ hc
  rw [palm_inner_eq p b hi ctx.hn (mask_supported b q 39 le_rfl)]
  exact mul_le_mul_of_nonneg_left (ht.bound hs) (sq_nonneg _)

theorem palm_root_coarse (ctx : PalmSetup p b q)
    (hl : rankMaskFirst b 40≤rankMaskEnd b)
    (hs : Schedule (rankMaskEnd b) [3] (palmTarget 40) xs)
    (hx : ∀ x ∈ xs, Physical186.Coarse.checkPalmQuote p (group (binaryRoot b)) x=true)
    (hc : rankRootUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).1/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts p.fullFeed (rankMaskEnd b)
      (price (plainPrice (physicalSourceRadialMask b q 40) outerTable)) 144 xs :=
    fun x h => Physical186.Coarse.palmVerifiedQuote ctx.hr ctx.ho ctx.hb ctx.ha
      (binaryRoot_valid ctx.hq ctx.nonlow ctx.hn hl) (hx x h)
  refine rankRootUnits ctx.hk ctx.hr ctx.ho ?_ hc
  rw [palm_root_eq p ctx.hn (mask_supported b q 40 le_rfl)]
  exact ht.bound hs

theorem palm_outer_coarse (ctx : PalmSetup p b q)
    (hl : rankMaskFirst b 40≤rankMaskEnd b)
    (hs : Schedule (rankMaskEnd b) [0,1,2,3] (palmTarget 39) xs)
    (hx : ∀ x ∈ xs, Physical186.Coarse.checkPalmQuote p (group (erasedPalm p b)) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts p.fullFeed (rankMaskEnd b)
      (fun y r => 10^10*price
        (combined (p.outerRadial (physicalSourceRadialMask b q 40)) b) y r) 164 xs :=
    fun x h => Physical186.Coarse.palmVerifiedQuote ctx.hr ctx.ho ctx.hb ctx.ha
      (erasedPalm_valid ctx.hr ctx.ho ctx.hq ctx.nonlow ctx.hn hl) (hx x h)
  refine rankOuterUnits ctx.hk ctx.hr ctx.ho ?_ hc
  rw [palm_outer_eq p b ctx.hn (mask_supported b q 40 le_rfl)]
  exact mul_le_mul_of_nonneg_left (required_descaled (ht.bound hs)) (sq_nonneg _)

end
end Physical186.SourceCertificate.Symbols


open PrimeGap186
namespace Physical186.SourceCertificate.AngleSum
open PackedNat Symbols Jets
noncomputable section

variable {p : RankData} {b : Fin 6} {q : ℕ} {xs : List Piece} {limit : ℕ}
theorem merged_low_outer_coarse {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (ctx : LowSetup b q) (ho : b.val<2) {f : Family} (hf : f = lowFamily b q)
    {corr : ℕ → ℕ} (hr : ∀ k≤f.channels,corr k = priceCorr (pairCorr (radialInput b q 40) (f.raw k)))
    (hs : Schedule (endRadial b q) [0,1] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, Physical186.Coarse.checkJetQuote f (group (mergedJets t f b corr)) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  subst f
  have hf := low_bounded ctx.hk ctx.he
  have ht' : Receipts ((lowFamily b q).views N) (endRadial b q)
      (fun y r => 10^10*price (combined (erasedV (jetDensity (lowFamily b q) (lowW b q 40))) b) y r) 164 xs :=
    fun x h => Physical186.Coarse.jetVerifiedQuote hf (mergedJets_valid ht hf (lowTable (ctx.rad40 ho)) hr b ctx.hn) (hx x h)
  refine jetOuterUnits ((low_outer_bound ctx.hk ho ctx.he).2.trans ?_) hc
  rw [jet_outer_eq (lowFamily b q) (by decide : 1<4) b ctx.hn (low_supported b q 40 (ctx.rad40 ho) le_rfl)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (required_descaled (ht'.bound hs)) (sq_nonneg _)) (div_nonneg (by norm_num) zLower_pos.le)

theorem merged_high_outer_coarse {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (ctx : HighSetup b q) {f : Family} (hf : f = highFamily b)
    {corr : ℕ → ℕ} (hr : ∀ k≤f.channels,corr k = priceCorr (pairCorr (highWindow b) (f.raw k)))
    (hs : Schedule (rankMaskEnd b) [0,1,2,3] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, Physical186.Coarse.checkJetQuote f (group (mergedJets t f b corr)) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  subst f
  have hf := high_bounded b ctx.he
  have ht' : Receipts ((highFamily b).views N) (rankMaskEnd b)
      (fun y r => 10^10*price (combined (erasedV (jetDensity (highFamily b)
        (physicalSourceRadialMask b q 40))) b) y r) 164 xs :=
    fun x h => Physical186.Coarse.jetVerifiedQuote hf (mergedJets_valid ht hf (highTable ctx.hq ctx.nonlow) hr b ctx.hn) (hx x h)
  refine jetOuterUnits ((high_outer_bound ctx.hk ctx.he).2.trans ?_) hc
  rw [jet_outer_eq (highFamily b) (by decide : 3<4) b ctx.hn (mask_supported b q 40 le_rfl)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (required_descaled (ht'.bound hs)) (sq_nonneg _)) (div_nonneg (by norm_num) zLower_pos.le)

theorem merged_palm_outer_coarse {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (ctx : PalmSetup p b q) (hl : rankMaskFirst b 40≤rankMaskEnd b)
    {corr : ℕ → ℕ} (hc : ∀ k≤3,corr k = palmCorr p b k)
    {xs : List Piece} {limit : ℕ}
    (hs : Schedule (rankMaskEnd b) [0,1,2,3] (palmTarget 39) xs)
    (hx : ∀ x ∈ xs, Physical186.Coarse.checkPalmQuote p (group (mergedPalm t b corr)) x=true)
    (hc' : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  have ht' : Receipts p.fullFeed (rankMaskEnd b)
      (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask b q 40)) b) y r) 164 xs :=
    fun x h => Physical186.Coarse.palmVerifiedQuote ctx.hr ctx.ho ctx.hb ctx.ha (mergedPalm_valid ht ctx hl hc) (hx x h)
  refine rankOuterUnits ctx.hk ctx.hr ctx.ho ?_ hc'
  rw [palm_outer_eq p b ctx.hn (mask_supported b q 40 le_rfl)]
  exact mul_le_mul_of_nonneg_left (required_descaled (ht'.bound hs)) (sq_nonneg _)

theorem low_coarse {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (ctx : LowSetup b q) (ho : b.val<2)
    (hs : Schedule (endRadial b q) [0,1] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, Physical186.Coarse.checkJetQuote (lowFamily b q) (group (low t b q)) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 :=
  merged_low_outer_coarse ht ctx ho rfl (fun k _ => memoMark_eq _ k) hs hx hc

theorem high_coarse {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    (ctx : HighSetup b q)
    (hs : Schedule (rankMaskEnd b) [0,1,2,3] (jetTarget 39) xs)
    (hx : ∀ x ∈ xs, Physical186.Coarse.checkJetQuote (highFamily b) (group (high t b)) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 :=
  merged_high_outer_coarse ht ctx rfl (fun k _ => memoMark_eq _ k) hs hx hc

theorem palm_coarse {t : FaceTable} (ht : ∀ s u v,t s u v=fullSigns s u v)
    {p : RankData} (ctx : PalmSetup p b q) (hl : rankMaskFirst b 40≤rankMaskEnd b)
    (hs : Schedule (rankMaskEnd b) [0,1,2,3] (palmTarget 39) xs)
    (hx : ∀ x ∈ xs, Physical186.Coarse.checkPalmQuote p (group (palm t p b)) x=true)
    (hc : rankOuterUnit (totalBound xs) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 :=
  merged_palm_outer_coarse ht ctx hl (fun _ _ => rfl) hs hx hc
end
end Physical186.SourceCertificate.AngleSum
end

section
section
namespace Physical186.Coarse.Store
open PackedNat

def fields (c : Cell) : ℕ → ℕ
  | 0 => c.info.first
  | 1 => c.info.length
  | 2 => c.info.degree
  | 3 => c.info.mass
  | 4 => c.info.loss
  | 5 => c.data.mass
  | 6 => c.data.loss
  | _ => c.ok.toNat

def width (m : ℕ) := 640*8+10240+blockWidth*m

def record (c : Cell) : ℕ :=
  append 640 8 (packTree 640 (fields c) 0 8) (append 10240 1 c.info.variation c.data.packed)

def extra (m : ℕ) (c : Cell) : ℕ :=
  let tails := (List.range 8).map (fun j => fields c j >>> 640)
  (c.info.variation >>> 10240) + (c.data.packed >>> (blockWidth*m)) + tails.sum

def batch (m : ℕ) (cells : List Cell) : ℕ :=
  let a := fun i => (cells[i]?).getD Cell.missing
  append (width m) cells.length (packTree (width m) (fun i => record (a i)) 0 cells.length)
    ((cells.map (extra m)).sum)

def decode (w : ℕ) : Cell :=
  let a := get 640 w
  let y := w >>> (640*8)
  ⟨⟨a 0,a 1,a 2,a 3,a 4,get 10240 y 0⟩,⟨y >>> 10240,a 5,a 6⟩,decide (a 7 = 1)⟩

def getCell (m count B : ℕ) (source : ℕ → Cell) (i : ℕ) : Cell :=
  if i<count ∧ B >>> (width m*count)=0 then decode (get (width m) B i)
  else source i

end Physical186.Coarse.Store


namespace Physical186.Coarse.Store
open PackedNat

theorem sum_nonnegative {α : Type} {l : List α} {f : α → ℕ}
    (h : (l.map f).sum = 0) {a : α} (ha : a ∈ l) : f a = 0 := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [List.map_cons,List.sum_cons] at h
    rcases List.mem_cons.mp ha with rfl|hl
    · exact (Nat.add_eq_zero_iff.mp h).1
    · exact ih (Nat.add_eq_zero_iff.mp h).2 hl

theorem shifted_zero {x w : ℕ} (h : x >>> w = 0) : x<2^w := by
  rw [Nat.shiftRight_eq_div_pow] at h
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp
    (show x/2^w<1 from Nat.lt_one_iff.mpr h) |>.trans_eq (Nat.one_mul _)

theorem app_top {w n x y : ℕ} (h : x < 2^(w*n)) :
    append w n x y >>> (w*n) = y := by
  rw [append,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt h,Nat.zero_add]

theorem app_lt {w n x y k : ℕ} (h : x < 2^(w*n)) (h' : y < 2^k) :
    append w n x y < 2^(w*n+k) := by
  rw [append,Nat.shiftLeft_eq,pow_add]
  calc
    _ < 2^(w*n)+y*2^(w*n) := Nat.add_lt_add_right h _
    _ = 2^(w*n)*(y+1) := by rw [Nat.mul_succ,Nat.mul_comm y,Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ h'

theorem app_digit {w n i y : ℕ} {f : ℕ → ℕ} (hi : i<n) (hf : ∀ j<n,f j<2^w) :
    get w (append w n (packTree w f 0 n) y) i = f i := by
  have hpack := pack_lt _ hf
  have he : pack (2^w) n (get w (append w n (packTree w f 0 n) y)) = pack (2^w) n f := by
    rw [pack_get,append,Nat.shiftLeft_eq,pow_mul,Nat.add_mul_mod_self_right,packTree_eq]
    simpa only [Nat.zero_add] using Nat.mod_eq_of_lt hpack
  have h := congrArg (fun v => get w v i) he
  change get w (pack _ _ _) i = get w (pack _ _ _) i at h
  rw [get_pack hi _ (fun _ _ => get_lt ..),get_pack hi _ hf] at h
  exact h

theorem record_properties {m : ℕ} {c : Cell} (h : extra m c = 0) :
    record c < 2^width m ∧ decode (record c) = c := by
  simp only [extra,Nat.add_eq_zero_iff] at h
  have hv : c.info.variation < 2^(10240*1) := shifted_zero h.1.1
  have hx := shifted_zero h.1.2
  have hf (i : ℕ) (hi : i<8) : fields c i < 2^640 :=
    shifted_zero (sum_nonnegative h.2 (List.mem_range.mpr hi))
  have he : packTree 640 (fields c) 0 8 < 2^(640*8) := by
    rw [packTree_eq,pow_mul]
    simpa only [Nat.zero_add] using pack_lt _ hf
  constructor
  · have hle := app_lt he (app_lt hv hx)
    rw [record,width,Nat.add_assoc]
    exact hle
  have hread {i : ℕ} (hi : i<8) : get 640 (record c) i = fields c i := app_digit hi hf
  let B := append 10240 1 c.info.variation c.data.packed
  have hu : record c >>> (640*8) = B := app_top he
  have hv' : get 10240 B 0 = c.info.variation := by
    unfold B
    rw [get_eq_div_mod,pow_zero,Nat.div_one,append,Nat.shiftLeft_eq,Nat.mul_one,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hv]
  have hx' : B >>> 10240 = c.data.packed := app_top hv
  simp only [decode,hu,hv',hx',hread (by decide : 0<8),hread (by decide : 1<8),
    hread (by decide : 2<8),hread (by decide : 3<8),hread (by decide : 4<8),
    hread (by decide : 5<8),hread (by decide : 6<8),hread (by decide : 7<8),fields]
  cases c with
  | mk s v good => cases good <;> rfl

theorem getCell_spec (m : ℕ) (cells : List Cell) (i : ℕ) :
    getCell m cells.length (batch m cells) (fun j => cells[j]?.getD Cell.missing) i =
      cells[i]?.getD Cell.missing := by
  unfold getCell
  split
  · rename_i hi
    have hr : batch m cells < 2^(width m * cells.length) := shifted_zero hi.2
    have htail : (cells.map (extra m)).sum = 0 := by
      by_contra! ht
      have hlow : 2^(width m * cells.length) ≤ (cells.map (extra m)).sum <<< (width m * cells.length) := by
        rw [Nat.shiftLeft_eq]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ht)
      exact hr.not_ge (hlow.trans (Nat.le_add_left _ _))
    have ok (j : ℕ) (hj : j<cells.length) : extra m (cells[j]?.getD Cell.missing)=0 := by
      rw [List.getElem?_eq_getElem hj,Option.getD_some]
      exact sum_nonnegative htail (List.getElem_mem hj)
    rw [batch,app_digit hi.1 (fun j hj => (record_properties (ok j hj)).1)]
    exact (record_properties (ok i hi.1)).2
  · rfl

end Physical186.Coarse.Store


namespace Physical186.Coarse.Store
open SourceCertificate SourceCertificate.Symbols

def listOf (s : Bank) (outs : List Use) : List Cell := outs.map (fun u => read s u.idx)

def freeze (m : ℕ) (s : Bank) (outs : List Use) := {x : ℕ // x=batch m (listOf s outs)}

def value {m : ℕ} {s : Bank} {outs : List Use} (b : freeze m s outs) (i : ℕ) :=
  getCell m outs.length b.val (fun j => (listOf s outs)[j]?.getD Cell.missing) i

theorem value_spec {m : ℕ} {s : Bank} {outs : List Use} (b : freeze m s outs) (i : ℕ)
    (hi : i < outs.length) :
    value b i = read s outs[i].idx := by
  rw [value,show outs.length = (listOf s outs).length by simp [listOf], b.property,getCell_spec,
    listOf,List.getElem?_map,List.getElem?_eq_getElem hi]
  rfl

end Physical186.Coarse.Store


namespace Physical186.Coarse.Store
open PackedNat

def build (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0,i => if i<n then f i else 0
  | k+1,i =>
    let d := 1 <<< k
    append w d (build w f n k i) (build w f n k (i+d))

def bundle (w : ℕ) (f : ℕ → ℕ) (n : ℕ) := build w f n (n.log2+1) 0

def small (c : Cell) :=
  append 640 8 (build 640 (fields c) 8 3 0) (append 10240 1 c.info.variation c.data.packed)

def valueBundle (m : ℕ) (cells : List Cell) : ℕ :=
  let a := fun i => (cells[i]?).getD Cell.missing
  append (width m) cells.length (bundle (width m) (fun i => small (a i)) cells.length)
    ((cells.map (extra m)).sum)

end Physical186.Coarse.Store


namespace Physical186.Coarse.Store
open PackedNat Finset

theorem build_eq (w : ℕ) (f : ℕ → ℕ) (n k i : ℕ) :
    build w f n k i = pack (2^w) (2^k) (fun j => if i+j<n then f (i+j) else 0) := by
  induction k generalizing i with
  | zero => simp [build,pack]
  | succ k ih =>
    simp only [build,Nat.shiftLeft_eq,one_mul,ih,pow_succ,Nat.mul_two,Nat.add_assoc]
    rw [← append_pack]

theorem bundle_eq (w : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    bundle w f n = packTree w f 0 n := by
  rw [bundle,build_eq,packTree_eq]
  simp only [Nat.zero_add,pack]
  symm
  calc
    _ = ∑ j ∈ range n, (if j<n then f j else 0)*(2^w)^j :=
      sum_congr rfl (fun j hj => by rw [ite_eq_left (mem_range.mp hj)])
    _ = _ := sum_subset (range_subset_range.mpr Nat.lt_log2_self.le)
      (fun j hj hj' => by rw [ite_eq_right (mt mem_range.mpr hj'),zero_mul])

theorem small_eq (c : Cell) : small c = record c := by
  have he : build 640 (fields c) 8 3 0 = packTree 640 (fields c) 0 8 := by
    rw [build_eq,packTree_eq,show 2^3=8 by decide]
    simp only [pack,Nat.zero_add]
    exact sum_congr rfl (fun j hj => by rw [ite_eq_left (mem_range.mp hj)])
  rw [small,record,he]

theorem valueBundle_eq (m : ℕ) (cells : List Cell) : valueBundle m cells = batch m cells := by
  simp only [valueBundle,batch,small_eq,bundle_eq]

end Physical186.Coarse.Store
end

section
namespace Physical186.Coarse
open SourceCertificate SourceCertificate.Symbols

def Saved (m : ℕ) (s : Bank) (outs : List Use) :=
  {x : ℕ // x=Store.valueBundle m (Store.listOf s outs)}

variable {m : ℕ} {s : Bank} {outs : List Use}

def Saved.get (saved : Saved m s outs) (i : ℕ) :=
  Store.getCell m outs.length saved.val (fun j => (Store.listOf s outs)[j]?.getD Cell.missing) i

theorem Saved.get_spec (saved : Saved m s outs) (i : ℕ) (hi : i < outs.length) :
    saved.get i = read s outs[i].idx := by
  let aux : Store.freeze m s outs := ⟨saved.val,saved.property.trans (Store.valueBundle_eq _ _)⟩
  exact Store.value_spec aux i hi

end Physical186.Coarse
end

section
namespace Physical186.Coarse
open SourceCertificate SourceCertificate.Symbols

def stepList (m : ℕ) (init : ℕ → Cell) (s : Bank) (prev : List Cell) (g : Gate) :=
  applyGate m init (prev::s) g :: prev

def advancePage (m : ℕ) (init : ℕ → Cell) (s : Bank) (ch : Chunk) :=
  (foldChunk (stepList m init s) ch []) :: s

def pageBank (m : ℕ) (init : ℕ → Cell) (chunks : List Chunk) (s : Bank := []) :=
  chunks.foldl (advancePage m init) s

end Physical186.Coarse
end

section
namespace Physical186.Coarse
open SourceCertificate SourceCertificate.Symbols

theorem read_of_flatten {a b : Bank} (h : a.flatten=b.flatten) (i : ℕ) :
    read a i = read b i := by
  rw [read,read,Pages.load_eq,Pages.load_eq,h]

theorem same_gate (m : ℕ) (init : ℕ → Cell) {a b : Bank} (h : a.flatten=b.flatten)
    (g : Gate) : applyGate m init a g = applyGate m init b g := by
  cases g <;> simp only [applyGate,read_of_flatten h]

theorem same_page (m : ℕ) (init : ℕ → Cell) (s : Bank) (gs : List Gate) (t : Bank)
    (prev : List Cell) (h : (prev::s).flatten=t.flatten) :
    ((gs.foldl (stepList m init s) prev)::s).flatten =
      (gs.foldl (advance m init) t).flatten := by
  induction gs generalizing t prev with
  | nil => exact h
  | cons g gs ih =>
    rw [List.foldl_cons,List.foldl_cons]
    refine ih _ _ ?_
    rw [advance,Pages.flatten_push,stepList,same_gate _ _ h,← h]
    rfl

theorem same_pages (m : ℕ) (init : ℕ → Cell) (ch : List Chunk) (s t : Bank)
    (h : s.flatten=t.flatten) :
    (pageBank m init ch s).flatten = (evaluateBank m init (ch.flatMap unpack) t).flatten := by
  unfold pageBank evaluateBank
  induction ch generalizing s t with
  | nil => exact h
  | cons g gs ih =>
    rw [List.foldl_cons,List.flatMap_cons,List.foldl_append]
    rw [advancePage, foldChunk_eq]
    exact ih _ _ (same_page m init s (unpack g) t [] h)

theorem page_read (m : ℕ) (init : ℕ → Cell) (b : Block) (i : ℕ) :
    read (pageBank m init b.code) i = read (evaluateBank m init b.gates) i :=
  read_of_flatten (same_pages m init b.code [] [] rfl) _

end Physical186.Coarse
end

section
namespace Physical186.Coarse
open SourceCertificate SourceCertificate.Symbols

/-- Checked lookup for all terminal outputs of a row. -/
structure Cache (m : ℕ) (s : Bank) (outs : List Use) where
  get : ℕ → Cell
  correct : ∀ i (h : i < outs.length), get i = read s outs[i].idx

variable {m : ℕ} {s : Bank} {outs : List Use}

def Cache.single (r : Saved m s outs) : Cache m s outs := ⟨r.get,r.get_spec⟩

def Cache.pair (n : ℕ) (a : Saved m s (outs.take n)) (b : Saved m s (outs.drop n)) :
    Cache m s outs :=
  ⟨fun i => if i<n then a.get i else b.get (i-n),by
    intro i hi
    split
    · rename_i h
      rw [a.get_spec i (by simp [hi,h]), List.getElem_take]
    · rename_i h
      rw [b.get_spec (i-n) (by rw [List.length_drop]; omega), List.getElem_drop]
      simp only [Nat.add_sub_of_le (Nat.le_of_not_gt h)]⟩

def Cache.fromPair (n : ℕ) (r : {x : ℕ × ℕ // x =
    (Store.valueBundle m (Store.listOf s (outs.take n)),
     Store.valueBundle m (Store.listOf s (outs.drop n)))}) : Cache m s outs :=
  Cache.pair n ⟨r.val.1,congrArg Prod.fst r.property⟩ ⟨r.val.2,congrArg Prod.snd r.property⟩

def Cache.ordinary {init : ℕ → Cell} (b : Block) (r : Cache m (pageBank m init b.code) outs) :
    Cache m (evaluateBank m init b.gates) outs :=
  ⟨r.get,fun i hi => (r.correct i hi).trans (page_read _ _ _ _)⟩

abbrev Rate := Cell → Use → Bool × ℤ

def Rate.ofPack (m : ℕ) (pack : Pack) : Rate := fun a u =>
  a.quote m (pack u.labels a.info.first a.info.length)

def Rate.one (f : Cell → ℕ → Bool × ℤ) : Rate := fun a u =>
  match u.labels with
  | [k] => f a k
  | _ => (false,0)

def Rate.apply (rate : Rate) (shape : ℕ) (a : Cell) (u : Use) : Bool × ℤ :=
  let q := rate a u
  (decide ((a.info.first,a.info.length) = Graph.readShape shape u.idx) && q.1,q.2)

def Rate.output (rate : Rate) (shape : ℕ) (s : Bank) (u : Use) :=
  rate.apply shape (read s u.idx) u

def settle (rows : List (Bool × ℤ)) (z : ℤ) :=
  rows.all Prod.fst && decide ((rows.map Prod.snd).sum ≤ z)

def rateSlice (r : Cache m s outs) (rate : Rate) (shape start n : ℕ) (z : ℤ) : Bool :=
  let targets := (outs.drop start).take n
  settle (targets.mapIdx (fun i u => rate.apply shape (r.get (start+i)) u)) z

theorem rateSlice_spec (r : Cache m s outs) (rate : Rate) (shape start n : ℕ) (z : ℤ) :
    rateSlice r rate shape start n z =
      settle (((outs.drop start).take n).map (rate.output shape s)) z := by
  apply congrArg (fun xs => settle xs z)
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hu : start+i < outs.length := by simp at hi;omega
    rw [List.getElem_mapIdx,List.getElem_map,List.getElem_take,List.getElem_drop,r.correct _ hu]
    rfl

variable {r : Cache m s outs} {rate : Rate} {shape start n k : ℕ} {u v : ℤ}

theorem rateSlice.join
    (h₁ : rateSlice r rate shape start n u = true)
    (h₂ : rateSlice r rate shape (start+n) k v = true) :
    rateSlice r rate shape start (n+k) (u+v) = true := by
  have hx : (outs.drop start).take (n+k) =
      (outs.drop start).take n ++ (outs.drop (start+n)).take k := by
    rw [← List.drop_drop, ← List.take_add]
  simp only [rateSlice_spec,settle,Bool.and_eq_true,decide_eq_true_eq] at *
  rw [hx,List.map_append,List.all_append,List.map_append,List.sum_append]
  exact ⟨Bool.and_eq_true_iff.mpr ⟨h₁.1,h₂.1⟩, add_le_add h₁.2 h₂.2⟩

theorem rateSlice.total (h : rateSlice r rate shape start n u = true) (hn : n=k) (hv : u≤v) :
    rateSlice r rate shape start k v = true := by
  subst k
  simp only [rateSlice_spec,settle,Bool.and_eq_true,decide_eq_true_eq] at *
  exact ⟨h.1,h.2.trans hv⟩

theorem rateSlice.due (h : rateSlice r rate shape start n u = true) (x : Piece)
    (hx : (outs.drop start).take n = x.1.outs) (hu : u≤x.2) :
    settle (x.1.outs.map (rate.output shape s)) x.2 = true := by
  simp only [rateSlice_spec,hx,settle,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨h.1,h.2.trans hu⟩

end Physical186.Coarse
end

section
namespace Physical186.Coarse
open SourceCertificate SourceCertificate.Symbols SourceCertificate.Jets

abbrev rowWidth (b : Block) := coarseLen (b.atoms.foldl (fun v t => max v t.end) 0)
abbrev directBank (m : ℕ) (atom : ℕ → Stored) (b : Block) :=
  evaluateBank m (starting m b.atoms atom) b.gates
def leanAtom (f : Family) (b : Block) (i : ℕ) := (leanList f b.atoms).getD i Stored.empty

theorem leanAtom_eq (f : Family) (b : Block) : leanAtom f b = f.storage b.atoms := by
  funext i
  exact congrArg (fun xs : List Stored => xs.getD i Stored.empty) (leanList_eq f b.atoms)

variable {m start n shape : ℕ} {s : Bank} {outs : List Use} {r : Cache m s outs}
    {pack : Pack} {u : ℤ} {x : Piece} {f : Family} {p : RankData}

theorem lhs_of_outs {n : ℕ} {ys xs : List Use} (h : xs.length=n) :
    ((xs++ys).drop 0).take n = xs := List.take_left' h

theorem rhs_of_outs {n k : ℕ} {ys xs : List Use} (h : xs.length=k) (g : ys.length=n) :
    ((xs++ys).drop k).take n = ys := by
  subst n k
  rw [List.drop_left,List.take_length]

theorem rateSlice.ledger {atom : ℕ → Stored}
    (h : rateSlice r (Rate.ofPack m pack) shape start n u=true)
    (hx : (outs.drop start).take n = x.1.outs)
    (hu : u≤x.2) (hz : Graph.packedDimensions x.1 = some shape)
    (hs : s=directBank m atom x.1) :
    ledgerQuote m atom pack x = true := by
  have h' : settledPackedQuote m s pack shape x = true := rateSlice.due h x hx hu
  rw [settledPackedQuote_eq _ _ _ _ hz,hs] at h'
  exact h'

theorem rateSlice.jetAt
    (h : rateSlice r (Rate.ofPack m pack) shape start n u=true)
    (hx : (outs.drop start).take n = x.1.outs)
    (hu : u≤x.2) (hz : Graph.packedDimensions x.1 = some shape)
    (hm : m=rowWidth x.1) (hs : s=directBank m (leanAtom f x.1) x.1)
    (hc : (f.layoutCheck x.1.atoms && f.offsets x.1.atoms)=true) :
    checkJetQuote f pack x = true := by
  have eq := rateSlice.ledger h hx hu hz hs
  rw [hm, leanAtom_eq] at eq
  exact Bool.and_eq_true_iff.mpr ⟨hc,eq⟩

theorem rateSlice.palmAt
    (h : rateSlice r (Rate.ofPack m pack) shape start n u=true)
    (hx : (outs.drop start).take n = x.1.outs)
    (hu : u≤x.2) (hz : Graph.packedDimensions x.1 = some shape)
    (hm : m=rowWidth x.1) (hs : s=directBank m (p.packedAtoms x.1.atoms) x.1)
    (hc : (p.atomLayoutCheck x.1.atoms && RankData.sameStarts x.1.atoms &&
      x.1.atoms.all p.supportOK)=true) :
    checkPalmQuote p pack x = true := by
  have eq := rateSlice.ledger h hx hu hz hs
  rw [hm] at eq
  exact Bool.and_eq_true_iff.mpr ⟨hc,eq⟩

end Physical186.Coarse
end

section
open PrimeGap186 Polynomial
namespace Physical186.Coarse
open SourceCertificate SourceCertificate.Symbols SourceCertificate.Jets
noncomputable section

def Rate.Sound (rate : Rate) (m c : ℕ) (W : Radial) : Prop :=
  ∀ (a : Cell) (u : Use) (P : ℝ[X]), Valid m a P →
    a.info.first+a.info.length ≤ N → (rate a u).1=true →
    (∑ i : Fin a.info.length, groupPrice W u.labels (a.info.first+i.val)*P.coeff i.val) ≤
    ((rate a u).2:ℝ)/2^(precision+c)

variable {m c shape start n stop : ℕ} {s : Bank} {outs : List Use} {r : Cache m s outs}
    {u : ℤ} {x : Piece} {rate : Rate} {W : Radial} {b : Block}

theorem Rate.one_sound {f : Cell → ℕ → Bool × ℤ}
    (h : ∀ (a : Cell) (k : ℕ) (P : ℝ[X]), Valid m a P →
      a.info.first+a.info.length ≤ N → (f a k).1=true →
      (∑ i : Fin a.info.length, W k (a.info.first+i.val)*P.coeff i.val) ≤
      ((f a k).2:ℝ)/2^(precision+c)) :
    (Rate.one f).Sound m c W := by
  intro a t P ha hn ht
  rcases t with ⟨j, labels⟩
  rcases labels with _ | ⟨k, _ | ⟨k', tail⟩⟩
  · change false=true at ht
    contradiction
  · simpa only [groupPrice,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Rate.one] using h a k P ha hn ht
  · change false=true at ht
    contradiction

theorem Rate.Sound.row {A : ℕ → ℝ[X]}
    (hs : Registers m b A s) (hf : b.fits stop=true) (hn : stop≤N)
    (hp : rate.Sound m c W) (hz : Graph.packedDimensions b=some shape)
    {t : Use} (ht : t∈b.outs) (ho : (rate.output shape s t).1=true) :
    outputValue b A W t ≤ ((rate.output shape s t).2:ℝ)/2^(precision+c) := by
  have hr := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hf).2 t ht
  have hk : (b.slot t).offset+(b.slot t).length=stop ∧ 0<(b.slot t).length := of_decide_eq_true hr
  simp only [Rate.output,Rate.apply,Bool.and_eq_true,decide_eq_true_eq,
    Graph.packedDimensions_spec hz,Pages.shape,Prod.mk.injEq] at ho
  obtain ⟨⟨h1,h2⟩,h3⟩ := ho
  rw [outputValue_eq b A W t h1 h2]
  exact hp _ _ _ (read_valid hs t.idx) (by rw [h1,h2,hk.1]; exact hn) h3

theorem rateSlice.valid {A : ℕ → ℝ[X]} {Y : Symbols.Table}
    (h : rateSlice r rate shape start n u = true)
    (hx : (outs.drop start).take n = x.1.outs)
    (hu : u≤x.2) (hz : Graph.packedDimensions x.1 = some shape)
    (hs : Registers m x.1 A s) (ha : ∀ i, Holds Y (Symbols.input x.1.atoms i) (A i))
    (hn : stop≤N) (hp : rate.Sound m c W) :
    Symbols.Certified Y stop W c x := by
  intro hf
  have hq := rateSlice.due h x hx hu
  simp only [settle,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.map_map] at hq
  exact block_upper hf ha _ (fun t ht => Rate.Sound.row hs hf hn hp hz ht
    (hq.1 (rate.output shape s t) (List.mem_map_of_mem ht))) hq.2

theorem rateSlice.jet {f : Family}
    (h : rateSlice r rate shape start n u = true)
    (hx : (outs.drop start).take n = x.1.outs) (hu : u≤x.2)
    (hz : Graph.packedDimensions x.1 = some shape)
    (hs : s=directBank m (leanAtom f x.1) x.1)
    (hc : (f.layoutCheck x.1.atoms && f.offsets x.1.atoms)=true)
    (hf : f.Bounded) (hn : stop≤N) (hp : rate.Sound m c W) :
    Symbols.Certified (f.views N) stop W c x := by
  obtain ⟨hl,ho⟩ := Bool.and_eq_true_iff.mp hc
  rw [leanAtom_eq] at hs
  refine rateSlice.valid h hx hu hz ?_ (f.holds hf hl ho) hn hp
  rw [hs]
  exact registers (f.storage_sound hf hl)

theorem rateSlice.palm {p : RankData} {B : RankBand}
    (h : rateSlice r rate shape start n u = true)
    (hx : (outs.drop start).take n = x.1.outs) (hu : u≤x.2)
    (hz : Graph.packedDimensions x.1 = some shape)
    (hs : s=directBank m (p.packedAtoms x.1.atoms) x.1)
    (hc : (p.atomLayoutCheck x.1.atoms && RankData.sameStarts x.1.atoms &&
      x.1.atoms.all p.supportOK)=true)
    (hr : p.Ready B) (ho : 1<p.order) (hb : p.bUp≤N) (ha : p.aDown≤N+1)
    (hn : stop≤N) (hp : rate.Sound m c W) :
    Symbols.Certified p.fullFeed stop W c x := by
  simp only [Bool.and_eq_true] at hc
  refine rateSlice.valid h hx hu hz ?_ (p.full_symbolic_input hr ho hc.1.1 hc.1.2 hc.2) hn hp
  rw [hs]
  exact registers (rank_realizes hr ho hb ha hc.1.1)

end
end Physical186.Coarse
end

section
open PrimeGap186
namespace Physical186.SourceCertificate.AngleSum
open PackedNat Symbols Jets
noncomputable section

variable {p : RankData} {b : Fin 6} {q : ℕ} {x : Piece} {limit : ℕ}

theorem rate_low_outer (ctx : LowSetup b q) (ho : b.val<2)
    (hs : Schedule (endRadial b q) [0,1] (jetTarget 39) [x])
    (hx : Symbols.Certified ((lowFamily b q).views N) (endRadial b q)
      (fun y r => 10^10*price (combined (erasedV (jetDensity (lowFamily b q) (lowW b q 40))) b) y r) 164 x)
    (hc : rankOuterUnit (totalBound [x]) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts ((lowFamily b q).views N) (endRadial b q)
      (fun y r => 10^10*price (combined (erasedV (jetDensity (lowFamily b q) (lowW b q 40))) b) y r) 164 [x] := by
    intro t h; rw [List.mem_singleton] at h; subst t; exact hx
  refine jetOuterUnits ((low_outer_bound ctx.hk ho ctx.he).2.trans ?_) hc
  rw [jet_outer_eq (lowFamily b q) (by decide : 1<4) b ctx.hn (low_supported b q 40 (ctx.rad40 ho) le_rfl)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (required_descaled (ht.bound hs)) (sq_nonneg _)) (div_nonneg (by norm_num) zLower_pos.le)

theorem rate_high_outer (ctx : HighSetup b q)
    (hs : Schedule (rankMaskEnd b) [0,1,2,3] (jetTarget 39) [x])
    (hx : Symbols.Certified ((highFamily b).views N) (rankMaskEnd b)
      (fun y r => 10^10*price (combined (erasedV (jetDensity (highFamily b)
        (physicalSourceRadialMask b q 40))) b) y r) 164 x)
    (hc : rankOuterUnit (totalBound [x]) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts ((highFamily b).views N) (rankMaskEnd b)
      (fun y r => 10^10*price (combined (erasedV (jetDensity (highFamily b)
        (physicalSourceRadialMask b q 40))) b) y r) 164 [x] := by
    intro t h; rw [List.mem_singleton] at h; subst t; exact hx
  refine jetOuterUnits ((high_outer_bound ctx.hk ctx.he).2.trans ?_) hc
  rw [jet_outer_eq (highFamily b) (by decide : 3<4) b ctx.hn (mask_supported b q 40 le_rfl)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (required_descaled (ht.bound hs)) (sq_nonneg _)) (div_nonneg (by norm_num) zLower_pos.le)

theorem rate_palm_outer (ctx : PalmSetup p b q)
    (hs : Schedule (rankMaskEnd b) [0,1,2,3] (palmTarget 39) [x])
    (hx : Symbols.Certified p.fullFeed (rankMaskEnd b)
      (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask b q 40)) b) y r) 164 x)
    (hc : rankOuterUnit (totalBound [x]) ≤ limit) :
    (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  have ht : Receipts p.fullFeed (rankMaskEnd b)
      (fun y r => 10^10*price (combined (p.outerRadial (physicalSourceRadialMask b q 40)) b) y r) 164 [x] := by
    intro t h; rw [List.mem_singleton] at h; subst t; exact hx
  refine rankOuterUnits ctx.hk ctx.hr ctx.ho ?_ hc
  rw [palm_outer_eq p b ctx.hn (mask_supported b q 40 le_rfl)]
  exact mul_le_mul_of_nonneg_left (required_descaled (ht.bound hs)) (sq_nonneg _)

end
end Physical186.SourceCertificate.AngleSum

namespace Physical186.Coarse
open SourceCertificate SourceCertificate.Symbols
theorem shape_known {b : Block} {v : ℕ} (h : (Graph.packedDimensions b).isSome=true)
    (hval : v=(Graph.packedDimensions b).getD 0) : Graph.packedDimensions b=some v := by
  generalize Graph.packedDimensions b = opt at *
  cases opt with
  | none => contradiction
  | some z => exact congrArg some hval.symm

def Tick {m : ℕ} {s : Bank} {outs : List Use}
    (r : Cache m s outs) (rate : Rate) (shape scale start n : ℕ) (u : ℤ) : Prop :=
  rateSlice r rate shape start n (u*(2:ℤ)^scale)=true

instance {m : ℕ} {s : Bank} {outs : List Use} {r : Cache m s outs} {rate : Rate}
    {shape scale start n : ℕ} {u : ℤ} : Decidable (Tick r rate shape scale start n u) :=
  inferInstanceAs (Decidable (_ = true))

variable {m : ℕ} {s : Bank} {outs : List Use} {r : Cache m s outs} {rate : Rate}
    {shape scale start n k : ℕ} {u v : ℤ}

theorem Tick.join (x : Tick r rate shape scale start n u)
    (y : Tick r rate shape scale (start+n) k v) : Tick r rate shape scale start (n+k) (u+v) := by
  rw [Tick,add_mul]
  exact rateSlice.join x y

theorem Tick.total (h : Tick r rate shape scale start n u) (hn : n=k) (hv : u*(2:ℤ)^scale≤v) :
    rateSlice r rate shape start k v=true := rateSlice.total h hn hv
end Physical186.Coarse
end
end

section
open PrimeGap186
namespace Physical186.SourceCertificate.Jets.DualInput
open PackedNat
noncomputable section

def data (a b cap z : ℕ) (e : Fin 2) : Eval :=
  let n := tiltSize a
  let p := stripeRun n z (rhoRow a n) 17
  let y := constantRow (append lanes n p (DickmanNat.rep lanes (N-n)))
  let f := sharedBackground (recipRow a cap) e (exactOrder a) (tailDepth a)
  shortTimes (shortTimes y (markFactor a b e)) f

theorem data_eq (b : Fin 6) (q : ℕ) (e : Fin 2) :
    data (firstBin b q) (lastBin b q) (hardCap b) (decay (lowStep b q)) e =
      lowEval b q e := by
  simp only [data,lowEval,shortTimes_eq,sharedBackground_eq,tiltedRow]

def pair (a b cap z : ℕ) : ℕ :=
  let l := data a b cap z 0
  let r := data a b cap z 1
  let p := raw 0 l
  if check l && check r && decide (p < 1 <<< (lanes*N)) then
    append lanes N p (raw a r) + 1
  else 0

def use (a v : ℕ) : Family :=
  ⟨1, a, fun k => if k=0 then lowField lanes N (v-1) else (v-1) >>> (lanes*N)⟩

theorem split_pair {w n x : ℕ} (y : ℕ) (hx : x < 1 <<< (w*n)) :
    lowField w n (append w n x y) = x ∧ (append w n x y >>> (w*n)) = y := by
  rw [Nat.shiftLeft_eq,one_mul] at hx
  simp only [append,lowField,Nat.shiftLeft_eq,one_mul,
    Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx,
    Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hx,zero_add,and_self]

theorem spec {b : Fin 6} {q a c t z v : ℕ}
    (h : firstBin b q = a ∧ lastBin b q = c ∧ hardCap b = t ∧ decay (lowStep b q) = z)
    (hp : v = pair a c t z) (hv : 0<v) :
    use a v = lowFamily b q ∧ ∀ e, check (lowEval b q e) = true := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩
  rw [hp] at hv ⊢
  simp only [pair, data_eq] at hv ⊢
  split at hv
  · next h =>
    rw [ite_eq_left h]
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hl,hr⟩,h⟩ := h
    constructor
    · unfold use lowFamily
      congr 1
      funext k
      rw [Nat.add_sub_cancel]
      split
      · rw [(split_pair _ h).1]; simp only [lowInput,Fin.val_zero,zero_mul]
      · rw [(split_pair _ h).2]; simp only [lowInput,Fin.val_one,one_mul]
    · intro e
      fin_cases e
      · exact hl
      · exact hr
  · exact absurd hv (by decide)

end
end Physical186.SourceCertificate.Jets.DualInput
end

section
namespace Physical186.Coarse.Store


def freezeSet (m : ℕ) (f : ℕ → Cell) (ids : List ℕ) :=
  {z : ℕ // z=valueBundle m (ids.map f)}

def via {m : ℕ} {f : ℕ → Cell} {ids : List ℕ}
    (z : freezeSet m f ids) (i : ℕ) :=
  let j := ids.idxOf i
  if j < ids.length then
    getCell m ids.length z.val (fun k => ((ids.map f)[k]?).getD Cell.missing) j
  else f i

theorem via_eq {m : ℕ} {f : ℕ → Cell} {ids : List ℕ} (z : freezeSet m f ids)
    (i : ℕ) : via z i = f i := by
  simp only [via]
  split
  · next h =>
    rw [z.property,valueBundle_eq,show ids.length=(ids.map f).length by simp,
      getCell_spec, List.getElem?_map, List.getElem?_eq_getElem h]
    simp only [List.getElem_idxOf h,Option.map_some,Option.getD_some]
  · rfl

end Physical186.Coarse.Store
end
