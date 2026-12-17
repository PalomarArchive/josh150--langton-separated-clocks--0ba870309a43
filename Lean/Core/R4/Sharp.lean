module

public import R4.Price

@[expose] public section
/-! Two-sided bounds with fixed positive constants for every n ≥ 6. -/
noncomputable section
namespace R4
namespace Sharp
variable {m : ℕ} {w : Word m}

theorem large_range (hw : Mixed w) {v : Bool} {k : ℕ} {R : ℝ} (A : Grid w v k R)
    (hk : 1 ≤ k) : 1 ≤ R := by
  have h := (A.edge hw 0 0 (Nat.zero_le _) (Nat.zero_le _)).1
  rw [A.left] at h
  linarith [A.one hw 0 0 (by omega) (by omega), A.bound 1 0 hk (by omega), A.bottom 1]

def lowerConst (w : Word m) (v : Bool) : ℝ :=
  (amp w v * freq w v) / ((rate w)^5 * (U w v 0 + U w v 1) * 4)

theorem const_pos (hw : Mixed w) (v : Bool) : 0 < lowerConst w v := by
  have hr := lt_trans zero_lt_one (rate_gt hw)
  have ha := amp_pos hw v
  have hf := hw.pos v
  have hu := upos hw v 0
  have ht := upos hw v 1
  unfold lowerConst; positivity

theorem lower (hw : Mixed w) (v : Bool) (n : ℕ) (hn : 6 ≤ n) :
    ENNReal.ofReal (lowerConst w v * (rate w^n / Real.sqrt n)) ≤ M w v n := by
  have hr := rate_gt hw
  have hr' := lt_trans zero_lt_one hr
  have ha := amp_pos hw v
  have hf := hw.pos v
  have hu := upos hw v 0
  have ht := upos hw v 1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine le_iInf fun C => le_iInf fun hc => le_iInf fun R => le_iInf fun hb =>
    ENNReal.ofReal_le_ofReal ?_
  let k := (n-4)/2
  obtain ⟨A⟩ := folded hw (valid_iff.mp hc) (range_head hw hb) (k := k)
    (by dsimp [k]; omega)
  have hR := large_range hw A (by dsimp [k]; omega)
  have hsc := A.scale hw k k
  rw [show alt v (k+k) = v by simp [alt, show (k+k)%2=0 by omega]] at hsc
  have hlim : freq w v * G w v k k ≤ 2 * R := by
    have h := mul_le_mul_of_nonneg_left (green_low hw A k k le_rfl le_rfl) hf.le
    linarith [A.bound k k le_rfl le_rfl]
  have hsq : Real.sqrt (((2*k:ℕ):ℝ)+1) ≤ Real.sqrt n := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast (show 2*k+1 ≤ n by dsimp [k]; omega)
  have he := center_low hw v k
  rw [evenU] at he
  have hm : rate w^(2*k) * amp w v * freq w v ≤
      (U w v 0+U w v 1) * (2*Real.sqrt n*(2*R)) := by
    apply le_trans (mul_le_mul_of_nonneg_right he hf.le)
    rw [mul_assoc, mul_assoc (2*_ : ℝ), mul_comm (G _ _ _ _) (freq _ _)]
    have hG : 0 ≤ G w v k k := by linarith [positive hw v k k]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 2)) hlim
        (mul_nonneg hf.le hG) (by positivity)) (by positivity)
  unfold lowerConst
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  have hp := pow_le_pow_right₀ hr.le (show n ≤ 5+2*k by dsimp [k]; omega)
  rw [pow_add] at hp
  linear_combination (amp w v * freq w v)*hp + (rate w^5)*hm

theorem upper_const (hw : Mixed w) (v : Bool) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 6 ≤ n →
      M w v n ≤ ENNReal.ofReal (b * (rate w^n / Real.sqrt n)) := by
  obtain ⟨B,hB,h⟩ := center_high hw v
  have hr := rate_gt hw
  have hr' := lt_trans zero_lt_one hr
  have ha := amp_pos hw v
  have hf := fee_pos hw
  refine ⟨fee w * B * amp w v * rate w^4,by positivity,?_⟩
  intro n hn
  let k := n/2
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply le_trans (upper hw v (k := k) (by dsimp [k]; omega : n ≤ 2*k+2))
  apply ENNReal.ofReal_le_ofReal
  have hsq : Real.sqrt n ≤ Real.sqrt (((2*(k+2):ℕ):ℝ)+1) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast (show n ≤ 2*(k+2)+1 by dsimp [k]; omega)
  have hG : 0 ≤ G w v (k+2) (k+2) := by linarith [positive hw v (k+2) (k+2)]
  have hm := (mul_le_mul_of_nonneg_right hsq hG).trans (h (k+2))
  rw [evenU] at hm
  have hp := pow_le_pow_right₀ hr.le (show 2*(k+2) ≤ 4+n by dsimp [k]; omega)
  rw [pow_add] at hp
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linear_combination fee w * hm + (fee w*B*amp w v)*hp
end Sharp

open Sharp
theorem sharp {m : ℕ} {w : Word m} (letters : ∀ l, ∃ i, w i = l) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (v : Bool) (n : ℕ), 6 ≤ n →
      a * (rate w ^ n / Real.sqrt n) ≤ (M w v n).toReal ∧
      (M w v n).toReal ≤ b * (rate w ^ n / Real.sqrt n) := by
  have hw := mixed_of_letters letters
  choose B hp hu using upper_const hw
  let a := min (lowerConst w true) (lowerConst w false)
  let b := max (B true) (B false)
  have ha : 0 < a := lt_min (const_pos hw true) (const_pos hw false)
  have hb : 0 < b := lt_of_lt_of_le (hp true) (le_max_left _ _)
  refine ⟨a,b,ha,hb,?_⟩
  intro v n hn
  have hl : a ≤ lowerConst w v := by cases v <;> simp [a]
  have hh : B v ≤ b := by cases v <;> simp [b]
  have hr := lt_trans zero_lt_one (rate_gt hw)
  have ht := (M_finite letters v n).ne
  constructor
  · have h := ENNReal.toReal_mono ht
      ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hl
        (by positivity : 0 ≤ rate w ^ n / Real.sqrt n))).trans (lower hw v n hn))
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  · have h := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
      ((hu v n hn).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hh
        (by positivity : 0 ≤ rate w ^ n / Real.sqrt n))))
    rwa [ENNReal.toReal_ofReal (by positivity)] at h

#print axioms sharp
end R4
