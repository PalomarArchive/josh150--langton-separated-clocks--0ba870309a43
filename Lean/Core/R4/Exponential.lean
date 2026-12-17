module

public import R4.Strip

@[expose] public section
noncomputable section
namespace R4
open Filter
variable {m : ℕ} {w : Word m} {vp : Bool} {b : ℝ}

-- The polynomial taper cancels at the corner. The remaining loss depends
-- on b and the word, never on the board or the clock.
theorem uniform (hw : Mixed w) (vp : Bool) (hb : 1 < b) (hlt : b < rate w) :
    ∃ A : ℝ, 0 < A ∧ ∀ n, 4 ≤ n → ∀ C : Clock m, Gains w vp n C →
      ∀ R, HeadBound n C R → b^n ≤ A * (1+R) := by
  have hp : 0 < b := by linarith
  have hr := rate_gt hw
  obtain ⟨K,hK⟩ := exists_nat_gt (rate w / (rate w-b))
  have hd : 0 < rate w-b := by linarith
  have hKp : 0 < (K:ℝ) := lt_trans (div_pos (by linarith) hd) hK
  rw [div_lt_iff₀ hd, mul_comm] at hK
  let F := amp w vp * freq w vp * (K:ℝ)^2
  have hf : 0 < F := by
    unfold F
    exact mul_pos (mul_pos (amp_pos hw _) (hw.pos _)) (sq_pos_of_pos hKp)
  have hB : 0 < budget w b K := by
    have ht := amp_pos hw true
    have ht' := amp_pos hw false
    unfold budget
    positivity
  refine ⟨b^5 * budget w b K / F, by positivity, ?_⟩
  intro n hn C hg R hR
  let k := (n-4)/2
  obtain ⟨G⟩ := folded hw hg hR (k := k) (by dsimp [k]; omega)
  have he : alt vp (k+k) = vp := by simp [alt, show (k+k)%2=0 by omega]
  have h := comparison hw hb hlt hK.le G k k le_rfl le_rfl
  simp only [test, width, he, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at h
  have hsc := G.scale hw k k
  rw [he] at hsc
  have hlim : freq w vp * G.D k k ≤ 1 + R := by
    rw [hsc]
    linarith [G.bound k k le_rfl le_rfl]
  have haux : b^(k+k) * F ≤ budget w b K * (1+R) := by
    unfold F
    apply le_trans _ (mul_le_mul_of_nonneg_left hlim hB.le)
    have hpv := hw.pos vp
    linear_combination (freq w vp) * h
  rw [div_mul_eq_mul_div, le_div_iff₀ hf]
  calc
    _ ≤ b^(5+(k+k))*F :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb.le (by dsimp [k]; omega)) hf.le
    _ = b^5*(b^(k+k)*F) := by rw [pow_add, mul_assoc]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left haux (by positivity)

theorem head_exponential (hw : Mixed w) (vp : Bool) (hb : 1 < b) (hlt : b < rate w) :
    ∀ᶠ n : ℕ in atTop, ∀ C : Clock m, Gains w vp n C →
      ∀ R, HeadBound n C R → b^n ≤ R := by
  obtain ⟨d,hbd,hd⟩ := exists_between hlt
  obtain ⟨A,hA,ha⟩ := uniform hw vp (lt_trans hb hbd) hd
  have hp : 0 < b := by linarith
  have hratio : 1 < d/b := by rw [lt_div_iff₀ hp]; linarith
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt hratio).eventually
    (eventually_ge_atTop (2*A))
  filter_upwards [hpow, eventually_ge_atTop 4] with n h hn
  intro C hg R hR
  change 2*A ≤ (d/b)^n at h
  rw [div_pow, le_div_iff₀ (by positivity : 0 < b^n)] at h
  have hu := ha n hn C hg R hR
  apply le_of_mul_le_mul_left _ hA
  nlinarith [one_le_pow₀ hb.le (n := n)]

end R4
