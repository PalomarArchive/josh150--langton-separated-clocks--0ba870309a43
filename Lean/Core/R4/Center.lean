module

public import R4.Moment

@[expose] public section
noncomputable section
namespace R4.Sharp
variable {m : ℕ} {w : Word m} {v : Bool}

theorem at_center (w : Word m) (v : Bool) (k : ℕ) :
    G w v k k = run w v (2*k) (fun i => walk i 0) := by simp [G,two_mul]

theorem center_low (hw : Mixed w) (v : Bool) (k : ℕ) :
    U w v (2*k) ≤ (U w v 0 + U w v 1) *
      (2 * Real.sqrt (((2*k:ℕ):ℝ)+1) * G w v k k) := by
  rw [at_center,← scale_run]
  refine (mass hw v (2*k)).trans (mul_le_mul_of_nonneg_left (mono hw v _ _ _ ?_)
    (add_nonneg (upos hw v _).le (upos hw v _).le))
  intro i hi he
  have h := central_est i (by omega)
  apply h.2.1.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hi 1)) (by norm_num)) h.1

theorem center_high (hw : Mixed w) (v : Bool) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, Real.sqrt (((2*k:ℕ):ℝ)+1) * G w v k k ≤ B * U w v (2*k) := by
  have ha := (enough hw).1
  have h₀ := upos hw v 0
  have h₁ := upos hw v 1
  let B := 2*(slope w+5)/U w v 0 + 2*(slope w+5)/U w v 1
  have hs : 0 < slope w+5 := by linarith
  have hb : 0 < B := by unfold B; positivity
  have hb₀ : 2*(slope w+5) ≤ B*U w v 0 := by
    rw [← div_le_iff₀ h₀]; exact le_add_of_nonneg_right (by positivity)
  have hb₁ : 2*(slope w+5) ≤ B*U w v 1 := by
    rw [← div_le_iff₀ h₁]; exact le_add_of_nonneg_left (by positivity)
  refine ⟨2*B,by positivity,?_⟩
  intro k
  rw [at_center,← scale_run]
  let d := 2*k
  have h : run w v d (fun i => Real.sqrt ((d:ℝ)+1) * walk i 0) ≤
      2*((d:ℝ)+1) * run w v d (invWeight 0) := by
    rw [← scale_run]
    apply mono hw
    intro i hi he
    have ha' := central_est i (by dsimp [d] at he; omega)
    have hil : Real.sqrt ((i:ℝ)+1) ≤ Real.sqrt ((d:ℝ)+1) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hi 1)
    simp only [invWeight,Nat.cast_zero,zero_add,← mul_div_assoc]
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = Real.sqrt ((d:ℝ)+1) * Real.sqrt ((i:ℝ)+1) *
          (Real.sqrt ((i:ℝ)+1) * walk i 0) := by
        rw [show ∀ a b c : ℝ, a*b*(b*c) = a*c*b^2 by intros; ring, Real.sq_sqrt (by positivity)]
      _ ≤ Real.sqrt ((d:ℝ)+1) * Real.sqrt ((d:ℝ)+1) * (2 * 2^i) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hil (by positivity)) ha'.2.2
          (mul_nonneg (by positivity) ha'.1) (by positivity)
      _ = _ := by rw [Real.mul_self_sqrt (by positivity)]; ring
  refine h.trans ((mul_le_mul_of_nonneg_left (moment hw v B hb hb₀ hb₁ d 0)
    (by positivity : (0:ℝ) ≤ 2*(d+1))).trans ?_)
  have e : (d:ℝ)+1 ≤ denom (slope w) d 0 := by simp [denom]; linarith
  have p := upos hw v d
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < denom (slope w) d 0)]
  change _ ≤ 2*B*U w v d*_
  linear_combination (2*B*U w v d)*e

theorem evenU (w : Word m) (v : Bool) (k : ℕ) :
    U w v (2*k) = rate w^(2*k) * amp w v := by simp [U,alt]

theorem green_low (hw : Mixed w) (Gd : Grid w v k R) (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    G w v i j ≤ Gd.D i j := by
  match i,j with
  | 0,j => rw [left]; exact Gd.one hw _ _ hi hj
  | i,0 => rw [bottom]; exact Gd.one hw _ _ hi hj
  | i+1,j+1 =>
    rw [green]
    have hp := wt_one hw (alt v (i+j))
    apply le_trans (add_le_add (add_le_add (green_low hw Gd i (j+1) (by omega) hj)
      (green_low hw Gd (i+1) j hi (by omega))) (mul_le_mul_of_nonneg_left
        (green_low hw Gd i j (by omega) (by omega)) (by linarith)))
    have hc := hw.pos (alt v (i+j))
    apply le_of_mul_le_mul_left _ hc
    rw [mul_add,← mul_assoc _ (wt w _) _,wt,mul_div_cancel₀ _ hc.ne']
    exact Gd.recurrence hw i j hi hj
termination_by i+j
end R4.Sharp
