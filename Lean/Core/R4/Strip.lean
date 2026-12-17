module

public import R4.Rate

@[expose] public section
noncomputable section
namespace R4
variable {m k K : ℕ} {w : Word m} {vp : Bool} {b R : ℝ}

def width (K i j : ℕ) : ℝ := (K:ℝ)^2 - ((i:ℝ)-j)^2

theorem width_ge (h : 0 < width K i j) : (K:ℝ) ≤ width K i j := by
  unfold width at *
  have hi : (i:ℝ)-j < K := by
    by_contra! ha
    nlinarith [(show (0:ℝ) ≤ K by positivity)]
  have hj : (j:ℝ)-i < K := by
    by_contra! ha
    nlinarith [(show (0:ℝ) ≤ K by positivity)]
  rw [sub_lt_iff_lt_add] at hi hj
  have a : i < K+j := by exact_mod_cast hi
  have d : j < K+i := by exact_mod_cast hj
  have u : (i:ℝ)+1 ≤ K+j := by exact_mod_cast (show i+1 ≤ K+j by omega)
  have v : (j:ℝ)+1 ≤ K+i := by exact_mod_cast (show j+1 ≤ K+i by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]

def test (w : Word m) (vp : Bool) (b : ℝ) (K i j : ℕ) :=
  b^(i+j) * amp w (alt vp (i+j)) * width K i j

def budget (w : Word m) (b : ℝ) (K : ℕ) :=
  b^K * (amp w true + amp w false) * (K:ℝ)^2

theorem subsolution (hw : Mixed w) (hb : 1 < b) (hlt : b < rate w)
    (hK : rate w ≤ (rate w-b)*K) (i j : ℕ) (hW : 0 < width K i j) :
    let c := freq w (alt vp (i+j))
    c * test w vp b K (i+1) (j+1) ≤
      c * (test w vp b K i (j+1) + test w vp b K (i+1) j) +
      (2-c) * test w vp b K i j := by
  have h := taper (hw.pos (alt vp (i+j)))
    (by linarith [hw.add (alt vp (i+j)), hw.pos (!(alt vp (i+j)))]) hb hlt
    (amp_pos hw _) (amp_pos hw _) hW
    (hK.trans (mul_le_mul_of_nonneg_left (width_ge hW) (by linarith)))
    (relation hw (alt vp (i+j)))
  have h' := mul_le_mul_of_nonneg_left h (pow_nonneg (by linarith : 0 ≤ b) (i+j))
  dsimp only [test]
  rw [Nat.succ_add, ← Nat.add_assoc i j 1, Nat.succ_add i j]
  simp only [toggle, Bool.not_not, pow_succ, width, Nat.cast_add, Nat.cast_one] at *
  linear_combination h'

theorem comparison (hw : Mixed w) (hb : 1 < b) (hlt : b < rate w)
    (hK : rate w ≤ (rate w-b)*K) (G : Grid w vp k R)
    (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    test w vp b K i j ≤ budget w b K * G.D i j := by
  have hp : 0 < b := by linarith
  have ht := amp_pos hw true
  have hf := amp_pos hw false
  have hB : 0 ≤ budget w b K := by unfold budget; positivity
  have hD := G.one hw i j hi hj
  by_cases h : 0 < width K i j
  · by_cases he : i = 0 ∨ j = 0
    · have hd : i+j ≤ K := by
        have heq : width K i j = (K:ℝ)^2 - ((i:ℝ)+j)^2 := by
          rcases he with rfl|rfl <;> simp [width]
        rw [heq] at h
        have hle : (i:ℝ)+j ≤ K := by nlinarith [(show (0:ℝ) ≤ K by positivity)]
        exact_mod_cast hle
      have ha : amp w (alt vp (i+j)) ≤ amp w true + amp w false := by
        cases alt vp (i+j) <;> linarith
      apply le_trans _ (le_mul_of_one_le_right hB hD)
      exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ hb.le hd) ha (amp_pos hw _).le
          (by positivity)) (sub_le_self _ (sq_nonneg _)) h.le (by positivity)
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by tauto : i ≠ 0)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by tauto : j ≠ 0)
      have hW : 0 < width K i j := by simpa [width] using h
      have h₁ := comparison hw hb hlt hK G i (j+1) (by omega) hj
      have h₂ := comparison hw hb hlt hK G (i+1) j hi (by omega)
      have h₃ := comparison hw hb hlt hK G i j (by omega) (by omega)
      have hc := hw.pos (alt vp (i+j))
      have hd : 0 ≤ 2 - freq w (alt vp (i+j)) := by
        linarith [hw.add (alt vp (i+j)),hw.pos (!(alt vp (i+j)))]
      apply le_of_mul_le_mul_left _ hc
      apply le_trans (subsolution hw hb hlt hK i j hW)
      apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc.le)
        (mul_le_mul_of_nonneg_left h₃ hd))
      have hrec := mul_le_mul_of_nonneg_left (G.recurrence hw i j hi hj) hB
      linear_combination hrec
  · apply le_trans _ (mul_nonneg hB (by linarith : 0 ≤ G.D i j))
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (amp_pos hw _).le)
      (le_of_not_gt h)
termination_by i+j

end R4
