module

public import R4.Recurrence

@[expose] public section
noncomputable section
namespace R4
variable {m : ℕ} {w : Word m}

def rate (w : Word m) := Real.sqrt (1 + 2 / (freq w true * freq w false))

def amp (w : Word m) (s : Bool) :=
  if s then rate w else (1 + freq w false) / freq w false

theorem rate_sq (hw : Mixed w) :
    rate w ^ 2 = 1 + 2 / (freq w true * freq w false) := by
  have := hw.pos true
  have := hw.pos false
  exact Real.sq_sqrt (by positivity)

theorem rate_gt (hw : Mixed w) : 1 < rate w := by
  have h₁ := hw.pos true
  have h₂ := hw.pos false
  have h : 0 < 2 / (freq w true * freq w false) := by positivity
  have h' : 0 ≤ rate w := Real.sqrt_nonneg _
  nlinarith [rate_sq hw]

theorem amp_pos (hw : Mixed w) (s : Bool) : 0 < amp w s := by
  have := hw.pos false
  unfold amp
  split
  · linarith [rate_gt hw]
  · positivity

theorem relation (hw : Mixed w) (s : Bool) :
    let c := freq w s
    c * rate w ^ 2 * amp w s =
      2*c*rate w*amp w (!s) + (2-c)*amp w s := by
  have hp := hw.pos true
  have hq := hw.pos false
  have ha : freq w true + freq w false = 1 := hw.add true
  cases s <;> simp only [amp, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
  · rw [show 2 * freq w false * rate w * rate w = 2 * freq w false * rate w ^ 2 by ring]
    rw [rate_sq hw]
    field_simp
    rw [show freq w true = 1 - freq w false by linarith]
    ring
  · rw [rate_sq hw]
    field_simp
    rw [show freq w true = 1 - freq w false by linarith]
    ring

-- A quadratic taper on a diagonal strip pays for replacing the critical
-- base L with b < L. Only positions with strictly positive taper need comparison.
theorem taper {c L b f g W : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hb : 1 < b)
    (hlt : b < L) (hf : 0 < f) (hg : 0 < g) (hW : 0 < W) (h : L ≤ (L-b)*W)
    (eq : c*L^2*f = 2*c*L*g + (2-c)*f) :
    c*b^2*f*W ≤ c*b*g*(2*W-2) + (2-c)*f*W := by
  have hL : 0 < L := by linarith
  have h₁ : b*W ≤ L*(W-1) := by linarith
  have h₂ : b^2*W ≤ L^2*W := by gcongr
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hL)
  calc
    _ = (2*c*L*g + (2-c)*f)*b^2*W := by rw [← eq]; ring
    _ = 2*c*L*g*b*(b*W) + (2-c)*f*(b^2*W) := by ring
    _ ≤ 2*c*L*g*b*(L*(W-1)) + (2-c)*f*(L^2*W) := by
      have : 0 ≤ 2-c := by linarith
      have : 0 < b := by linarith
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = _ := by ring

end R4
