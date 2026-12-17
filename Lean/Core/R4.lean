module

public import R4.States
public import R4.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section
/-! R4 for additive clocks with real coefficients on square boards. -/
noncomputable section
namespace R4
open Filter Finset
open scoped ENNReal
variable {m : ℕ} {w : Word m}

theorem mixed_of_letters (letters : ∀ l, ∃ i, w i = l) : Mixed w := by
  obtain ⟨i,_⟩ := letters true
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  refine ⟨hm, fun l => ?_⟩
  unfold freq
  apply div_pos _ (by exact_mod_cast hm)
  obtain ⟨j,hj⟩ := letters l
  exact sum_pos' (fun _ _ => by split <;> norm_num) ⟨j,mem_univ _,by simp [hj]⟩

-- Infimum of the ranges. Extended nonnegative reals avoid any requirement
-- to assume attainment, an upper bound, or even existence of a clock.
def M (w : Word m) (vp : Bool) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (C : Clock m) (_ : Valid w vp n C) (R : ℝ) (_ : RangeBound n C R),
    ENNReal.ofReal R

theorem exponential (letters : ∀ l, ∃ i, w i = l) (vp : Bool)
    {b : ℝ} (hb : 1 < b) (hlt : b < rate w) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (b^n) ≤ M w vp n := by
  have hw := mixed_of_letters letters
  filter_upwards [head_exponential hw vp hb hlt] with n hn
  unfold M
  refine le_iInf fun C => le_iInf fun hv => le_iInf fun R => le_iInf fun hr => ?_
  exact ENNReal.ofReal_le_ofReal (hn C (valid_iff.mp hv) R (range_head hw hr))

theorem r4 (letters : ∀ l, ∃ i, w i = l) (vp : Bool) :
    ENNReal.ofReal (Real.sqrt (1 + 2 / (freq w true * freq w false))) ≤
      liminf (fun n : ℕ => M w vp n ^ ((n:ℝ)⁻¹)) atTop := by
  change ENNReal.ofReal (rate w) ≤ _
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  have hfin := (lt_trans ha ENNReal.ofReal_lt_top).ne
  have he := (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp ha
  obtain ⟨b,hb,hlt⟩ := exists_between (max_lt (rate_gt (mixed_of_letters letters)) he)
  obtain ⟨hb₁,hb₂⟩ := max_lt_iff.mp hb
  refine le_liminf_of_le (h := ?_)
  filter_upwards [exponential letters vp hb₁ hlt,eventually_ge_atTop 1] with n hn hp
  rw [ENNReal.ofReal_pow (by linarith : 0 ≤ b)] at hn
  have h := ENNReal.rpow_le_rpow hn (by positivity : 0 ≤ (n:ℝ)⁻¹)
  rw [ENNReal.pow_rpow_inv_natCast (by omega : n ≠ 0)] at h
  exact le_trans ((ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr hb₂).le h

#print axioms r4
end R4
