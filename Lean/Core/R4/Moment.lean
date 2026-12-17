module

public import R4.Paths

@[expose] public section
noncomputable section
namespace R4.Sharp
variable {m : ℕ} {w : Word m} {v : Bool}

def U (w : Word m) (v : Bool) (d : ℕ) := rate w ^ d * amp w (alt v d)

theorem upos (hw : Mixed w) (v : Bool) (d : ℕ) : 0 < U w v d :=
  mul_pos (pow_pos (lt_trans zero_lt_one (rate_gt hw)) _) (amp_pos hw _)

theorem recU (hw : Mixed w) (v : Bool) (d : ℕ) :
    U w v (d+2) = 2*U w v (d+1)+wt w (alt v d)*U w v d := by
  unfold U wt
  rw [toggle v (d+1),toggle,Bool.not_not,pow_add,pow_succ,div_mul_eq_mul_div]
  have hc := hw.pos (alt v d)
  apply mul_left_cancel₀ hc.ne'
  rw [mul_add,mul_div_cancel₀ _ hc.ne']
  have h := relation hw (alt v d)
  dsimp only at h
  linear_combination (rate w^d)*h

theorem mass (hw : Mixed w) (v : Bool) (d : ℕ) :
    U w v d ≤ (U w v 0 + U w v 1)*run w v d (fun h => 2^h) := by
  match d with
  | 0 => rw [run,pow_zero,mul_one]; linarith [upos hw v 1]
  | 1 => rw [run,pow_one]; linarith [upos hw v 0,upos hw v 1]
  | d+2 =>
    rw [recU hw,run]
    simp only [pow_succ',scale_run]
    have ht : 0 ≤ wt w (alt v d) := by linarith [wt_one hw (alt v d)]
    linear_combination 2*mass hw v (d+1) + wt w (alt v d)*mass hw v d

-- An elementary majorant for a reciprocal first moment. A unit step
-- increases the denominator by A-1 while a diagonal decreases it by two.
theorem fraction_step {P Q A D : ℝ} (_hp : 0 < P) (hq : 0 ≤ Q) (ha : 1 ≤ A)
    (hd : A+4 ≤ D) (h : 4*Q ≤ P*(A-1)) :
    P/(D+(A-1)) + Q/(D-2) ≤ (P+Q)/D := by
  have h1 : 0 < D + (A-1) := by linarith
  have h2 : 0 < D-2 := by linarith
  have h3 : 0 < D := by linarith
  have h4 : 2*Q*(D+(A-1)) ≤ P*(A-1)*(D-2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h h2.le)
    nlinarith [mul_nonneg hq (show 0 ≤ D-A-3 by linarith)]
  field_simp
  linarith

def cost (w : Word m) (s : Bool) :=
  4 * (wt w s * amp w s) / (2 * (rate w * amp w (!s)))
def slope (w : Word m) := 1 + cost w true + cost w false

theorem enough (hw : Mixed w) : 1 ≤ slope w ∧ ∀ (v : Bool) (d : ℕ),
    4 * (wt w (alt v d) * U w v d) ≤ 2 * U w v (d+1) * (slope w - 1) := by
  have hr := lt_trans zero_lt_one (rate_gt hw)
  have hc (s : Bool) : 0 ≤ cost w s :=
    div_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (by linarith [wt_one hw s]) (amp_pos hw s).le))
      (by have := amp_pos hw (!s); positivity)
  constructor
  · unfold slope; linarith [hc true,hc false]
  intro v d
  have h : cost w (alt v d) ≤ slope w - 1 := by
    unfold slope; cases alt v d <;> linarith [hc true,hc false]
  unfold cost at h
  rw [div_le_iff₀ (by have := amp_pos hw (!(alt v d)); positivity)] at h
  unfold U
  rw [toggle,pow_succ]
  linear_combination (rate w^d)*h

def invWeight (s : ℕ) (h : ℕ) : ℝ := 2^h / ((s:ℝ)+h+1)
def denom (A : ℝ) (d s : ℕ) : ℝ := d+A*((s:ℝ)+1)+4

theorem moment (hw : Mixed w) (v : Bool) (B : ℝ) (hb : 0 < B)
    (hb₀ : 2*(slope w+5) ≤ B*U w v 0) (hb₁ : 2*(slope w+5) ≤ B*U w v 1)
    (d s : ℕ) :
    run w v d (invWeight s) ≤ B*U w v d / denom (slope w) d s := by
  have ha := (enough hw).1
  have ha' : 0 < slope w := by linarith
  have hD (d : ℕ) : slope w+4 ≤ denom (slope w) d s := by
    unfold denom; nlinarith [mul_nonneg ha'.le (Nat.cast_nonneg (α := ℝ) s)]
  match d with
  | 0 =>
    rw [run,invWeight,div_le_div_iff₀ (by positivity) (by unfold denom; positivity)]
    simp [denom]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (show 0 ≤ B*U w v 0 - slope w by linarith)]
  | 1 =>
    rw [run,invWeight,div_le_div_iff₀ (by positivity) (by unfold denom; positivity)]
    simp [denom]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (show 0 ≤ B*U w v 1 - 2*slope w by linarith)]
  | d+2 =>
    have ht := wt_one hw (alt v d)
    have he : (fun h => invWeight s (h+1)) = (fun h => 2*invWeight (s+1) h) := by
      funext h; simp only [invWeight,pow_succ,Nat.cast_succ]; ring
    rw [run,he,scale_run]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (moment hw v B hb hb₀ hb₁ (d+1) (s+1))
      (by norm_num : (0:ℝ) ≤ 2)) (mul_le_mul_of_nonneg_left (moment hw v B hb hb₀ hb₁ d s)
        (by linarith : 0 ≤ wt w (alt v d)))) ?_
    have e1 : denom (slope w) (d+1) (s+1) = denom (slope w) (d+2) s + (slope w-1) :=
      by unfold denom; push_cast; ring
    have e2 : denom (slope w) d s = denom (slope w) (d+2) s - 2 :=
      by unfold denom; push_cast; ring
    rw [e1,e2,recU hw]
    have h := fraction_step (by linarith [upos hw v (d+1)] : 0 < 2*U w v (d+1))
      (mul_nonneg (by linarith) (upos hw v d).le) ha (hD (d+2)) ((enough hw).2 v d)
    linear_combination B*h
termination_by d
end R4.Sharp
