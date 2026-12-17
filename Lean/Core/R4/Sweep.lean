module

public import R4.Center

@[expose] public section
noncomputable section
namespace R4.Sharp
open Finset
variable {m : ℕ} {w : Word m} {v : Bool}

-- X i j is the incoming horizontal magnitude, Y i j = X j i.
def X (w : Word m) (v : Bool) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | i+1,j => (1 + X w v i j + X w v j i) / freq w (alt v (i+j)) - X w v i j
termination_by i j => i+j

def D (w : Word m) (v : Bool) (i j : ℕ) :=
  (1 + X w v i j + X w v j i) / freq w (alt v (i+j))

theorem symD (w : Word m) (v : Bool) (i j : ℕ) : D w v i j = D w v j i := by
  unfold D; rw [Nat.add_comm i j]; ring

theorem east (w : Word m) (v : Bool) (i j : ℕ) :
    X w v (i+1) j = D w v i j - X w v i j := by rw [X]; rfl

theorem north (w : Word m) (v : Bool) (i j : ℕ) :
    X w v (j+1) i = D w v i j - X w v j i := by rw [east,symD]

theorem scaleD (hw : Mixed w) (v : Bool) (i j : ℕ) :
    freq w (alt v (i+j)) * D w v i j = 1 + X w v i j + X w v j i :=
  mul_div_cancel₀ _ (hw.pos _).ne'

theorem c_le (hw : Mixed w) (s : Bool) : freq w s ≤ 1 :=
  by linarith [hw.add s,hw.pos (!s)]

theorem x_pos (hw : Mixed w) (v : Bool) (i j : ℕ) : 0 ≤ X w v i j := by
  match i with
  | 0 => rw [X]
  | i+1 =>
    rw [east, sub_nonneg,D,le_div_iff₀ (hw.pos _)]
    exact (mul_le_of_le_one_right (x_pos hw v i j) (c_le hw _)).trans
      (by linarith [x_pos hw v j i])
termination_by i+j

theorem d_pos (hw : Mixed w) (v : Bool) (i j : ℕ) :
    1 + X w v i j + X w v j i ≤ D w v i j := by
  unfold D; rw [le_div_iff₀ (hw.pos _)]
  exact mul_le_of_le_one_right (by linarith [x_pos hw v i j,x_pos hw v j i]) (c_le hw _)

theorem d_one (hw : Mixed w) (v : Bool) (i j : ℕ) : 1 ≤ D w v i j :=
  by linarith [d_pos hw v i j,x_pos hw v i j,x_pos hw v j i]

theorem homogeneous (hw : Mixed w) (v : Bool) (i j : ℕ) :
    D w v (i+1) (j+1) + 2 = (D w v i (j+1)+2) + (D w v (i+1) j+2) +
      wt w (alt v (i+j))*(D w v i j+2) := by
  have a := scaleD hw v i j
  have b := scaleD hw v i (j+1)
  have d := scaleD hw v (i+1) j
  have e := scaleD hw v (i+1) (j+1)
  have hf : freq w (!(alt v (i+j))) = 1 - freq w (alt v (i+j)) :=
    by linarith [hw.add (alt v (i+j))]
  rw [← Nat.add_assoc, toggle, hf] at b
  rw [Nat.succ_add,toggle,hf] at d
  rw [Nat.succ_add, ← Nat.add_assoc i j 1,toggle,toggle,Bool.not_not] at e
  apply mul_left_cancel₀ (hw.pos (alt v (i+j))).ne'
  rw [mul_add _ (_ + _ + _), ← mul_assoc _ (wt _ _) _,wt,mul_div_cancel₀ _ (hw.pos _).ne']
  linarith only [a,b,d,e,east w v i (j+1),north w v (i+1) j,east w v i j,north w v i j]

def factor (w : Word m) := 2 + 2/freq w true + 2/freq w false

theorem factor_le (hw : Mixed w) (s : Bool) : 2 + 2/freq w s ≤ factor w := by
  have ht := hw.pos true
  have hf := hw.pos false
  unfold factor
  cases s <;> linarith [show 0 < 2/freq w true by positivity,show 0 < 2/freq w false by positivity]

theorem fpos (hw : Mixed w) : 0 < factor w := by
  have ht := hw.pos true
  have hf := hw.pos false
  unfold factor; positivity

theorem edgeD (hw : Mixed w) (v : Bool) (i : ℕ) :
    D w v (i+1) 0 = D w v i 0 + 2/freq w (alt v (i+1)) := by
  have a := scaleD hw v i 0
  have b := scaleD hw v (i+1) 0
  simp only [Nat.add_zero] at a b
  rw [show X w v 0 i = 0 by rw [X]] at a
  rw [show X w v 0 (i+1) = 0 by rw [X]] at b
  apply mul_left_cancel₀ (hw.pos (alt v (i+1))).ne'
  rw [mul_add, mul_div_cancel₀ _ (hw.pos _).ne']
  have h := hw.add (alt v i)
  rw [← toggle] at h
  linarith only [a,b,east w v i 0,congrArg (fun z => z*D w v i 0) h]

theorem major_axis (hw : Mixed w) (v : Bool) (i : ℕ) :
    D w v i 0 + 2 ≤ factor w * G w v (i+1) 1 := by
  have f := fpos hw
  induction i with
  | zero =>
    have h : D w v 0 0 + 2 ≤ factor w := by
      simp only [D, X,add_zero]
      have hc := hw.pos (alt v 0)
      linarith [factor_le hw (alt v 0), show 0 < 1/freq w (alt v 0) by positivity,
        show 2/freq w (alt v 0) = 2*(1/freq w (alt v 0)) by ring]
    exact h.trans (le_mul_of_one_le_right f.le (positive hw v _ _))
  | succ i ih =>
    rw [edgeD hw, green w v (i+1) 0, bottom,bottom]
    have hp : 0 ≤ factor w * wt w (alt v (i+1+0)) :=
      mul_nonneg f.le (by linarith [wt_one hw (alt v (i+1+0))])
    linarith [factor_le hw (alt v (i+1))]

theorem symG (w : Word m) (v : Bool) (i j : ℕ) : G w v i j = G w v j i := by
  match i,j with
  | 0,_ | _,0 => simp
  | i+1,j+1 =>
    rw [green,green w v j i,Nat.add_comm i j,symG w v i (j+1),symG w v (i+1) j,symG w v i j]
    ring
termination_by i+j

theorem major (hw : Mixed w) (v : Bool) (i j : ℕ) :
    D w v i j + 2 ≤ factor w * G w v (i+1) (j+1) := by
  match i,j with
  | i,0 => exact major_axis hw v i
  | 0,j => rw [symD,symG]; exact major_axis hw v j
  | i+1,j+1 =>
    rw [homogeneous hw,green w v (i+1) (j+1),show i+1+(j+1) = i+j+1+1 by omega,
      toggle,toggle,Bool.not_not]
    have h : 0 ≤ wt w (alt v (i+j)) := by linarith [wt_one hw (alt v (i+j))]
    linear_combination major hw v i (j+1) + major hw v (i+1) j + wt w (alt v (i+j))*major hw v i j
termination_by i+j

-- A mixed difference telescopes the cost of a whole square.
theorem rise (hw : Mixed w) (v : Bool) (i j : ℕ) :
    G w v i j ≤ (G w v (i+1) (j+1) - G w v (i+1) j) -
      (G w v i (j+1) - G w v i j) := by
  rw [green]
  have hp := mul_nonneg (show 0 ≤ wt w (alt v (i+j)) by linarith [wt_one hw (alt v (i+j))])
    (show 0 ≤ G w v i j by linarith [positive hw v i j])
  linarith

theorem area (hw : Mixed w) (v : Bool) (k : ℕ) :
    ∑ i ∈ range k, ∑ j ∈ range k, G w v i j ≤ G w v k k := by
  have row (i : ℕ) : ∑ j ∈ range k, G w v i j ≤ G w v (i+1) k - G w v i k := by
    apply le_trans (sum_le_sum (s := range k) (fun j _ => rise hw v i j))
    rw [sum_sub_distrib,sum_range_sub,sum_range_sub,bottom,bottom]
    linarith
  apply le_trans (sum_le_sum (s := range k) (fun i _ => row i))
  rw [sum_range_sub (fun i => G w v i k),left]
  linarith

theorem price (hw : Mixed w) (v : Bool) (k : ℕ) :
    ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), D w v i j ≤
      factor w * G w v (k+2) (k+2) := by
  have shift (f : ℕ → ℝ) (hf : 0 ≤ f 0) :
      ∑ i ∈ range (k+1), f (i+1) ≤ ∑ i ∈ range (k+2), f i := by
    rw [sum_range_succ' f (k+1)]; exact le_add_of_nonneg_right hf
  have h (i j : ℕ) : 0 ≤ G w v i j := by linarith [positive hw v i j]
  calc
    _ ≤ ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), factor w * G w v (i+1) (j+1) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => by linarith [major hw v i j]
    _ = factor w * ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), G w v (i+1) (j+1) :=
      by simp only [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (fpos hw).le
      apply le_trans _ (area hw v (k+2))
      apply le_trans _ (shift (fun i => ∑ j ∈ range (k+2), G w v i j)
        (sum_nonneg fun j _ => h _ _))
      exact sum_le_sum fun i _ => shift (G w v (i+1)) (h _ _)
end R4.Sharp
