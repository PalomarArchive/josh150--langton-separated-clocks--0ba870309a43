module

public import ExactOdd

@[expose] public section
/- Independent restatement of the table equations from imfinn/langton-two-black,
   positive_speed/Langton/SquareTimeClock.lean, revision 55d4e6d.
   Real-valued equations, after casting the integer table. -/
noncomputable section
namespace Compare
open R4.Odd
def e (a b : ℕ) : ℝ := if (a+b)%2 = 0 then 0 else 1
structure Table where
  G : ℕ → ℕ → ℝ
  bottom : ∀ a, G a 0 = 0
  start : ∀ b, G 1 b = e 0 b
  next : ∀ a b, G (a+2) (b+1) = G (a+1) (b+1) +
    2*G (b+1) (a+1) + 2*e (a+1) (b+1)

variable (T : Table)
def out (a b : ℕ) := 2*T.G a b + e a b
def incoming (a b : ℕ) := -2*T.G (a+1) b + e a b
def gap (a b : ℕ) := if a = 0 ∨ b = 0 then 0 else 2*(T.G a b + T.G b a + e a b)

theorem flip (a b : ℕ) : e (a+1) b = 1 - e a b := by
  unfold e; split_ifs <;> first | omega | norm_num

theorem symm (a b : ℕ) : e a b = e b a := by unfold e; rw [Nat.add_comm]

private theorem X_induction {motive : ℕ → ℕ → Prop}
    (base : ∀ j, motive 0 j)
    (step : ∀ i j, motive i j → motive j i → motive (i+1) j)
    (i j : ℕ) : motive i j := by
  cases i with
  | zero => exact base j
  | succ i => exact step i j (X_induction base step i j) (X_induction base step j i)
termination_by i+j

theorem shift (a b : ℕ) : out T (a+1) b = Z (a+1) b + 1/2 := by
  cases b with
  | zero =>
    rw [out,T.bottom,Z,zeroX]
    unfold e
    split_ifs <;> first | omega | norm_num
  | succ b =>
    rw [Z]
    induction a,b using X_induction with
    | base j =>
      rw [out,T.start,flip,zeroX]
      unfold e
      split_ifs <;> first | omega | norm_num
    | step i j h g =>
      unfold out at *
      rw [T.next,flip (i+1),east]
      rw [symm (j+1) (i+1)] at g
      linarith only [h,g]

theorem inward (a b : ℕ) : incoming T a b = -Z (a+1) b + 1/2 := by
  have h := shift T a b
  rw [out,flip] at h
  unfold incoming; linarith

theorem cross (b : ℕ) : incoming T 0 b = Z 0 b + 1/2 := by
  rw [inward,advance,seam]; ring

theorem field (a b : ℕ) : gap T a b = width a b / 2 := by
  cases a with
  | zero => simp [gap]
  | succ a =>
    cases b with
    | zero => rw [swap,seam]; simp [gap]
    | succ b =>
      have h := shift T a (b+1)
      have g := shift T b (a+1)
      unfold out at h g
      rw [symm (b+1) (a+1)] at g
      simp only [gap,Nat.succ_ne_zero,or_self,ite_false,width]
      linarith only [h,g]
end Compare

namespace Compare
open R4.Odd
def avg (f : ℕ → ℕ → ℝ) (i j : ℕ) :=
  (f i j + f (i+1) j + f i (j+1) + f (i+1) (j+1))/4

theorem rayStep (i j : ℕ) : Z (i+1) j = 2+Z i j+2*Z j i := by
  rw [advance,width]; ring

theorem smooth {w : R4.Word 2} (hw : w 0 ≠ w 1) (v : Bool) (i j : ℕ) :
    avg Z i j = R4.Sharp.X w v i j := by
  induction i,j using X_induction with
  | base j =>
    rw [avg,advance 0 j,advance 0 (j+1),seam,seam,R4.Sharp.X]; ring
  | step i j h g =>
    rw [R4.Binary.east2 hw,← h,← g]
    unfold avg
    simp only [rayStep]
    ring

theorem smoothGap (T : Table) {w : R4.Word 2} (hw : w 0 ≠ w 1) (v : Bool) (i j : ℕ) :
    avg (gap T) i j = R4.Binary.L w v i j := by
  rw [R4.Binary.L,← smooth hw,← smooth hw]
  simp only [avg,field,width]; ring

-- The center line is counted once in each direction. At a=0 both scores coincide.
def outward (T : Table) (a b : ℕ) := if a = 0 then incoming T 0 b else out T a b
theorem rayOut (T : Table) (a b : ℕ) : outward T a b = Z a b + 1/2 := by
  cases a with
  | zero => exact cross T b
  | succ a => exact shift T a b

theorem smoothOut (T : Table) {w : R4.Word 2} (hw : w 0 ≠ w 1) (v : Bool) (i j : ℕ) :
    avg (outward T) i j = R4.Sharp.X w v i j + 1/2 := by
  rw [← smooth hw]; simp only [avg,rayOut]; ring

theorem smoothIn (T : Table) {w : R4.Word 2} (hw : w 0 ≠ w 1) (v : Bool) (i j : ℕ) :
    avg (incoming T) i j = -R4.Sharp.X w v (i+1) j + 1/2 := by
  rw [← smooth hw]; simp only [avg,inward]; ring
end Compare
