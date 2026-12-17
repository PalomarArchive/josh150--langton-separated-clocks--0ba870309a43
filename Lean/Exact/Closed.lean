module

public import Prices
public import Formula

@[expose] public section
noncomputable section
namespace R4.Prices
open Ant

theorem diagonal (k : ℕ) : S k = oddSum k := by
  cases k with
  | zero => simp [S,oddSum]
  | succ k =>
    have h := Odd.headFormula k
    rw [(oddPrices k).1,oddHead] at h
    linarith only [h]

theorem evenClosed (k : ℕ) :
    (exactHead k : ℝ) = oddSum (k+1) - oddSum k - 2 ∧
    (exactPrice k : ℝ) - exactHead k =
      (oddSum (k+2) - oddSum (k+1))/2 - 1 - (2*(k:ℝ)+3)^2 := by
  simpa only [diagonal] using evenPrices k
end R4.Prices
