module

public import R4.Attain

@[expose] public section
noncomputable section
namespace R4.Odd
open Finset

-- The board has side 2*k+3. Omit the center row and column in this grid.
def coord (k i : ℕ) (s : Bool) : ℤ := if s then (k:ℤ)+2+i else (k:ℤ)-i

theorem nextCoord (k i : ℕ) (s : Bool) :
    coord k (i+1) s = coord k i s + step s := by
  cases s <;> simp [coord,step] <;> omega

theorem inside {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) (s t : Bool) :
    Inside (2*k+3) (coord k i s) (coord k j t) := by
  unfold Inside coord; split_ifs <;> omega

-- Structural recursion on the distance sum keeps private auxiliary
-- declarations distinct from those generated for R4.Sharp.X during replay.
def sweep : ℕ → ℕ → ℕ → ℝ
  | 0,_,j => if j%2 = 0 then 3/2 else 1/2
  | _+1,0,j => if j%2 = 0 then 3/2 else 1/2
  | d+1,i+1,j => 2 + sweep d i j + 2 * sweep d j i

def X (i j : ℕ) := sweep (i+j) i j

theorem zeroX (j : ℕ) : X 0 j = if j%2 = 0 then 3/2 else 1/2 := by
  cases j <;> simp [X,sweep]

theorem east (i j : ℕ) : X (i+1) j = 2 + X i j + 2 * X j i := by
  unfold X; rw [Nat.succ_add,sweep,Nat.add_comm j i]

def L (i j : ℕ) := 1 + X i j + X j i
def headCost (k : ℕ) := 2 * L k k
def area (k : ℕ) := 4 * ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), L i j

end R4.Odd
