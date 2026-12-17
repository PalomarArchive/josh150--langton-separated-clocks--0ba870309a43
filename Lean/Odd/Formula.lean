module

public import OddSpec
public import Lower

@[expose] public section
noncomputable section
namespace R4.Odd
open Finset Ant

-- Use a common upper cutoff N in order to take mixed differences.
def K (N a b : ℕ) : ℝ :=
  ∑ r ∈ range (N+1), (4:ℝ)^r * (a.choose r : ℝ) * (b.choose r : ℝ)

theorem left (N b : ℕ) : K N 0 b = 1 := by
  rw [K,sum_range_succ']
  simp

theorem bottom (N a : ℕ) : K N a 0 = 1 := by
  rw [K,sum_range_succ']
  simp

theorem top (N : ℕ) : K N N N = oddSum N := by
  unfold K oddSum
  exact sum_congr rfl fun i _ => by ring

theorem mixedDiff (N a b : ℕ) (ha : a < N) :
    (K N (a+1) (b+1) - K N (a+1) b) - (K N a (b+1) - K N a b) =
      4 * K N a b := by
  unfold K
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,sum_range_succ',
    sum_range_succ _ N,Nat.choose_eq_zero_of_lt ha]
  simp only [Nat.choose_zero_right,Nat.cast_one,Nat.cast_zero,mul_zero,zero_mul,
    sub_self,add_zero,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Nat.choose_succ_succ,Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem fromCorner (N i j : ℕ) (hi : i < N) (hj : j < N) :
    1 + L i j = K N (i+1) (j+1) := by
  match i,j with
  | 0,0 =>
    have a := mixedDiff N 0 0 hi
    rw [bottom,left,left] at a
    norm_num [L,zeroX]; linarith
  | i+1,0 =>
    have a := mixedDiff N (i+1) 0 hi
    rw [bottom,bottom] at a
    rw [boundary]
    linarith only [a,fromCorner N i 0 (by omega) hj]
  | 0,j+1 =>
    have a := mixedDiff N 0 (j+1) hi
    rw [left,left] at a
    have e : L 0 (j+1) = L 0 j + 4 := by
      have h := boundary j; unfold L at h ⊢; linarith only [h]
    rw [e]
    linarith only [a,fromCorner N 0 j hi (by omega)]
  | i+1,j+1 =>
    rw [square]
    linarith only [mixedDiff N (i+1) (j+1) hi,fromCorner N i (j+1) (by omega) hj,
      fromCorner N (i+1) j hi (by omega),fromCorner N i j (by omega) (by omega)]
termination_by i+j

theorem headFormula (k : ℕ) : headCost k = oddHead (k+1) := by
  rw [headCost,oddHead,← top,← fromCorner _ k k (by omega) (by omega)]
  ring

theorem telescope (N : ℕ) :
    4 * (∑ i ∈ range N, ∑ j ∈ range N, K N i j) = oddSum N - 1 := by
  have row (i : ℕ) (hi : i < N) :
      4 * (∑ j ∈ range N, K N i j) = K N (i+1) N - K N i N := by
    rw [mul_sum]
    simp_rw [← mixedDiff N i _ hi]
    rw [sum_sub_distrib,sum_range_sub,sum_range_sub,bottom,bottom]
    ring
  rw [mul_sum]
  apply Eq.trans (sum_congr rfl (fun i hi => row i (mem_range.mp hi)))
  rw [sum_range_sub (fun i => K N i N),top,left]

theorem fieldFormula (k : ℕ) : area k = oddField (k+1) := by
  have row (i : ℕ) (hi : i < k+1) :
      (∑ j ∈ range (k+2), K (k+2) (i+1) j) =
      (∑ j ∈ range (k+1), L i j) + ((k:ℝ)+2) := by
    rw [sum_range_succ',bottom]
    have e : (∑ j ∈ range (k+1), K (k+2) (i+1) (j+1)) =
        ∑ j ∈ range (k+1), (1+L i j) := by
      refine sum_congr rfl fun j hj => ?_
      exact (fromCorner _ _ _ (by omega) (by have := mem_range.mp hj; omega)).symm
    rw [e,sum_add_distrib]
    simp; ring
  have p := telescope (k+2)
  rw [sum_range_succ' _ (k+1),sum_congr rfl (fun i hi => row i (mem_range.mp hi)),
      sum_add_distrib] at p
  simp only [left,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at p
  push_cast at p
  unfold area oddField
  push_cast
  rw [Nat.add_assoc k 1 1]
  linarith only [p]
end R4.Odd
