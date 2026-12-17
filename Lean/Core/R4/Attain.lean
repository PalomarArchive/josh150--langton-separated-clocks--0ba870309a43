module

public import R4.Even

@[expose] public section
noncomputable section
namespace R4.Binary
open Sharp Finset
variable {w : Word 2} {v : Bool} {C : Clock 2} {k n : ℕ} {R : ℝ}

def fieldCost (n : ℕ) (C : Clock 2) := ∑ p ∈ board n, gap C p.1 p.2

theorem splitRange : RangeBound n C R ↔ HeadBound n C (R - fieldCost n C) := by
  constructor
  · intro h x y hi b u t hu g
    let P : Field 2 := fun z => if C.φ z.1 z.2 0 ≤ C.φ z.1 z.2 1 then 1 else 0
    let Q : Field 2 := fun z => if C.φ z.1 z.2 0 ≤ C.φ z.1 z.2 1 then 0 else 1
    have eq : fieldCost n C =
        (∑ p ∈ board n, C.φ p.1 p.2 (P p)) - ∑ p ∈ board n, C.φ p.1 p.2 (Q p) := by
      rw [fieldCost,← sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      unfold gap P Q
      split
      · rw [abs_of_nonpos (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith)]
    specialize h x y hi b P u t hu g Q
    unfold score at h
    rw [eq]; linarith
  · intro h x y hi b P u t hu g Q
    specialize h x y hi b u t hu g
    have le : (∑ p ∈ board n, C.φ p.1 p.2 (P p)) -
        ∑ p ∈ board n, C.φ p.1 p.2 (Q p) ≤ fieldCost n C := by
      rw [← sum_sub_distrib,fieldCost]
      apply sum_le_sum
      intro p _
      have two (i : Fin 2) : i = 0 ∨ i = 1 := by omega
      unfold gap
      rcases two (P p) with a|a <;> rcases two (Q p) with b|b <;>
        rw [a,b] <;> first | exact le_abs_self _ | (rw [abs_sub_comm]; exact le_abs_self _) | simp
    unfold score
    linarith

def cost (w : Word 2) (v : Bool) (k : ℕ) :=
  2 * L w v k k + 4 * ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), L w v i j

theorem fieldLower (hw : w 0 ≠ w 1) (hg : Gains w v (2*k+2) C) :
    4 * ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), L w v i j ≤ fieldCost (2*k+2) C := by
  rw [fieldCost,areaSum]
  simp only [mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have a : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  have b : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  obtain ⟨r,s⟩ := propagate hw hg i j a b
  have p (x y : Bool) := (site hw hg i j a b x y).1
  unfold four at r s ⊢
  unfold L
  linarith only [r,s,p false false,p false true,p true false,p true true]

theorem necessary (hw : w 0 ≠ w 1) (hc : Valid w v (2*k+2) C)
    (hr : RangeBound (2*k+2) C R) : cost w v k ≤ R := by
  have hg := valid_iff.mp hc
  unfold cost
  linarith only [fieldLower hw hg,corner hw hg (splitRange.mp hr)]

theorem monoX (hw : w 0 ≠ w 1) (v : Bool) (i j u t : ℕ) (a : i ≤ u) (b : j ≤ t) :
    X w v i j ≤ X w v u t := by
  cases i with
  | zero => rw [X]; exact x_pos (mixed hw) _ _ _
  | succ i =>
    cases u with
    | zero => omega
    | succ u =>
      rw [east2 hw,east2 hw]
      linarith only [monoX hw v i j u t (by omega) b,monoX hw v j i t u b (by omega)]
termination_by i+j

theorem head (hw : w 0 ≠ w 1) (v : Bool) (k : ℕ) :
    HeadBound (2*k+2) (clock w v k) (2 * L w v k k) := by
  have bounds (x y : ℤ) (hi : Inside (2*k+2) x y) (b : Bool) :
      -X w v (k+1) k ≤ (clock w v k).J x y b ∧ (clock w v k).J x y b ≤ X w v k k := by
    have lineLe (z : ℤ) (j : ℕ) (a : idx k z ≤ k) (d : j ≤ k) :
        -X w v (k+1) k ≤ line w v k z j b ∧ line w v k z j b ≤ X w v k k := by
      have p := x_pos (mixed hw) v k k
      have q := x_pos (mixed hw) v (k+1) k
      unfold line; split
      · constructor <;> linarith [monoX hw v _ _ _ _ a d,x_pos (mixed hw) v (idx k z) j]
      · rw [← neg_sub,← east]
        constructor <;> linarith [monoX hw v _ _ _ _ (Nat.succ_le_succ a) d,
          x_pos (mixed hw) v (idx k z+1) j]
    have e : idx k x ≤ k ∧ idx k y ≤ k := by
      unfold Inside at hi
      simp only [idx,side,decide_eq_true_eq]; split_ifs <;> omega
    simp only [clock]; split
    · exact lineLe _ _ e.2 e.1
    · exact lineLe _ _ e.1 e.2
  intro x y hi b u t hu g
  have a := (bounds u t hu g).1
  rw [east2 hw] at a
  unfold L
  linarith only [a,(bounds x y hi b).2]

theorem exactGap (hw : w 0 ≠ w 1) (v : Bool) (k i j : ℕ) (s t : Bool) :
    gap (clock w v k) (coord k i s) (coord k j t) = L w v i j := by
  simp only [gap,clock,idx_coord]
  rw [abs_sub_comm,← mul_sub,← rot0,tab_step (mixed hw),half hw,abs_mul,abs_of_nonneg (zero_le_one.trans (d_one (mixed hw) _ _ _))]
  unfold D L
  rw [half hw]
  split <;> norm_num

theorem fieldUpper (hw : w 0 ≠ w 1) (v : Bool) (k : ℕ) :
    fieldCost (2*k+2) (clock w v k) =
      4 * ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), L w v i j := by
  rw [fieldCost,areaSum]
  simp only [four,exactGap hw,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem sufficient (hw : w 0 ≠ w 1) (v : Bool) (k : ℕ) :
    RangeBound (2*k+2) (clock w v k) (cost w v k) := by
  rw [splitRange,fieldUpper hw,cost,add_sub_cancel_right]
  exact head hw v k
end R4.Binary
