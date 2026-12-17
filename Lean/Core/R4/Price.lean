module

public import R4.Clock

@[expose] public section
noncomputable section
namespace R4.Sharp
open Finset
variable {m n k : ℕ} {w : Word m}

def bill (w : Word m) (v : Bool) (k : ℕ) (p : ℤ × ℤ) :=
  D w v (idx k p.1) (idx k p.2)

def box (k : ℕ) : Finset ((ℕ × ℕ) × (Bool × Bool)) :=
  (range (k+1) ×ˢ range (k+1)) ×ˢ univ

def embed (k : ℕ) (a : (ℕ × ℕ) × (Bool × Bool)) :=
  (coord k a.1.1 a.2.1, coord k a.1.2 a.2.2)

theorem inject (k : ℕ) : Function.Injective (embed k) := by
  have h : Function.LeftInverse
      (fun z : ℤ × ℤ => ((idx k z.1,idx k z.2),(side k z.1,side k z.2))) (embed k) :=
    by intro a; simp [embed]
  exact h.injective

theorem cover (hn : n ≤ 2*k+2) : board n ⊆ (box k).image (embed k) := by
  rintro ⟨x,y⟩ h
  have hi := Ant.member.mp h
  unfold Inside at hi
  apply mem_image.mpr
  refine ⟨((idx k x,idx k y),(side k x,side k y)),?_,by simp [embed, at_idx]⟩
  simp only [box,mem_product,mem_range,mem_univ,and_true,idx,side,decide_eq_true_eq]
  split_ifs <;> omega

theorem board_price (hw : Mixed w) (v : Bool) (hn : n ≤ 2*k+2) :
    ∑ p ∈ board n, bill w v k p ≤ 4 * (factor w * G w v (k+2) (k+2)) := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (cover hn) (f := bill w v k)
    (fun p _ _ => le_trans zero_le_one (d_one hw v _ _)))
  rw [sum_image (inject k).injOn]
  unfold box
  rw [sum_product]
  simp only [bill,embed,idx_coord,sum_const,card_univ,Fintype.card_prod,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,← mul_sum]
  rw [sum_product]
  norm_num
  exact price hw v k

theorem line_bound (hw : Mixed w) (v : Bool) (k : ℕ) (x : ℤ) (j : ℕ) (h : Bool) :
    |line w v k x j h| ≤ D w v (idx k x) j := by
  unfold line
  have hx := x_pos hw v (idx k x) j
  have hy := x_pos hw v j (idx k x)
  have hd := d_pos hw v (idx k x) j
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem score_bound (hw : Mixed w) (v : Bool) (k n : ℕ) (x y : ℤ)
    (hi : Inside n x y) (h : Bool) (P : Field m) :
    |score (clock w v k) n x y h P| ≤
      (1+2*m) * ∑ p ∈ board n, bill w v k p := by
  have hj : |(clock w v k).J x y h| ≤ bill w v k (x,y) := by
    simp only [clock,bill]
    split
    · rw [symD]; exact line_bound hw _ _ _ _ _
    · exact line_bound hw _ _ _ _ _
  have hp (p : ℤ × ℤ) : 0 ≤ bill w v k p := le_trans zero_le_one (d_one hw v _ _)
  unfold score
  rw [add_mul,one_mul]
  apply le_trans (abs_add_le _ _)
  refine add_le_add (hj.trans (single_le_sum (f := bill w v k) (fun p _ => hp p)
    (Ant.member.mpr hi))) ?_
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  change |bill w v k p * tab w _ _| ≤ _
  rw [abs_mul,abs_of_nonneg (hp p),mul_comm (bill w v k p)]
  exact mul_le_mul_of_nonneg_right (tab_bound hw _ _) (hp p)

def fee (w : Word m) := 2*(1+2*(m:ℝ))*4*factor w

theorem fee_pos (hw : Mixed w) : 0 < fee w := by
  have h := fpos hw; unfold fee; positivity

theorem upper (hw : Mixed w) (v : Bool) (hn : n ≤ 2*k+2) :
    M w v n ≤ ENNReal.ofReal (fee w * G w v (k+2) (k+2)) := by
  let C := clock w v k
  have h : RangeBound n C (fee w * G w v (k+2) (k+2)) := by
    intro x y hi h P u t hu g Q
    apply le_trans (le_abs_self _)
    apply le_trans (abs_sub _ _)
    apply le_trans (add_le_add (score_bound hw v k n x y hi h P) (score_bound hw v k n u t hu g Q))
    unfold fee
    linear_combination (2*(1+2*(m:ℝ))) * board_price hw v hn
  exact iInf_le_of_le C (iInf_le_of_le (good hw v k n)
    (iInf_le_of_le _ (iInf_le_of_le h le_rfl)))
end R4.Sharp
