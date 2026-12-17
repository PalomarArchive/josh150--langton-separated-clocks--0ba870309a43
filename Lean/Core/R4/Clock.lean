module

public import R4.Sweep
public import Existence

@[expose] public section
noncomputable section
namespace R4.Sharp
open Finset
variable {m : ℕ} {w : Word m}

def tab (w : Word m) (l : Bool) (i : Fin m) : ℝ :=
  (∑ a : Fin m, if w a = l then (slot a i : ℝ) else 0) / m

theorem tab_step (hw : Mixed w) (l : Bool) (i : Fin m) :
    tab w l (finRotate m i) - tab w l i = freq w l - if w i = l then 1 else 0 := by
  have hm : (0:ℝ) < m := by exact_mod_cast hw.length
  unfold tab freq
  rw [← sub_div,← sum_sub_distrib]
  have e (a : Fin m) :
      (if w a = l then (slot a (finRotate m i) : ℝ) else 0) -
      (if w a = l then (slot a i : ℝ) else 0) =
      (if w a = l then (1:ℝ) else 0) - (if i = a then if w i = l then (m:ℝ) else 0 else 0) := by
    by_cases ha : i = a
    · subst a
      by_cases hl : w i = l <;> simp [-finRotate_apply, hl, reset]
    · by_cases hl : w a = l <;> simp [-finRotate_apply, hl, reset,ha]
  simp_rw [e]
  rw [sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ _),sub_div]
  split <;> simp [hm.ne']

theorem tab_bound (hw : Mixed w) (l : Bool) (i : Fin m) :
    |tab w l i| ≤ 2*m := by
  have hm : (0:ℝ) < m := by exact_mod_cast hw.length
  unfold tab
  rw [abs_of_nonneg (by apply div_nonneg _ hm.le; apply sum_nonneg; intros; split <;> positivity),div_le_iff₀ hm]
  calc
    _ ≤ ∑ _a : Fin m, (2:ℝ)*m := by
      apply sum_le_sum
      intro a _
      split
      · exact_mod_cast (show slot a i ≤ 2*m by unfold slot; split <;> omega)
      · positivity
    _ = _ := by simp; ring

def side (k : ℕ) (x : ℤ) := decide ((k:ℤ) < x)
def idx (k : ℕ) (x : ℤ) := if side k x then (x-k-1).toNat else ((k:ℤ)-x).toNat

@[simp] theorem side_coord (k i : ℕ) (s : Bool) : side k (coord k i s) = s := by
  cases s <;> simp [side,coord]; omega
@[simp] theorem idx_coord (k i : ℕ) (s : Bool) : idx k (coord k i s) = i := by
  unfold idx; rw [side_coord]; cases s <;> simp [coord]; omega
theorem at_idx (k : ℕ) (x : ℤ) : coord k (idx k x) (side k x) = x := by
  simp only [coord,idx,side,decide_eq_true_eq]; split <;> omega

-- Signed score on the line of arrival. At the central seam both scores vanish.
def line (w : Word m) (v : Bool) (k : ℕ) (x : ℤ) (j : ℕ) (h : Bool) :=
  X w v (idx k x) j - if h = side k x then 0 else D w v (idx k x) j

theorem line_step (w : Word m) (v : Bool) (k : ℕ) (x : ℤ) (j : ℕ) (g : Bool) :
    line w v k (x+step g) j g =
      (if g = side k x then D w v (idx k x) j else 0) - X w v (idx k x) j := by
  suffices ∀ i s, line w v k (coord k i s+step g) j g =
      (if g = s then D w v i j else 0) - X w v i j by
    simpa only [at_idx] using this (idx k x) (side k x)
  intro i s
  by_cases h : g = s
  · subst g
    rw [← nextCoord]; simp [line,east]
  · have he : g = !s := by cases g <;> cases s <;> simp_all
    rw [ite_eq_right h, he]
    cases i with
    | zero =>
      have e : coord k 0 s + step (!s) = coord k 0 (!s) :=
        by cases s <;> simp [coord,step]
      rw [e]; simp [line,X]
    | succ i =>
      have e : coord k (i+1) s + step (!s) = coord k i s :=
        by rw [nextCoord]; cases s <;> simp [step]
      rw [e]; simp [line,east]

def letter (v : Bool) (k : ℕ) (x y : ℤ) := alt v (idx k x + idx k y)

theorem letter_eq (v : Bool) (k : ℕ) (x y : ℤ) :
    letter v k x y = thru (vert v x y) (side k x) (side k y) := by
  have e := axis_eq v (side k x) (side k y) (idx k x) (idx k y) k
  rw [at_idx,at_idx] at e
  rw [e]
  unfold axis thru letter; split <;> simp

def clock (w : Word m) (v : Bool) (k : ℕ) : Clock m where
  J x y h := if vert v x y then line w v k y (idx k x) h else line w v k x (idx k y) h
  φ x y i := D w v (idx k x) (idx k y) * tab w (letter v k x y) i

theorem flipX (v : Bool) (x y : ℤ) (g : Bool) :
    vert v (x+step g) y = !(vert v x y) := by
  cases g <;> simp [vert,step] <;> split_ifs <;> simp <;> omega
theorem flipY (v : Bool) (x y : ℤ) (g : Bool) :
    vert v x (y+step g) = !(vert v x y) := by
  cases g <;> simp [vert,step] <;> split_ifs <;> simp <;> omega

theorem payment (a sx sy h l : Bool) (z : ℝ) (hz : 0 ≤ z) :
    let g := if l = a then h else !h
    (if l = thru a sx sy then (1:ℝ) else 0)*z ≤
      (if g = sx then z else 0) + (if h = sy then 0 else z) := by
  cases a <;> cases sx <;> cases sy <;> cases h <;> cases l <;> simp [thru] <;> linarith

theorem good (hw : Mixed w) (v : Bool) (k n : ℕ) : Valid w v n (clock w v k) := by
  rw [valid_iff]
  intro x y _ h i
  dsimp only [clock]
  intro _
  rw [← mul_sub,tab_step hw]
  have hs := scaleD hw v (idx k x) (idx k y)
  change freq w (letter v k x y)*_ = _ at hs
  have hp : 0 ≤ D w v (idx k x) (idx k y) :=
    by linarith [d_one hw v (idx k x) (idx k y)]
  cases ha : vert v x y
  · simp only [Bool.false_eq_true,ite_false,flipY,ha,Bool.not_false,ite_true,line_step]
    rw [symD w v (idx k y) (idx k x)]
    unfold line
    have e := payment false (side k y) (side k x) h (w i) _ hp
    have hl : letter v k x y = thru false (side k y) (side k x) := by
      rw [letter_eq,ha]; cases side k x <;> cases side k y <;> rfl
    rw [← hl] at e
    dsimp only at e
    linarith only [e,hs]
  · simp only [ite_true,flipX,ha,Bool.not_true,Bool.false_eq_true,ite_false,line_step]
    unfold line
    rw [symD w v (idx k y) (idx k x)]
    have e := payment true (side k x) (side k y) h (w i) _ hp
    have hl := letter_eq v k x y
    rw [ha] at hl
    rw [← hl] at e
    dsimp only at e
    linarith only [e,hs]
end R4.Sharp
