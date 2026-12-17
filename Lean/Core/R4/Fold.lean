module

public import R4.Geometry

@[expose] public section
noncomputable section
namespace R4
variable {m n k : ℕ} {w : Word m} {vp : Bool} {C : Clock m}

def alt (v : Bool) (d : ℕ) := if d%2 = 0 then v else !v
theorem toggle (v : Bool) (d : ℕ) : alt v (d+1) = !(alt v d) := by
  unfold alt
  split <;> split <;> simp_all <;> omega

def coord (k i : ℕ) (s : Bool) : ℤ := if s then k+1+(i:ℤ) else (k:ℤ)-i
theorem nextCoord (k i : ℕ) (s : Bool) :
    coord k (i+1) s = coord k i s + step s := by
  cases s <;> simp [coord,step] <;> omega

def axis (v sx sy : Bool) (i j : ℕ) := thru (alt v (i+j)) sx sy
theorem axis_eq (v sx sy : Bool) (i j k : ℕ) :
    vert v (coord k i sx) (coord k j sy) = axis v sx sy i j := by
  cases sx <;> cases sy <;> simp [vert, coord, axis, thru, alt] <;>
    split_ifs <;> simp <;> omega

def termX (C : Clock m) (vp : Bool) (k i j : ℕ) (s t : Bool) :=
  horiz C (axis vp s t i j) s (coord k i s) (coord k j t)
def termY (C : Clock m) (vp : Bool) (k i j : ℕ) (s t : Bool) :=
  vertical C (axis vp s t i j) t (coord k i s) (coord k j t)
def four (f : Bool → Bool → ℝ) := f false false + f false true + f true false + f true true

structure Grid (w : Word m) (vp : Bool) (k : ℕ) (R : ℝ) where
  X : ℕ → ℕ → ℝ
  Y : ℕ → ℕ → ℝ
  left : ∀ j, X 0 j = 0
  bottom : ∀ i, Y i 0 = 0
  east : ∀ i j, i ≤ k → j ≤ k →
    1 + X i j + Y i j ≤ freq w (alt vp (i+j)) * (X (i+1) j + X i j)
  north : ∀ i j, i ≤ k → j ≤ k →
    1 + X i j + Y i j ≤ freq w (alt vp (i+j)) * (Y i (j+1) + Y i j)
  bound : ∀ i j, i ≤ k → j ≤ k → X i j + Y i j ≤ R

theorem seamX (C : Clock m) (vp : Bool) (k j : ℕ) :
    four (termX C vp k 0 j) = 0 := by
  unfold four termX axis thru horiz
  cases h : alt vp (0+j) <;> simp [coord,step,sub_eq_add_neg,add_assoc]

theorem seamY (C : Clock m) (vp : Bool) (k i : ℕ) :
    four (termY C vp k i 0) = 0 := by
  unfold four termY axis thru vertical
  cases h : alt vp (i+0) <;> simp [coord,step,sub_eq_add_neg,add_assoc]

variable {R : ℝ}
theorem folded (hw : Mixed w) (hg : Gains w vp n C) (hb : HeadBound n C R)
    (hn : 2*k+4 ≤ n) : Nonempty (Grid w vp k R) := by
  -- shift center by one to leave a margin
  let a := k+1
  have good (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) (s t : Bool) :
      let x := coord a i s
      let y := coord a j t
      Inside n x y ∧ (∀ u, Inside n (x+step u) y) ∧ (∀ u, Inside n x (y+step u)) := by
    dsimp [Inside,coord,step,a]
    split_ifs <;> refine ⟨by omega, ?_, ?_⟩ <;> intro u <;> split <;> omega
  have part (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) (s t : Bool) :
      let x := termX C vp a i j s t
      let y := termY C vp a i j s t
      let c := freq w (alt vp (i+j))
      (1+(x+y) ≤ c * (termX C vp a (i+1) j s t + x)) ∧
      (1+(x+y) ≤ c * (termY C vp a i (j+1) s t + y)) ∧ x+y ≤ R := by
    obtain ⟨hin,hx,hy⟩ := good i j hi hj s t
    have h := localStep hw hg _ _ _ s t (axis_eq vp s t i j a) hin hx hy
    have ex : axis vp s t (i+1) j = !(axis vp s t i j) := by
      unfold axis thru
      rw [Nat.succ_add, toggle]
      split <;> rfl
    have ey : axis vp s t i (j+1) = !(axis vp s t i j) := by
      unfold axis thru
      rw [← Nat.add_assoc, toggle]
      split <;> rfl
    have et : thru (axis vp s t i j) s t = alt vp (i+j) := by
      unfold axis thru
      split <;> simp
    rw [et] at h
    simp only [termX,termY,ex,ey,nextCoord]
    refine ⟨h.1,h.2,?_⟩
    have neg (u : Bool) : step (!u) = -step u := by cases u <;> simp [step]
    have hx' := hx (!s)
    have hy' := hy (!t)
    rw [neg, ← sub_eq_add_neg] at hx' hy'
    cases axis vp s t i j
    · simpa [horiz,vertical,sub_eq_add_neg] using hb _ _ hin s _ _ hy' (!t)
    · simpa [horiz,vertical,sub_eq_add_neg,add_comm] using hb _ _ hin t _ _ hx' (!s)
  refine ⟨⟨fun i j => four (termX C vp a i j)/4, fun i j => four (termY C vp a i j)/4,
    fun j => by simp [seamX],fun i => by simp [seamY],?_,?_,?_⟩⟩
  all_goals
    intro i j hi hj
    have p := part i j hi hj
    dsimp [four] at *
  · linarith only [(p false false).1,(p false true).1,(p true false).1,(p true true).1]
  · linarith only [(p false false).2.1,(p false true).2.1,(p true false).2.1,(p true true).2.1]
  · linarith only [(p false false).2.2,(p false true).2.2,(p true false).2.2,(p true true).2.2]
end R4
