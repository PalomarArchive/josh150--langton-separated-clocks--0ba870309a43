module

public import Base

@[expose] public section
noncomputable section
namespace R4.Odd
variable {w : Word 2} {v : Bool} {C : Clock 2} {k n : ℕ}

-- The ray goes back from (x,y) in direction -s or -t. The score is
-- positive for an arrival, negated for a departure along that ray.
def H (C : Clock 2) (v : Bool) (x y : ℤ) (s : Bool) := horiz C (vert v x y) s x y
def V (C : Clock 2) (v : Bool) (x y : ℤ) (t : Bool) := vertical C (vert v x y) t x y

theorem flipX (v : Bool) (x y : ℤ) (s : Bool) :
    vert v (x+step s) y = !(vert v x y) := by
  unfold vert step; split_ifs <;> simp <;> omega

theorem flipY (v : Bool) (x y : ℤ) (t : Bool) :
    vert v x (y+step t) = !(vert v x y) := by
  unfold vert step; split_ifs <;> simp <;> omega

theorem revX (C : Clock 2) (v : Bool) (x y : ℤ) (s : Bool) :
    H C v (x+step s) y s = -H C v x y (!s) := by
  unfold H; rw [flipX]
  cases vert v x y <;> cases s <;> simp [horiz,step,sub_eq_add_neg]

theorem revY (C : Clock 2) (v : Bool) (x y : ℤ) (t : Bool) :
    V C v x (y+step t) t = -V C v x y (!t) := by
  unfold V; rw [flipY]
  cases vert v x y <;> cases t <;> simp [vertical,step,sub_eq_add_neg]

-- Pair of opposite-phase inequalities, valid even if one predecessor is virtual.
theorem transverseX (hw : w 0 ≠ w 1) (hg : Gains w v n C) (x y : ℤ) (t : Bool)
    (hi : Inside n x y) (hx : ∀ s, Inside n (x+step s) y)
    (hy : Inside n x (y-step t)) :
    2+2*V C v x y t ≤ H C v (x+step true) y true + H C v (x+step false) y false := by
  have h := (Binary.localPair hw hg x y _ true t rfl hi
    (by simpa [step, sub_eq_add_neg] using hx false) hy).2.2.1 (hx true)
  have e : 2+H C v x y true+2*V C v x y t ≤ H C v (x+step true) y true := by
    unfold H; rw [flipX]; exact h
  rw [revX C v x y false]; simp only [Bool.not_false]
  linarith only [e]

theorem transverseY (hw : w 0 ≠ w 1) (hg : Gains w v n C) (x y : ℤ) (s : Bool)
    (hi : Inside n x y) (hx : Inside n (x-step s) y)
    (hy : ∀ t, Inside n x (y+step t)) :
    2+2*H C v x y s ≤ V C v x (y+step true) true + V C v x (y+step false) false := by
  have h := (Binary.localPair hw hg x y _ s true rfl hi hx
    (by simpa [step, sub_eq_add_neg] using hy false)).2.2.2 (hy true)
  have e : 2+2*H C v x y s+V C v x y true ≤ V C v x (y+step true) true := by
    unfold V; rw [flipY]; exact h
  rw [revY C v x y false]; simp only [Bool.not_false]
  linarith only [e]

def tx (C : Clock 2) (v : Bool) (k i j : ℕ) (s t : Bool) :=
  H C v (coord k i s) (coord k j t) s
def ty (C : Clock 2) (v : Bool) (k i j : ℕ) (s t : Bool) :=
  V C v (coord k i s) (coord k j t) t

def mid (k : ℕ) : ℤ := (k:ℤ)+1
theorem first (k : ℕ) (s : Bool) : coord k 0 s = mid k + step s := by
  cases s <;> simp [mid,coord,step]; omega

theorem baseX (hw : w 0 ≠ w 1) (hg : Gains w v (2*k+3) C) (j : ℕ)
    (hj : j ≤ k) (t u : Bool) (hu : u = t ∨ j < k) :
    2+2*V C v (mid k) (coord k j t) u ≤ tx C v k 0 j true t + tx C v k 0 j false t := by
  unfold tx; rw [first,first]
  apply transverseX hw hg
  · unfold Inside coord mid; split <;> omega
  · intro s; unfold Inside coord mid step; split_ifs <;> omega
  · unfold Inside coord mid step; split_ifs <;> grind

theorem baseY (hw : w 0 ≠ w 1) (hg : Gains w v (2*k+3) C) (i : ℕ)
    (hi : i ≤ k) (s u : Bool) (hu : u = s ∨ i < k) :
    2+2*H C v (coord k i s) (mid k) u ≤ ty C v k i 0 s true + ty C v k i 0 s false := by
  unfold ty; rw [first,first]
  apply transverseY hw hg
  · unfold Inside coord mid; split <;> omega
  · unfold Inside coord mid step; split_ifs <;> grind
  · intro t; unfold Inside coord mid step; split_ifs <;> omega

theorem center (hw : w 0 ≠ w 1) (hg : Gains w v (2*k+3) C) :
    12 ≤ four (tx C v k 0 0) + four (ty C v k 0 0) := by
  have r (t : Bool) := baseX hw hg 0 (Nat.zero_le _) t t (.inl rfl)
  have s (t : Bool) := baseY hw hg 0 (Nat.zero_le _) t t (.inl rfl)
  have p (t : Bool) := transverseX hw hg (mid k) (mid k) t
    (by unfold Inside mid; omega)
    (by intro u; unfold Inside mid step; split <;> omega)
    (by unfold Inside mid step; split <;> omega)
  simp only [first, revX, revY] at r s p
  unfold four
  have r₁ := r true; have r₂ := r false; have s₁ := s true; have s₂ := s false
  simp only [Bool.not_true,Bool.not_false] at r₁ r₂ s₁ s₂ p
  linarith only [r₁,r₂,s₁,s₂,p true,p false]

theorem edgeX (hw : w 0 ≠ w 1) (hg : Gains w v (2*k+3) C) (j : ℕ) (hj : j < k) :
    8 ≤ four (tx C v k 0 j) + four (tx C v k 0 (j+1)) := by
  have p (t : Bool) := baseX hw hg j hj.le t (!t) (.inr hj)
  have q (t : Bool) := baseX hw hg (j+1) hj t t (.inl rfl)
  simp only [nextCoord,revY] at q
  unfold four
  linarith only [p true,p false,q true,q false]

theorem edgeY (hw : w 0 ≠ w 1) (hg : Gains w v (2*k+3) C) (i : ℕ) (hi : i < k) :
    8 ≤ four (ty C v k i 0) + four (ty C v k (i+1) 0) := by
  have p (s : Bool) := baseY hw hg i hi.le s (!s) (.inr hi)
  have q (s : Bool) := baseY hw hg (i+1) hi s s (.inl rfl)
  simp only [nextCoord,revX] at q
  unfold four
  linarith only [p true,p false,q true,q false]

end R4.Odd
