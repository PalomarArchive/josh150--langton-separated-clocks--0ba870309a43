module

public import R4.Rate
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section
noncomputable section
namespace R4.Sharp
-- Simple walks, counted without normalizing by 2^h.
def walk : ℕ → ℤ → ℝ
  | 0, x => if x = 0 then 1 else 0
  | h+1, x => walk h (x-1) + walk h (x+1)

theorem walk_zero (h : ℕ) (x : ℤ) (hx : (h:ℤ) < x ∨ x < -(h:ℤ)) :
    walk h x = 0 := by
  induction h generalizing x with
  | zero => simp [walk, show x ≠ 0 by omega]
  | succ h ih => rw [walk, ih _ (by omega), ih _ (by omega), add_zero]

theorem walk_edge (h : ℕ) :
    walk h h = 1 ∧ walk h (-(h:ℤ)) = 1 := by
  induction h with
  | zero => simp [walk]
  | succ h ih =>
    constructor
    · rw [walk, show ((h+1:ℕ):ℤ)-1 = h by omega, ih.1, walk_zero _ _ (by omega), add_zero]
    · rw [walk, show -((h+1:ℕ):ℤ)+1 = -(h:ℤ) by omega, ih.2, walk_zero _ _ (by omega), zero_add]

theorem choose_walk (h k : ℕ) :
    walk h (2*(k:ℤ)-h) = (h.choose k : ℝ) := by
  induction h generalizing k with
  | zero =>
    cases k with
    | zero => simp [walk]
    | succ k => rw [walk_zero _ _ (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  | succ h ih =>
    cases k with
    | zero => simpa using (walk_edge (h+1)).2
    | succ k =>
      rw [walk, show 2*((k+1:ℕ):ℤ)-((h+1:ℕ):ℤ)-1 = 2*(k:ℤ)-h by omega,
        show 2*((k+1:ℕ):ℤ)-((h+1:ℕ):ℤ)+1 = 2*((k+1:ℕ):ℤ)-h by omega,
        ih,ih,Nat.choose_succ_succ,Nat.cast_add]

theorem center (k : ℕ) : walk (2*k) 0 = (Nat.centralBinom k : ℝ) := by
  simpa [Nat.centralBinom] using choose_walk (2*k) k

-- The two quadratic estimates are preserved by the central-binomial ratio.
theorem binom (k : ℕ) :
    let a : ℝ := Nat.centralBinom k
    let b : ℝ := 2^(2*k)
    (k+1:ℝ)*a^2 ≤ b^2 ∧ b^2 ≤ (4*k+1:ℝ)*a^2 := by
  induction k with
  | zero => simp [Nat.centralBinom]
  | succ k ih =>
    let a : ℝ := Nat.centralBinom k
    let t : ℝ := Nat.centralBinom (k+1)
    let b : ℝ := 2^(2*k)
    have he : ((k:ℝ)+1)*t = 2*(2*k+1)*a := by
      unfold t a
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have he2 := congrArg (fun x : ℝ => x^2) he
    change (k+1:ℝ)*a^2 ≤ b^2 ∧ b^2 ≤ (4*k+1:ℝ)*a^2 at ih
    simp only [Nat.cast_succ, Nat.mul_succ,pow_add]
    change ((k:ℝ)+1+1)*t^2 ≤ (b*2^2)^2 ∧ (b*2^2)^2 ≤ (4*((k:ℝ)+1)+1)*t^2
    have hk : 0 ≤ (k:ℝ) := by positivity
    constructor
    · apply le_of_mul_le_mul_left _ (by positivity : 0 < ((k:ℝ)+1)^2)
      linear_combination (norm := ring_nf) (16*((k:ℝ)+1)^2)*ih.1 + ((k:ℝ)+2)*he2
      linarith [sq_nonneg a, mul_nonneg hk (sq_nonneg a)]
    · apply le_of_mul_le_mul_left _ (by positivity : 0 < ((k:ℝ)+1)^2)
      linear_combination (norm := ring_nf) (16*((k:ℝ)+1)^2)*ih.2 - (4*(k:ℝ)+5)*he2
      exact neg_nonpos.mpr (by positivity)

theorem central_est (h : ℕ) (he : h%2=0) :
    0 ≤ walk h 0 ∧
    (2:ℝ)^h ≤ 2 * Real.sqrt (h+1) * walk h 0 ∧
    Real.sqrt (h+1) * walk h 0 ≤ 2 * (2:ℝ)^h := by
  obtain ⟨k,rfl⟩ : ∃ k, h = 2*k := ⟨h/2,by omega⟩
  rw [center]
  have hs := Real.sq_sqrt (by positivity : (0:ℝ) ≤ ((2*k:ℕ):ℝ)+1)
  have ha := binom k
  dsimp only at ha
  refine ⟨by positivity,?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, hs]
    push_cast
    apply ha.2.trans
    gcongr; linarith
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hs,mul_pow]
    push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_left ha.1 (by norm_num : (0:ℝ) ≤ 2^2))
    rw [← mul_assoc]
    gcongr; linarith
end R4.Sharp
