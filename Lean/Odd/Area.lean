module

public import Base

@[expose] public section
noncomputable section
namespace R4.Odd
open Finset

def embed (k : ℕ) (a : (ℕ × ℕ) × (Bool × Bool)) :=
  (coord k a.1.1 a.2.1, coord k a.1.2 a.2.2)

theorem inject (k : ℕ) : Function.Injective (embed k) := by
  rintro ⟨⟨i,j⟩,s,t⟩ ⟨⟨a,b⟩,u,v⟩ h
  cases s <;> cases t <;> cases u <;> cases v <;> simp [embed,coord] at h ⊢ <;> omega

theorem subset (k : ℕ) : (Sharp.box k).image (embed k) ⊆ board (2*k+3) := by
  intro p hp
  obtain ⟨⟨⟨i,j⟩,s,t⟩,h,rfl⟩ := mem_image.mp hp
  simp [Sharp.box] at h
  exact Ant.member.mpr (inside (by omega : i ≤ k) (by omega : j ≤ k) s t)

theorem areaImage (k : ℕ) (f : ℤ → ℤ → ℝ) :
    ∑ p ∈ (Sharp.box k).image (embed k), f p.1 p.2 =
      ∑ i ∈ range (k+1), ∑ j ∈ range (k+1),
        four (fun s t => f (coord k i s) (coord k j t)) := by
  rw [sum_image (inject k).injOn,Sharp.box,sum_product,sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [Fintype.sum_prod_type,embed,four]
  ring

theorem areaSum (k : ℕ) (f : ℤ → ℤ → ℝ)
    (h : ∀ x y : ℤ, x = (k:ℤ)+1 ∨ y = (k:ℤ)+1 → f x y = 0) :
    ∑ p ∈ board (2*k+3), f p.1 p.2 =
      ∑ i ∈ range (k+1), ∑ j ∈ range (k+1),
        four (fun s t => f (coord k i s) (coord k j t)) := by
  rw [← areaImage]
  apply Eq.symm
  apply sum_subset (subset k)
  rintro ⟨x,y⟩ hp hn
  apply h
  by_contra e
  apply hn
  have hi := Ant.member.mp hp
  unfold Inside at hi
  have hit (a : ℤ) (ha : 0 ≤ a) (hb : a < (↑(2*k+3 : ℕ) : ℤ))
      (hc : a ≠ (k:ℤ)+1) : ∃ i : ℕ, ∃ s : Bool, i < k+1 ∧ coord k i s = a := by
    by_cases h' : a ≤ (k:ℤ)
    · exact ⟨(k-a).toNat,false,by omega,by simp [coord]; omega⟩
    · exact ⟨(a-k-2).toNat,true,by omega,by simp [coord]; omega⟩
  obtain ⟨i,s,a,ha⟩ := hit x hi.1 hi.2.1 (fun hx => e (Or.inl hx))
  obtain ⟨j,t,b,hb⟩ := hit y hi.2.2.1 hi.2.2.2 (fun hy => e (Or.inr hy))
  exact mem_image.mpr ⟨((i,j),(s,t)),by simp [Sharp.box,a,b],by simp [embed,ha,hb]⟩

end R4.Odd
