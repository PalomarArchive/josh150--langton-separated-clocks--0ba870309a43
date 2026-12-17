module

public import Rigidity
public import Bridge

@[expose] public section
noncomputable section
open Finset Function Ant
namespace Rigidity
variable {m n : ℕ}

def arc (w : Fin m → Bool) (v : Bool) (n : ℕ) (J : Nonlinear.Head)
    (z : ↥(square n)) : Graph (Fin m) :=
  fun i j c => j = successor i ∧ ∃ d, allowed v z.val.1 z.val.2 d ∧
    let e := turn d (w i)
    let t := walk z.val.1 z.val.2 e
    t ∈ square n ∧ c = 1 + J z.val.1 z.val.2 d - J t.1 t.2 e

theorem bridge (w : Fin m → Bool) (v : Bool) (J : Nonlinear.Head) (F : Nonlinear.Field m n) :
    Nonlinear.legal w v n J F ↔ legal (arc w v n J) F := by
  constructor
  · rintro h ⟨⟨x,y⟩,hz⟩ p i j c ⟨rfl,d,hd,ht,rfl⟩
    specialize h x y hz d hd (update p ⟨(x,y),hz⟩ i)
    simp only [update_self,update_idem] at h
    dsimp only at ht ⊢
    linarith only [h ht]
  · intro h x y hz d hd p
    dsimp only
    intro ht
    let z : ↥(square n) := ⟨(x,y),hz⟩
    let t := walk x y (turn d (w (p z)))
    have r := h z p (p z) (successor (p z)) (1 + J x y d - J t.1 t.2 (turn d (w (p z))))
      ⟨rfl,d,hd,ht,rfl⟩
    simp only [update_eq_self] at r
    unfold t z at r
    linarith only [r]

variable [NeZero m]
def exactSite (G : Graph (Fin m)) :=
  ∀ i, G i (successor i) (low G (successor i) - low G i)

theorem constantCycle (f : Fin m → ℝ) (h : ∀ i, f i ≤ f (successor i)) (i : Fin m) :
    f i = f 0 := by
  have aux : ∀ i, f i = f (successor i) := by
    by_contra! a
    obtain ⟨j,hj⟩ := a
    have r := sum_lt_sum (s := univ) (fun i _ => h i)
      ⟨j,mem_univ _,lt_of_le_of_ne (h j) hj⟩
    simp_rw [Ant.phase] at r
    rw [Equiv.sum_comp] at r
    exact lt_irrefl _ r
  obtain ⟨k,hk⟩ := i
  induction k with
  | zero => rfl
  | succ k ih =>
    have p := aux ⟨k,by omega⟩
    simp only [successor,dite_eq_left hk] at p
    exact p.symm.trans (ih (by omega))

theorem exactForced {G : Graph (Fin m)} (he : exactSite G) : forced G := by
  intro f hf i j
  have a (k) : (f k - low G k) ≤ (f (successor k) - low G (successor k)) := by
    linarith only [hf _ _ _ (he k)]
  have b := constantCycle (fun k => f k - low G k) a
  linarith only [b i,b j]

theorem antCriterion (w : Fin m → Bool) (v : Bool) (J : Nonlinear.Head)
    (h : ∃ F, Nonlinear.legal w v n J F) :
    let E := arc w v n J
    (∀ F, Nonlinear.legal w v n J F → Nonlinear.fieldFits F (∑ z, D (E z)) → additive F) ↔
    (∀ z, pinned (E z)) ∨ uniqueShape E := by
  obtain ⟨F,hF⟩ := h
  have a := (bridge w v J F).mp hF
  simp only [bridge]
  exact criterion (fun z => ⟨_,a z (fun _ => 0)⟩)

theorem forcedExact (hm : 2 ≤ m) (w : Fin m → Bool) (v : Bool) (J : Nonlinear.Head)
    (z : ↥(square n)) (h : feasible (arc w v n J z)) :
    forced (arc w v n J z) → exactSite (arc w v n J z) := by
  classical
  let G := arc w v n J z
  intro fixed i
  by_contra bad
  let t := successor i
  have ti : t ≠ i := by
    intro eq
    have tval := congrArg Fin.val eq
    unfold t successor at tval
    split at tval <;> simp only at tval <;> omega
  let c := fun d => 1 + J z.val.1 z.val.2 d -
    J (walk z.val.1 z.val.2 (turn d (w i))).1
      (walk z.val.1 z.val.2 (turn d (w i))).2 (turn d (w i))
  let dirs : Finset Compass := {.north,.east,.south,.west}
  let S := insert (low G t - low G i - 1)
    ((dirs.image c).filter fun a => G i t a)
  have hs : S.Nonempty := ⟨_,mem_insert_self _ _⟩
  obtain ⟨r,hr,highr⟩ := exists_max_image S id hs
  have lt : r < low G t - low G i := by
    rcases mem_insert.mp hr with hr|hr
    · rw [hr]; linarith
    have e := (mem_filter.mp hr).2
    exact lt_of_le_of_ne ((least h).1 _ _ _ e) (by intro eq; rw [eq] at e; exact bad e)
  let δ := low G t - low G i - r
  have pos : 0 < δ := sub_pos.mpr lt
  let f := fun j => low G j + if j = i then δ else 0
  have valid : ok G f := by
    intro a b x hx
    have p := (least h).1 a b x hx
    by_cases e : a = i
    · subst a
      have bt : b = t := hx.1
      subst b
      have mem : x ∈ S := by
        apply mem_insert_of_mem
        refine mem_filter.mpr ⟨?_,hx⟩
        obtain ⟨_,d,_,_,rfl⟩ := hx
        exact mem_image.mpr ⟨d,by cases d <;> simp [dirs],rfl⟩
      have le : x ≤ r := highr x mem
      simp only [f,ite_true,ite_eq_right ti]
      unfold δ; linarith
    simp only [f,ite_eq_right e]
    split <;> linarith
  have eq : f t - f i = low G t - low G i := fixed f valid i t
  simp only [f,ite_true,ite_eq_right ti] at eq
  linarith

theorem cyclic (hm : 2 ≤ m) (w : Fin m → Bool) (v : Bool) (J : Nonlinear.Head)
    (h : ∃ F, Nonlinear.legal w v n J F) :
    let E := arc w v n J
    (∀ F, Nonlinear.legal w v n J F → Nonlinear.fieldFits F (∑ z, D (E z)) → additive F) ↔
    (∀ z, pinned (E z)) ∨ (∀ z u, ¬ exactSite (E z) → ¬ exactSite (E u) → z = u) := by
  have main := antCriterion w v J h
  obtain ⟨F,hF⟩ := h
  have a := (bridge w v J F).mp hF
  have t (z : ↥(square n)) : forced (arc w v n J z) ↔ exactSite (arc w v n J z) :=
    ⟨forcedExact hm w v J z ⟨_,a z (fun _ => 0)⟩,exactForced⟩
  simpa only [uniqueShape,t] using main
end Rigidity
