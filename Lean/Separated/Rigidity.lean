module

public import Nonlinear

@[expose] public section
/- Product difference constraints, after the fixed-head criterion proposed in
   the third AI review. This version allows arbitrary local directed graphs.
   Parallel arcs, real weights and missing arcs are allowed. -/
noncomputable section
open Finset Function
namespace Rigidity
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B]

abbrev Graph (B : Type) := B → B → ℝ → Prop
def rev (G : Graph B) : Graph B := fun i j => G j i
def ok (G : Graph B) (f : B → ℝ) :=
  ∀ i j c, G i j c → c ≤ f j - f i
def good (G : Graph B) (f : B → ℝ) := ok G f ∧ ∀ i, 0 ≤ f i

def low (G : Graph B) (i : B) := sInf {r | ∃ f, good G f ∧ f i = r}
omit [Fintype B] [Nonempty B] in
theorem lower {G : Graph B} {f : B → ℝ} (hf : good G f) (i : B) : low G i ≤ f i :=
  csInf_le (show BddBelow {r | ∃ g, good G g ∧ g i = r} from
    ⟨0,by rintro _ ⟨g,hg,rfl⟩; exact hg.2 i⟩) ⟨f,hf,rfl⟩

def feasible (G : Graph B) := ∃ f, ok G f
omit [Fintype B] [Nonempty B] in
theorem reverse {G : Graph B} (hg : feasible G) : feasible (rev G) := by
  obtain ⟨f,h⟩ := hg
  refine ⟨fun i => -f i,fun i j c a => ?_⟩
  linarith only [h j i c a]

theorem least {G : Graph B} (hg : feasible G) : good G (low G) := by
  obtain ⟨f,hf⟩ := hg
  obtain ⟨t,_,ht⟩ := exists_min_image univ f univ_nonempty
  have ne (i : B) : {r | ∃ g, good G g ∧ g i = r}.Nonempty :=
    ⟨f i - f t,fun j => f j - f t, ⟨by intro a b c h; dsimp; linarith [hf a b c h],
          fun j => sub_nonneg.mpr (ht j (mem_univ _))⟩,rfl⟩
  constructor
  · intro i j c h
    rw [le_sub_iff_add_le]
    apply le_csInf (ne j)
    rintro _ ⟨g,hg,rfl⟩
    linarith only [lower hg i, hg.1 i j c h]
  · intro i
    apply le_csInf (ne i)
    rintro _ ⟨g,hg,rfl⟩
    exact hg.2 i

def peak (G : Graph B) := Classical.choose (exists_max_image univ (low G) univ_nonempty)
def D (G : Graph B) := low G (peak G)
theorem leD (G : Graph B) (i : B) : low G i ≤ D G :=
  (Classical.choose_spec (exists_max_image univ (low G) univ_nonempty)).2 i (mem_univ _)

def high (G : Graph B) (i : B) := D G - low (rev G) i
theorem bounds {G : Graph B} (hg : feasible G) :
    ok G (high G) ∧ ∀ i, low G i ≤ high G i ∧ high G i ≤ D G := by
  have a := least hg
  have b := least (reverse hg)
  have t : good (rev G) (fun i => D G - low G i) := by
    refine ⟨?_,fun i => sub_nonneg.mpr (leD G i)⟩
    intro i j c h; dsimp; linarith only [a.1 j i c h]
  constructor
  · intro i j c h; unfold high; linarith only [b.1 j i c h]
  · intro i; unfold high; constructor <;> linarith only [lower t i,b.2 i]

def legal (E : A → Graph B) (F : (A → B) → ℝ) :=
  ∀ z p, ok (E z) (fun i => F (update p z i))
def fits (E : A → Graph B) (F : (A → B) → ℝ) :=
  ∀ p q, F p ≤ F q + ∑ z, D (E z)
def total (f : A → B → ℝ) (p : A → B) := ∑ z, f z (p z)
def additive (F : (A → B) → ℝ) := ∃ c f, ∀ p, F p = c + total f p

omit [Fintype B] [Nonempty B] in
theorem diff (f : A → B → ℝ) (p : A → B) (z : A) (i j : B) :
    total f (update p z j) - total f (update p z i) = f z j - f z i := by
  unfold total
  rw [← sum_sub_distrib,sum_eq_single z]
  · simp
  · intro b _ h; simp [h]
  · simp

omit [Fintype B] [Nonempty B] in
theorem sumLegal {E : A → Graph B} {f : A → B → ℝ} (h : ∀ z, ok (E z) (f z)) :
    legal E (total f) := by
  intro z p i j c a
  rw [diff]; exact h z i j c a

variable {E : A → Graph B} {F : (A → B) → ℝ}
def base (E : A → Graph B) (z : A) := low (E z)
theorem sandwich (hF : legal E F) :
    ∃ q, ∀ p, F q + total (base E) p ≤ F p := by
  obtain ⟨q,h⟩ := LocalDrops.sandwich F
  refine ⟨q,fun p => le_trans (add_le_add_right (sum_le_sum ?_) _) (h p).2⟩
  intro z _
  apply lower (f := LocalDrops.table F z)
  refine ⟨?_,LocalDrops.nonneg F z⟩
  intro i j c a
  exact LocalDrops.transfer F z i j c (fun r => hF z r i j c a)

theorem price (hF : legal E F) :
    ∃ p q, F q + ∑ z, D (E z) ≤ F p := by
  obtain ⟨q,h⟩ := sandwich hF
  exact ⟨_,q,h (fun z => peak (E z))⟩

theorem attained (h : ∀ z, feasible (E z)) :
    legal E (total (base E)) ∧ fits E (total (base E)) := by
  refine ⟨sumLegal fun z => (least (h z)).1, ?_⟩
  intro p q
  have l : 0 ≤ total (base E) q := sum_nonneg fun z _ => (least (h z)).2 _
  exact (sum_le_sum (fun z _ => leD (E z) (p z))).trans (le_add_of_nonneg_left l)

def pinned (G : Graph B) := ∀ i, low G i = high G i
def forced (G : Graph B) := ∀ f, ok G f → ∀ i j, f j - f i = low G j - low G i

theorem pin (hF : legal E F) (cap : fits E F) (h : ∀ z, pinned (E z)) : additive F := by
  have revF : legal (fun z => rev (E z)) (fun p => -F p) := by
    intro z p i j c a; dsimp; linarith only [hF z p j i c a]
  obtain ⟨q,g⟩ := sandwich hF
  obtain ⟨r,b⟩ := sandwich revF
  refine ⟨F q,base E,fun p => le_antisymm ?_ (g p)⟩
  have t : total (base E) p + total (base (fun z => rev (E z))) p = ∑ z, D (E z) := by
    unfold total base
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    rw [h z (p z),high]; ring
  linarith only [cap r q,b p,t]

omit [Fintype B] [Nonempty B] in
theorem splitOff (u : A) (hF : legal E F) (h : ∀ z, z ≠ u → forced (E z)) : additive F := by
  let R := fun p => F p - total (base E) p
  have changeOne (p : A → B) (z : A) (hz : z ≠ u) (i : B) : R (update p z i) = R p := by
    have a := h z hz _ (hF z p) (p z) i
    have b := diff (base E) p z (p z) i
    rw [update_eq_self] at a b
    unfold R; unfold base at *
    linarith only [a,b]
  have same (s : Finset A) (p q : A → B) (e : p u = q u)
      (eq : ∀ z, z ∉ s → p z = q z) : R p = R q := by
    induction s using Finset.induction_on generalizing p with
    | empty =>
      have : p = q := funext fun z => eq z (by simp)
      rw [this]
    | @insert z s _ ih =>
      by_cases zu : z = u
      · subst z
        exact ih p e (by intro i hi; by_cases a : i = u; exact a ▸ e; exact eq i (by simp [hi,a]))
      rw [← changeOne p z zu (q z)]
      apply ih
      · simp [Ne.symm zu,e]
      · intro i hi; by_cases a : i = z
        · subst i; simp
        · rw [update_of_ne a]; exact eq i (by simp [a,hi])
  let f := fun z i => base E z i + if z = u then R (fun _ => i) else 0
  refine ⟨0,f,fun p => ?_⟩
  have r := same univ p (fun _ => p u) rfl (by simp)
  simp only [total,f,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,zero_add]
  unfold R total at *
  linarith only [r]

theorem residual {z : A} {t : B → ℝ}
    (h : ∀ a, feasible (E a)) (ht : ok (E z) (fun i => low (E z) i + t i)) :
    legal E (fun p => total (base E) p + t (p z)) := by
  intro u p i j c e
  rw [add_sub_add_comm,diff]
  by_cases a : z = u
  · subst u; rw [update_self,update_self]
    specialize ht i j c e
    rw [add_sub_add_comm] at ht
    exact ht
  rw [update_of_ne a,update_of_ne a,sub_self,add_zero]
  exact (least (h u)).1 i j c e

omit [Fintype B] [Nonempty B] [Fintype A] in
theorem minLegal {K : (A → B) → ℝ} (hF : legal E F) (hK : legal E K) :
    legal E (fun p => min (F p) (K p)) := by
  intro z p i j c e
  rw [le_sub_iff_add_le]
  apply le_min
  · linarith only [hF z p i j c e, min_le_left (F (update p z i)) (K (update p z i))]
  · linarith only [hK z p i j c e, min_le_right (F (update p z i)) (K (update p z i))]

theorem variation {G : Graph B} (h : ¬ forced G) :
    ∃ t : B → ℝ, ok G (fun i => low G i + t i) ∧ (∀ i, 0 ≤ t i) ∧
      (∃ a, t a = 0) ∧ (∃ b, 0 < t b) := by
  unfold forced at h
  push Not at h
  obtain ⟨f,hf,i,j,neq⟩ := h
  let r := fun k => f k - low G k
  obtain ⟨a,_,ha⟩ := exists_min_image univ r univ_nonempty
  refine ⟨fun k => r k - r a,?_,fun k => sub_nonneg.mpr (ha k (mem_univ _)),⟨a,sub_self _⟩,?_⟩
  · intro u v c e
    dsimp [r]; linarith only [hf u v c e]
  · by_contra! no
    apply neq
    have a1 := ha i (mem_univ _)
    have a2 := ha j (mem_univ _)
    unfold r at *
    linarith only [a1,a2,no i,no j]

theorem nonlinear (h : ∀ a, feasible (E a)) {z u : A} (ne : z ≠ u)
    (hz : ¬ pinned (E z)) (hu : ¬ forced (E u)) :
    ∃ F, legal E F ∧ fits E F ∧ ¬ additive F := by
  let s := fun i => high (E z) i - low (E z) i
  have hs (i) : 0 ≤ s i := sub_nonneg.mpr ((bounds (h z)).2 i).1
  let a := peak (E z)
  have sa : s a = 0 := by
    have e : high (E z) a ≤ low (E z) a := ((bounds (h z)).2 a).2
    exact sub_eq_zero.mpr (le_antisymm e ((bounds (h z)).2 a).1)
  unfold pinned at hz
  push Not at hz
  obtain ⟨b,hb⟩ := hz
  have sb : 0 < s b := sub_pos.mpr (lt_of_le_of_ne ((bounds (h z)).2 b).1 hb)
  obtain ⟨t,ht,tn,⟨c,tc⟩,⟨d,td⟩⟩ := variation hu
  let W := fun p : A → B => total (base E) p + min (s (p z)) (t (p u))
  refine ⟨W,?_,?_,?_⟩
  · have e : ok (E z) (fun i => low (E z) i + s i) := by
      simpa only [s,add_sub_cancel] using (bounds (h z)).1
    have g := minLegal (residual h e) (residual h ht)
    simp only [min_add_add_left] at g
    exact g
  · intro p q
    have l : 0 ≤ total (base E) q := sum_nonneg fun i _ => (least (h i)).2 _
    have r : 0 ≤ min (s (q z)) (t (q u)) := le_min (hs _) (tn _)
    have m : total (base E) p + s (p z) ≤ ∑ i, D (E i) := by
      have aux : (∑ i, if i = z then s (p z) else 0) = s (p z) := by simp
      rw [← aux,total,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      split
      · subst i; unfold s base; linarith only [((bounds (h z)).2 (p z)).2]
      · rw [add_zero]; exact leD _ _
    unfold W
    linarith only [l,r,m,min_le_left (s (p z)) (t (p u))]
  · rintro ⟨k,f,hf⟩
    have eq (i : B) :
        base E z b - base E z a + min (s b) (t i) = f z b - f z a := by
      let p : A → B := fun _ => i
      have m := hf (update p z b)
      have n := hf (update p z a)
      simp only [W,update_self,update_of_ne (Ne.symm ne),p,sa,min_eq_left (tn i)] at m n
      linarith only [m,n,diff f p z a b,diff (base E) p z a b]
    have r := eq c
    rw [tc,min_eq_right (hs b)] at r
    linarith only [r,eq d,lt_min sb td]

def uniqueShape (E : A → Graph B) :=
  ∀ z u, ¬ forced (E z) → ¬ forced (E u) → z = u

theorem criterion (h : ∀ z, feasible (E z)) :
    (∀ F, legal E F → fits E F → additive F) ↔
    (∀ z, pinned (E z)) ∨ uniqueShape E := by
  constructor
  · intro all
    by_cases hp : ∀ z, pinned (E z)
    · exact Or.inl hp
    push Not at hp
    obtain ⟨z,hz⟩ := hp
    have only (u) (hu : ¬ forced (E u)) : z = u := by
      by_contra neq
      obtain ⟨W,a,b,c⟩ := nonlinear h neq hz hu
      exact c (all W a b)
    exact Or.inr fun i j hi hj => (only i hi).symm.trans (only j hj)
  · rintro (hp|hu) F hf hb
    · exact pin hf hb hp
    by_cases hp : ∀ z, pinned (E z)
    · exact pin hf hb hp
    push Not at hp
    obtain ⟨z,hz⟩ := hp
    have nz : ¬ forced (E z) := by
      intro f
      apply hz
      intro i
      have a := f _ (bounds (h z)).1 (peak (E z)) i
      have b : high (E z) (peak (E z)) ≤ low (E z) (peak (E z)) :=
        ((bounds (h z)).2 _).2
      linarith only [a,b,((bounds (h z)).2 i).1]
    exact splitOff z hf (fun i hi => by_contra fun ng => hi (hu i z ng nz))

end Rigidity
