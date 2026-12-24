import Std
namespace IMark5
open List
set_option maxHeartbeats 800000

-- Search for the least excluded natural, discarding a tested value each time.
def seek (l : List Nat) (a : Nat) : Nat :=
  if h : a ∈ l then seek (l.erase a) (a+1) else a
termination_by l.length
decreasing_by
  rw [length_erase_of_mem h]
  have := length_pos_of_mem h
  omega

theorem seek_spec (l : List Nat) (a : Nat) :
    a ≤ seek l a ∧ seek l a ∉ l ∧ ∀ b, a ≤ b → b < seek l a → b ∈ l := by
  rw [seek]
  split
  next h =>
    obtain ⟨lo,ex,least⟩ := seek_spec (l.erase a) (a+1)
    refine ⟨by omega, ?_, ?_⟩
    · exact fun t => ex ((mem_erase_of_ne (by omega : seek (l.erase a) (a+1) ≠ a)).mpr t)
    · intro b hb ub
      by_cases e : b = a
      · exact e.symm ▸ h
      · exact mem_of_mem_erase (least b (by omega) ub)
  next h => exact ⟨Nat.le_refl _,h,by intro b e f; omega⟩
termination_by l.length
decreasing_by
  rename_i h
  rw [length_erase_of_mem h]
  have := length_pos_of_mem h
  omega

def mex (l : List Nat) := seek l 0
theorem missing (l) : mex l ∉ l := (seek_spec l 0).2.1
theorem lower (l) (b) (h : b < mex l) : b ∈ l := (seek_spec l 0).2.2 b (Nat.zero_le _) h
theorem mex_eq (l) (a) (absent : a ∉ l) (all : ∀ b, b < a → b ∈ l) : mex l = a := by
  have := missing l
  have := lower l a
  grind only

theorem mex_zero (l) : mex l = 0 ↔ 0 ∉ l := by
  constructor
  · intro h; rw [← h]; exact missing l
  · intro h; exact mex_eq l 0 h (by omega)

def divs (g : Nat → Nat) (m : Nat) : List Nat :=
  (if m%2 = 0 then [g (m/2)] else []) ++
  (if m%4 = 0 then [g (m/4)] else [])

def G (m : Nat) : Nat :=
  if m = 0 then 0 else
    mex (G (m-1) :: ((if m%2 = 0 then [G (m/2)] else []) ++
      (if m%4 = 0 then [G (m/4)] else [])))
termination_by m
decreasing_by all_goals omega

def step (m x : Nat) := mex (x :: divs G m)
theorem grundy (m : Nat) (h : 0 < m) : G m = step m (G (m-1)) := by
  rw [G,ite_eq_right (by omega : m ≠ 0)]
  rfl

def Z (m : Nat) := G m = 0
def C (m : Nat) := 0 ∉ divs G m
theorem clear (m : Nat) : C m ↔
    (m%2 = 0 → ¬ Z (m/2)) ∧ (m%4 = 0 → ¬ Z (m/4)) := by
  simp [C,divs,Z,eq_comm]
theorem zero (m : Nat) (h : 0 < m) : Z m ↔ ¬ Z (m-1) ∧ C m := by
  unfold Z C
  rw [grundy m h,step,mex_zero]
  simp [eq_comm]
theorem adjacent (m : Nat) : Z m → ¬ Z (m+1) := by
  rw [zero (m+1) (by omega),Nat.add_sub_cancel]
  grind only

def guess (n x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => step (n+t+1) (guess n x t)

theorem persist {n x y t : Nat} (e : guess n x t = guess n y t) (u : Nat) (le : t ≤ u) :
    guess n x u = guess n y u := by
  induction u with
  | zero => have : t = 0 := by omega
            exact this ▸ e
  | succ u ih =>
    by_cases h : t = u+1
    · exact h ▸ e
    · rw [guess,guess,ih (by omega)]

theorem step_zero (m x) : step m x = 0 ↔ x ≠ 0 ∧ C m := by
  rw [step,mex_zero]; simp [C,eq_comm]

theorem g1 : G 1 = 1 := by
  rw [grundy 1 (by decide)]
  change mex [G 0] = 1
  rw [show G 0 = 0 by rw [G]; simp]
  apply mex_eq
  · simp
  · intro t h; simp; omega

theorem g2 : G 2 = 0 := by
  rw [grundy 2 (by decide)]
  change mex [G 1,G 1] = 0
  rw [g1,mex_zero]
  decide

theorem g3 : G 3 = 1 := by
  rw [grundy 3 (by decide)]
  change mex [G 2] = 1
  rw [g2]
  apply mex_eq
  · simp
  · intro t h; simp; omega

theorem g4 : G 4 = 2 := by
  rw [grundy 4 (by decide)]
  change mex [G 3,G 2,G 1] = 2
  rw [g3,g2,g1]
  apply mex_eq
  · simp
  · intro t h; simp; omega

theorem free (m : Nat) (h : m%2 = 1) : C m := by
  rw [clear]
  constructor <;> intro e <;> omega

theorem odd_zero (m : Nat) (lo : 5 ≤ m) (odd : m%2 = 1) : Z m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [zero m (by omega)]
    refine ⟨?_,free m odd⟩
    by_cases e : m = 5
    · subst m
      change G 4 ≠ 0
      rw [g4]; decide
    · intro z
      exact ((zero (m-1) (by omega)).mp z).1 (ih (m-2) (by omega) (by omega) (by omega))

theorem window (n : Nat) : ∃ m, n < m ∧ m ≤ n+4 ∧ m%2 = 0 ∧ ¬C m := by
  by_cases a : n < 4
  · exact ⟨4,by omega,by omega,rfl,fun h => ((clear 4).mp h).1 rfl g2⟩
  by_cases b : n < 8
  · exact ⟨8,by omega,by omega,rfl,fun h => ((clear 8).mp h).2 rfl g2⟩
  let m := 4*((n+2)/4)+2
  refine ⟨m,by omega,by omega,by omega,fun h => ?_⟩
  exact ((clear m).mp h).1 (by omega) (odd_zero (m/2) (by omega) (by omega))

theorem sync (n x y : Nat) : guess n x 5 = guess n y 5 := by
  obtain ⟨m,lo,hi,even,bad⟩ := window n
  obtain ⟨i,hi'⟩ : ∃ i, n+i+1 = m := ⟨m-n-1,by omega⟩
  have eq : ∀ a, guess n a (i+1+1) = 0 := by
    intro a
    rw [guess,guess,show n+(i+1)+1=m+1 by omega,hi',step_zero]
    exact ⟨fun z => bad ((step_zero _ _).mp z).2,free _ (by omega)⟩
  exact persist ((eq x).trans (eq y).symm) 5 (by omega)

theorem values : guess 4 0 4 = 3 ∧ guess 4 1 4 = 1 := by
  have e (x : Nat) : guess 4 x 4 = mex [mex [mex [mex [x],G 3]],G 4,G 2] := by rfl
  rw [e,e,g3,g4,g2]
  decide +kernel

theorem witness : guess 4 0 4 ≠ guess 4 1 4 := by
  rw [values.1, values.2]
  decide

-- Count legal moves as in measure_convergence.cpp, including the terminal case.
def degree (n : Nat) : Nat :=
  if n = 0 then 0 else 1 + (if n%2=0 then 1 else 0) +
    (if n%4=0 then 1 else 0)

def Uniform (c : Nat) : Prop :=
  1 ≤ c ∧ ∀ n x y, x ≤ degree n → y ≤ degree n → guess n x c = guess n y c

theorem exact5 (c : Nat) : Uniform c ↔ 5 ≤ c := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    exact witness (persist (h.2 4 0 1 (by decide) (by decide)) 4 (by omega))
  · intro h
    exact ⟨by omega, fun n x y _ _ => persist (sync n x y) c h⟩

theorem actual (n t : Nat) : guess n (G n) t = G (n+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [guess,ih,grundy (n+t.succ) (by omega)]
    rfl

theorem convergence (n x t : Nat) (h : 5 ≤ t) : guess n x t = G (n+t) :=
  (persist (sync n x (G n)) t h).trans (actual n t)

#check exact5
#check convergence
#print axioms exact5
#print axioms convergence
#print axioms witness
#print axioms sync
end IMark5
