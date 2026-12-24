import Std
namespace IMark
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
  (if m%3 = 0 then [g (m/3)] else []) ++
  (if m%5 = 0 then [g (m/5)] else [])

def G (m : Nat) : Nat :=
  if m = 0 then 0 else
    mex (G (m-1) :: ((if m%2 = 0 then [G (m/2)] else []) ++
      (if m%3 = 0 then [G (m/3)] else []) ++
      (if m%5 = 0 then [G (m/5)] else [])))
termination_by m
decreasing_by all_goals omega

def step (m x : Nat) := mex (x :: divs G m)
theorem grundy (m : Nat) (h : 0 < m) : G m = step m (G (m-1)) := by
  rw [G,ite_eq_right (by omega : m ≠ 0)]
  rfl

def Z (m : Nat) := G m = 0
def C (m : Nat) := 0 ∉ divs G m
theorem clear (m : Nat) : C m ↔
    (m%2 = 0 → ¬ Z (m/2)) ∧ (m%3 = 0 → ¬ Z (m/3)) ∧ (m%5 = 0 → ¬ Z (m/5)) := by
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

def Mono (n : Nat) := ∀ i j, n < i → i ≤ j → j ≤ n+12 → C j → C i

theorem unsynced {n x y : Nat} (h : guess n x 12 ≠ guess n y 12) : Mono n := by
  have back : ∀ m, n < m → m+1 ≤ n+12 → C (m+1) → C m := by
    intro m lo hi c
    apply Classical.byContradiction
    intro no
    have eq : ∀ a, guess n a (m-n+1) = 0 := by
      intro a
      obtain ⟨t,et⟩ : ∃ t, m-n = t+1 := ⟨m-n-1,by omega⟩
      rw [et,guess,guess,show n+(t+1)+1=m+1 by omega,show n+t+1=m by omega,step_zero]
      exact ⟨fun z => no ((step_zero _ _).mp z).2,c⟩
    exact h (persist ((eq x).trans (eq y).symm) 12 (by omega))
  intro i j lo mid hi cj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j+1
    · exact e.symm ▸ cj
    · exact ih (by omega) (by omega) (back j (by omega) hi cj)
end IMark
namespace IMark
set_option maxHeartbeats 1200000

theorem c60_2 (k : Nat) : C (60*k+2) ↔ ¬ Z (30*k+1) := by
  rw [clear, show (60*k+2)%2 = 0 by omega, show (60*k+2)%3 = 2 by omega, show (60*k+2)%5 = 2 by omega]
  rw [show (60*k+2)/2 = (30*k+1) by omega]
  simp

theorem c60_4 (k : Nat) : C (60*k+4) ↔ ¬ Z (30*k+2) := by
  rw [clear, show (60*k+4)%2 = 0 by omega, show (60*k+4)%3 = 1 by omega, show (60*k+4)%5 = 4 by omega]
  rw [show (60*k+4)/2 = (30*k+2) by omega]
  simp

theorem c60_6 (k : Nat) : C (60*k+6) ↔ ¬ Z (30*k+3) ∧ ¬ Z (20*k+2) := by
  rw [clear, show (60*k+6)%2 = 0 by omega, show (60*k+6)%3 = 0 by omega, show (60*k+6)%5 = 1 by omega]
  rw [show (60*k+6)/2 = (30*k+3) by omega, show (60*k+6)/3 = (20*k+2) by omega]
  simp

theorem c60_8 (k : Nat) : C (60*k+8) ↔ ¬ Z (30*k+4) := by
  rw [clear, show (60*k+8)%2 = 0 by omega, show (60*k+8)%3 = 2 by omega, show (60*k+8)%5 = 3 by omega]
  rw [show (60*k+8)/2 = (30*k+4) by omega]
  simp

theorem c60_10 (k : Nat) : C (60*k+10) ↔ ¬ Z (30*k+5) ∧ ¬ Z (12*k+2) := by
  rw [clear, show (60*k+10)%2 = 0 by omega, show (60*k+10)%3 = 1 by omega, show (60*k+10)%5 = 0 by omega]
  rw [show (60*k+10)/2 = (30*k+5) by omega, show (60*k+10)/5 = (12*k+2) by omega]
  simp

theorem c60_11 (k : Nat) : C (60*k+11) ↔ True := by
  rw [clear, show (60*k+11)%2 = 1 by omega, show (60*k+11)%3 = 2 by omega, show (60*k+11)%5 = 1 by omega]
  simp

theorem c60_12 (k : Nat) : C (60*k+12) ↔ ¬ Z (30*k+6) ∧ ¬ Z (20*k+4) := by
  rw [clear, show (60*k+12)%2 = 0 by omega, show (60*k+12)%3 = 0 by omega, show (60*k+12)%5 = 2 by omega]
  rw [show (60*k+12)/2 = (30*k+6) by omega, show (60*k+12)/3 = (20*k+4) by omega]
  simp

theorem c60_13 (k : Nat) : C (60*k+13) ↔ True := by
  rw [clear, show (60*k+13)%2 = 1 by omega, show (60*k+13)%3 = 1 by omega, show (60*k+13)%5 = 3 by omega]
  simp

theorem c60_14 (k : Nat) : C (60*k+14) ↔ ¬ Z (30*k+7) := by
  rw [clear, show (60*k+14)%2 = 0 by omega, show (60*k+14)%3 = 2 by omega, show (60*k+14)%5 = 4 by omega]
  rw [show (60*k+14)/2 = (30*k+7) by omega]
  simp

theorem c60_16 (k : Nat) : C (60*k+16) ↔ ¬ Z (30*k+8) := by
  rw [clear, show (60*k+16)%2 = 0 by omega, show (60*k+16)%3 = 1 by omega, show (60*k+16)%5 = 1 by omega]
  rw [show (60*k+16)/2 = (30*k+8) by omega]
  simp

theorem c60_20 (k : Nat) : C (60*k+20) ↔ ¬ Z (30*k+10) ∧ ¬ Z (12*k+4) := by
  rw [clear, show (60*k+20)%2 = 0 by omega, show (60*k+20)%3 = 2 by omega, show (60*k+20)%5 = 0 by omega]
  rw [show (60*k+20)/2 = (30*k+10) by omega, show (60*k+20)/5 = (12*k+4) by omega]
  simp

theorem c60_22 (k : Nat) : C (60*k+22) ↔ ¬ Z (30*k+11) := by
  rw [clear, show (60*k+22)%2 = 0 by omega, show (60*k+22)%3 = 1 by omega, show (60*k+22)%5 = 2 by omega]
  rw [show (60*k+22)/2 = (30*k+11) by omega]
  simp

theorem c60_23 (k : Nat) : C (60*k+23) ↔ True := by
  rw [clear, show (60*k+23)%2 = 1 by omega, show (60*k+23)%3 = 2 by omega, show (60*k+23)%5 = 3 by omega]
  simp

theorem c60_24 (k : Nat) : C (60*k+24) ↔ ¬ Z (30*k+12) ∧ ¬ Z (20*k+8) := by
  rw [clear, show (60*k+24)%2 = 0 by omega, show (60*k+24)%3 = 0 by omega, show (60*k+24)%5 = 4 by omega]
  rw [show (60*k+24)/2 = (30*k+12) by omega, show (60*k+24)/3 = (20*k+8) by omega]
  simp

theorem c60_26 (k : Nat) : C (60*k+26) ↔ ¬ Z (30*k+13) := by
  rw [clear, show (60*k+26)%2 = 0 by omega, show (60*k+26)%3 = 2 by omega, show (60*k+26)%5 = 1 by omega]
  rw [show (60*k+26)/2 = (30*k+13) by omega]
  simp

theorem c60_28 (k : Nat) : C (60*k+28) ↔ ¬ Z (30*k+14) := by
  rw [clear, show (60*k+28)%2 = 0 by omega, show (60*k+28)%3 = 1 by omega, show (60*k+28)%5 = 3 by omega]
  rw [show (60*k+28)/2 = (30*k+14) by omega]
  simp

theorem c60_29 (k : Nat) : C (60*k+29) ↔ True := by
  rw [clear, show (60*k+29)%2 = 1 by omega, show (60*k+29)%3 = 2 by omega, show (60*k+29)%5 = 4 by omega]
  simp

theorem c60_30 (k : Nat) : C (60*k+30) ↔ ¬ Z (30*k+15) ∧ ¬ Z (20*k+10) ∧ ¬ Z (12*k+6) := by
  rw [clear, show (60*k+30)%2 = 0 by omega, show (60*k+30)%3 = 0 by omega, show (60*k+30)%5 = 0 by omega]
  rw [show (60*k+30)/2 = (30*k+15) by omega, show (60*k+30)/3 = (20*k+10) by omega, show (60*k+30)/5 = (12*k+6) by omega]
  simp

theorem c60_31 (k : Nat) : C (60*k+31) ↔ True := by
  rw [clear, show (60*k+31)%2 = 1 by omega, show (60*k+31)%3 = 1 by omega, show (60*k+31)%5 = 1 by omega]
  simp

theorem c60_32 (k : Nat) : C (60*k+32) ↔ ¬ Z (30*k+16) := by
  rw [clear, show (60*k+32)%2 = 0 by omega, show (60*k+32)%3 = 2 by omega, show (60*k+32)%5 = 2 by omega]
  rw [show (60*k+32)/2 = (30*k+16) by omega]
  simp

theorem c60_34 (k : Nat) : C (60*k+34) ↔ ¬ Z (30*k+17) := by
  rw [clear, show (60*k+34)%2 = 0 by omega, show (60*k+34)%3 = 1 by omega, show (60*k+34)%5 = 4 by omega]
  rw [show (60*k+34)/2 = (30*k+17) by omega]
  simp

theorem c60_36 (k : Nat) : C (60*k+36) ↔ ¬ Z (30*k+18) ∧ ¬ Z (20*k+12) := by
  rw [clear, show (60*k+36)%2 = 0 by omega, show (60*k+36)%3 = 0 by omega, show (60*k+36)%5 = 1 by omega]
  rw [show (60*k+36)/2 = (30*k+18) by omega, show (60*k+36)/3 = (20*k+12) by omega]
  simp

theorem c60_37 (k : Nat) : C (60*k+37) ↔ True := by
  rw [clear, show (60*k+37)%2 = 1 by omega, show (60*k+37)%3 = 1 by omega, show (60*k+37)%5 = 2 by omega]
  simp

theorem c60_38 (k : Nat) : C (60*k+38) ↔ ¬ Z (30*k+19) := by
  rw [clear, show (60*k+38)%2 = 0 by omega, show (60*k+38)%3 = 2 by omega, show (60*k+38)%5 = 3 by omega]
  rw [show (60*k+38)/2 = (30*k+19) by omega]
  simp

theorem c60_41 (k : Nat) : C (60*k+41) ↔ True := by
  rw [clear, show (60*k+41)%2 = 1 by omega, show (60*k+41)%3 = 2 by omega, show (60*k+41)%5 = 1 by omega]
  simp

theorem c60_44 (k : Nat) : C (60*k+44) ↔ ¬ Z (30*k+22) := by
  rw [clear, show (60*k+44)%2 = 0 by omega, show (60*k+44)%3 = 2 by omega, show (60*k+44)%5 = 4 by omega]
  rw [show (60*k+44)/2 = (30*k+22) by omega]
  simp

theorem c60_46 (k : Nat) : C (60*k+46) ↔ ¬ Z (30*k+23) := by
  rw [clear, show (60*k+46)%2 = 0 by omega, show (60*k+46)%3 = 1 by omega, show (60*k+46)%5 = 1 by omega]
  rw [show (60*k+46)/2 = (30*k+23) by omega]
  simp

theorem c60_47 (k : Nat) : C (60*k+47) ↔ True := by
  rw [clear, show (60*k+47)%2 = 1 by omega, show (60*k+47)%3 = 2 by omega, show (60*k+47)%5 = 2 by omega]
  simp

theorem c60_48 (k : Nat) : C (60*k+48) ↔ ¬ Z (30*k+24) ∧ ¬ Z (20*k+16) := by
  rw [clear, show (60*k+48)%2 = 0 by omega, show (60*k+48)%3 = 0 by omega, show (60*k+48)%5 = 3 by omega]
  rw [show (60*k+48)/2 = (30*k+24) by omega, show (60*k+48)/3 = (20*k+16) by omega]
  simp

theorem c60_50 (k : Nat) : C (60*k+50) ↔ ¬ Z (30*k+25) ∧ ¬ Z (12*k+10) := by
  rw [clear, show (60*k+50)%2 = 0 by omega, show (60*k+50)%3 = 2 by omega, show (60*k+50)%5 = 0 by omega]
  rw [show (60*k+50)/2 = (30*k+25) by omega, show (60*k+50)/5 = (12*k+10) by omega]
  simp

theorem c60_52 (k : Nat) : C (60*k+52) ↔ ¬ Z (30*k+26) := by
  rw [clear, show (60*k+52)%2 = 0 by omega, show (60*k+52)%3 = 1 by omega, show (60*k+52)%5 = 2 by omega]
  rw [show (60*k+52)/2 = (30*k+26) by omega]
  simp

theorem c60_53 (k : Nat) : C (60*k+53) ↔ True := by
  rw [clear, show (60*k+53)%2 = 1 by omega, show (60*k+53)%3 = 2 by omega, show (60*k+53)%5 = 3 by omega]
  simp

theorem c60_54 (k : Nat) : C (60*k+54) ↔ ¬ Z (30*k+27) ∧ ¬ Z (20*k+18) := by
  rw [clear, show (60*k+54)%2 = 0 by omega, show (60*k+54)%3 = 0 by omega, show (60*k+54)%5 = 4 by omega]
  rw [show (60*k+54)/2 = (30*k+27) by omega, show (60*k+54)/3 = (20*k+18) by omega]
  simp

theorem c60_56 (k : Nat) : C (60*k+56) ↔ ¬ Z (30*k+28) := by
  rw [clear, show (60*k+56)%2 = 0 by omega, show (60*k+56)%3 = 2 by omega, show (60*k+56)%5 = 1 by omega]
  rw [show (60*k+56)/2 = (30*k+28) by omega]
  simp

theorem c60_58 (k : Nat) : C (60*k+58) ↔ ¬ Z (30*k+29) := by
  rw [clear, show (60*k+58)%2 = 0 by omega, show (60*k+58)%3 = 1 by omega, show (60*k+58)%5 = 3 by omega]
  rw [show (60*k+58)/2 = (30*k+29) by omega]
  simp

theorem c60_59 (k : Nat) : C (60*k+59) ↔ True := by
  rw [clear, show (60*k+59)%2 = 1 by omega, show (60*k+59)%3 = 2 by omega, show (60*k+59)%5 = 4 by omega]
  simp

theorem c60_60 (k : Nat) : C (60*k+60) ↔ ¬ Z (30*k+30) ∧ ¬ Z (20*k+20) ∧ ¬ Z (12*k+12) := by
  rw [clear, show (60*k+60)%2 = 0 by omega, show (60*k+60)%3 = 0 by omega, show (60*k+60)%5 = 0 by omega]
  rw [show (60*k+60)/2 = (30*k+30) by omega, show (60*k+60)/3 = (20*k+20) by omega, show (60*k+60)/5 = (12*k+12) by omega]
  simp

theorem c60_62 (k : Nat) : C (60*k+62) ↔ ¬ Z (30*k+31) := by
  rw [clear, show (60*k+62)%2 = 0 by omega, show (60*k+62)%3 = 2 by omega, show (60*k+62)%5 = 2 by omega]
  rw [show (60*k+62)/2 = (30*k+31) by omega]
  simp

theorem c60_67 (k : Nat) : C (60*k+67) ↔ True := by
  rw [clear, show (60*k+67)%2 = 1 by omega, show (60*k+67)%3 = 1 by omega, show (60*k+67)%5 = 2 by omega]
  simp

theorem c30_2 (k : Nat) : C (30*k+2) ↔ ¬ Z (15*k+1) := by
  rw [clear, show (30*k+2)%2 = 0 by omega, show (30*k+2)%3 = 2 by omega, show (30*k+2)%5 = 2 by omega]
  rw [show (30*k+2)/2 = (15*k+1) by omega]
  simp

theorem c30_3 (k : Nat) : C (30*k+3) ↔ ¬ Z (10*k+1) := by
  rw [clear, show (30*k+3)%2 = 1 by omega, show (30*k+3)%3 = 0 by omega, show (30*k+3)%5 = 3 by omega]
  rw [show (30*k+3)/3 = (10*k+1) by omega]
  simp

theorem c30_4 (k : Nat) : C (30*k+4) ↔ ¬ Z (15*k+2) := by
  rw [clear, show (30*k+4)%2 = 0 by omega, show (30*k+4)%3 = 1 by omega, show (30*k+4)%5 = 4 by omega]
  rw [show (30*k+4)/2 = (15*k+2) by omega]
  simp

theorem c30_5 (k : Nat) : C (30*k+5) ↔ ¬ Z (6*k+1) := by
  rw [clear, show (30*k+5)%2 = 1 by omega, show (30*k+5)%3 = 2 by omega, show (30*k+5)%5 = 0 by omega]
  rw [show (30*k+5)/5 = (6*k+1) by omega]
  simp

theorem c30_6 (k : Nat) : C (30*k+6) ↔ ¬ Z (15*k+3) ∧ ¬ Z (10*k+2) := by
  rw [clear, show (30*k+6)%2 = 0 by omega, show (30*k+6)%3 = 0 by omega, show (30*k+6)%5 = 1 by omega]
  rw [show (30*k+6)/2 = (15*k+3) by omega, show (30*k+6)/3 = (10*k+2) by omega]
  simp

theorem c30_7 (k : Nat) : C (30*k+7) ↔ True := by
  rw [clear, show (30*k+7)%2 = 1 by omega, show (30*k+7)%3 = 1 by omega, show (30*k+7)%5 = 2 by omega]
  simp

theorem c30_8 (k : Nat) : C (30*k+8) ↔ ¬ Z (15*k+4) := by
  rw [clear, show (30*k+8)%2 = 0 by omega, show (30*k+8)%3 = 2 by omega, show (30*k+8)%5 = 3 by omega]
  rw [show (30*k+8)/2 = (15*k+4) by omega]
  simp

theorem c30_11 (k : Nat) : C (30*k+11) ↔ True := by
  rw [clear, show (30*k+11)%2 = 1 by omega, show (30*k+11)%3 = 2 by omega, show (30*k+11)%5 = 1 by omega]
  simp

theorem c30_13 (k : Nat) : C (30*k+13) ↔ True := by
  rw [clear, show (30*k+13)%2 = 1 by omega, show (30*k+13)%3 = 1 by omega, show (30*k+13)%5 = 3 by omega]
  simp

theorem c30_14 (k : Nat) : C (30*k+14) ↔ ¬ Z (15*k+7) := by
  rw [clear, show (30*k+14)%2 = 0 by omega, show (30*k+14)%3 = 2 by omega, show (30*k+14)%5 = 4 by omega]
  rw [show (30*k+14)/2 = (15*k+7) by omega]
  simp

theorem c30_15 (k : Nat) : C (30*k+15) ↔ ¬ Z (10*k+5) ∧ ¬ Z (6*k+3) := by
  rw [clear, show (30*k+15)%2 = 1 by omega, show (30*k+15)%3 = 0 by omega, show (30*k+15)%5 = 0 by omega]
  rw [show (30*k+15)/3 = (10*k+5) by omega, show (30*k+15)/5 = (6*k+3) by omega]
  simp

theorem c30_16 (k : Nat) : C (30*k+16) ↔ ¬ Z (15*k+8) := by
  rw [clear, show (30*k+16)%2 = 0 by omega, show (30*k+16)%3 = 1 by omega, show (30*k+16)%5 = 1 by omega]
  rw [show (30*k+16)/2 = (15*k+8) by omega]
  simp

theorem c30_17 (k : Nat) : C (30*k+17) ↔ True := by
  rw [clear, show (30*k+17)%2 = 1 by omega, show (30*k+17)%3 = 2 by omega, show (30*k+17)%5 = 2 by omega]
  simp

theorem c30_19 (k : Nat) : C (30*k+19) ↔ True := by
  rw [clear, show (30*k+19)%2 = 1 by omega, show (30*k+19)%3 = 1 by omega, show (30*k+19)%5 = 4 by omega]
  simp

theorem c30_23 (k : Nat) : C (30*k+23) ↔ True := by
  rw [clear, show (30*k+23)%2 = 1 by omega, show (30*k+23)%3 = 2 by omega, show (30*k+23)%5 = 3 by omega]
  simp

theorem c30_24 (k : Nat) : C (30*k+24) ↔ ¬ Z (15*k+12) ∧ ¬ Z (10*k+8) := by
  rw [clear, show (30*k+24)%2 = 0 by omega, show (30*k+24)%3 = 0 by omega, show (30*k+24)%5 = 4 by omega]
  rw [show (30*k+24)/2 = (15*k+12) by omega, show (30*k+24)/3 = (10*k+8) by omega]
  simp

theorem c30_25 (k : Nat) : C (30*k+25) ↔ ¬ Z (6*k+5) := by
  rw [clear, show (30*k+25)%2 = 1 by omega, show (30*k+25)%3 = 1 by omega, show (30*k+25)%5 = 0 by omega]
  rw [show (30*k+25)/5 = (6*k+5) by omega]
  simp

theorem c30_26 (k : Nat) : C (30*k+26) ↔ ¬ Z (15*k+13) := by
  rw [clear, show (30*k+26)%2 = 0 by omega, show (30*k+26)%3 = 2 by omega, show (30*k+26)%5 = 1 by omega]
  rw [show (30*k+26)/2 = (15*k+13) by omega]
  simp

theorem c30_27 (k : Nat) : C (30*k+27) ↔ ¬ Z (10*k+9) := by
  rw [clear, show (30*k+27)%2 = 1 by omega, show (30*k+27)%3 = 0 by omega, show (30*k+27)%5 = 2 by omega]
  rw [show (30*k+27)/3 = (10*k+9) by omega]
  simp

theorem c30_28 (k : Nat) : C (30*k+28) ↔ ¬ Z (15*k+14) := by
  rw [clear, show (30*k+28)%2 = 0 by omega, show (30*k+28)%3 = 1 by omega, show (30*k+28)%5 = 3 by omega]
  rw [show (30*k+28)/2 = (15*k+14) by omega]
  simp

theorem c30_29 (k : Nat) : C (30*k+29) ↔ True := by
  rw [clear, show (30*k+29)%2 = 1 by omega, show (30*k+29)%3 = 2 by omega, show (30*k+29)%5 = 4 by omega]
  simp

theorem c30_31 (k : Nat) : C (30*k+31) ↔ True := by
  rw [clear, show (30*k+31)%2 = 1 by omega, show (30*k+31)%3 = 1 by omega, show (30*k+31)%5 = 1 by omega]
  simp

theorem block0 (n k : Nat) (lo : n < (60*k+2)) (hi : (60*k+11) ≤ n+12) (m : Mono n) : False := by
  have m2 : C (60*k+4) → C (60*k+2) := m _ _ (by omega) (by omega) (by omega)
  have m4 : C (60*k+6) → C (60*k+4) := m _ _ (by omega) (by omega) (by omega)
  have m6 : C (60*k+8) → C (60*k+6) := m _ _ (by omega) (by omega) (by omega)
  have m8 : C (60*k+11) → C (60*k+8) := m _ _ (by omega) (by omega) (by omega)
  have c2 := c60_2 k
  have c4 := c60_4 k
  have z4 := zero (30*k+2) (by omega)
  rw [show (30*k+2)-1 = (30*k+1) by omega, c30_2] at z4
  have c6 := c60_6 k
  have z6 := zero (30*k+3) (by omega)
  rw [show (30*k+3)-1 = (30*k+2) by omega, c30_3] at z6
  have c8 := c60_8 k
  have z8 := zero (30*k+4) (by omega)
  rw [show (30*k+4)-1 = (30*k+3) by omega, c30_4] at z8
  have c11 := c60_11 k
  have adj15 := adjacent (15*k+1)
  grind only

theorem block1 (n k : Nat) (lo : n < (60*k+4)) (hi : (60*k+13) ≤ n+12) (m : Mono n) : False := by
  have m4 : C (60*k+6) → C (60*k+4) := m _ _ (by omega) (by omega) (by omega)
  have m6 : C (60*k+8) → C (60*k+6) := m _ _ (by omega) (by omega) (by omega)
  have m8 : C (60*k+10) → C (60*k+8) := m _ _ (by omega) (by omega) (by omega)
  have m10 : C (60*k+12) → C (60*k+10) := m _ _ (by omega) (by omega) (by omega)
  have m12 : C (60*k+13) → C (60*k+12) := m _ _ (by omega) (by omega) (by omega)
  have c4 := c60_4 k
  have c6 := c60_6 k
  have z6 := zero (30*k+3) (by omega)
  rw [show (30*k+3)-1 = (30*k+2) by omega, c30_3] at z6
  have c8 := c60_8 k
  have z8 := zero (30*k+4) (by omega)
  rw [show (30*k+4)-1 = (30*k+3) by omega, c30_4] at z8
  have c10 := c60_10 k
  have z10 := zero (30*k+5) (by omega)
  rw [show (30*k+5)-1 = (30*k+4) by omega, c30_5] at z10
  have c12 := c60_12 k
  have z12 := zero (30*k+6) (by omega)
  rw [show (30*k+6)-1 = (30*k+5) by omega, c30_6] at z12
  have c13 := c60_13 k
  have adj10 := adjacent (10*k+1)
  have adj15 := adjacent (15*k+2)
  grind only

theorem block2 (n k : Nat) (lo : n < (60*k+12)) (hi : (60*k+16) ≤ n+12) (m : Mono n) : False := by
  have m12 : C (60*k+13) → C (60*k+12) := m _ _ (by omega) (by omega) (by omega)
  have m13 : C (60*k+14) → C (60*k+13) := m _ _ (by omega) (by omega) (by omega)
  have m14 : C (60*k+16) → C (60*k+14) := m _ _ (by omega) (by omega) (by omega)
  have c12 := c60_12 k
  have c13 := c60_13 k
  have c14 := c60_14 k
  have z14 := zero (30*k+7) (by omega)
  rw [show (30*k+7)-1 = (30*k+6) by omega, c30_7] at z14
  have c16 := c60_16 k
  have z16 := zero (30*k+8) (by omega)
  rw [show (30*k+8)-1 = (30*k+7) by omega, c30_8] at z16
  grind only

theorem block3 (n k : Nat) (lo : n < (60*k+20)) (hi : (60*k+23) ≤ n+12) (m : Mono n) : False := by
  have m20 : C (60*k+22) → C (60*k+20) := m _ _ (by omega) (by omega) (by omega)
  have m22 : C (60*k+23) → C (60*k+22) := m _ _ (by omega) (by omega) (by omega)
  have c20 := c60_20 k
  have c22 := c60_22 k
  have z22 := zero (30*k+11) (by omega)
  rw [show (30*k+11)-1 = (30*k+10) by omega, c30_11] at z22
  have c23 := c60_23 k
  grind only

theorem block4 (n k : Nat) (lo : n < (60*k+24)) (hi : (60*k+29) ≤ n+12) (m : Mono n) : False := by
  have m24 : C (60*k+26) → C (60*k+24) := m _ _ (by omega) (by omega) (by omega)
  have m26 : C (60*k+29) → C (60*k+26) := m _ _ (by omega) (by omega) (by omega)
  have c24 := c60_24 k
  have c26 := c60_26 k
  have z26 := zero (30*k+13) (by omega)
  rw [show (30*k+13)-1 = (30*k+12) by omega, c30_13] at z26
  have c29 := c60_29 k
  grind only

theorem block5 (n k : Nat) (lo : n < (60*k+26)) (hi : (60*k+34) ≤ n+12) (m : Mono n) : False := by
  have m26 : C (60*k+28) → C (60*k+26) := m _ _ (by omega) (by omega) (by omega)
  have m28 : C (60*k+30) → C (60*k+28) := m _ _ (by omega) (by omega) (by omega)
  have m30 : C (60*k+31) → C (60*k+30) := m _ _ (by omega) (by omega) (by omega)
  have m31 : C (60*k+32) → C (60*k+31) := m _ _ (by omega) (by omega) (by omega)
  have m32 : C (60*k+34) → C (60*k+32) := m _ _ (by omega) (by omega) (by omega)
  have c26 := c60_26 k
  have c28 := c60_28 k
  have z28 := zero (30*k+14) (by omega)
  rw [show (30*k+14)-1 = (30*k+13) by omega, c30_14] at z28
  have c30 := c60_30 k
  have z30 := zero (30*k+15) (by omega)
  rw [show (30*k+15)-1 = (30*k+14) by omega, c30_15] at z30
  have c31 := c60_31 k
  have c32 := c60_32 k
  have z32 := zero (30*k+16) (by omega)
  rw [show (30*k+16)-1 = (30*k+15) by omega, c30_16] at z32
  have c34 := c60_34 k
  have z34 := zero (30*k+17) (by omega)
  rw [show (30*k+17)-1 = (30*k+16) by omega, c30_17] at z34
  have adj15 := adjacent (15*k+7)
  grind only

theorem block6 (n k : Nat) (lo : n < (60*k+32)) (hi : (60*k+37) ≤ n+12) (m : Mono n) : False := by
  have m32 : C (60*k+34) → C (60*k+32) := m _ _ (by omega) (by omega) (by omega)
  have m34 : C (60*k+37) → C (60*k+34) := m _ _ (by omega) (by omega) (by omega)
  have c32 := c60_32 k
  have c34 := c60_34 k
  have z34 := zero (30*k+17) (by omega)
  rw [show (30*k+17)-1 = (30*k+16) by omega, c30_17] at z34
  have c37 := c60_37 k
  grind only

theorem block7 (n k : Nat) (lo : n < (60*k+36)) (hi : (60*k+41) ≤ n+12) (m : Mono n) : False := by
  have m36 : C (60*k+38) → C (60*k+36) := m _ _ (by omega) (by omega) (by omega)
  have m38 : C (60*k+41) → C (60*k+38) := m _ _ (by omega) (by omega) (by omega)
  have c36 := c60_36 k
  have c38 := c60_38 k
  have z38 := zero (30*k+19) (by omega)
  rw [show (30*k+19)-1 = (30*k+18) by omega, c30_19] at z38
  have c41 := c60_41 k
  grind only

theorem block8 (n k : Nat) (lo : n < (60*k+44)) (hi : (60*k+47) ≤ n+12) (m : Mono n) : False := by
  have m44 : C (60*k+46) → C (60*k+44) := m _ _ (by omega) (by omega) (by omega)
  have m46 : C (60*k+47) → C (60*k+46) := m _ _ (by omega) (by omega) (by omega)
  have c44 := c60_44 k
  have c46 := c60_46 k
  have z46 := zero (30*k+23) (by omega)
  rw [show (30*k+23)-1 = (30*k+22) by omega, c30_23] at z46
  have c47 := c60_47 k
  grind only

theorem block9 (n k : Nat) (lo : n < (60*k+46)) (hi : (60*k+56) ≤ n+12) (m : Mono n) : False := by
  have m46 : C (60*k+48) → C (60*k+46) := m _ _ (by omega) (by omega) (by omega)
  have m48 : C (60*k+50) → C (60*k+48) := m _ _ (by omega) (by omega) (by omega)
  have m50 : C (60*k+52) → C (60*k+50) := m _ _ (by omega) (by omega) (by omega)
  have m52 : C (60*k+53) → C (60*k+52) := m _ _ (by omega) (by omega) (by omega)
  have m53 : C (60*k+54) → C (60*k+53) := m _ _ (by omega) (by omega) (by omega)
  have m54 : C (60*k+56) → C (60*k+54) := m _ _ (by omega) (by omega) (by omega)
  have c46 := c60_46 k
  have c48 := c60_48 k
  have z48 := zero (30*k+24) (by omega)
  rw [show (30*k+24)-1 = (30*k+23) by omega, c30_24] at z48
  have c50 := c60_50 k
  have z50 := zero (30*k+25) (by omega)
  rw [show (30*k+25)-1 = (30*k+24) by omega, c30_25] at z50
  have c52 := c60_52 k
  have z52 := zero (30*k+26) (by omega)
  rw [show (30*k+26)-1 = (30*k+25) by omega, c30_26] at z52
  have c53 := c60_53 k
  have c54 := c60_54 k
  have z54 := zero (30*k+27) (by omega)
  rw [show (30*k+27)-1 = (30*k+26) by omega, c30_27] at z54
  have c56 := c60_56 k
  have z56 := zero (30*k+28) (by omega)
  rw [show (30*k+28)-1 = (30*k+27) by omega, c30_28] at z56
  have adj15 := adjacent (15*k+12)
  have adj10 := adjacent (10*k+8)
  grind only

theorem block10 (n k : Nat) (lo : n < (60*k+48)) (hi : (60*k+58) ≤ n+12) (m : Mono n) : False := by
  have m48 : C (60*k+50) → C (60*k+48) := m _ _ (by omega) (by omega) (by omega)
  have m50 : C (60*k+52) → C (60*k+50) := m _ _ (by omega) (by omega) (by omega)
  have m52 : C (60*k+53) → C (60*k+52) := m _ _ (by omega) (by omega) (by omega)
  have m53 : C (60*k+54) → C (60*k+53) := m _ _ (by omega) (by omega) (by omega)
  have m54 : C (60*k+56) → C (60*k+54) := m _ _ (by omega) (by omega) (by omega)
  have m56 : C (60*k+58) → C (60*k+56) := m _ _ (by omega) (by omega) (by omega)
  have c48 := c60_48 k
  have c50 := c60_50 k
  have z50 := zero (30*k+25) (by omega)
  rw [show (30*k+25)-1 = (30*k+24) by omega, c30_25] at z50
  have c52 := c60_52 k
  have z52 := zero (30*k+26) (by omega)
  rw [show (30*k+26)-1 = (30*k+25) by omega, c30_26] at z52
  have c53 := c60_53 k
  have c54 := c60_54 k
  have z54 := zero (30*k+27) (by omega)
  rw [show (30*k+27)-1 = (30*k+26) by omega, c30_27] at z54
  have c56 := c60_56 k
  have z56 := zero (30*k+28) (by omega)
  rw [show (30*k+28)-1 = (30*k+27) by omega, c30_28] at z56
  have c58 := c60_58 k
  have z58 := zero (30*k+29) (by omega)
  rw [show (30*k+29)-1 = (30*k+28) by omega, c30_29] at z58
  have adj15 := adjacent (15*k+13)
  grind only

theorem block11 (n k : Nat) (lo : n < (60*k+56)) (hi : (60*k+59) ≤ n+12) (m : Mono n) : False := by
  have m56 : C (60*k+58) → C (60*k+56) := m _ _ (by omega) (by omega) (by omega)
  have m58 : C (60*k+59) → C (60*k+58) := m _ _ (by omega) (by omega) (by omega)
  have c56 := c60_56 k
  have c58 := c60_58 k
  have z58 := zero (30*k+29) (by omega)
  rw [show (30*k+29)-1 = (30*k+28) by omega, c30_29] at z58
  have c59 := c60_59 k
  grind only

theorem block12 (n k : Nat) (lo : n < (60*k+60)) (hi : (60*k+67) ≤ n+12) (m : Mono n) : False := by
  have m60 : C (60*k+62) → C (60*k+60) := m _ _ (by omega) (by omega) (by omega)
  have m62 : C (60*k+67) → C (60*k+62) := m _ _ (by omega) (by omega) (by omega)
  have c60 := c60_60 k
  have c62 := c60_62 k
  have z62 := zero (30*k+31) (by omega)
  rw [show (30*k+31)-1 = (30*k+30) by omega, c30_31] at z62
  have c67 := c60_67 k
  grind only

theorem sync (n x y : Nat) : guess n x 12 = guess n y 12 := by
  apply Classical.byContradiction
  intro h
  have m := unsynced h
  let k := n/60
  have range : 60*k ≤ n ∧ n < 60*k+60 := by unfold k; omega
  by_cases b0 : n < (60*k+2)
  · exact block0 n k b0 (by omega) m
  by_cases b1 : n < (60*k+4)
  · exact block1 n k b1 (by omega) m
  by_cases b2 : n < (60*k+12)
  · exact block2 n k b2 (by omega) m
  by_cases b3 : n < (60*k+20)
  · exact block3 n k b3 (by omega) m
  by_cases b4 : n < (60*k+24)
  · exact block4 n k b4 (by omega) m
  by_cases b5 : n < (60*k+26)
  · exact block5 n k b5 (by omega) m
  by_cases b6 : n < (60*k+32)
  · exact block6 n k b6 (by omega) m
  by_cases b7 : n < (60*k+36)
  · exact block7 n k b7 (by omega) m
  by_cases b8 : n < (60*k+44)
  · exact block8 n k b8 (by omega) m
  by_cases b9 : n < (60*k+46)
  · exact block9 n k b9 (by omega) m
  by_cases b10 : n < (60*k+48)
  · exact block10 n k b10 (by omega) m
  by_cases b11 : n < (60*k+56)
  · exact block11 n k b11 (by omega) m
  by_cases b12 : n < (60*k+60)
  · exact block12 n k b12 (by omega) m
  omega
end IMark
namespace IMark
set_option maxHeartbeats 600000
-- Sparse certificate for the witness. Each fact follows from the recurrence.

private theorem z0 : Z 0 := 
  by unfold Z; rw [G]; simp
private theorem z1 : ¬ Z 1 := 
  adjacent 0 z0
private theorem z2 : Z 2 := 
  (zero 2 (by decide)).mpr ⟨z1, (clear 2).mpr ⟨fun _ => z1, fun h => False.elim ((by decide : ¬ 2%3 = 0) h), fun h => False.elim ((by decide : ¬ 2%5 = 0) h)⟩⟩
private theorem z3 : ¬ Z 3 := 
  adjacent 2 z2
private theorem z4 : ¬ Z 4 := 
  fun h => ((clear 4).mp ((zero 4 (by decide)).mp h).2).1 (by decide) z2
private theorem z5 : Z 5 := 
  (zero 5 (by decide)).mpr ⟨z4, (clear 5).mpr ⟨fun h => False.elim ((by decide : ¬ 5%2 = 0) h), fun h => False.elim ((by decide : ¬ 5%3 = 0) h), fun _ => z1⟩⟩
private theorem z6 : ¬ Z 6 := 
  fun h => ((clear 6).mp ((zero 6 (by decide)).mp h).2).2.1 (by decide) z2
private theorem z7 : Z 7 := 
  (zero 7 (by decide)).mpr ⟨z6, (clear 7).mpr ⟨fun h => False.elim ((by decide : ¬ 7%2 = 0) h), fun h => False.elim ((by decide : ¬ 7%3 = 0) h), fun h => False.elim ((by decide : ¬ 7%5 = 0) h)⟩⟩
private theorem z8 : ¬ Z 8 := 
  adjacent 7 z7
private theorem z9 : Z 9 := 
  (zero 9 (by decide)).mpr ⟨z8, (clear 9).mpr ⟨fun h => False.elim ((by decide : ¬ 9%2 = 0) h), fun _ => z3, fun h => False.elim ((by decide : ¬ 9%5 = 0) h)⟩⟩
private theorem z10 : ¬ Z 10 := 
  fun h => ((clear 10).mp ((zero 10 (by decide)).mp h).2).1 (by decide) z5
private theorem z11 : Z 11 := 
  (zero 11 (by decide)).mpr ⟨z10, (clear 11).mpr ⟨fun h => False.elim ((by decide : ¬ 11%2 = 0) h), fun h => False.elim ((by decide : ¬ 11%3 = 0) h), fun h => False.elim ((by decide : ¬ 11%5 = 0) h)⟩⟩
private theorem z12 : ¬ Z 12 := 
  adjacent 11 z11
private theorem z13 : Z 13 := 
  (zero 13 (by decide)).mpr ⟨z12, (clear 13).mpr ⟨fun h => False.elim ((by decide : ¬ 13%2 = 0) h), fun h => False.elim ((by decide : ¬ 13%3 = 0) h), fun h => False.elim ((by decide : ¬ 13%5 = 0) h)⟩⟩
private theorem z14 : ¬ Z 14 := 
  fun h => ((clear 14).mp ((zero 14 (by decide)).mp h).2).1 (by decide) z7
private theorem z15 : ¬ Z 15 := 
  fun h => ((clear 15).mp ((zero 15 (by decide)).mp h).2).2.1 (by decide) z5
private theorem z16 : Z 16 := 
  (zero 16 (by decide)).mpr ⟨z15, (clear 16).mpr ⟨fun _ => z8, fun h => False.elim ((by decide : ¬ 16%3 = 0) h), fun h => False.elim ((by decide : ¬ 16%5 = 0) h)⟩⟩
private theorem z17 : ¬ Z 17 := 
  adjacent 16 z16
private theorem z18 : ¬ Z 18 := 
  fun h => ((clear 18).mp ((zero 18 (by decide)).mp h).2).1 (by decide) z9
private theorem z19 : Z 19 := 
  (zero 19 (by decide)).mpr ⟨z18, (clear 19).mpr ⟨fun h => False.elim ((by decide : ¬ 19%2 = 0) h), fun h => False.elim ((by decide : ¬ 19%3 = 0) h), fun h => False.elim ((by decide : ¬ 19%5 = 0) h)⟩⟩
private theorem z20 : ¬ Z 20 := 
  adjacent 19 z19
private theorem z21 : ¬ Z 21 := 
  fun h => ((clear 21).mp ((zero 21 (by decide)).mp h).2).2.1 (by decide) z7
private theorem z22 : ¬ Z 22 := 
  fun h => ((clear 22).mp ((zero 22 (by decide)).mp h).2).1 (by decide) z11
private theorem z23 : Z 23 := 
  (zero 23 (by decide)).mpr ⟨z22, (clear 23).mpr ⟨fun h => False.elim ((by decide : ¬ 23%2 = 0) h), fun h => False.elim ((by decide : ¬ 23%3 = 0) h), fun h => False.elim ((by decide : ¬ 23%5 = 0) h)⟩⟩
private theorem z25 : ¬ Z 25 := 
  fun h => ((clear 25).mp ((zero 25 (by decide)).mp h).2).2.2 (by decide) z5
private theorem z27 : ¬ Z 27 := 
  fun h => ((clear 27).mp ((zero 27 (by decide)).mp h).2).2.1 (by decide) z9
private theorem z28 : Z 28 := 
  (zero 28 (by decide)).mpr ⟨z27, (clear 28).mpr ⟨fun _ => z14, fun h => False.elim ((by decide : ¬ 28%3 = 0) h), fun h => False.elim ((by decide : ¬ 28%5 = 0) h)⟩⟩
private theorem z29 : ¬ Z 29 := 
  adjacent 28 z28
private theorem z30 : Z 30 := 
  (zero 30 (by decide)).mpr ⟨z29, (clear 30).mpr ⟨fun _ => z15, fun _ => z10, fun _ => z6⟩⟩
private theorem z31 : ¬ Z 31 := 
  adjacent 30 z30
private theorem z32 : ¬ Z 32 := 
  fun h => ((clear 32).mp ((zero 32 (by decide)).mp h).2).1 (by decide) z16
private theorem z33 : ¬ Z 33 := 
  fun h => ((clear 33).mp ((zero 33 (by decide)).mp h).2).2.1 (by decide) z11
private theorem z35 : ¬ Z 35 := 
  fun h => ((clear 35).mp ((zero 35 (by decide)).mp h).2).2.2 (by decide) z7
private theorem z36 : Z 36 := 
  (zero 36 (by decide)).mpr ⟨z35, (clear 36).mpr ⟨fun _ => z18, fun _ => z12, fun h => False.elim ((by decide : ¬ 36%5 = 0) h)⟩⟩
private theorem z37 : ¬ Z 37 := 
  adjacent 36 z36
private theorem z39 : ¬ Z 39 := 
  fun h => ((clear 39).mp ((zero 39 (by decide)).mp h).2).2.1 (by decide) z13
private theorem z40 : Z 40 := 
  (zero 40 (by decide)).mpr ⟨z39, (clear 40).mpr ⟨fun _ => z20, fun h => False.elim ((by decide : ¬ 40%3 = 0) h), fun _ => z8⟩⟩
private theorem z41 : ¬ Z 41 := 
  adjacent 40 z40
private theorem z42 : Z 42 := 
  (zero 42 (by decide)).mpr ⟨z41, (clear 42).mpr ⟨fun _ => z21, fun _ => z14, fun h => False.elim ((by decide : ¬ 42%5 = 0) h)⟩⟩
private theorem z43 : ¬ Z 43 := 
  adjacent 42 z42
private theorem z45 : ¬ Z 45 := 
  fun h => ((clear 45).mp ((zero 45 (by decide)).mp h).2).2.2 (by decide) z9
private theorem z48 : ¬ Z 48 := 
  fun h => ((clear 48).mp ((zero 48 (by decide)).mp h).2).2.1 (by decide) z16
private theorem z56 : ¬ Z 56 := 
  fun h => ((clear 56).mp ((zero 56 (by decide)).mp h).2).1 (by decide) z28
private theorem z57 : ¬ Z 57 := 
  fun h => ((clear 57).mp ((zero 57 (by decide)).mp h).2).2.1 (by decide) z19
private theorem z58 : Z 58 := 
  (zero 58 (by decide)).mpr ⟨z57, (clear 58).mpr ⟨fun _ => z29, fun h => False.elim ((by decide : ¬ 58%3 = 0) h), fun h => False.elim ((by decide : ¬ 58%5 = 0) h)⟩⟩
private theorem z60 : ¬ Z 60 := 
  fun h => ((clear 60).mp ((zero 60 (by decide)).mp h).2).1 (by decide) z30
private theorem z61 : Z 61 := 
  (zero 61 (by decide)).mpr ⟨z60, (clear 61).mpr ⟨fun h => False.elim ((by decide : ¬ 61%2 = 0) h), fun h => False.elim ((by decide : ¬ 61%3 = 0) h), fun h => False.elim ((by decide : ¬ 61%5 = 0) h)⟩⟩
private theorem z62 : ¬ Z 62 := 
  adjacent 61 z61
private theorem z63 : Z 63 := 
  (zero 63 (by decide)).mpr ⟨z62, (clear 63).mpr ⟨fun h => False.elim ((by decide : ¬ 63%2 = 0) h), fun _ => z21, fun h => False.elim ((by decide : ¬ 63%5 = 0) h)⟩⟩
private theorem z65 : ¬ Z 65 := 
  fun h => ((clear 65).mp ((zero 65 (by decide)).mp h).2).2.2 (by decide) z13
private theorem z66 : Z 66 := 
  (zero 66 (by decide)).mpr ⟨z65, (clear 66).mpr ⟨fun _ => z33, fun _ => z22, fun h => False.elim ((by decide : ¬ 66%5 = 0) h)⟩⟩
private theorem z69 : ¬ Z 69 := 
  fun h => ((clear 69).mp ((zero 69 (by decide)).mp h).2).2.1 (by decide) z23
private theorem z70 : Z 70 := 
  (zero 70 (by decide)).mpr ⟨z69, (clear 70).mpr ⟨fun _ => z35, fun h => False.elim ((by decide : ¬ 70%3 = 0) h), fun _ => z14⟩⟩
private theorem z72 : ¬ Z 72 := 
  fun h => ((clear 72).mp ((zero 72 (by decide)).mp h).2).1 (by decide) z36
private theorem z73 : Z 73 := 
  (zero 73 (by decide)).mpr ⟨z72, (clear 73).mpr ⟨fun h => False.elim ((by decide : ¬ 73%2 = 0) h), fun h => False.elim ((by decide : ¬ 73%3 = 0) h), fun h => False.elim ((by decide : ¬ 73%5 = 0) h)⟩⟩
private theorem z74 : ¬ Z 74 := 
  adjacent 73 z73
private theorem z75 : Z 75 := 
  (zero 75 (by decide)).mpr ⟨z74, (clear 75).mpr ⟨fun h => False.elim ((by decide : ¬ 75%2 = 0) h), fun _ => z25, fun _ => z15⟩⟩
private theorem z76 : ¬ Z 76 := 
  adjacent 75 z75
private theorem z77 : Z 77 := 
  (zero 77 (by decide)).mpr ⟨z76, (clear 77).mpr ⟨fun h => False.elim ((by decide : ¬ 77%2 = 0) h), fun h => False.elim ((by decide : ¬ 77%3 = 0) h), fun h => False.elim ((by decide : ¬ 77%5 = 0) h)⟩⟩
private theorem z84 : ¬ Z 84 := 
  fun h => ((clear 84).mp ((zero 84 (by decide)).mp h).2).1 (by decide) z42
private theorem z85 : Z 85 := 
  (zero 85 (by decide)).mpr ⟨z84, (clear 85).mpr ⟨fun h => False.elim ((by decide : ¬ 85%2 = 0) h), fun h => False.elim ((by decide : ¬ 85%3 = 0) h), fun _ => z17⟩⟩
private theorem z86 : ¬ Z 86 := 
  adjacent 85 z85
private theorem z87 : Z 87 := 
  (zero 87 (by decide)).mpr ⟨z86, (clear 87).mpr ⟨fun h => False.elim ((by decide : ¬ 87%2 = 0) h), fun _ => z29, fun h => False.elim ((by decide : ¬ 87%5 = 0) h)⟩⟩
private theorem z90 : ¬ Z 90 := 
  fun h => ((clear 90).mp ((zero 90 (by decide)).mp h).2).2.1 (by decide) z30
private theorem z91 : Z 91 := 
  (zero 91 (by decide)).mpr ⟨z90, (clear 91).mpr ⟨fun h => False.elim ((by decide : ¬ 91%2 = 0) h), fun h => False.elim ((by decide : ¬ 91%3 = 0) h), fun h => False.elim ((by decide : ¬ 91%5 = 0) h)⟩⟩
private theorem z92 : ¬ Z 92 := 
  adjacent 91 z91
private theorem z93 : Z 93 := 
  (zero 93 (by decide)).mpr ⟨z92, (clear 93).mpr ⟨fun h => False.elim ((by decide : ¬ 93%2 = 0) h), fun _ => z31, fun h => False.elim ((by decide : ¬ 93%5 = 0) h)⟩⟩
private theorem z95 : ¬ Z 95 := 
  fun h => ((clear 95).mp ((zero 95 (by decide)).mp h).2).2.2 (by decide) z19
private theorem z96 : Z 96 := 
  (zero 96 (by decide)).mpr ⟨z95, (clear 96).mpr ⟨fun _ => z48, fun _ => z32, fun h => False.elim ((by decide : ¬ 96%5 = 0) h)⟩⟩
private theorem z97 : ¬ Z 97 := 
  adjacent 96 z96
private theorem z108 : ¬ Z 108 := 
  fun h => ((clear 108).mp ((zero 108 (by decide)).mp h).2).2.1 (by decide) z36
private theorem z109 : Z 109 := 
  (zero 109 (by decide)).mpr ⟨z108, (clear 109).mpr ⟨fun h => False.elim ((by decide : ¬ 109%2 = 0) h), fun h => False.elim ((by decide : ¬ 109%3 = 0) h), fun h => False.elim ((by decide : ¬ 109%5 = 0) h)⟩⟩
private theorem z110 : ¬ Z 110 := 
  adjacent 109 z109
private theorem z111 : Z 111 := 
  (zero 111 (by decide)).mpr ⟨z110, (clear 111).mpr ⟨fun h => False.elim ((by decide : ¬ 111%2 = 0) h), fun _ => z37, fun h => False.elim ((by decide : ¬ 111%5 = 0) h)⟩⟩
private theorem z116 : ¬ Z 116 := 
  fun h => ((clear 116).mp ((zero 116 (by decide)).mp h).2).1 (by decide) z58
private theorem z122 : ¬ Z 122 := 
  fun h => ((clear 122).mp ((zero 122 (by decide)).mp h).2).1 (by decide) z61
private theorem z123 : Z 123 := 
  (zero 123 (by decide)).mpr ⟨z122, (clear 123).mpr ⟨fun h => False.elim ((by decide : ¬ 123%2 = 0) h), fun _ => z41, fun h => False.elim ((by decide : ¬ 123%5 = 0) h)⟩⟩
private theorem z124 : ¬ Z 124 := 
  adjacent 123 z123
private theorem z126 : ¬ Z 126 := 
  fun h => ((clear 126).mp ((zero 126 (by decide)).mp h).2).1 (by decide) z63
private theorem z127 : Z 127 := 
  (zero 127 (by decide)).mpr ⟨z126, (clear 127).mpr ⟨fun h => False.elim ((by decide : ¬ 127%2 = 0) h), fun h => False.elim ((by decide : ¬ 127%3 = 0) h), fun h => False.elim ((by decide : ¬ 127%5 = 0) h)⟩⟩
private theorem z128 : ¬ Z 128 := 
  adjacent 127 z127
private theorem z129 : Z 129 := 
  (zero 129 (by decide)).mpr ⟨z128, (clear 129).mpr ⟨fun h => False.elim ((by decide : ¬ 129%2 = 0) h), fun _ => z43, fun h => False.elim ((by decide : ¬ 129%5 = 0) h)⟩⟩
private theorem z132 : ¬ Z 132 := 
  fun h => ((clear 132).mp ((zero 132 (by decide)).mp h).2).1 (by decide) z66
private theorem z133 : Z 133 := 
  (zero 133 (by decide)).mpr ⟨z132, (clear 133).mpr ⟨fun h => False.elim ((by decide : ¬ 133%2 = 0) h), fun h => False.elim ((by decide : ¬ 133%3 = 0) h), fun h => False.elim ((by decide : ¬ 133%5 = 0) h)⟩⟩
private theorem z134 : ¬ Z 134 := 
  adjacent 133 z133
private theorem z135 : Z 135 := 
  (zero 135 (by decide)).mpr ⟨z134, (clear 135).mpr ⟨fun h => False.elim ((by decide : ¬ 135%2 = 0) h), fun _ => z45, fun _ => z27⟩⟩
private theorem z136 : ¬ Z 136 := 
  adjacent 135 z135
private theorem z137 : Z 137 := 
  (zero 137 (by decide)).mpr ⟨z136, (clear 137).mpr ⟨fun h => False.elim ((by decide : ¬ 137%2 = 0) h), fun h => False.elim ((by decide : ¬ 137%3 = 0) h), fun h => False.elim ((by decide : ¬ 137%5 = 0) h)⟩⟩
private theorem z138 : ¬ Z 138 := 
  adjacent 137 z137
private theorem z139 : Z 139 := 
  (zero 139 (by decide)).mpr ⟨z138, (clear 139).mpr ⟨fun h => False.elim ((by decide : ¬ 139%2 = 0) h), fun h => False.elim ((by decide : ¬ 139%3 = 0) h), fun h => False.elim ((by decide : ¬ 139%5 = 0) h)⟩⟩
private theorem z140 : ¬ Z 140 := 
  fun h => ((clear 140).mp ((zero 140 (by decide)).mp h).2).1 (by decide) z70
private theorem z146 : ¬ Z 146 := 
  fun h => ((clear 146).mp ((zero 146 (by decide)).mp h).2).1 (by decide) z73
private theorem z154 : ¬ Z 154 := 
  fun h => ((clear 154).mp ((zero 154 (by decide)).mp h).2).1 (by decide) z77
private theorem z155 : Z 155 := 
  (zero 155 (by decide)).mpr ⟨z154, (clear 155).mpr ⟨fun h => False.elim ((by decide : ¬ 155%2 = 0) h), fun h => False.elim ((by decide : ¬ 155%3 = 0) h), fun _ => z31⟩⟩
private theorem z170 : ¬ Z 170 := 
  fun h => ((clear 170).mp ((zero 170 (by decide)).mp h).2).1 (by decide) z85
private theorem z171 : Z 171 := 
  (zero 171 (by decide)).mpr ⟨z170, (clear 171).mpr ⟨fun h => False.elim ((by decide : ¬ 171%2 = 0) h), fun _ => z57, fun h => False.elim ((by decide : ¬ 171%5 = 0) h)⟩⟩
private theorem z172 : ¬ Z 172 := 
  adjacent 171 z171
private theorem z173 : Z 173 := 
  (zero 173 (by decide)).mpr ⟨z172, (clear 173).mpr ⟨fun h => False.elim ((by decide : ¬ 173%2 = 0) h), fun h => False.elim ((by decide : ¬ 173%3 = 0) h), fun h => False.elim ((by decide : ¬ 173%5 = 0) h)⟩⟩
private theorem z174 : ¬ Z 174 := 
  fun h => ((clear 174).mp ((zero 174 (by decide)).mp h).2).1 (by decide) z87
private theorem z175 : Z 175 := 
  (zero 175 (by decide)).mpr ⟨z174, (clear 175).mpr ⟨fun h => False.elim ((by decide : ¬ 175%2 = 0) h), fun h => False.elim ((by decide : ¬ 175%3 = 0) h), fun _ => z35⟩⟩
private theorem z183 : ¬ Z 183 := 
  fun h => ((clear 183).mp ((zero 183 (by decide)).mp h).2).2.1 (by decide) z61
private theorem z184 : Z 184 := 
  (zero 184 (by decide)).mpr ⟨z183, (clear 184).mpr ⟨fun _ => z92, fun h => False.elim ((by decide : ¬ 184%3 = 0) h), fun h => False.elim ((by decide : ¬ 184%5 = 0) h)⟩⟩
private theorem z185 : ¬ Z 185 := 
  adjacent 184 z184
private theorem z186 : ¬ Z 186 := 
  fun h => ((clear 186).mp ((zero 186 (by decide)).mp h).2).1 (by decide) z93
private theorem z187 : Z 187 := 
  (zero 187 (by decide)).mpr ⟨z186, (clear 187).mpr ⟨fun h => False.elim ((by decide : ¬ 187%2 = 0) h), fun h => False.elim ((by decide : ¬ 187%3 = 0) h), fun h => False.elim ((by decide : ¬ 187%5 = 0) h)⟩⟩
private theorem z192 : ¬ Z 192 := 
  fun h => ((clear 192).mp ((zero 192 (by decide)).mp h).2).1 (by decide) z96
private theorem z193 : Z 193 := 
  (zero 193 (by decide)).mpr ⟨z192, (clear 193).mpr ⟨fun h => False.elim ((by decide : ¬ 193%2 = 0) h), fun h => False.elim ((by decide : ¬ 193%3 = 0) h), fun h => False.elim ((by decide : ¬ 193%5 = 0) h)⟩⟩
private theorem z194 : ¬ Z 194 := 
  adjacent 193 z193
private theorem z218 : ¬ Z 218 := 
  fun h => ((clear 218).mp ((zero 218 (by decide)).mp h).2).1 (by decide) z109
private theorem z219 : ¬ Z 219 := 
  fun h => ((clear 219).mp ((zero 219 (by decide)).mp h).2).2.1 (by decide) z73
private theorem z231 : ¬ Z 231 := 
  fun h => ((clear 231).mp ((zero 231 (by decide)).mp h).2).2.1 (by decide) z77
private theorem z232 : Z 232 := 
  (zero 232 (by decide)).mpr ⟨z231, (clear 232).mpr ⟨fun _ => z116, fun h => False.elim ((by decide : ¬ 232%3 = 0) h), fun h => False.elim ((by decide : ¬ 232%5 = 0) h)⟩⟩
private theorem z233 : ¬ Z 233 := 
  adjacent 232 z232
private theorem z258 : ¬ Z 258 := 
  fun h => ((clear 258).mp ((zero 258 (by decide)).mp h).2).1 (by decide) z129
private theorem z259 : Z 259 := 
  (zero 259 (by decide)).mpr ⟨z258, (clear 259).mpr ⟨fun h => False.elim ((by decide : ¬ 259%2 = 0) h), fun h => False.elim ((by decide : ¬ 259%3 = 0) h), fun h => False.elim ((by decide : ¬ 259%5 = 0) h)⟩⟩
private theorem z278 : ¬ Z 278 := 
  fun h => ((clear 278).mp ((zero 278 (by decide)).mp h).2).1 (by decide) z139
private theorem z279 : ¬ Z 279 := 
  fun h => ((clear 279).mp ((zero 279 (by decide)).mp h).2).2.1 (by decide) z93
private theorem z280 : Z 280 := 
  (zero 280 (by decide)).mpr ⟨z279, (clear 280).mpr ⟨fun _ => z140, fun h => False.elim ((by decide : ¬ 280%3 = 0) h), fun _ => z56⟩⟩
private theorem z290 : ¬ Z 290 := 
  fun h => ((clear 290).mp ((zero 290 (by decide)).mp h).2).2.2 (by decide) z58
private theorem z291 : Z 291 := 
  (zero 291 (by decide)).mpr ⟨z290, (clear 291).mpr ⟨fun h => False.elim ((by decide : ¬ 291%2 = 0) h), fun _ => z97, fun h => False.elim ((by decide : ¬ 291%5 = 0) h)⟩⟩
private theorem z310 : ¬ Z 310 := 
  fun h => ((clear 310).mp ((zero 310 (by decide)).mp h).2).1 (by decide) z155
private theorem z311 : Z 311 := 
  (zero 311 (by decide)).mpr ⟨z310, (clear 311).mpr ⟨fun h => False.elim ((by decide : ¬ 311%2 = 0) h), fun h => False.elim ((by decide : ¬ 311%3 = 0) h), fun h => False.elim ((by decide : ¬ 311%5 = 0) h)⟩⟩
private theorem z346 : ¬ Z 346 := 
  fun h => ((clear 346).mp ((zero 346 (by decide)).mp h).2).1 (by decide) z173
private theorem z347 : Z 347 := 
  (zero 347 (by decide)).mpr ⟨z346, (clear 347).mpr ⟨fun h => False.elim ((by decide : ¬ 347%2 = 0) h), fun h => False.elim ((by decide : ¬ 347%3 = 0) h), fun h => False.elim ((by decide : ¬ 347%5 = 0) h)⟩⟩
private theorem z348 : ¬ Z 348 := 
  adjacent 347 z347
private theorem z349 : Z 349 := 
  (zero 349 (by decide)).mpr ⟨z348, (clear 349).mpr ⟨fun h => False.elim ((by decide : ¬ 349%2 = 0) h), fun h => False.elim ((by decide : ¬ 349%3 = 0) h), fun h => False.elim ((by decide : ¬ 349%5 = 0) h)⟩⟩
private theorem z350 : ¬ Z 350 := 
  fun h => ((clear 350).mp ((zero 350 (by decide)).mp h).2).1 (by decide) z175
private theorem z369 : ¬ Z 369 := 
  fun h => ((clear 369).mp ((zero 369 (by decide)).mp h).2).2.1 (by decide) z123
private theorem z370 : Z 370 := 
  (zero 370 (by decide)).mpr ⟨z369, (clear 370).mpr ⟨fun _ => z185, fun h => False.elim ((by decide : ¬ 370%3 = 0) h), fun _ => z74⟩⟩
private theorem z371 : ¬ Z 371 := 
  adjacent 370 z370
private theorem z372 : Z 372 := 
  (zero 372 (by decide)).mpr ⟨z371, (clear 372).mpr ⟨fun _ => z186, fun _ => z124, fun h => False.elim ((by decide : ¬ 372%5 = 0) h)⟩⟩
private theorem z373 : ¬ Z 373 := 
  adjacent 372 z372
private theorem z374 : ¬ Z 374 := 
  fun h => ((clear 374).mp ((zero 374 (by decide)).mp h).2).1 (by decide) z187
private theorem z387 : ¬ Z 387 := 
  fun h => ((clear 387).mp ((zero 387 (by decide)).mp h).2).2.1 (by decide) z129
private theorem z388 : Z 388 := 
  (zero 388 (by decide)).mpr ⟨z387, (clear 388).mpr ⟨fun _ => z194, fun h => False.elim ((by decide : ¬ 388%3 = 0) h), fun h => False.elim ((by decide : ¬ 388%5 = 0) h)⟩⟩
private theorem z389 : ¬ Z 389 := 
  adjacent 388 z388
private theorem z435 : ¬ Z 435 := 
  fun h => ((clear 435).mp ((zero 435 (by decide)).mp h).2).2.2 (by decide) z87
private theorem z436 : Z 436 := 
  (zero 436 (by decide)).mpr ⟨z435, (clear 436).mpr ⟨fun _ => z218, fun h => False.elim ((by decide : ¬ 436%3 = 0) h), fun h => False.elim ((by decide : ¬ 436%5 = 0) h)⟩⟩
private theorem z437 : ¬ Z 437 := 
  adjacent 436 z436
private theorem z438 : Z 438 := 
  (zero 438 (by decide)).mpr ⟨z437, (clear 438).mpr ⟨fun _ => z219, fun _ => z146, fun h => False.elim ((by decide : ¬ 438%5 = 0) h)⟩⟩
private theorem z465 : ¬ Z 465 := 
  fun h => ((clear 465).mp ((zero 465 (by decide)).mp h).2).2.1 (by decide) z155
private theorem z466 : Z 466 := 
  (zero 466 (by decide)).mpr ⟨z465, (clear 466).mpr ⟨fun _ => z233, fun h => False.elim ((by decide : ¬ 466%3 = 0) h), fun h => False.elim ((by decide : ¬ 466%5 = 0) h)⟩⟩
private theorem z467 : ¬ Z 467 := 
  adjacent 466 z466
private theorem z519 : ¬ Z 519 := 
  fun h => ((clear 519).mp ((zero 519 (by decide)).mp h).2).2.1 (by decide) z173
private theorem z555 : ¬ Z 555 := 
  fun h => ((clear 555).mp ((zero 555 (by decide)).mp h).2).2.2 (by decide) z111
private theorem z556 : Z 556 := 
  (zero 556 (by decide)).mpr ⟨z555, (clear 556).mpr ⟨fun _ => z278, fun h => False.elim ((by decide : ¬ 556%3 = 0) h), fun h => False.elim ((by decide : ¬ 556%5 = 0) h)⟩⟩
private theorem z557 : ¬ Z 557 := 
  adjacent 556 z556
private theorem z558 : Z 558 := 
  (zero 558 (by decide)).mpr ⟨z557, (clear 558).mpr ⟨fun _ => z279, fun _ => z186, fun h => False.elim ((by decide : ¬ 558%5 = 0) h)⟩⟩
private theorem z561 : ¬ Z 561 := 
  fun h => ((clear 561).mp ((zero 561 (by decide)).mp h).2).2.1 (by decide) z187
private theorem z582 : ¬ Z 582 := 
  fun h => ((clear 582).mp ((zero 582 (by decide)).mp h).2).1 (by decide) z291
private theorem z583 : Z 583 := 
  (zero 583 (by decide)).mpr ⟨z582, (clear 583).mpr ⟨fun h => False.elim ((by decide : ¬ 583%2 = 0) h), fun h => False.elim ((by decide : ¬ 583%3 = 0) h), fun h => False.elim ((by decide : ¬ 583%5 = 0) h)⟩⟩
private theorem z584 : ¬ Z 584 := 
  adjacent 583 z583
private theorem z622 : ¬ Z 622 := 
  fun h => ((clear 622).mp ((zero 622 (by decide)).mp h).2).1 (by decide) z311
private theorem z623 : Z 623 := 
  (zero 623 (by decide)).mpr ⟨z622, (clear 623).mpr ⟨fun h => False.elim ((by decide : ¬ 623%2 = 0) h), fun h => False.elim ((by decide : ¬ 623%3 = 0) h), fun h => False.elim ((by decide : ¬ 623%5 = 0) h)⟩⟩
private theorem z698 : ¬ Z 698 := 
  fun h => ((clear 698).mp ((zero 698 (by decide)).mp h).2).1 (by decide) z349
private theorem z699 : Z 699 := 
  (zero 699 (by decide)).mpr ⟨z698, (clear 699).mpr ⟨fun h => False.elim ((by decide : ¬ 699%2 = 0) h), fun _ => z233, fun h => False.elim ((by decide : ¬ 699%5 = 0) h)⟩⟩
private theorem z700 : ¬ Z 700 := 
  adjacent 699 z699
private theorem z701 : Z 701 := 
  (zero 701 (by decide)).mpr ⟨z700, (clear 701).mpr ⟨fun h => False.elim ((by decide : ¬ 701%2 = 0) h), fun h => False.elim ((by decide : ¬ 701%3 = 0) h), fun h => False.elim ((by decide : ¬ 701%5 = 0) h)⟩⟩
private theorem z777 : ¬ Z 777 := 
  fun h => ((clear 777).mp ((zero 777 (by decide)).mp h).2).2.1 (by decide) z259
private theorem z778 : Z 778 := 
  (zero 778 (by decide)).mpr ⟨z777, (clear 778).mpr ⟨fun _ => z389, fun h => False.elim ((by decide : ¬ 778%3 = 0) h), fun h => False.elim ((by decide : ¬ 778%5 = 0) h)⟩⟩
private theorem z779 : ¬ Z 779 := 
  adjacent 778 z778
private theorem z875 : ¬ Z 875 := 
  fun h => ((clear 875).mp ((zero 875 (by decide)).mp h).2).2.2 (by decide) z175
private theorem z876 : ¬ Z 876 := 
  fun h => ((clear 876).mp ((zero 876 (by decide)).mp h).2).1 (by decide) z438
private theorem z877 : Z 877 := 
  (zero 877 (by decide)).mpr ⟨z876, (clear 877).mpr ⟨fun h => False.elim ((by decide : ¬ 877%2 = 0) h), fun h => False.elim ((by decide : ¬ 877%3 = 0) h), fun h => False.elim ((by decide : ¬ 877%5 = 0) h)⟩⟩
private theorem z935 : ¬ Z 935 := 
  fun h => ((clear 935).mp ((zero 935 (by decide)).mp h).2).2.2 (by decide) z187
private theorem z1116 : ¬ Z 1116 := 
  fun h => ((clear 1116).mp ((zero 1116 (by decide)).mp h).2).1 (by decide) z558
private theorem z1117 : Z 1117 := 
  (zero 1117 (by decide)).mpr ⟨z1116, (clear 1117).mpr ⟨fun h => False.elim ((by decide : ¬ 1117%2 = 0) h), fun h => False.elim ((by decide : ¬ 1117%3 = 0) h), fun h => False.elim ((by decide : ¬ 1117%5 = 0) h)⟩⟩
private theorem z1118 : ¬ Z 1118 := 
  adjacent 1117 z1117
private theorem z1119 : Z 1119 := 
  (zero 1119 (by decide)).mpr ⟨z1118, (clear 1119).mpr ⟨fun h => False.elim ((by decide : ¬ 1119%2 = 0) h), fun _ => z373, fun h => False.elim ((by decide : ¬ 1119%5 = 0) h)⟩⟩
private theorem z1120 : ¬ Z 1120 := 
  adjacent 1119 z1119
private theorem z1121 : Z 1121 := 
  (zero 1121 (by decide)).mpr ⟨z1120, (clear 1121).mpr ⟨fun h => False.elim ((by decide : ¬ 1121%2 = 0) h), fun h => False.elim ((by decide : ¬ 1121%3 = 0) h), fun h => False.elim ((by decide : ¬ 1121%5 = 0) h)⟩⟩
private theorem z1122 : ¬ Z 1122 := 
  adjacent 1121 z1121
private theorem z1123 : Z 1123 := 
  (zero 1123 (by decide)).mpr ⟨z1122, (clear 1123).mpr ⟨fun h => False.elim ((by decide : ¬ 1123%2 = 0) h), fun h => False.elim ((by decide : ¬ 1123%3 = 0) h), fun h => False.elim ((by decide : ¬ 1123%5 = 0) h)⟩⟩
private theorem z1166 : ¬ Z 1166 := 
  fun h => ((clear 1166).mp ((zero 1166 (by decide)).mp h).2).1 (by decide) z583
private theorem z1167 : Z 1167 := 
  (zero 1167 (by decide)).mpr ⟨z1166, (clear 1167).mpr ⟨fun h => False.elim ((by decide : ¬ 1167%2 = 0) h), fun _ => z389, fun h => False.elim ((by decide : ¬ 1167%5 = 0) h)⟩⟩
private theorem z1168 : ¬ Z 1168 := 
  adjacent 1167 z1167
private theorem z1169 : Z 1169 := 
  (zero 1169 (by decide)).mpr ⟨z1168, (clear 1169).mpr ⟨fun h => False.elim ((by decide : ¬ 1169%2 = 0) h), fun h => False.elim ((by decide : ¬ 1169%3 = 0) h), fun h => False.elim ((by decide : ¬ 1169%5 = 0) h)⟩⟩
private theorem z1400 : ¬ Z 1400 := 
  fun h => ((clear 1400).mp ((zero 1400 (by decide)).mp h).2).2.2 (by decide) z280
private theorem z1401 : Z 1401 := 
  (zero 1401 (by decide)).mpr ⟨z1400, (clear 1401).mpr ⟨fun h => False.elim ((by decide : ¬ 1401%2 = 0) h), fun _ => z467, fun h => False.elim ((by decide : ¬ 1401%5 = 0) h)⟩⟩
private theorem z1402 : ¬ Z 1402 := 
  fun h => ((clear 1402).mp ((zero 1402 (by decide)).mp h).2).1 (by decide) z701
private theorem z1403 : Z 1403 := 
  (zero 1403 (by decide)).mpr ⟨z1402, (clear 1403).mpr ⟨fun h => False.elim ((by decide : ¬ 1403%2 = 0) h), fun h => False.elim ((by decide : ¬ 1403%3 = 0) h), fun h => False.elim ((by decide : ¬ 1403%5 = 0) h)⟩⟩
private theorem z1556 : ¬ Z 1556 := 
  fun h => ((clear 1556).mp ((zero 1556 (by decide)).mp h).2).1 (by decide) z778
private theorem z1557 : Z 1557 := 
  (zero 1557 (by decide)).mpr ⟨z1556, (clear 1557).mpr ⟨fun h => False.elim ((by decide : ¬ 1557%2 = 0) h), fun _ => z519, fun h => False.elim ((by decide : ¬ 1557%5 = 0) h)⟩⟩
private theorem z1558 : ¬ Z 1558 := 
  adjacent 1557 z1557
private theorem z1559 : Z 1559 := 
  (zero 1559 (by decide)).mpr ⟨z1558, (clear 1559).mpr ⟨fun h => False.elim ((by decide : ¬ 1559%2 = 0) h), fun h => False.elim ((by decide : ¬ 1559%3 = 0) h), fun h => False.elim ((by decide : ¬ 1559%5 = 0) h)⟩⟩
private theorem z1749 : ¬ Z 1749 := 
  fun h => ((clear 1749).mp ((zero 1749 (by decide)).mp h).2).2.1 (by decide) z583
private theorem z1750 : Z 1750 := 
  (zero 1750 (by decide)).mpr ⟨z1749, (clear 1750).mpr ⟨fun _ => z875, fun h => False.elim ((by decide : ¬ 1750%3 = 0) h), fun _ => z350⟩⟩
private theorem z1751 : ¬ Z 1751 := 
  adjacent 1750 z1750
private theorem z1752 : Z 1752 := 
  (zero 1752 (by decide)).mpr ⟨z1751, (clear 1752).mpr ⟨fun _ => z876, fun _ => z584, fun h => False.elim ((by decide : ¬ 1752%5 = 0) h)⟩⟩
private theorem z1753 : ¬ Z 1753 := 
  adjacent 1752 z1752
private theorem z1754 : ¬ Z 1754 := 
  fun h => ((clear 1754).mp ((zero 1754 (by decide)).mp h).2).1 (by decide) z877
private theorem z1869 : ¬ Z 1869 := 
  fun h => ((clear 1869).mp ((zero 1869 (by decide)).mp h).2).2.1 (by decide) z623
private theorem z1870 : Z 1870 := 
  (zero 1870 (by decide)).mpr ⟨z1869, (clear 1870).mpr ⟨fun _ => z935, fun h => False.elim ((by decide : ¬ 1870%3 = 0) h), fun _ => z374⟩⟩
private theorem z1871 : ¬ Z 1871 := 
  adjacent 1870 z1870
private theorem z2334 : ¬ Z 2334 := 
  fun h => ((clear 2334).mp ((zero 2334 (by decide)).mp h).2).1 (by decide) z1167
private theorem z2335 : Z 2335 := 
  (zero 2335 (by decide)).mpr ⟨z2334, (clear 2335).mpr ⟨fun h => False.elim ((by decide : ¬ 2335%2 = 0) h), fun h => False.elim ((by decide : ¬ 2335%3 = 0) h), fun _ => z467⟩⟩
private theorem z2336 : ¬ Z 2336 := 
  adjacent 2335 z2335
private theorem z2337 : Z 2337 := 
  (zero 2337 (by decide)).mpr ⟨z2336, (clear 2337).mpr ⟨fun h => False.elim ((by decide : ¬ 2337%2 = 0) h), fun _ => z779, fun h => False.elim ((by decide : ¬ 2337%5 = 0) h)⟩⟩
private theorem z2338 : ¬ Z 2338 := 
  fun h => ((clear 2338).mp ((zero 2338 (by decide)).mp h).2).1 (by decide) z1169
private theorem z2339 : Z 2339 := 
  (zero 2339 (by decide)).mpr ⟨z2338, (clear 2339).mpr ⟨fun h => False.elim ((by decide : ¬ 2339%2 = 0) h), fun h => False.elim ((by decide : ¬ 2339%3 = 0) h), fun h => False.elim ((by decide : ¬ 2339%5 = 0) h)⟩⟩
private theorem z2802 : ¬ Z 2802 := 
  fun h => ((clear 2802).mp ((zero 2802 (by decide)).mp h).2).1 (by decide) z1401
private theorem z2803 : Z 2803 := 
  (zero 2803 (by decide)).mpr ⟨z2802, (clear 2803).mpr ⟨fun h => False.elim ((by decide : ¬ 2803%2 = 0) h), fun h => False.elim ((by decide : ¬ 2803%3 = 0) h), fun h => False.elim ((by decide : ¬ 2803%5 = 0) h)⟩⟩
private theorem z2804 : ¬ Z 2804 := 
  adjacent 2803 z2803
private theorem z2805 : Z 2805 := 
  (zero 2805 (by decide)).mpr ⟨z2804, (clear 2805).mpr ⟨fun h => False.elim ((by decide : ¬ 2805%2 = 0) h), fun _ => z935, fun _ => z561⟩⟩
private theorem z2806 : ¬ Z 2806 := 
  fun h => ((clear 2806).mp ((zero 2806 (by decide)).mp h).2).1 (by decide) z1403
private theorem z2807 : Z 2807 := 
  (zero 2807 (by decide)).mpr ⟨z2806, (clear 2807).mpr ⟨fun h => False.elim ((by decide : ¬ 2807%2 = 0) h), fun h => False.elim ((by decide : ¬ 2807%3 = 0) h), fun h => False.elim ((by decide : ¬ 2807%5 = 0) h)⟩⟩
private theorem z3115 : ¬ Z 3115 := 
  fun h => ((clear 3115).mp ((zero 3115 (by decide)).mp h).2).2.2 (by decide) z623
private theorem z3116 : Z 3116 := 
  (zero 3116 (by decide)).mpr ⟨z3115, (clear 3116).mpr ⟨fun _ => z1558, fun h => False.elim ((by decide : ¬ 3116%3 = 0) h), fun h => False.elim ((by decide : ¬ 3116%5 = 0) h)⟩⟩
private theorem z3117 : ¬ Z 3117 := 
  adjacent 3116 z3116
private theorem z3118 : ¬ Z 3118 := 
  fun h => ((clear 3118).mp ((zero 3118 (by decide)).mp h).2).1 (by decide) z1559
private theorem z3119 : Z 3119 := 
  (zero 3119 (by decide)).mpr ⟨z3118, (clear 3119).mpr ⟨fun h => False.elim ((by decide : ¬ 3119%2 = 0) h), fun h => False.elim ((by decide : ¬ 3119%3 = 0) h), fun h => False.elim ((by decide : ¬ 3119%5 = 0) h)⟩⟩
private theorem z3505 : ¬ Z 3505 := 
  fun h => ((clear 3505).mp ((zero 3505 (by decide)).mp h).2).2.2 (by decide) z701
private theorem z3506 : Z 3506 := 
  (zero 3506 (by decide)).mpr ⟨z3505, (clear 3506).mpr ⟨fun _ => z1753, fun h => False.elim ((by decide : ¬ 3506%3 = 0) h), fun h => False.elim ((by decide : ¬ 3506%5 = 0) h)⟩⟩
private theorem z3507 : ¬ Z 3507 := 
  fun h => ((clear 3507).mp ((zero 3507 (by decide)).mp h).2).2.1 (by decide) z1169
private theorem z3508 : Z 3508 := 
  (zero 3508 (by decide)).mpr ⟨z3507, (clear 3508).mpr ⟨fun _ => z1754, fun h => False.elim ((by decide : ¬ 3508%3 = 0) h), fun h => False.elim ((by decide : ¬ 3508%5 = 0) h)⟩⟩
private theorem z3509 : ¬ Z 3509 := 
  adjacent 3508 z3508
private theorem z4674 : ¬ Z 4674 := 
  fun h => ((clear 4674).mp ((zero 4674 (by decide)).mp h).2).1 (by decide) z2337
private theorem z4675 : Z 4675 := 
  (zero 4675 (by decide)).mpr ⟨z4674, (clear 4675).mpr ⟨fun h => False.elim ((by decide : ¬ 4675%2 = 0) h), fun h => False.elim ((by decide : ¬ 4675%3 = 0) h), fun _ => z935⟩⟩
private theorem z4677 : ¬ Z 4677 := 
  fun h => ((clear 4677).mp ((zero 4677 (by decide)).mp h).2).2.1 (by decide) z1559
private theorem z4678 : ¬ Z 4678 := 
  fun h => ((clear 4678).mp ((zero 4678 (by decide)).mp h).2).1 (by decide) z2339
private theorem z4679 : Z 4679 := 
  (zero 4679 (by decide)).mpr ⟨z4678, (clear 4679).mpr ⟨fun h => False.elim ((by decide : ¬ 4679%2 = 0) h), fun h => False.elim ((by decide : ¬ 4679%3 = 0) h), fun h => False.elim ((by decide : ¬ 4679%5 = 0) h)⟩⟩
private theorem z5610 : ¬ Z 5610 := 
  fun h => ((clear 5610).mp ((zero 5610 (by decide)).mp h).2).1 (by decide) z2805
private theorem z5611 : Z 5611 := 
  (zero 5611 (by decide)).mpr ⟨z5610, (clear 5611).mpr ⟨fun h => False.elim ((by decide : ¬ 5611%2 = 0) h), fun h => False.elim ((by decide : ¬ 5611%3 = 0) h), fun h => False.elim ((by decide : ¬ 5611%5 = 0) h)⟩⟩
private theorem z5612 : ¬ Z 5612 := 
  adjacent 5611 z5611
private theorem z5613 : Z 5613 := 
  (zero 5613 (by decide)).mpr ⟨z5612, (clear 5613).mpr ⟨fun h => False.elim ((by decide : ¬ 5613%2 = 0) h), fun _ => z1871, fun h => False.elim ((by decide : ¬ 5613%5 = 0) h)⟩⟩
private theorem z5614 : ¬ Z 5614 := 
  fun h => ((clear 5614).mp ((zero 5614 (by decide)).mp h).2).1 (by decide) z2807
private theorem z5615 : ¬ Z 5615 := 
  fun h => ((clear 5615).mp ((zero 5615 (by decide)).mp h).2).2.2 (by decide) z1123
private theorem z7012 : ¬ Z 7012 := 
  fun h => ((clear 7012).mp ((zero 7012 (by decide)).mp h).2).1 (by decide) z3506
private theorem z7013 : Z 7013 := 
  (zero 7013 (by decide)).mpr ⟨z7012, (clear 7013).mpr ⟨fun h => False.elim ((by decide : ¬ 7013%2 = 0) h), fun h => False.elim ((by decide : ¬ 7013%3 = 0) h), fun h => False.elim ((by decide : ¬ 7013%5 = 0) h)⟩⟩
private theorem z7017 : ¬ Z 7017 := 
  fun h => ((clear 7017).mp ((zero 7017 (by decide)).mp h).2).2.1 (by decide) z2339
private theorem z7018 : Z 7018 := 
  (zero 7018 (by decide)).mpr ⟨z7017, (clear 7018).mpr ⟨fun _ => z3509, fun h => False.elim ((by decide : ¬ 7018%3 = 0) h), fun h => False.elim ((by decide : ¬ 7018%5 = 0) h)⟩⟩
private theorem z7019 : ¬ Z 7019 := 
  adjacent 7018 z7018
private theorem z9350 : ¬ Z 9350 := 
  fun h => ((clear 9350).mp ((zero 9350 (by decide)).mp h).2).1 (by decide) z4675
private theorem z9351 : Z 9351 := 
  (zero 9351 (by decide)).mpr ⟨z9350, (clear 9351).mpr ⟨fun h => False.elim ((by decide : ¬ 9351%2 = 0) h), fun _ => z3117, fun h => False.elim ((by decide : ¬ 9351%5 = 0) h)⟩⟩
private theorem z9352 : ¬ Z 9352 := 
  adjacent 9351 z9351
private theorem z9353 : Z 9353 := 
  (zero 9353 (by decide)).mpr ⟨z9352, (clear 9353).mpr ⟨fun h => False.elim ((by decide : ¬ 9353%2 = 0) h), fun h => False.elim ((by decide : ¬ 9353%3 = 0) h), fun h => False.elim ((by decide : ¬ 9353%5 = 0) h)⟩⟩
private theorem z9354 : ¬ Z 9354 := 
  adjacent 9353 z9353
private theorem z9355 : Z 9355 := 
  (zero 9355 (by decide)).mpr ⟨z9354, (clear 9355).mpr ⟨fun h => False.elim ((by decide : ¬ 9355%2 = 0) h), fun h => False.elim ((by decide : ¬ 9355%3 = 0) h), fun _ => z1871⟩⟩
private theorem z9356 : ¬ Z 9356 := 
  adjacent 9355 z9355
private theorem z9357 : ¬ Z 9357 := 
  fun h => ((clear 9357).mp ((zero 9357 (by decide)).mp h).2).2.1 (by decide) z3119
private theorem z9358 : ¬ Z 9358 := 
  fun h => ((clear 9358).mp ((zero 9358 (by decide)).mp h).2).1 (by decide) z4679
private theorem z9359 : Z 9359 := 
  (zero 9359 (by decide)).mpr ⟨z9358, (clear 9359).mpr ⟨fun h => False.elim ((by decide : ¬ 9359%2 = 0) h), fun h => False.elim ((by decide : ¬ 9359%3 = 0) h), fun h => False.elim ((by decide : ¬ 9359%5 = 0) h)⟩⟩
private theorem z14026 : ¬ Z 14026 := 
  fun h => ((clear 14026).mp ((zero 14026 (by decide)).mp h).2).1 (by decide) z7013
private theorem z14027 : Z 14027 := 
  (zero 14027 (by decide)).mpr ⟨z14026, (clear 14027).mpr ⟨fun h => False.elim ((by decide : ¬ 14027%2 = 0) h), fun h => False.elim ((by decide : ¬ 14027%3 = 0) h), fun h => False.elim ((by decide : ¬ 14027%5 = 0) h)⟩⟩
private theorem z14028 : ¬ Z 14028 := 
  adjacent 14027 z14027
private theorem z14029 : Z 14029 := 
  (zero 14029 (by decide)).mpr ⟨z14028, (clear 14029).mpr ⟨fun h => False.elim ((by decide : ¬ 14029%2 = 0) h), fun h => False.elim ((by decide : ¬ 14029%3 = 0) h), fun h => False.elim ((by decide : ¬ 14029%5 = 0) h)⟩⟩
private theorem z14030 : ¬ Z 14030 := 
  adjacent 14029 z14029
private theorem z14031 : Z 14031 := 
  (zero 14031 (by decide)).mpr ⟨z14030, (clear 14031).mpr ⟨fun h => False.elim ((by decide : ¬ 14031%2 = 0) h), fun _ => z4677, fun h => False.elim ((by decide : ¬ 14031%5 = 0) h)⟩⟩
private theorem z14032 : ¬ Z 14032 := 
  adjacent 14031 z14031
private theorem z14033 : Z 14033 := 
  (zero 14033 (by decide)).mpr ⟨z14032, (clear 14033).mpr ⟨fun h => False.elim ((by decide : ¬ 14033%2 = 0) h), fun h => False.elim ((by decide : ¬ 14033%3 = 0) h), fun h => False.elim ((by decide : ¬ 14033%5 = 0) h)⟩⟩
private theorem z14034 : ¬ Z 14034 := 
  adjacent 14033 z14033
private theorem z14035 : ¬ Z 14035 := 
  fun h => ((clear 14035).mp ((zero 14035 (by decide)).mp h).2).2.2 (by decide) z2807
private theorem z14036 : ¬ Z 14036 := 
  fun h => ((clear 14036).mp ((zero 14036 (by decide)).mp h).2).1 (by decide) z7018
private theorem z14037 : ¬ Z 14037 := 
  fun h => ((clear 14037).mp ((zero 14037 (by decide)).mp h).2).2.1 (by decide) z4679
private theorem z14038 : Z 14038 := 
  (zero 14038 (by decide)).mpr ⟨z14037, (clear 14038).mpr ⟨fun _ => z7019, fun h => False.elim ((by decide : ¬ 14038%3 = 0) h), fun h => False.elim ((by decide : ¬ 14038%5 = 0) h)⟩⟩

theorem g5614 : G 5614 = 1 := by
  rw [grundy 5614 (by decide)]
  change mex [G 5613, G 2807] = 1
  rw [show G 5613 = 0 from z5613,show G 2807 = 0 from z2807]
  apply mex_eq
  · simp
  · intro b h; simp; omega

theorem g5615 : G 5615 = 2 := by
  rw [grundy 5615 (by decide)]
  change mex [G 5614, G 1123] = 2
  rw [g5614,show G 1123 = 0 from z1123]
  apply mex_eq
  · simp
  · intro b h; simp; omega

theorem eight (x : Nat) : guess 28066 x 8 = 0 ↔ x = 0 := by
  have e1 : guess 28066 x 1 = 0 ↔ guess 28066 x 0 ≠ 0 := by
    change step 28067 (guess 28066 x 0) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 28067).mpr ⟨fun h => False.elim ((by decide : ¬ 28067%2 = 0) h), fun h => False.elim ((by decide : ¬ 28067%3 = 0) h), fun h => False.elim ((by decide : ¬ 28067%5 = 0) h)⟩)]
  have e2 : guess 28066 x 2 = 0 ↔ guess 28066 x 1 ≠ 0 := by
    change step 28068 (guess 28066 x 1) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 28068).mpr ⟨fun _ => z14034, fun _ => z9356, fun h => False.elim ((by decide : ¬ 28068%5 = 0) h)⟩)]
  have e3 : guess 28066 x 3 = 0 ↔ guess 28066 x 2 ≠ 0 := by
    change step 28069 (guess 28066 x 2) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 28069).mpr ⟨fun h => False.elim ((by decide : ¬ 28069%2 = 0) h), fun h => False.elim ((by decide : ¬ 28069%3 = 0) h), fun h => False.elim ((by decide : ¬ 28069%5 = 0) h)⟩)]
  have e4 : guess 28066 x 4 = 0 ↔ guess 28066 x 3 ≠ 0 := by
    change step 28070 (guess 28066 x 3) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 28070).mpr ⟨fun _ => z14035, fun h => False.elim ((by decide : ¬ 28070%3 = 0) h), fun _ => z5614⟩)]
  have e5 : guess 28066 x 5 = 0 ↔ guess 28066 x 4 ≠ 0 := by
    change step 28071 (guess 28066 x 4) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 28071).mpr ⟨fun h => False.elim ((by decide : ¬ 28071%2 = 0) h), fun _ => z9357, fun h => False.elim ((by decide : ¬ 28071%5 = 0) h)⟩)]
  have e6 : guess 28066 x 6 = 0 ↔ guess 28066 x 5 ≠ 0 := by
    change step 28072 (guess 28066 x 5) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 28072).mpr ⟨fun _ => z14036, fun h => False.elim ((by decide : ¬ 28072%3 = 0) h), fun h => False.elim ((by decide : ¬ 28072%5 = 0) h)⟩)]
  have e7 : guess 28066 x 7 = 0 ↔ guess 28066 x 6 ≠ 0 := by
    change step 28073 (guess 28066 x 6) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 28073).mpr ⟨fun h => False.elim ((by decide : ¬ 28073%2 = 0) h), fun h => False.elim ((by decide : ¬ 28073%3 = 0) h), fun h => False.elim ((by decide : ¬ 28073%5 = 0) h)⟩)]
  have e8 : guess 28066 x 8 = 0 ↔ guess 28066 x 7 ≠ 0 := by
    change step 28074 (guess 28066 x 7) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 28074).mpr ⟨fun _ => z14037, fun _ => z9358, fun h => False.elim ((by decide : ¬ 28074%5 = 0) h)⟩)]
  have e0 : guess 28066 x 0 = x := rfl
  grind only

theorem witness : guess 28066 0 11 ≠ guess 28066 1 11 := by
  have a : guess 28066 0 9 = 1 := by
    change mex [guess 28066 0 8,G 5615] = 1
    rw [(eight 0).mpr rfl,g5615]
    apply mex_eq
    · simp
    · intro b h; simp; omega
  have b : guess 28066 1 9 = 0 := by
    change mex [guess 28066 1 8,G 5615] = 0
    rw [mex_zero,g5615]
    have h : guess 28066 1 8 ≠ 0 := fun e => Nat.noConfusion ((eight 1).mp e)
    simp [Ne.symm h]
  have u : mex [1,0] = 2 := by
    apply mex_eq
    · simp
    · intro t h; simp; omega
  have v : mex [0,0] = 1 := by
    apply mex_eq
    · simp
    · intro t h; simp; omega
  have w : mex [2,0] = 1 := by
    apply mex_eq
    · simp
    · intro t h; simp; omega
  change mex [mex [guess 28066 0 9,G 14038],G 9359] ≠
         mex [mex [guess 28066 1 9,G 14038],G 9359]
  rw [a,b,show G 14038 = 0 from z14038,show G 9359 = 0 from z9359,u,v,w,u]
  decide

-- Count legal moves as in measure_convergence.cpp, including the terminal case.
def degree (n : Nat) : Nat :=
  if n = 0 then 0 else 1 + (if n%2=0 then 1 else 0) +
    (if n%3=0 then 1 else 0) + (if n%5=0 then 1 else 0)

def Uniform (c : Nat) : Prop :=
  1 ≤ c ∧ ∀ n x y, x ≤ degree n → y ≤ degree n → guess n x c = guess n y c

theorem exact12 (c : Nat) : Uniform c ↔ 12 ≤ c := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    exact witness (persist (h.2 28066 0 1 (by decide) (by decide)) 11 (by omega))
  · intro h
    exact ⟨by omega, fun n x y _ _ => persist (sync n x y) c h⟩

theorem actual (n t : Nat) : guess n (G n) t = G (n+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [guess,ih,grundy (n+t.succ) (by omega)]
    rfl

theorem convergence (n x t : Nat) (h : 12 ≤ t) : guess n x t = G (n+t) :=
  (persist (sync n x (G n)) t h).trans (actual n t)

#check exact12
#check convergence
#print axioms exact12
#print axioms convergence
#print axioms witness
#print axioms sync
end IMark
