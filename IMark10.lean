import Std
namespace IMark10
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
  (if m%3 = 0 then [g (m/3)] else [])

def G (m : Nat) : Nat :=
  if m = 0 then 0 else
    mex (G (m-1) :: ((if m%2 = 0 then [G (m/2)] else []) ++
      (if m%3 = 0 then [G (m/3)] else [])))
termination_by m
decreasing_by all_goals omega

def step (m x : Nat) := mex (x :: divs G m)
theorem grundy (m : Nat) (h : 0 < m) : G m = step m (G (m-1)) := by
  rw [G,ite_eq_right (by omega : m ≠ 0)]
  rfl

def Z (m : Nat) := G m = 0
def C (m : Nat) := 0 ∉ divs G m
theorem clear (m : Nat) : C m ↔
    (m%2 = 0 → ¬ Z (m/2)) ∧ (m%3 = 0 → ¬ Z (m/3)) := by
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

def Mono (n : Nat) := ∀ i j, n < i → i ≤ j → j ≤ n+10 → C j → C i

theorem unsynced {n x y : Nat} (h : guess n x 10 ≠ guess n y 10) : Mono n := by
  have back : ∀ m, n < m → m+1 ≤ n+10 → C (m+1) → C m := by
    intro m lo hi c
    apply Classical.byContradiction
    intro no
    have eq : ∀ a, guess n a (m-n+1) = 0 := by
      intro a
      obtain ⟨t,et⟩ : ∃ t, m-n = t+1 := ⟨m-n-1,by omega⟩
      rw [et,guess,guess,show n+(t+1)+1=m+1 by omega,show n+t+1=m by omega,step_zero]
      exact ⟨fun z => no ((step_zero _ _).mp z).2,c⟩
    exact h (persist ((eq x).trans (eq y).symm) 10 (by omega))
  intro i j lo mid hi cj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j+1
    · exact e.symm ▸ cj
    · exact ih (by omega) (by omega) (back j (by omega) hi cj)
end IMark10
namespace IMark10

-- A triple contains a position with no zero division follower.
theorem triple (a : Nat) : C a ∨ C (a+1) ∨ C (a+2) := by
  have free : ∀ b : Nat, b%2 ≠ 0 → b%3 ≠ 0 → C b := by
    intro b h k
    rw [clear]
    exact ⟨fun e => False.elim (h e), fun e => False.elim (k e)⟩
  by_cases h : a%2 = 0
  · by_cases t : (a+1)%3 = 0
    · have ad := adjacent (a/2)
      rw [show a/2+1=(a+2)/2 by omega] at ad
      by_cases z : Z (a/2)
      · exact .inr (.inr ((clear _).mpr ⟨fun _ => ad z, fun e => by omega⟩))
      · exact .inl ((clear _).mpr ⟨fun _ => z, fun e => by omega⟩)
    · exact .inr (.inl (free _ (by omega) t))
  · by_cases t : a%3 = 0
    · exact .inr (.inr (free _ (by omega) (by omega)))
    · exact .inl (free _ h t)

-- A self-contained proof of Friman–Nivasch, Theorem 5.
theorem four (b : Nat) : ∃ j, b < j ∧ j ≤ b+4 ∧ Z j := by
  obtain ⟨i,lo,hi,c⟩ : ∃ i, b+2 ≤ i ∧ i ≤ b+4 ∧ C i := by
    rcases triple (b+2) with h | h | h
    · exact ⟨_,by omega,by omega,h⟩
    · exact ⟨_,by omega,by omega,h⟩
    · exact ⟨_,by omega,by omega,h⟩
  by_cases p : Z (i-1)
  · exact ⟨i-1,by omega,by omega,p⟩
  · exact ⟨i,by omega,hi,(zero i (by omega)).mpr ⟨p,c⟩⟩

theorem sync (n x y : Nat) : guess n x 10 = guess n y 10 := by
  apply Classical.byContradiction
  intro h
  have m := unsynced h
  obtain ⟨j,lo,hi,z⟩ := four (n/2)
  have early : ¬ C (2*j) := by
    intro c
    have e := ((clear _).mp c).1 (by omega)
    rw [show 2*j/2=j by omega] at e
    exact e z
  rcases triple (n+8) with c | c | c
  · exact early (m _ (n+8) (by omega) (by omega) (by omega) c)
  · exact early (m _ (n+8+1) (by omega) (by omega) (by omega) c)
  · exact early (m _ (n+8+2) (by omega) (by omega) (by omega) c)
end IMark10
namespace IMark10
set_option maxHeartbeats 600000
-- Sparse certificate for the witness. Each fact follows from the recurrence.

private theorem z0 : Z 0 := 
  by unfold Z; rw [G]; simp
private theorem z1 : ¬ Z 1 := 
  adjacent 0 z0
private theorem z2 : Z 2 := 
  (zero 2 (by decide)).mpr ⟨z1, (clear 2).mpr ⟨fun _ => z1, fun h => False.elim ((by decide : ¬ 2%3 = 0) h)⟩⟩
private theorem z3 : ¬ Z 3 := 
  adjacent 2 z2
private theorem z4 : ¬ Z 4 := 
  fun h => ((clear 4).mp ((zero 4 (by decide)).mp h).2).1 (by decide) z2
private theorem z5 : Z 5 := 
  (zero 5 (by decide)).mpr ⟨z4, (clear 5).mpr ⟨fun h => False.elim ((by decide : ¬ 5%2 = 0) h), fun h => False.elim ((by decide : ¬ 5%3 = 0) h)⟩⟩
private theorem z6 : ¬ Z 6 := 
  fun h => ((clear 6).mp ((zero 6 (by decide)).mp h).2).2 (by decide) z2
private theorem z7 : Z 7 := 
  (zero 7 (by decide)).mpr ⟨z6, (clear 7).mpr ⟨fun h => False.elim ((by decide : ¬ 7%2 = 0) h), fun h => False.elim ((by decide : ¬ 7%3 = 0) h)⟩⟩
private theorem z8 : ¬ Z 8 := 
  adjacent 7 z7
private theorem z9 : Z 9 := 
  (zero 9 (by decide)).mpr ⟨z8, (clear 9).mpr ⟨fun h => False.elim ((by decide : ¬ 9%2 = 0) h), fun _ => z3⟩⟩
private theorem z10 : ¬ Z 10 := 
  fun h => ((clear 10).mp ((zero 10 (by decide)).mp h).2).1 (by decide) z5
private theorem z11 : Z 11 := 
  (zero 11 (by decide)).mpr ⟨z10, (clear 11).mpr ⟨fun h => False.elim ((by decide : ¬ 11%2 = 0) h), fun h => False.elim ((by decide : ¬ 11%3 = 0) h)⟩⟩
private theorem z14 : ¬ Z 14 := 
  fun h => ((clear 14).mp ((zero 14 (by decide)).mp h).2).1 (by decide) z7
private theorem z15 : ¬ Z 15 := 
  fun h => ((clear 15).mp ((zero 15 (by decide)).mp h).2).2 (by decide) z5
private theorem z16 : Z 16 := 
  (zero 16 (by decide)).mpr ⟨z15, (clear 16).mpr ⟨fun _ => z8, fun h => False.elim ((by decide : ¬ 16%3 = 0) h)⟩⟩
private theorem z17 : ¬ Z 17 := 
  adjacent 16 z16
private theorem z21 : ¬ Z 21 := 
  fun h => ((clear 21).mp ((zero 21 (by decide)).mp h).2).2 (by decide) z7
private theorem z22 : ¬ Z 22 := 
  fun h => ((clear 22).mp ((zero 22 (by decide)).mp h).2).1 (by decide) z11
private theorem z23 : Z 23 := 
  (zero 23 (by decide)).mpr ⟨z22, (clear 23).mpr ⟨fun h => False.elim ((by decide : ¬ 23%2 = 0) h), fun h => False.elim ((by decide : ¬ 23%3 = 0) h)⟩⟩
private theorem z27 : ¬ Z 27 := 
  fun h => ((clear 27).mp ((zero 27 (by decide)).mp h).2).2 (by decide) z9
private theorem z28 : Z 28 := 
  (zero 28 (by decide)).mpr ⟨z27, (clear 28).mpr ⟨fun _ => z14, fun h => False.elim ((by decide : ¬ 28%3 = 0) h)⟩⟩
private theorem z29 : ¬ Z 29 := 
  adjacent 28 z28
private theorem z30 : Z 30 := 
  (zero 30 (by decide)).mpr ⟨z29, (clear 30).mpr ⟨fun _ => z15, fun _ => z10⟩⟩
private theorem z31 : ¬ Z 31 := 
  adjacent 30 z30
private theorem z33 : ¬ Z 33 := 
  fun h => ((clear 33).mp ((zero 33 (by decide)).mp h).2).2 (by decide) z11
private theorem z34 : Z 34 := 
  (zero 34 (by decide)).mpr ⟨z33, (clear 34).mpr ⟨fun _ => z17, fun h => False.elim ((by decide : ¬ 34%3 = 0) h)⟩⟩
private theorem z35 : ¬ Z 35 := 
  adjacent 34 z34
private theorem z46 : ¬ Z 46 := 
  fun h => ((clear 46).mp ((zero 46 (by decide)).mp h).2).1 (by decide) z23
private theorem z47 : Z 47 := 
  (zero 47 (by decide)).mpr ⟨z46, (clear 47).mpr ⟨fun h => False.elim ((by decide : ¬ 47%2 = 0) h), fun h => False.elim ((by decide : ¬ 47%3 = 0) h)⟩⟩
private theorem z60 : ¬ Z 60 := 
  fun h => ((clear 60).mp ((zero 60 (by decide)).mp h).2).1 (by decide) z30
private theorem z61 : Z 61 := 
  (zero 61 (by decide)).mpr ⟨z60, (clear 61).mpr ⟨fun h => False.elim ((by decide : ¬ 61%2 = 0) h), fun h => False.elim ((by decide : ¬ 61%3 = 0) h)⟩⟩
private theorem z62 : ¬ Z 62 := 
  adjacent 61 z61
private theorem z63 : Z 63 := 
  (zero 63 (by decide)).mpr ⟨z62, (clear 63).mpr ⟨fun h => False.elim ((by decide : ¬ 63%2 = 0) h), fun _ => z21⟩⟩
private theorem z69 : ¬ Z 69 := 
  fun h => ((clear 69).mp ((zero 69 (by decide)).mp h).2).2 (by decide) z23
private theorem z70 : Z 70 := 
  (zero 70 (by decide)).mpr ⟨z69, (clear 70).mpr ⟨fun _ => z35, fun h => False.elim ((by decide : ¬ 70%3 = 0) h)⟩⟩
private theorem z71 : ¬ Z 71 := 
  adjacent 70 z70
private theorem z90 : ¬ Z 90 := 
  fun h => ((clear 90).mp ((zero 90 (by decide)).mp h).2).2 (by decide) z30
private theorem z91 : Z 91 := 
  (zero 91 (by decide)).mpr ⟨z90, (clear 91).mpr ⟨fun h => False.elim ((by decide : ¬ 91%2 = 0) h), fun h => False.elim ((by decide : ¬ 91%3 = 0) h)⟩⟩
private theorem z92 : ¬ Z 92 := 
  adjacent 91 z91
private theorem z93 : Z 93 := 
  (zero 93 (by decide)).mpr ⟨z92, (clear 93).mpr ⟨fun h => False.elim ((by decide : ¬ 93%2 = 0) h), fun _ => z31⟩⟩
private theorem z94 : ¬ Z 94 := 
  fun h => ((clear 94).mp ((zero 94 (by decide)).mp h).2).1 (by decide) z47
private theorem z95 : Z 95 := 
  (zero 95 (by decide)).mpr ⟨z94, (clear 95).mpr ⟨fun h => False.elim ((by decide : ¬ 95%2 = 0) h), fun h => False.elim ((by decide : ¬ 95%3 = 0) h)⟩⟩
private theorem z140 : ¬ Z 140 := 
  fun h => ((clear 140).mp ((zero 140 (by decide)).mp h).2).1 (by decide) z70
private theorem z141 : ¬ Z 141 := 
  fun h => ((clear 141).mp ((zero 141 (by decide)).mp h).2).2 (by decide) z47
private theorem z142 : Z 142 := 
  (zero 142 (by decide)).mpr ⟨z141, (clear 142).mpr ⟨fun _ => z71, fun h => False.elim ((by decide : ¬ 142%3 = 0) h)⟩⟩
private theorem z143 : ¬ Z 143 := 
  adjacent 142 z142
private theorem z189 : ¬ Z 189 := 
  fun h => ((clear 189).mp ((zero 189 (by decide)).mp h).2).2 (by decide) z63
private theorem z190 : ¬ Z 190 := 
  fun h => ((clear 190).mp ((zero 190 (by decide)).mp h).2).1 (by decide) z95
private theorem z191 : Z 191 := 
  (zero 191 (by decide)).mpr ⟨z190, (clear 191).mpr ⟨fun h => False.elim ((by decide : ¬ 191%2 = 0) h), fun h => False.elim ((by decide : ¬ 191%3 = 0) h)⟩⟩
private theorem z279 : ¬ Z 279 := 
  fun h => ((clear 279).mp ((zero 279 (by decide)).mp h).2).2 (by decide) z93
private theorem z280 : Z 280 := 
  (zero 280 (by decide)).mpr ⟨z279, (clear 280).mpr ⟨fun _ => z140, fun h => False.elim ((by decide : ¬ 280%3 = 0) h)⟩⟩
private theorem z281 : ¬ Z 281 := 
  adjacent 280 z280
private theorem z282 : Z 282 := 
  (zero 282 (by decide)).mpr ⟨z281, (clear 282).mpr ⟨fun _ => z141, fun _ => z94⟩⟩
private theorem z283 : ¬ Z 283 := 
  adjacent 282 z282
private theorem z284 : ¬ Z 284 := 
  fun h => ((clear 284).mp ((zero 284 (by decide)).mp h).2).1 (by decide) z142
private theorem z285 : ¬ Z 285 := 
  fun h => ((clear 285).mp ((zero 285 (by decide)).mp h).2).2 (by decide) z95
private theorem z286 : Z 286 := 
  (zero 286 (by decide)).mpr ⟨z285, (clear 286).mpr ⟨fun _ => z143, fun h => False.elim ((by decide : ¬ 286%3 = 0) h)⟩⟩

theorem six (x : Nat) : guess 564 x 6 = 0 ↔ x = 0 := by
  have e1 : guess 564 x 1 = 0 ↔ guess 564 x 0 ≠ 0 := by
    change step 565 (guess 564 x 0) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 565).mpr ⟨fun h => False.elim ((by decide : ¬ 565%2 = 0) h), fun h => False.elim ((by decide : ¬ 565%3 = 0) h)⟩)]
  have e2 : guess 564 x 2 = 0 ↔ guess 564 x 1 ≠ 0 := by
    change step 566 (guess 564 x 1) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 566).mpr ⟨fun _ => z283, fun h => False.elim ((by decide : ¬ 566%3 = 0) h)⟩)]
  have e3 : guess 564 x 3 = 0 ↔ guess 564 x 2 ≠ 0 := by
    change step 567 (guess 564 x 2) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 567).mpr ⟨fun h => False.elim ((by decide : ¬ 567%2 = 0) h), fun _ => z189⟩)]
  have e4 : guess 564 x 4 = 0 ↔ guess 564 x 3 ≠ 0 := by
    change step 568 (guess 564 x 3) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 568).mpr ⟨fun _ => z284, fun h => False.elim ((by decide : ¬ 568%3 = 0) h)⟩)]
  have e5 : guess 564 x 5 = 0 ↔ guess 564 x 4 ≠ 0 := by
    change step 569 (guess 564 x 4) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 569).mpr ⟨fun h => False.elim ((by decide : ¬ 569%2 = 0) h), fun h => False.elim ((by decide : ¬ 569%3 = 0) h)⟩)]
  have e6 : guess 564 x 6 = 0 ↔ guess 564 x 5 ≠ 0 := by
    change step 570 (guess 564 x 5) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 570).mpr ⟨fun _ => z285, fun _ => z190⟩)]
  have e0 : guess 564 x 0 = x := rfl
  grind only

-- The two seeds in Figure 1 still differ at 573.
theorem witness : guess 564 0 9 ≠ guess 564 1 9 := by
  have a : guess 564 0 7 = 1 := by
    change mex [guess 564 0 6] = 1
    rw [(six 0).mpr rfl]
    apply mex_eq
    · simp
    · intro b h; simp; omega
  have b : guess 564 1 7 = 0 := by
    change mex [guess 564 1 6] = 0
    rw [mex_zero]
    have h : guess 564 1 6 ≠ 0 := fun e => Nat.noConfusion ((six 1).mp e)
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
  change mex [mex [guess 564 0 7,G 286],G 191] ≠
         mex [mex [guess 564 1 7,G 286],G 191]
  rw [a,b,show G 286 = 0 from z286,show G 191 = 0 from z191,u,v,w,u]
  decide

-- Count legal moves as in measure_convergence.cpp, including the terminal case.
def degree (n : Nat) : Nat :=
  if n = 0 then 0 else 1 + (if n%2=0 then 1 else 0) +
    (if n%3=0 then 1 else 0)

def Uniform (c : Nat) : Prop :=
  1 ≤ c ∧ ∀ n x y, x ≤ degree n → y ≤ degree n → guess n x c = guess n y c

theorem exact10 (c : Nat) : Uniform c ↔ 10 ≤ c := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    exact witness (persist (h.2 564 0 1 (by decide) (by decide)) 9 (by omega))
  · intro h
    exact ⟨by omega, fun n x y _ _ => persist (sync n x y) c h⟩

theorem actual (n t : Nat) : guess n (G n) t = G (n+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [guess,ih,grundy (n+t.succ) (by omega)]
    rfl

theorem convergence (n x t : Nat) (h : 10 ≤ t) : guess n x t = G (n+t) :=
  (persist (sync n x (G n)) t h).trans (actual n t)

#check exact10
#check convergence
#print axioms exact10
#print axioms convergence
#print axioms witness
#print axioms sync
end IMark10
