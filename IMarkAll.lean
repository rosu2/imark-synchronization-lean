import Std
namespace IMarkAll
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

def divs (d : Nat) (g : Nat → Nat) (m : Nat) : List Nat :=
  (if m%2 = 0 then [g (m/2)] else []) ++
  (if m%d = 0 then [g (m/d)] else [])

def G (d : Nat) (m : Nat) : Nat :=
  if m = 0 ∨ d < 3 then 0 else
    mex (G d (m-1) :: ((if m%2 = 0 then [G d (m/2)] else []) ++
      (if m%d = 0 then [G d (m/d)] else [])))
termination_by m
decreasing_by all_goals first | omega | apply Nat.div_lt_self <;> omega

def step (d : Nat) (m x : Nat) := mex (x :: divs d (G d) m)
theorem grundy (d : Nat) (hd : 3 ≤ d) (m : Nat) (h : 0 < m) : G d m = step d m (G d (m-1)) := by
  rw [G,ite_eq_right (by omega : ¬ (m = 0 ∨ d < 3))]
  rfl

def Z (d : Nat) (m : Nat) := G d m = 0
def C (d : Nat) (m : Nat) := 0 ∉ divs d (G d) m
theorem clear (d : Nat) (m : Nat) : C d m ↔
    (m%2 = 0 → ¬ Z d (m/2)) ∧ (m%d = 0 → ¬ Z d (m/d)) := by
  simp [C,divs,Z,eq_comm]
theorem zero (d : Nat) (hd : 3 ≤ d) (m : Nat) (h : 0 < m) : Z d m ↔ ¬ Z d (m-1) ∧ C d m := by
  unfold Z C
  rw [grundy d hd m h,step,mex_zero]
  simp [eq_comm]
theorem adjacent (d : Nat) (hd : 3 ≤ d) (m : Nat) : Z d m → ¬ Z d (m+1) := by
  rw [zero d hd (m+1) (by omega),Nat.add_sub_cancel]
  grind only

def guess (d : Nat) (n x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => step d (n+t+1) (guess d n x t)

theorem persist (d : Nat) {n x y t : Nat} (e : guess d n x t = guess d n y t) (u : Nat) (le : t ≤ u) :
    guess d n x u = guess d n y u := by
  induction u with
  | zero => have : t = 0 := by omega
            exact this ▸ e
  | succ u ih =>
    by_cases h : t = u+1
    · exact h ▸ e
    · rw [guess,guess,ih (by omega)]

theorem step_zero (d : Nat) (m x) : step d m x = 0 ↔ x ≠ 0 ∧ C d m := by
  rw [step,mex_zero]; simp [C,eq_comm]

def Mono (d : Nat) (n : Nat) := ∀ i j, n < i → i ≤ j → j ≤ n+10 → C d j → C d i

theorem unsynced (d : Nat) {n x y : Nat} (h : guess d n x 10 ≠ guess d n y 10) : Mono d n := by
  have back : ∀ m, n < m → m+1 ≤ n+10 → C d (m+1) → C d m := by
    intro m lo hi c
    apply Classical.byContradiction
    intro no
    have eq : ∀ a, guess d n a (m-n+1) = 0 := by
      intro a
      obtain ⟨t,et⟩ : ∃ t, m-n = t+1 := ⟨m-n-1,by omega⟩
      rw [et,guess,guess,show n+(t+1)+1=m+1 by omega,show n+t+1=m by omega,step_zero]
      exact ⟨fun z => no ((step_zero d _ _).mp z).2,c⟩
    exact h (persist d ((eq x).trans (eq y).symm) 10 (by omega))
  intro i j lo mid hi cj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j+1
    · exact e.symm ▸ cj
    · exact ih (by omega) (by omega) (back j (by omega) hi cj)

-- Two distinct multiples of d cannot be one or two positions apart.
theorem apart (d : Nat) (hd : 3 ≤ d) (i j : Nat) (lt : i < j) (near : j ≤ i+2)
    (a : i%d = 0) (b : j%d = 0) : False := by
  have dv : d ∣ j-i := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero b) (Nat.dvd_of_mod_eq_zero a)
  have := Nat.le_of_dvd (by omega : 0 < j-i) dv
  omega

theorem triple (d : Nat) (hd : 3 ≤ d) (m : Nat) :
    C d m ∨ C d (m+1) ∨ C d (m+2) := by
  apply Classical.byContradiction
  intro no
  have hit (i : Nat) (lo : m ≤ i) (hi : i ≤ m+2) :
      i%d = 0 ∨ (i%2 = 0 ∧ Z d (i/2)) := by
    apply Classical.byContradiction
    intro bad
    have c : C d i := (clear d i).mpr
      ⟨fun e z => bad (.inr ⟨e,z⟩),fun e _ => bad (.inl e)⟩
    rcases (show i=m ∨ i=m+1 ∨ i=m+2 by omega) with rfl | rfl | rfl
    · exact no (.inl c)
    · exact no (.inr (.inl c))
    · exact no (.inr (.inr c))
  have a := hit m (by omega) (by omega)
  have b := hit (m+1) (by omega) (by omega)
  have c := hit (m+2) (by omega) (by omega)
  by_cases e : m%2 = 0
  · have mid := b.resolve_right (fun p => by omega)
    have l := a.resolve_left (fun h => apart d hd m (m+1) (by omega) (by omega) h mid)
    have r := c.resolve_left (fun h => apart d hd (m+1) (m+2) (by omega) (by omega) mid h)
    exact adjacent d hd _ l.2 (by rw [show m/2+1=(m+2)/2 by omega]; exact r.2)
  · exact apart d hd m (m+2) (by omega) (by omega)
      (a.resolve_right (fun p => by omega)) (c.resolve_right (fun p => by omega))

theorem four (d : Nat) (hd : 3 ≤ d) (k : Nat) :
    ¬ (∀ i, k ≤ i → i ≤ k+3 → ¬ Z d i) := by
  intro nz
  have bad (i : Nat) (lo : k < i) (hi : i ≤ k+3) (c : C d i) : False :=
    nz i (by omega) hi ((zero d hd i (by omega)).mpr ⟨nz (i-1) (by omega) (by omega),c⟩)
  rcases triple d hd (k+1) with h | h | h <;> exact bad _ (by omega) (by omega) h

theorem sync (d : Nat) (hd : 3 ≤ d) (n x y : Nat) :
    guess d n x 10 = guess d n y 10 := by
  apply Classical.byContradiction
  intro h
  have mono := unsynced d h
  have first (i : Nat) (lo : n < i) (hi : i ≤ n+8) : C d i := by
    rcases triple d hd (n+8) with c | c | c <;> exact mono i _ lo (by omega) (by omega) c
  apply four d hd (n/2+1)
  intro i lo hi
  have c := first (2*i) (by omega) (by omega)
  have nz := ((clear d _).mp c).1 (by omega)
  rwa [show 2*i/2=i by omega] at nz

theorem actual (d : Nat) (hd : 3 ≤ d) (n t : Nat) : guess d n (G d n) t = G d (n+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [guess,ih,grundy d hd (n+t.succ) (by omega)]
    rfl

theorem convergence (d : Nat) (hd : 3 ≤ d) (n x t : Nat) (h : 10 ≤ t) :
    guess d n x t = G d (n+t) :=
  (persist d (sync d hd n x (G d n)) t h).trans (actual d hd n t)

def degree (d n : Nat) : Nat :=
  if n = 0 then 0 else 1 + (if n%2=0 then 1 else 0) + (if n%d=0 then 1 else 0)

def Uniform (d c : Nat) : Prop :=
  1 ≤ c ∧ ∀ n x y, x ≤ degree d n → y ≤ degree d n → guess d n x c = guess d n y c

theorem upper (d : Nat) (hd : 3 ≤ d) (c : Nat) (h : 10 ≤ c) : Uniform d c :=
  ⟨by omega,fun n x y _ _ => persist d (sync d hd n x y) c h⟩

-- Explicit recurrence certificate. All numeric claims are checked in the kernel.
theorem values : guess 5 46 0 9 = 1 ∧ guess 5 46 1 9 = 2 := by
  have g0 : G 5 0 = 0 := by rw [G]; simp
  have g1 : G 5 1 = 1 := by
    rw [grundy 5 (by decide) 1 (by decide)]
    change mex [G 5 0] = 1
    rw [g0]
    decide +kernel
  have g2 : G 5 2 = 0 := by
    rw [grundy 5 (by decide) 2 (by decide)]
    change mex [G 5 1,G 5 1] = 0
    rw [g1]
    decide +kernel
  have g3 : G 5 3 = 1 := by
    rw [grundy 5 (by decide) 3 (by decide)]
    change mex [G 5 2] = 1
    rw [g2]
    decide +kernel
  have g4 : G 5 4 = 2 := by
    rw [grundy 5 (by decide) 4 (by decide)]
    change mex [G 5 3,G 5 2] = 2
    rw [g3,g2]
    decide +kernel
  have g5 : G 5 5 = 0 := by
    rw [grundy 5 (by decide) 5 (by decide)]
    change mex [G 5 4,G 5 1] = 0
    rw [g4,g1]
    decide +kernel
  have g6 : G 5 6 = 2 := by
    rw [grundy 5 (by decide) 6 (by decide)]
    change mex [G 5 5,G 5 3] = 2
    rw [g5,g3]
    decide +kernel
  have g7 : G 5 7 = 0 := by
    rw [grundy 5 (by decide) 7 (by decide)]
    change mex [G 5 6] = 0
    rw [g6]
    decide +kernel
  have g8 : G 5 8 = 1 := by
    rw [grundy 5 (by decide) 8 (by decide)]
    change mex [G 5 7,G 5 4] = 1
    rw [g7,g4]
    decide +kernel
  have g9 : G 5 9 = 0 := by
    rw [grundy 5 (by decide) 9 (by decide)]
    change mex [G 5 8] = 0
    rw [g8]
    decide +kernel
  have g10 : G 5 10 = 1 := by
    rw [grundy 5 (by decide) 10 (by decide)]
    change mex [G 5 9,G 5 5,G 5 2] = 1
    rw [g9,g5,g2]
    decide +kernel
  have g11 : G 5 11 = 0 := by
    rw [grundy 5 (by decide) 11 (by decide)]
    change mex [G 5 10] = 0
    rw [g10]
    decide +kernel
  have g12 : G 5 12 = 1 := by
    rw [grundy 5 (by decide) 12 (by decide)]
    change mex [G 5 11,G 5 6] = 1
    rw [g11,g6]
    decide +kernel
  have g13 : G 5 13 = 0 := by
    rw [grundy 5 (by decide) 13 (by decide)]
    change mex [G 5 12] = 0
    rw [g12]
    decide +kernel
  have g14 : G 5 14 = 1 := by
    rw [grundy 5 (by decide) 14 (by decide)]
    change mex [G 5 13,G 5 7] = 1
    rw [g13,g7]
    decide +kernel
  have g15 : G 5 15 = 0 := by
    rw [grundy 5 (by decide) 15 (by decide)]
    change mex [G 5 14,G 5 3] = 0
    rw [g14,g3]
    decide +kernel
  have g16 : G 5 16 = 2 := by
    rw [grundy 5 (by decide) 16 (by decide)]
    change mex [G 5 15,G 5 8] = 2
    rw [g15,g8]
    decide +kernel
  have g17 : G 5 17 = 0 := by
    rw [grundy 5 (by decide) 17 (by decide)]
    change mex [G 5 16] = 0
    rw [g16]
    decide +kernel
  have g18 : G 5 18 = 1 := by
    rw [grundy 5 (by decide) 18 (by decide)]
    change mex [G 5 17,G 5 9] = 1
    rw [g17,g9]
    decide +kernel
  have g19 : G 5 19 = 0 := by
    rw [grundy 5 (by decide) 19 (by decide)]
    change mex [G 5 18] = 0
    rw [g18]
    decide +kernel
  have g20 : G 5 20 = 3 := by
    rw [grundy 5 (by decide) 20 (by decide)]
    change mex [G 5 19,G 5 10,G 5 4] = 3
    rw [g19,g10,g4]
    decide +kernel
  have g21 : G 5 21 = 0 := by
    rw [grundy 5 (by decide) 21 (by decide)]
    change mex [G 5 20] = 0
    rw [g20]
    decide +kernel
  have g22 : G 5 22 = 1 := by
    rw [grundy 5 (by decide) 22 (by decide)]
    change mex [G 5 21,G 5 11] = 1
    rw [g21,g11]
    decide +kernel
  have g23 : G 5 23 = 0 := by
    rw [grundy 5 (by decide) 23 (by decide)]
    change mex [G 5 22] = 0
    rw [g22]
    decide +kernel
  have g24 : G 5 24 = 2 := by
    rw [grundy 5 (by decide) 24 (by decide)]
    change mex [G 5 23,G 5 12] = 2
    rw [g23,g12]
    decide +kernel
  have g25 : G 5 25 = 1 := by
    rw [grundy 5 (by decide) 25 (by decide)]
    change mex [G 5 24,G 5 5] = 1
    rw [g24,g5]
    decide +kernel
  have g26 : G 5 26 = 2 := by
    rw [grundy 5 (by decide) 26 (by decide)]
    change mex [G 5 25,G 5 13] = 2
    rw [g25,g13]
    decide +kernel
  have g27 : G 5 27 = 0 := by
    rw [grundy 5 (by decide) 27 (by decide)]
    change mex [G 5 26] = 0
    rw [g26]
    decide +kernel
  have e (x : Nat) : guess 5 46 x 9 =
      mex [mex [mex [mex [mex [mex [mex [mex [mex [x],G 5 24]],G 5 25,G 5 10]],G 5 26]],G 5 27],G 5 11] := by rfl
  rw [e,e,g24,g25,g10,g26,g27,g11]
  decide +kernel

theorem witness : guess 5 46 0 9 ≠ guess 5 46 1 9 := by
  rw [values.1,values.2]
  decide

theorem exactD5 (c : Nat) : Uniform 5 c ↔ 10 ≤ c := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    exact witness (persist 5 (h.2 46 0 1 (by decide) (by decide)) 9 (by omega))
  · exact upper 5 (by decide) c

theorem exactFamily (c : Nat) : (∀ d : Nat, 3 ≤ d → Uniform d c) ↔ 10 ≤ c := by
  exact ⟨fun h => (exactD5 c).mp (h 5 (by decide)),fun h d hd => upper d hd c h⟩

#check convergence
#check values
#check exactD5
#check exactFamily
#print axioms convergence
#print axioms sync
#print axioms values
#print axioms witness
#print axioms exactD5
#print axioms exactFamily
end IMarkAll
