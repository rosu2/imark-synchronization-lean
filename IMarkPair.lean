import Std
namespace IMarkPair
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

def divs (u d : Nat) (g : Nat → Nat) (m : Nat) : List Nat :=
  (if m%u = 0 then [g (m/u)] else []) ++
  (if m%d = 0 then [g (m/d)] else [])

def G (u d : Nat) (m : Nat) : Nat :=
  if m = 0 ∨ u < 3 ∨ d ≤ u then 0 else
    mex (G u d (m-1) :: ((if m%u = 0 then [G u d (m/u)] else []) ++
      (if m%d = 0 then [G u d (m/d)] else [])))
termination_by m
decreasing_by all_goals first | omega | apply Nat.div_lt_self <;> omega

def step (u d : Nat) (m x : Nat) := mex (x :: divs u d (G u d) m)
theorem grundy (u d : Nat) (hd : 3 ≤ u ∧ u < d) (m : Nat) (h : 0 < m) : G u d m = step u d m (G u d (m-1)) := by
  rw [G,ite_eq_right (by omega : ¬ (m = 0 ∨ u < 3 ∨ d ≤ u))]
  rfl

def Z (u d : Nat) (m : Nat) := G u d m = 0
def C (u d : Nat) (m : Nat) := 0 ∉ divs u d (G u d) m
theorem clear (u d : Nat) (m : Nat) : C u d m ↔
    (m%u = 0 → ¬ Z u d (m/u)) ∧ (m%d = 0 → ¬ Z u d (m/d)) := by
  simp [C,divs,Z,eq_comm]
theorem zero (u d : Nat) (hd : 3 ≤ u ∧ u < d) (m : Nat) (h : 0 < m) : Z u d m ↔ ¬ Z u d (m-1) ∧ C u d m := by
  unfold Z C
  rw [grundy u d hd m h,step,mex_zero]
  simp [eq_comm]
theorem adjacent (u d : Nat) (hd : 3 ≤ u ∧ u < d) (m : Nat) : Z u d m → ¬ Z u d (m+1) := by
  rw [zero u d hd (m+1) (by omega),Nat.add_sub_cancel]
  grind only

def guess (u d : Nat) (n x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => step u d (n+t+1) (guess u d n x t)

theorem persist (a d : Nat) {n x y t : Nat} (e : guess a d n x t = guess a d n y t) (u : Nat) (le : t ≤ u) :
    guess a d n x u = guess a d n y u := by
  induction u with
  | zero => have : t = 0 := by omega
            exact this ▸ e
  | succ u ih =>
    by_cases h : t = u+1
    · exact h ▸ e
    · rw [guess,guess,ih (by omega)]

theorem step_zero (u d : Nat) (m x) : step u d m x = 0 ↔ x ≠ 0 ∧ C u d m := by
  rw [step,mex_zero]; simp [C,eq_comm]

def Mono (u d : Nat) (n : Nat) := ∀ i j, n < i → i ≤ j → j ≤ n+(4*u+2) → C u d j → C u d i

theorem unsynced (u d : Nat) {n x y : Nat} (h : guess u d n x (4*u+2) ≠ guess u d n y (4*u+2)) : Mono u d n := by
  have back : ∀ m, n < m → m+1 ≤ n+(4*u+2) → C u d (m+1) → C u d m := by
    intro m lo hi c
    apply Classical.byContradiction
    intro no
    have eq : ∀ a, guess u d n a (m-n+1) = 0 := by
      intro a
      obtain ⟨t,et⟩ : ∃ t, m-n = t+1 := ⟨m-n-1,by omega⟩
      rw [et,guess,guess,show n+(t+1)+1=m+1 by omega,show n+t+1=m by omega,step_zero]
      exact ⟨fun z => no ((step_zero u d _ _).mp z).2,c⟩
    exact h (persist u d ((eq x).trans (eq y).symm) (4*u+2) (by omega))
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



theorem triple (u d : Nat) (hd : 3 ≤ u ∧ u < d) (m : Nat) :
    C u d m ∨ C u d (m+1) ∨ C u d (m+2) := by
  have hit (i : Nat) (h : ¬ C u d i) : i%u = 0 ∨ i%d = 0 := by
    apply Classical.byContradiction
    intro bad
    exact h ((clear u d i).mpr ⟨fun e _ => bad (.inl e), fun e _ => bad (.inr e)⟩)
  apply Classical.byContradiction
  intro no
  have one := hit m (fun c => no (.inl c))
  have two := hit (m+1) (fun c => no (.inr (.inl c)))
  have three := hit (m+2) (fun c => no (.inr (.inr c)))
  have avoid (v : Nat) (hv : 3 ≤ v) :
      ¬ (m%v=0 ∧ (m+1)%v=0) ∧ ¬ (m%v=0 ∧ (m+2)%v=0) ∧ ¬ ((m+1)%v=0 ∧ (m+2)%v=0) :=
    ⟨fun h => apart v hv m (m+1) (by omega) (by omega) h.1 h.2,
     fun h => apart v hv m (m+2) (by omega) (by omega) h.1 h.2,
     fun h => apart v hv (m+1) (m+2) (by omega) (by omega) h.1 h.2⟩
  have au := avoid u hd.1
  have ad := avoid d (by omega)
  grind only

theorem four (u d : Nat) (hd : 3 ≤ u ∧ u < d) (k : Nat) :
    ¬ (∀ i, k ≤ i → i ≤ k+3 → ¬ Z u d i) := by
  intro nz
  have bad (i : Nat) (lo : k < i) (hi : i ≤ k+3) (c : C u d i) : False :=
    nz i (by omega) hi ((zero u d hd i (by omega)).mpr ⟨nz (i-1) (by omega) (by omega),c⟩)
  rcases triple u d hd (k+1) with h | h | h <;> exact bad _ (by omega) (by omega) h

theorem sync (u d : Nat) (hd : 3 ≤ u ∧ u < d) (n x y : Nat) :
    guess u d n x (4*u+2) = guess u d n y (4*u+2) := by
  apply Classical.byContradiction
  intro h
  have mono := unsynced u d h
  have first (i : Nat) (lo : n < i) (hi : i ≤ n+4*u) : C u d i := by
    rcases triple u d hd (n+4*u) with c | c | c <;> exact mono i _ lo (by omega) (by omega) c

  apply four u d hd (n/u+1)
  intro i lo hi
  have rem := Nat.mod_add_div n u
  have sm := Nat.mod_lt n (show 0 < u by omega)
  have l := Nat.mul_le_mul_left u lo
  have r := Nat.mul_le_mul_left u hi
  simp only [Nat.mul_succ] at l r
  have c := first (u*i) (by omega) (by omega)
  have nz := ((clear u d _).mp c).1 (Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right u i))
  rwa [Nat.mul_div_cancel_left i (by omega : 0 < u)] at nz

theorem actual (u d : Nat) (hd : 3 ≤ u ∧ u < d) (n t : Nat) : guess u d n (G u d n) t = G u d (n+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [guess,ih,grundy u d hd (n+t.succ) (by omega)]
    rfl

theorem convergence (u d : Nat) (hd : 3 ≤ u ∧ u < d) (n x t : Nat) (h : (4*u+2) ≤ t) :
    guess u d n x t = G u d (n+t) :=
  (persist u d (sync u d hd n x (G u d n)) t h).trans (actual u d hd n t)

def degree (u d n : Nat) : Nat :=
  if n = 0 then 0 else 1 + (if n%u=0 then 1 else 0) + (if n%d=0 then 1 else 0)

def Uniform (u d c : Nat) : Prop :=
  1 ≤ c ∧ ∀ n x y, x ≤ degree u d n → y ≤ degree u d n → guess u d n x c = guess u d n y c

theorem upper (u d : Nat) (hd : 3 ≤ u ∧ u < d) (c : Nat) (h : (4*u+2) ≤ c) : Uniform u d c :=
  ⟨by omega,fun n x y _ _ => persist u d (sync u d hd n x y) c h⟩


-- Zero and nonzero certificates for the division inputs of the witness.
private theorem z0 : Z 3 4 0 :=
  by unfold Z; rw [G]; simp
private theorem z1 : ¬ Z 3 4 1 :=
  adjacent 3 4 (by decide) 0 z0
private theorem z2 : Z 3 4 2 :=
  (zero 3 4 (by decide) 2 (by decide)).mpr ⟨z1, (clear 3 4 2).mpr ⟨fun h => False.elim ((by decide : ¬ 2%3 = 0) h), fun h => False.elim ((by decide : ¬ 2%4 = 0) h)⟩⟩
private theorem z3 : ¬ Z 3 4 3 :=
  adjacent 3 4 (by decide) 2 z2
private theorem z4 : Z 3 4 4 :=
  (zero 3 4 (by decide) 4 (by decide)).mpr ⟨z3, (clear 3 4 4).mpr ⟨fun h => False.elim ((by decide : ¬ 4%3 = 0) h), fun _ => z1⟩⟩
private theorem z5 : ¬ Z 3 4 5 :=
  adjacent 3 4 (by decide) 4 z4
private theorem z6 : ¬ Z 3 4 6 :=
  fun h => ((clear 3 4 6).mp ((zero 3 4 (by decide) 6 (by decide)).mp h).2).1 (by decide) z2
private theorem z7 : Z 3 4 7 :=
  (zero 3 4 (by decide) 7 (by decide)).mpr ⟨z6, (clear 3 4 7).mpr ⟨fun h => False.elim ((by decide : ¬ 7%3 = 0) h), fun h => False.elim ((by decide : ¬ 7%4 = 0) h)⟩⟩
private theorem z12 : ¬ Z 3 4 12 :=
  fun h => ((clear 3 4 12).mp ((zero 3 4 (by decide) 12 (by decide)).mp h).2).1 (by decide) z4
private theorem z13 : Z 3 4 13 :=
  (zero 3 4 (by decide) 13 (by decide)).mpr ⟨z12, (clear 3 4 13).mpr ⟨fun h => False.elim ((by decide : ¬ 13%3 = 0) h), fun h => False.elim ((by decide : ¬ 13%4 = 0) h)⟩⟩
private theorem z14 : ¬ Z 3 4 14 :=
  adjacent 3 4 (by decide) 13 z13
private theorem z15 : Z 3 4 15 :=
  (zero 3 4 (by decide) 15 (by decide)).mpr ⟨z14, (clear 3 4 15).mpr ⟨fun _ => z5, fun h => False.elim ((by decide : ¬ 15%4 = 0) h)⟩⟩
private theorem z16 : ¬ Z 3 4 16 :=
  fun h => ((clear 3 4 16).mp ((zero 3 4 (by decide) 16 (by decide)).mp h).2).2 (by decide) z4
private theorem z21 : ¬ Z 3 4 21 :=
  fun h => ((clear 3 4 21).mp ((zero 3 4 (by decide) 21 (by decide)).mp h).2).1 (by decide) z7
private theorem z22 : Z 3 4 22 :=
  (zero 3 4 (by decide) 22 (by decide)).mpr ⟨z21, (clear 3 4 22).mpr ⟨fun h => False.elim ((by decide : ¬ 22%3 = 0) h), fun h => False.elim ((by decide : ¬ 22%4 = 0) h)⟩⟩
private theorem z28 : ¬ Z 3 4 28 :=
  fun h => ((clear 3 4 28).mp ((zero 3 4 (by decide) 28 (by decide)).mp h).2).2 (by decide) z7
private theorem z29 : Z 3 4 29 :=
  (zero 3 4 (by decide) 29 (by decide)).mpr ⟨z28, (clear 3 4 29).mpr ⟨fun h => False.elim ((by decide : ¬ 29%3 = 0) h), fun h => False.elim ((by decide : ¬ 29%4 = 0) h)⟩⟩
private theorem z45 : ¬ Z 3 4 45 :=
  fun h => ((clear 3 4 45).mp ((zero 3 4 (by decide) 45 (by decide)).mp h).2).1 (by decide) z15
private theorem z46 : Z 3 4 46 :=
  (zero 3 4 (by decide) 46 (by decide)).mpr ⟨z45, (clear 3 4 46).mpr ⟨fun h => False.elim ((by decide : ¬ 46%3 = 0) h), fun h => False.elim ((by decide : ¬ 46%4 = 0) h)⟩⟩
private theorem z47 : ¬ Z 3 4 47 :=
  adjacent 3 4 (by decide) 46 z46
private theorem z48 : Z 3 4 48 :=
  (zero 3 4 (by decide) 48 (by decide)).mpr ⟨z47, (clear 3 4 48).mpr ⟨fun _ => z16, fun _ => z12⟩⟩
private theorem z49 : ¬ Z 3 4 49 :=
  adjacent 3 4 (by decide) 48 z48
private theorem z50 : Z 3 4 50 :=
  (zero 3 4 (by decide) 50 (by decide)).mpr ⟨z49, (clear 3 4 50).mpr ⟨fun h => False.elim ((by decide : ¬ 50%3 = 0) h), fun h => False.elim ((by decide : ¬ 50%4 = 0) h)⟩⟩
private theorem z60 : ¬ Z 3 4 60 :=
  fun h => ((clear 3 4 60).mp ((zero 3 4 (by decide) 60 (by decide)).mp h).2).2 (by decide) z15
private theorem z61 : Z 3 4 61 :=
  (zero 3 4 (by decide) 61 (by decide)).mpr ⟨z60, (clear 3 4 61).mpr ⟨fun h => False.elim ((by decide : ¬ 61%3 = 0) h), fun h => False.elim ((by decide : ¬ 61%4 = 0) h)⟩⟩
private theorem z62 : ¬ Z 3 4 62 :=
  adjacent 3 4 (by decide) 61 z61
private theorem z63 : Z 3 4 63 :=
  (zero 3 4 (by decide) 63 (by decide)).mpr ⟨z62, (clear 3 4 63).mpr ⟨fun _ => z21, fun h => False.elim ((by decide : ¬ 63%4 = 0) h)⟩⟩
private theorem z64 : ¬ Z 3 4 64 :=
  adjacent 3 4 (by decide) 63 z63
private theorem z65 : Z 3 4 65 :=
  (zero 3 4 (by decide) 65 (by decide)).mpr ⟨z64, (clear 3 4 65).mpr ⟨fun h => False.elim ((by decide : ¬ 65%3 = 0) h), fun h => False.elim ((by decide : ¬ 65%4 = 0) h)⟩⟩
private theorem z66 : ¬ Z 3 4 66 :=
  fun h => ((clear 3 4 66).mp ((zero 3 4 (by decide) 66 (by decide)).mp h).2).1 (by decide) z22
private theorem z67 : Z 3 4 67 :=
  (zero 3 4 (by decide) 67 (by decide)).mpr ⟨z66, (clear 3 4 67).mpr ⟨fun h => False.elim ((by decide : ¬ 67%3 = 0) h), fun h => False.elim ((by decide : ¬ 67%4 = 0) h)⟩⟩
private theorem z87 : ¬ Z 3 4 87 :=
  fun h => ((clear 3 4 87).mp ((zero 3 4 (by decide) 87 (by decide)).mp h).2).1 (by decide) z29
private theorem z88 : ¬ Z 3 4 88 :=
  fun h => ((clear 3 4 88).mp ((zero 3 4 (by decide) 88 (by decide)).mp h).2).2 (by decide) z22
private theorem z89 : Z 3 4 89 :=
  (zero 3 4 (by decide) 89 (by decide)).mpr ⟨z88, (clear 3 4 89).mpr ⟨fun h => False.elim ((by decide : ¬ 89%3 = 0) h), fun h => False.elim ((by decide : ¬ 89%4 = 0) h)⟩⟩
private theorem z195 : ¬ Z 3 4 195 :=
  fun h => ((clear 3 4 195).mp ((zero 3 4 (by decide) 195 (by decide)).mp h).2).1 (by decide) z65
private theorem z196 : Z 3 4 196 :=
  (zero 3 4 (by decide) 196 (by decide)).mpr ⟨z195, (clear 3 4 196).mpr ⟨fun h => False.elim ((by decide : ¬ 196%3 = 0) h), fun _ => z49⟩⟩
private theorem z197 : ¬ Z 3 4 197 :=
  adjacent 3 4 (by decide) 196 z196
private theorem z198 : Z 3 4 198 :=
  (zero 3 4 (by decide) 198 (by decide)).mpr ⟨z197, (clear 3 4 198).mpr ⟨fun _ => z66, fun h => False.elim ((by decide : ¬ 198%4 = 0) h)⟩⟩
private theorem z199 : ¬ Z 3 4 199 :=
  adjacent 3 4 (by decide) 198 z198
private theorem z200 : ¬ Z 3 4 200 :=
  fun h => ((clear 3 4 200).mp ((zero 3 4 (by decide) 200 (by decide)).mp h).2).2 (by decide) z50
private theorem z201 : ¬ Z 3 4 201 :=
  fun h => ((clear 3 4 201).mp ((zero 3 4 (by decide) 201 (by decide)).mp h).2).1 (by decide) z67
private theorem z202 : Z 3 4 202 :=
  (zero 3 4 (by decide) 202 (by decide)).mpr ⟨z201, (clear 3 4 202).mpr ⟨fun h => False.elim ((by decide : ¬ 202%3 = 0) h), fun h => False.elim ((by decide : ¬ 202%4 = 0) h)⟩⟩
private theorem z260 : ¬ Z 3 4 260 :=
  fun h => ((clear 3 4 260).mp ((zero 3 4 (by decide) 260 (by decide)).mp h).2).2 (by decide) z65
private theorem z261 : Z 3 4 261 :=
  (zero 3 4 (by decide) 261 (by decide)).mpr ⟨z260, (clear 3 4 261).mpr ⟨fun _ => z87, fun h => False.elim ((by decide : ¬ 261%4 = 0) h)⟩⟩
private theorem z262 : ¬ Z 3 4 262 :=
  adjacent 3 4 (by decide) 261 z261
private theorem z263 : Z 3 4 263 :=
  (zero 3 4 (by decide) 263 (by decide)).mpr ⟨z262, (clear 3 4 263).mpr ⟨fun h => False.elim ((by decide : ¬ 263%3 = 0) h), fun h => False.elim ((by decide : ¬ 263%4 = 0) h)⟩⟩
private theorem z264 : ¬ Z 3 4 264 :=
  adjacent 3 4 (by decide) 263 z263
private theorem z265 : Z 3 4 265 :=
  (zero 3 4 (by decide) 265 (by decide)).mpr ⟨z264, (clear 3 4 265).mpr ⟨fun h => False.elim ((by decide : ¬ 265%3 = 0) h), fun h => False.elim ((by decide : ¬ 265%4 = 0) h)⟩⟩
private theorem z266 : ¬ Z 3 4 266 :=
  adjacent 3 4 (by decide) 265 z265
private theorem z267 : ¬ Z 3 4 267 :=
  fun h => ((clear 3 4 267).mp ((zero 3 4 (by decide) 267 (by decide)).mp h).2).1 (by decide) z89
private theorem z268 : ¬ Z 3 4 268 :=
  fun h => ((clear 3 4 268).mp ((zero 3 4 (by decide) 268 (by decide)).mp h).2).2 (by decide) z67
private theorem z269 : Z 3 4 269 :=
  (zero 3 4 (by decide) 269 (by decide)).mpr ⟨z268, (clear 3 4 269).mpr ⟨fun h => False.elim ((by decide : ¬ 269%3 = 0) h), fun h => False.elim ((by decide : ¬ 269%4 = 0) h)⟩⟩
theorem eleven (x : Nat) : guess 3 4 795 x 11 = 0 ↔ x ≠ 0 := by
  have e1 : guess 3 4 795 x 1 = 0 ↔ guess 3 4 795 x 0 ≠ 0 := by
    change step 3 4 796 (guess 3 4 795 x 0) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 3 4 796).mpr ⟨fun h => False.elim ((by decide : ¬ 796%3 = 0) h), fun _ => z199⟩)]
  have e2 : guess 3 4 795 x 2 = 0 ↔ guess 3 4 795 x 1 ≠ 0 := by
    change step 3 4 797 (guess 3 4 795 x 1) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 3 4 797).mpr ⟨fun h => False.elim ((by decide : ¬ 797%3 = 0) h), fun h => False.elim ((by decide : ¬ 797%4 = 0) h)⟩)]
  have e3 : guess 3 4 795 x 3 = 0 ↔ guess 3 4 795 x 2 ≠ 0 := by
    change step 3 4 798 (guess 3 4 795 x 2) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 3 4 798).mpr ⟨fun _ => z266, fun h => False.elim ((by decide : ¬ 798%4 = 0) h)⟩)]
  have e4 : guess 3 4 795 x 4 = 0 ↔ guess 3 4 795 x 3 ≠ 0 := by
    change step 3 4 799 (guess 3 4 795 x 3) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 3 4 799).mpr ⟨fun h => False.elim ((by decide : ¬ 799%3 = 0) h), fun h => False.elim ((by decide : ¬ 799%4 = 0) h)⟩)]
  have e5 : guess 3 4 795 x 5 = 0 ↔ guess 3 4 795 x 4 ≠ 0 := by
    change step 3 4 800 (guess 3 4 795 x 4) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 3 4 800).mpr ⟨fun h => False.elim ((by decide : ¬ 800%3 = 0) h), fun _ => z200⟩)]
  have e6 : guess 3 4 795 x 6 = 0 ↔ guess 3 4 795 x 5 ≠ 0 := by
    change step 3 4 801 (guess 3 4 795 x 5) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 3 4 801).mpr ⟨fun _ => z267, fun h => False.elim ((by decide : ¬ 801%4 = 0) h)⟩)]
  have e7 : guess 3 4 795 x 7 = 0 ↔ guess 3 4 795 x 6 ≠ 0 := by
    change step 3 4 802 (guess 3 4 795 x 6) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 3 4 802).mpr ⟨fun h => False.elim ((by decide : ¬ 802%3 = 0) h), fun h => False.elim ((by decide : ¬ 802%4 = 0) h)⟩)]
  have e8 : guess 3 4 795 x 8 = 0 ↔ guess 3 4 795 x 7 ≠ 0 := by
    change step 3 4 803 (guess 3 4 795 x 7) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 3 4 803).mpr ⟨fun h => False.elim ((by decide : ¬ 803%3 = 0) h), fun h => False.elim ((by decide : ¬ 803%4 = 0) h)⟩)]
  have e9 : guess 3 4 795 x 9 = 0 ↔ guess 3 4 795 x 8 ≠ 0 := by
    change step 3 4 804 (guess 3 4 795 x 8) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 3 4 804).mpr ⟨fun _ => z268, fun _ => z201⟩)]
  have e10 : guess 3 4 795 x 10 = 0 ↔ guess 3 4 795 x 9 ≠ 0 := by
    change step 3 4 805 (guess 3 4 795 x 9) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 3 4 805).mpr ⟨fun h => False.elim ((by decide : ¬ 805%3 = 0) h), fun h => False.elim ((by decide : ¬ 805%4 = 0) h)⟩)]
  have e11 : guess 3 4 795 x 11 = 0 ↔ guess 3 4 795 x 10 ≠ 0 := by
    change step 3 4 806 (guess 3 4 795 x 10) = 0 ↔ _
    rw [step_zero, and_iff_left ((clear 3 4 806).mpr ⟨fun h => False.elim ((by decide : ¬ 806%3 = 0) h), fun h => False.elim ((by decide : ¬ 806%4 = 0) h)⟩)]
  have e0 : guess 3 4 795 x 0 = x := rfl
  grind only

theorem values : guess 3 4 795 0 13 = 1 ∧ guess 3 4 795 1 13 = 2 := by
  have a : guess 3 4 795 0 11 = 1 := by
    have nz : guess 3 4 795 0 11 ≠ 0 := fun h => (eleven 0).mp h rfl
    change mex [guess 3 4 795 0 10] ≠ 0 at nz
    rw [Ne, mex_zero] at nz
    have eq : guess 3 4 795 0 10 = 0 := by simpa [eq_comm] using nz
    change mex [guess 3 4 795 0 10] = 1
    rw [eq]
    decide +kernel
  have b := (eleven 1).mpr (by decide)
  have fin (x : Nat) : guess 3 4 795 x 13 =
      mex [mex [guess 3 4 795 x 11,G 3 4 269],G 3 4 202] := rfl
  rw [fin,fin,a,b,show G 3 4 269 = 0 from z269,show G 3 4 202 = 0 from z202]
  decide +kernel

theorem exact34 (c : Nat) : Uniform 3 4 c ↔ 14 ≤ c := by
  constructor
  · intro h
    have eq := h.2 795 0 1 (by decide) (by decide)
    apply Classical.byContradiction
    intro bad
    have e := persist 3 4 eq 13 (by omega)
    rw [values.1,values.2] at e
    contradiction
  · exact upper 3 4 (by decide) c

theorem exactFamily3 (c : Nat) : (∀ d : Nat, 3 < d → Uniform 3 d c) ↔ 14 ≤ c := by
  exact ⟨fun h => (exact34 c).mp (h 4 (by decide)),fun h d hd => upper 3 d ⟨by decide,hd⟩ c h⟩

#check convergence
#check values
#check exact34
#check exactFamily3
#print axioms convergence
#print axioms values
#print axioms exact34
#print axioms exactFamily3
end IMarkPair
