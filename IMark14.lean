import Std
namespace IMark14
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
  if m < 2 then 0 else
    mex (G (m-2) :: ((if m%2 = 0 then [G (m/2)] else []) ++
      (if m%3 = 0 then [G (m/3)] else [])))
termination_by m
decreasing_by all_goals omega

def step (m x : Nat) := mex (x :: divs G m)
theorem grundy (m : Nat) (h : 2 ≤ m) : G m = step m (G (m-2)) := by
  rw [G,ite_eq_right (by omega : ¬ m < 2)]
  rfl

def Z (m : Nat) := G m = 0
def C (m : Nat) := 0 ∉ divs G m
theorem clear (m : Nat) : C m ↔
    (m%2 = 0 → ¬ Z (m/2)) ∧ (m%3 = 0 → ¬ Z (m/3)) := by
  simp [C,divs,Z,eq_comm]
theorem zero (m : Nat) (h : 2 ≤ m) : Z m ↔ ¬ Z (m-2) ∧ C m := by
  unfold Z C
  rw [grundy m h,step,mex_zero]
  simp [eq_comm]
-- A seed gives the two values at n and n+1. Division always uses G.
abbrev Seed := Nat × Nat
def guess (n : Nat) (p : Seed) : Nat → Nat
  | 0 => p.1
  | 1 => p.2
  | t+2 => step (n+(t+2)) (guess n p t)

theorem step_zero (m x) : step m x = 0 ↔ x ≠ 0 ∧ C m := by
  rw [step,mex_zero]; simp [C,eq_comm]

theorem odd_zero (m : Nat) (h : m%2=1) : Z m ↔ m%4=1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : m < 2
    · have : m = 1 := by omega
      subst m
      unfold Z
      rw [G]; simp
    rw [zero _ (by omega),ih (m-2) (by omega) (by omega),clear]
    by_cases d : m%3=0
    · rw [ih (m/3) (by omega) (by omega)]
      omega
    · omega

theorem hit_even (m : Nat) (h : m%8=2) : ¬ C m := by
  intro c
  exact ((clear m).mp c).1 (by omega) ((odd_zero _ (by omega : m/2%2=1)).mpr (by omega))

theorem free_even (m : Nat) (h : m%8=6) : C m := by
  rw [clear]
  constructor
  · intro _ z
    have := (odd_zero (m/2) (by omega)).mp z
    omega
  · intro d z
    exact hit_even (m/3) (by omega) ((zero (m/3) (by omega)).mp z).2

theorem hit_odd (m : Nat) (h : m%12=3) : ¬ C m := by
  intro c
  exact ((clear m).mp c).2 (by omega) ((odd_zero _ (by omega : m/3%2=1)).mpr (by omega))

theorem free_odd (m : Nat) (h : m%12=5) : C m := by
  rw [clear]
  constructor <;> intro d <;> omega

theorem persist {n i : Nat} {p q : Seed} (e : guess n p i = guess n q i)
    (u : Nat) (le : i ≤ u) (par : u%2=i%2) : guess n p u = guess n q u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases t : u=i
    · exact t.symm ▸ e
    obtain ⟨v,ev⟩ : ∃ v, u=v+2 := ⟨u-2,by omega⟩
    subst u
    rw [guess,guess,ih v (by omega) (by omega) (by omega)]

theorem reset (n : Nat) (p q : Seed) (i : Nat) (lo : 2 ≤ i)
    (a : ¬ C (n+i)) (b : C (n+(i+2))) : guess n p (i+2) = guess n q (i+2) := by
  have eq : ∀ s, guess n s (i+2) = 0 := by
    intro s
    rw [guess,step_zero]
    refine ⟨?_,b⟩
    obtain ⟨v,ev⟩ : ∃ v, i=v+2 := ⟨i-2,by omega⟩
    subst i
    rw [guess,ne_eq,step_zero]
    exact fun t => a t.2
  exact (eq p).trans (eq q).symm

-- A forced nonzero followed, in the same parity, by a clear position.
theorem sync (n : Nat) (p q : Seed) (t : Nat) (h : 14 ≤ t) :
    guess n p t = guess n q t := by
  let s := n+t-14
  have hs : s+14 = n+t := by unfold s; omega
  by_cases even : s%2=0
  · let m := 8*((s+6)/8)+2
    have hm : s+2 ≤ m ∧ m ≤ s+8 ∧ m%8=2 := by unfold m; omega
    by_cases c : C (m+2)
    · exact persist (reset n p q (m-n) (by omega)
        (hit_even _ (by omega)) (by rw [show n+(m-n+2) = m+2 by omega]; exact c))
        t (by omega) (by omega)
    · exact persist (reset n p q (m+2-n) (by omega)
        (by rw [show n+(m+2-n)=m+2 by omega]; exact c) (free_even _ (by omega)))
        t (by omega) (by omega)
  · let m := 12*((s+9)/12)+3
    have hm : s+2 ≤ m ∧ m ≤ s+12 ∧ m%12=3 := by unfold m; omega
    exact persist (reset n p q (m-n) (by omega)
      (hit_odd _ (by omega)) (free_odd _ (by omega))) t (by omega) (by omega)
end IMark14
namespace IMark14

-- Legal subtraction if m ≥ 2, and legal divisions at positive multiples.
def degree (m : Nat) :=
  if m = 0 then 0 else (if 2 ≤ m then 1 else 0) +
    (if m%2 = 0 then 1 else 0) + (if m%3 = 0 then 1 else 0)

def Legal (n : Nat) (p : Seed) := p.1 ≤ degree n ∧ p.2 ≤ degree (n+1)

def Uniform (c : Nat) : Prop :=
  2 ≤ c ∧ ∀ (n : Nat) (p q : Seed), Legal n p → Legal n q →
    guess n p c = guess n q c ∧ guess n p (c+1) = guess n q (c+1)

theorem witness : guess 2 (0,0) 13 = 2 ∧ guess 2 (0,1) 13 = 1 := by
  have one : mex [0] = 1 := by
    apply mex_eq
    · simp
    · intro b h; simp; omega
  have two : mex [0,1] = 2 := by
    apply mex_eq
    · simp
    · intro b h; simp; omega
  have other : mex [1,0] = 2 := by
    apply mex_eq
    · simp
    · intro b h; simp; omega
  have double : mex [0,0] = 1 := by
    apply mex_eq
    · simp
    · intro b h; simp; omega
  have m1 : mex [1] = 0 := (mex_zero _).mpr (by decide)
  have m2 : mex [2] = 0 := (mex_zero _).mpr (by decide)
  have m11 : mex [1,1] = 0 := (mex_zero _).mpr (by decide)
  have g1 : G 1 = 0 := by rw [G]; simp
  have g3 : G 3 = 1 := by
    rw [grundy 3 (by decide)]
    change mex [G 1,G 1] = 1
    rw [g1,double]
  have g5 : G 5 = 0 := (odd_zero 5 (by decide)).mpr (by decide)
  have e (x : Nat) : guess 2 (0,x) 13 =
      mex [mex [mex [mex [mex [mex [x]],G 3]]],G 5] := by
    rfl
  rw [e,e,g3,g5]
  simp only [one,two,other,double,m1,m2,m11,and_self]

theorem exact14 (c : Nat) : Uniform c ↔ 14 ≤ c := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro small
    have eq := h.2 2 (0,0) (0,1) (by unfold Legal; decide) (by unfold Legal; decide)
    have diff : guess 2 (0,0) 13 ≠ guess 2 (0,1) 13 := by
      rw [witness.1,witness.2]
      decide
    by_cases parity : c%2=1
    · exact diff (persist eq.1 13 (by omega) (by omega))
    · exact diff (persist eq.2 13 (by omega) (by omega))
  · intro h
    exact ⟨by omega, fun n p q _ _ => ⟨sync n p q c h,sync n p q (c+1) (by omega)⟩⟩

theorem actual (n t : Nat) : guess n (G n,G (n+1)) t = G (n+t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => rfl
    | 1 => rfl
    | v+2 =>
      rw [guess, ih v (by omega),grundy (n+(v+2)) (by omega),
        show n+(v+2)-2=n+v by omega]

theorem convergence (n : Nat) (p : Seed) (t : Nat) (h : 14 ≤ t) :
    guess n p t = G (n+t) :=
  (sync n p (G n,G (n+1)) t h).trans (actual n t)

#check exact14
#check convergence
#check witness
#print axioms odd_zero
#print axioms sync
#print axioms witness
#print axioms exact14
#print axioms convergence
end IMark14
