import Std
namespace IMark18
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
  (if m%4 = 0 then [g (m/4)] else []) ++
  (if m%3 = 0 then [g (m/3)] else [])

def G (m : Nat) : Nat :=
  if m < 2 then 0 else
    mex (G (m-2) :: ((if m%4 = 0 then [G (m/4)] else []) ++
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
    (m%4 = 0 → ¬ Z (m/4)) ∧ (m%3 = 0 → ¬ Z (m/3)) := by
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

end IMark18
namespace IMark18
set_option maxHeartbeats 1000000
theorem hit (m : Nat) (e : m%16=4) : ¬ C m := by
  intro c
  exact ((clear _).mp c).1 (by omega) ((odd_zero (m/4) (by omega)).mpr (by omega))

theorem plain (m : Nat) (a : m%4 ≠ 0) (b : m%3 ≠ 0) : C m := by
  rw [clear]; exact ⟨fun e => False.elim (a e), fun e => False.elim (b e)⟩

-- If a position is nonzero despite clear divisions, its predecessor is zero.
theorem back {m : Nat} (h : 2 ≤ m) (a : ¬ Z m) (b : C m) : Z (m-2) :=
  Classical.byContradiction (fun e => a ((zero m h).mpr ⟨e,b⟩))

theorem prev {m : Nat} (h : 2 ≤ m) (z : Z m) : ¬ Z (m-2) := ((zero m h).mp z).1

theorem forced {m : Nat} (h : 2 ≤ m) (e : m%16=4) : ¬ Z m :=
  fun z => hit m e ((zero m h).mp z).2

theorem from12 (k : Nat) (hk : 1 ≤ k) (a : ¬ Z (12*k-2)) : Z (4*k-2) := by
  have z4 : Z (12*k-4) := back (m:=12*k-2) (by omega) a (plain _ (by omega) (by omega))
  by_cases sm : k=1
  · exfalso
    subst k
    have x : ¬ Z 4 := forced (by decide) (by decide)
    have y : Z 6 := (zero 6 (by decide)).mpr ⟨x, (clear 6).mpr
      ⟨by intro; omega,fun _ => fun z => prev (m:=2) (by decide) z (by unfold Z; rw [G]; simp)⟩⟩
    exact prev (m:=8) (by decide) z4 y
  apply Classical.byContradiction
  intro no
  have c6 : C (12*k-6) := by
    rw [clear]
    refine ⟨fun e => by omega, fun _ => ?_⟩
    rwa [show (12*k-6)/3=4*k-2 by omega]
  have z8 : Z (12*k-8) := back (m:=12*k-6) (by omega) (prev (m:=12*k-4) (by omega) z4) c6
  have z12 : Z (12*k-12) := back (m:=12*k-10) (by omega) (prev (m:=12*k-8) (by omega) z8)
    (plain _ (by omega) (by omega))
  have z16 : Z (12*k-16) := back (m:=12*k-14) (by omega) (prev (m:=12*k-12) (by omega) z12)
    (plain _ (by omega) (by omega))
  have h4 := mt (forced (m:=12*k-4) (by omega)) (fun e => e z4)
  have h8 := mt (forced (m:=12*k-8) (by omega)) (fun e => e z8)
  have h12 := mt (forced (m:=12*k-12) (by omega)) (fun e => e z12)
  have h16 := mt (forced (m:=12*k-16) (by omega)) (fun e => e z16)
  have cases4 : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases cases4 with t|t|t|t <;> omega

theorem from16 (k : Nat) (hk : 1 ≤ k) (z : Z (4*k-2)) (a : ¬ Z (16*k)) :
    Z (16*k-2) := by
  apply Classical.byContradiction
  intro no
  have nz4 : ¬ Z (4*k) := fun b => prev (m:=4*k) (by omega) b z
  have d : (16*k)%3=0 ∧ Z (16*k/3) := by
    apply Classical.byContradiction
    intro h
    apply no
    apply back (m:=16*k) (by omega) a
    rw [clear,show 16*k/4=4*k by omega]
    exact ⟨fun _ => nz4, fun u v => h ⟨u,v⟩⟩
  have nz8 : ¬ Z (16*k-8) := by
    intro e
    have c := ((zero _ (by omega : 2 ≤ 16*k-8)).mp e).2
    have j := ((clear _).mp c).1 (by omega)
    rw [show (16*k-8)/4=4*k-2 by omega] at j
    exact j z
  have z6 : Z (16*k-6) := by
    rw [zero _ (by omega),clear,show (16*k-6)/3=16*k/3-2 by omega]
    exact ⟨nz8,fun e => by omega,fun _ => prev (m:=16*k/3) (by omega) d.2⟩
  have nz4' : ¬ Z (16*k-4) := fun e => prev (m:=16*k-4) (by omega) e z6
  exact no ((zero _ (by omega : 2 ≤ 16*k-2)).mpr
    ⟨nz4',plain _ (by omega) (by omega)⟩)

theorem special (k : Nat) (hk : 1 ≤ k) :
    ¬ C (48*k-8) ∨ ¬ C (48*k-6) ∨ ¬ C (48*k) := by
  by_cases a : C (48*k-8)
  · by_cases b : C (48*k)
    · right; left; intro c
      have f := ((clear _).mp a).1 (by omega)
      have g := ((clear _).mp b).2 (by omega)
      have h := ((clear _).mp c).2 (by omega)
      rw [show (48*k-8)/4=12*k-2 by omega] at f
      rw [show 48*k/3=16*k by omega] at g
      rw [show (48*k-6)/3=16*k-2 by omega] at h
      exact h (from16 k hk (from12 k hk f) g)
    · exact .inr (.inr b)
  · exact .inl a
end IMark18
namespace IMark18
set_option maxHeartbeats 1200000

def PairAt (s : Nat) := ∃ i, s+2 ≤ i ∧ i+2 ≤ s+18 ∧ i%2=s%2 ∧ ¬ C i ∧ C (i+2)

theorem bridge (s a b : Nat) (lo : s+2 ≤ a) (mid : a < b) (hi : b ≤ s+18)
    (p : a%2=s%2) (q : b%2=s%2) (ha : ¬ C a) (hb : C b) : PairAt s := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : C (b-2)
    · have : b-2 ≠ a := by intro e; rw [e] at h; exact ha h
      exact ih (b-2) (by omega) (by omega) (by omega) (by omega) h
    · exact ⟨b-2,by omega,by omega,by omega,h,by rw [show b-2+2=b by omega]; exact hb⟩

theorem pair_even (s : Nat) (e : s%2=0) : PairAt s := by
  let l := s/48
  have h : 48*l ≤ s ∧ s < 48*l+48 := by unfold l; omega
  by_cases h0 : s < 48*l+4
  · exact bridge s (48*l+4) (48*l+10) (by omega) (by omega) (by omega) (by omega) (by omega) (hit _ (by omega)) (plain _ (by omega) (by omega))
  by_cases h1 : s < 48*l+20
  · exact bridge s (48*l+20) (48*l+22) (by omega) (by omega) (by omega) (by omega) (by omega) (hit _ (by omega)) (plain _ (by omega) (by omega))
  by_cases h2 : s < 48*l+36
  · exact bridge s (48*l+36) (48*l+38) (by omega) (by omega) (by omega) (by omega) (by omega) (hit _ (by omega)) (plain _ (by omega) (by omega))
  by_cases h3 : s < 48*l+40
  · rcases special (l+1) (by omega) with ha | ha | ha
    · exact bridge s (48*(l+1)-8) (48*l+50) (by omega) (by omega) (by omega) (by omega) (by omega) ha (plain _ (by omega) (by omega))
    · exact bridge s (48*(l+1)-6) (48*l+50) (by omega) (by omega) (by omega) (by omega) (by omega) ha (plain _ (by omega) (by omega))
    · exact bridge s (48*(l+1)) (48*l+50) (by omega) (by omega) (by omega) (by omega) (by omega) ha (plain _ (by omega) (by omega))
  exact bridge s (48*l+52) (48*l+58) (by omega) (by omega) (by omega) (by omega) (by omega) (hit _ (by omega)) (plain _ (by omega) (by omega))

theorem pair_all (s : Nat) : PairAt s := by
  by_cases e : s%2=0
  · exact pair_even s e
  let a := 12*((s+9)/12)+3
  have h : s+2 ≤ a ∧ a ≤ s+12 ∧ a%12=3 := by unfold a; omega
  exact ⟨a,h.1,by omega,by omega,hit_odd _ h.2.2,free_odd _ (by omega)⟩

theorem sync (n : Nat) (p q : Seed) (t : Nat) (h : 18 ≤ t) :
    guess n p t = guess n q t := by
  obtain ⟨i,lo,hi,par,b,c⟩ := pair_all (n+t-18)
  have u := reset n p q (i-n) (by omega) (by rwa [show n+(i-n)=i by omega])
    (by rwa [show n+(i-n+2)=i+2 by omega])
  exact persist u t (by omega) (by omega)
end IMark18
namespace IMark18

-- Legal subtraction if m ≥ 2, and legal divisions at positive multiples.
def degree (m : Nat) :=
  if m = 0 then 0 else (if 2 ≤ m then 1 else 0) +
    (if m%4 = 0 then 1 else 0) + (if m%3 = 0 then 1 else 0)

def Legal (n : Nat) (p : Seed) := p.1 ≤ degree n ∧ p.2 ≤ degree (n+1)

def Uniform (c : Nat) : Prop :=
  2 ≤ c ∧ ∀ (n : Nat) (p q : Seed), Legal n p → Legal n q →
    guess n p c = guess n q c ∧ guess n p (c+1) = guess n q (c+1)

theorem witness : guess 3 (0,0) 17 = 2 ∧ guess 3 (0,1) 17 = 1 := by
  have g0 : G 0 = 0 := by rw [G]; simp
  have g1 : G 1 = 0 := by rw [G]; simp
  have g2 : G 2 = 1 := by
    rw [grundy 2 (by decide)]
    change mex [G 0] = 1
    simp only [g0]
    apply mex_eq
    · simp
    · intro b h; simp <;> omega
  have g3 : G 3 = 1 := by
    rw [grundy 3 (by decide)]
    change mex [G 1,G 1] = 1
    simp only [g1]
    apply mex_eq
    · simp
    · intro b h; simp <;> omega
  have g4 : G 4 = 2 := by
    rw [grundy 4 (by decide)]
    change mex [G 2,G 1] = 2
    simp only [g1, g2]
    apply mex_eq
    · simp
    · intro b h; simp <;> omega
  have g5 : G 5 = 0 := by
    rw [grundy 5 (by decide)]
    change mex [G 3] = 0
    simp only [g3]
    rw [mex_zero]; decide
  have g6 : G 6 = 0 := by
    rw [grundy 6 (by decide)]
    change mex [G 4,G 2] = 0
    simp only [g2, g4]
    rw [mex_zero]; decide
  have r0 : mex [0,1] = 2 := by
    apply mex_eq
    · simp
    · intro b h; simp <;> omega
  have r1 : mex [2,1] = 0 := by
    rw [mex_zero]; decide
  have r2 : mex [0] = 1 := by
    apply mex_eq
    · simp
    · intro b h; simp <;> omega
  have r3 : mex [1,1,2] = 0 := by
    rw [mex_zero]; decide
  have r4 : mex [1,2] = 0 := by
    rw [mex_zero]; decide
  have r5 : mex [0,0] = 1 := by
    apply mex_eq
    · simp
    · intro b h; simp <;> omega
  have r6 : mex [1,0] = 2 := by
    apply mex_eq
    · simp
    · intro b h; simp <;> omega
  have r7 : mex [1,1] = 0 := by
    rw [mex_zero]; decide
  have r8 : mex [2] = 0 := by
    rw [mex_zero]; decide
  have r9 : mex [0,1,2] = 3 := by
    apply mex_eq
    · simp
    · intro b h; simp <;> omega
  have r10 : mex [3] = 0 := by
    rw [mex_zero]; decide
  have r11 : mex [0,2] = 1 := by
    apply mex_eq
    · simp
    · intro b h; simp <;> omega
  have r12 : mex [2,0] = 1 := by
    apply mex_eq
    · simp
    · intro b h; simp <;> omega
  have e (x : Nat) : guess 3 (0,x) 17 = mex [mex [mex [mex [mex [mex [mex [mex [x,G 2],G 2]],G 3,G 4]],G 4],G 6],G 5] := by rfl
  rw [e,e,g2,g3,g4,g5,g6]
  simp only [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, and_self]

theorem exact18 (c : Nat) : Uniform c ↔ 18 ≤ c := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro small
    have eq := h.2 3 (0,0) (0,1) (by unfold Legal; decide) (by unfold Legal; decide)
    have diff : guess 3 (0,0) 17 ≠ guess 3 (0,1) 17 := by
      rw [witness.1,witness.2]
      decide
    by_cases parity : c%2=1
    · exact diff (persist eq.1 17 (by omega) (by omega))
    · exact diff (persist eq.2 17 (by omega) (by omega))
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

theorem convergence (n : Nat) (p : Seed) (t : Nat) (h : 18 ≤ t) :
    guess n p t = G (n+t) :=
  (sync n p (G n,G (n+1)) t h).trans (actual n t)

#check exact18
#check convergence
#check witness
#print axioms odd_zero
#print axioms sync
#print axioms witness
#print axioms exact18
#print axioms convergence
end IMark18

