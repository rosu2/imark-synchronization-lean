import Std
namespace IMark24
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
  if m < 2 then 0 else if m = 2 then mex [G 1] else
    mex (G (m-3) :: ((if m%2 = 0 then [G (m/2)] else []) ++
      (if m%3 = 0 then [G (m/3)] else [])))
termination_by m
decreasing_by all_goals omega

def step (m x : Nat) := mex (x :: divs G m)
theorem grundy (m : Nat) (h : 3 ≤ m) : G m = step m (G (m-3)) := by
  rw [G,ite_eq_right (by omega : ¬ m < 2), ite_eq_right (by omega : m ≠ 2)]
  rfl

def Z (m : Nat) := G m = 0
def C (m : Nat) := 0 ∉ divs G m
theorem clear (m : Nat) : C m ↔
    (m%2 = 0 → ¬ Z (m/2)) ∧ (m%3 = 0 → ¬ Z (m/3)) := by
  simp [C,divs,Z,eq_comm]
theorem zero (m : Nat) (h : 3 ≤ m) : Z m ↔ ¬ Z (m-3) ∧ C m := by
  unfold Z C
  rw [grundy m h,step,mex_zero]
  simp [eq_comm]
-- A seed gives the three values at n, n+1, n+2. Division always uses G.
abbrev Seed := Nat × Nat × Nat
def guess (n : Nat) (p : Seed) : Nat → Nat
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2
  | t+3 => step (n+(t+3)) (guess n p t)

theorem step_zero (m x) : step m x = 0 ↔ x ≠ 0 ∧ C m := by
  rw [step,mex_zero]; simp [C,eq_comm]

-- G(2) uses division only. The general step is used only for m ≥ 3.
theorem g1 : G 1 = 0 := by rw [G]; simp
theorem g2 : G 2 = 1 := by
  rw [G]; simp [g1]
  apply mex_eq
  · simp
  · intro b hb; simp; omega

theorem off_zero (m : Nat) (h : m%3 ≠ 0) : Z m ↔ m%2=1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases sm : m < 3
    · rcases (show m=1 ∨ m=2 by omega) with e | e <;> subst m <;> simp [Z,g1,g2]
    rw [zero _ (by omega),ih (m-3) (by omega) (by omega),clear]
    by_cases e : m%2=0
    · have : (m-3)%2=1 := by omega
      simp [this,e]
    · omega

theorem hit_off (m : Nat) (h : m%3 ≠ 0) (e : m%4=2) : ¬ C m := by
  intro c
  exact ((clear m).mp c).1 (by omega) ((off_zero (m/2) (by omega)).mpr (by omega))

theorem free_off (m : Nat) (h : m%3 ≠ 0) (e : m%2=1) : C m := by
  rw [clear]; constructor <;> intro d <;> omega

theorem hit3 (a : Nat) (h : a%3 ≠ 0) (e : a%2=1) : ¬ C (3*a) := by
  intro c
  have f := ((clear _).mp c).2 (by omega)
  rw [show 3*a/3=a by omega] at f
  exact f ((off_zero a h).mpr e)

theorem free3 (a : Nat) (h : a%3 ≠ 0) (e : a%4=2) : C (3*a) := by
  rw [clear,show 3*a/3=a by omega,show 3*a/2=3*(a/2) by omega]
  constructor
  · intro _ z
    exact hit3 (a/2) (by omega) (by omega) ((zero _ (by omega : 3 ≤ 3*(a/2))).mp z).2
  · intro _ z
    have := (off_zero a h).mp z
    omega

theorem prev (m : Nat) (h : 3 ≤ m) (z : Z m) : ¬ Z (m-3) :=
  ((zero m h).mp z).1

-- The only exceptional window starts at lane index 12k+1.
theorem special (k : Nat) :
    C (3*(12*k+6)) ∨ C (3*(12*k+8)) ∨ C (3*(12*k+9)) := by
  by_cases e : C (3*(12*k+8))
  · exact .inr (.inl e)
  by_cases f : C (3*(12*k+9))
  · exact .inr (.inr f)
  have a : Z (3*(6*k+4)) := by
    apply Classical.byContradiction
    intro no
    apply e
    rw [clear,show 3*(12*k+8)/2=3*(6*k+4) by omega,show 3*(12*k+8)/3=12*k+8 by omega]
    refine ⟨fun _ => no, fun _ z => ?_⟩
    have := (off_zero (12*k+8) (by omega)).mp z
    omega
  have b : Z (3*(4*k+3)) := by
    apply Classical.byContradiction
    intro no
    apply f
    rw [clear,show 3*(12*k+9)/3=3*(4*k+3) by omega]
    exact ⟨fun d => by omega,fun _ => no⟩
  left
  rw [clear,show 3*(12*k+6)/2=3*(6*k+4)-3 by omega,
    show 3*(12*k+6)/3=3*(4*k+3)-3 by omega]
  exact ⟨fun _ => prev _ (by omega) a,fun _ => prev _ (by omega) b⟩
end IMark24
namespace IMark24
set_option maxHeartbeats 1500000
theorem persist {n i : Nat} {p q : Seed} (e : guess n p i = guess n q i)
    (u : Nat) (le : i ≤ u) (par : u%3=i%3) : guess n p u = guess n q u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases t : u=i
    · exact t.symm ▸ e
    obtain ⟨v,ev⟩ : ∃ v, u=v+3 := ⟨u-3,by omega⟩
    subst u
    rw [guess,guess,ih v (by omega) (by omega) (by omega)]

theorem reset (n : Nat) (p q : Seed) (i : Nat) (lo : 3 ≤ i)
    (a : ¬ C (n+i)) (b : C (n+(i+3))) : guess n p (i+3) = guess n q (i+3) := by
  have eq : ∀ s, guess n s (i+3) = 0 := by
    intro s
    rw [guess,step_zero]
    refine ⟨?_,b⟩
    obtain ⟨v,ev⟩ : ∃ v, i=v+3 := ⟨i-3,by omega⟩
    subst i
    rw [guess,ne_eq,step_zero]
    exact fun t => a t.2
  exact (eq p).trans (eq q).symm

def PairAt (s : Nat) := ∃ i, s+3 ≤ i ∧ i+3 ≤ s+24 ∧ i%3=s%3 ∧ ¬ C i ∧ C (i+3)

theorem bridge (s a b : Nat) (lo : s+3 ≤ a) (mid : a < b) (hi : b ≤ s+24)
    (p : a%3=s%3) (q : b%3=s%3) (ha : ¬ C a) (hb : C b) : PairAt s := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : C (b-3)
    · have : b-3 ≠ a := by intro e; rw [e] at h; exact ha h
      exact ih (b-3) (by omega) (by omega) (by omega) (by omega) h
    · exact ⟨b-3,by omega,by omega,by omega,h,by rw [show b-3+3=b by omega]; exact hb⟩


-- In the 0 mod 3 lane, indices are divided by 3.
theorem pair3 (s : Nat) : PairAt (3*s) := by
  let k := s/12
  have hk : 12*k ≤ s ∧ s < 12*k+12 := by unfold k; omega
  have usePair (a b : Nat) (l : s < a) (m : a < b) (u : b ≤ s+8)
      (a3 : a%3 ≠ 0) (a2 : a%2=1) (cb : C (3*b)) : PairAt (3*s) :=
    bridge (3*s) (3*a) (3*b) (by omega) (by omega) (by omega)
      (by omega) (by omega) (hit3 a a3 a2) cb
  by_cases h0 : s = 12*k
  · exact usePair (12*k+1) (12*k+2) (by omega) (by omega) (by omega)
      (by omega) (by omega) (free3 _ (by omega) (by omega))
  by_cases h1 : s = 12*k+1
  · rcases special k with p | p | p
    · exact usePair (12*k+5) (12*k+6) (by omega) (by omega) (by omega) (by omega) (by omega) p
    · exact usePair (12*k+5) (12*k+8) (by omega) (by omega) (by omega) (by omega) (by omega) p
    · exact usePair (12*k+5) (12*k+9) (by omega) (by omega) (by omega) (by omega) (by omega) p
  by_cases h4 : s ≤ 12*k+4
  · exact usePair (12*k+5) (12*k+10) (by omega) (by omega) (by omega)
      (by omega) (by omega) (free3 _ (by omega) (by omega))
  by_cases h6 : s ≤ 12*k+6
  · exact usePair (12*k+7) (12*k+10) (by omega) (by omega) (by omega)
      (by omega) (by omega) (free3 _ (by omega) (by omega))
  by_cases h10 : s ≤ 12*k+10
  · exact usePair (12*k+11) (12*k+14) (by omega) (by omega) (by omega)
      (by omega) (by omega) (free3 _ (by omega) (by omega))
  exact usePair (12*k+13) (12*k+14) (by omega) (by omega) (by omega)
    (by omega) (by omega) (free3 _ (by omega) (by omega))

theorem pair_off (s : Nat) (h : s%3 ≠ 0) :
    ∃ i, s+3 ≤ i ∧ i+3 ≤ s+15 ∧ i%3=s%3 ∧ ¬ C i ∧ C (i+3) := by
  have stepAt (i : Nat) (lo : s+3 ≤ i) (hi : i+3 ≤ s+15)
      (par : i%3=s%3) (e : i%4=2) :
      ∃ j, s+3 ≤ j ∧ j+3 ≤ s+15 ∧ j%3=s%3 ∧ ¬ C j ∧ C (j+3) :=
    ⟨i,lo,hi,par,hit_off i (by omega) e,free_off _ (by omega) (by omega)⟩
  rcases (show s%4=0 ∨ s%4=1 ∨ s%4=2 ∨ s%4=3 by omega) with r|r|r|r
  · exact stepAt (s+6) (by omega) (by omega) (by omega) (by omega)
  · exact stepAt (s+9) (by omega) (by omega) (by omega) (by omega)
  · exact stepAt (s+12) (by omega) (by omega) (by omega) (by omega)
  · exact stepAt (s+3) (by omega) (by omega) (by omega) (by omega)

theorem pair_all (s : Nat) : PairAt s := by
  by_cases h : s%3=0
  · have t := pair3 (s/3)
    rwa [show 3*(s/3)=s by omega] at t
  · obtain ⟨i,l,u,p,b,c⟩ := pair_off s h
    exact ⟨i,l,by omega,p,b,c⟩

theorem sync (n : Nat) (p q : Seed) (t : Nat) (h : 24 ≤ t) :
    guess n p t = guess n q t := by
  obtain ⟨i,lo,hi,par,b,c⟩ := pair_all (n+t-24)
  have u := reset n p q (i-n) (by omega) (by rwa [show n+(i-n)=i by omega])
    (by rwa [show n+(i-n+3)=i+3 by omega])
  exact persist u t (by omega) (by omega)
end IMark24
namespace IMark24
set_option maxHeartbeats 800000
-- Sparse witness certificate. The kernel checks each step from G, not a table oracle.
private theorem g0 : G 0 = 0 := by rw [G]; simp
private theorem n2 : ¬ Z 2 := by simp [Z,g2]

private theorem n3 : ¬ Z 3 :=
  fun h => ((clear 3).mp ((zero 3 (by decide)).mp h).2).2 (by decide) g1
private theorem g5 : G 5 = 0 :=
  (off_zero 5 (by decide)).mpr (by decide)
private theorem g6 : G 6 = 0 :=
  (zero 6 (by decide)).mpr ⟨n3, (clear 6).mpr ⟨fun _ => n3, fun _ => n2⟩⟩
private theorem g7 : G 7 = 0 :=
  (off_zero 7 (by decide)).mpr (by decide)
private theorem n8 : ¬ Z 8 :=
  fun h => (by decide : ¬ 8%2=1) ((off_zero 8 (by decide)).mp h)
private theorem n10 : ¬ Z 10 :=
  fun h => (by decide : ¬ 10%2=1) ((off_zero 10 (by decide)).mp h)
private theorem n12 : ¬ Z 12 :=
  fun h => ((clear 12).mp ((zero 12 (by decide)).mp h).2).1 (by decide) g6
private theorem g13 : G 13 = 0 :=
  (off_zero 13 (by decide)).mpr (by decide)
private theorem n14 : ¬ Z 14 :=
  fun h => (by decide : ¬ 14%2=1) ((off_zero 14 (by decide)).mp h)
private theorem n15 : ¬ Z 15 :=
  fun h => ((clear 15).mp ((zero 15 (by decide)).mp h).2).2 (by decide) g5
private theorem g19 : G 19 = 0 :=
  (off_zero 19 (by decide)).mpr (by decide)
private theorem n21 : ¬ Z 21 :=
  fun h => ((clear 21).mp ((zero 21 (by decide)).mp h).2).2 (by decide) g7
private theorem g24 : G 24 = 0 :=
  (zero 24 (by decide)).mpr ⟨n21, (clear 24).mpr ⟨fun _ => n12, fun _ => n8⟩⟩
private theorem g25 : G 25 = 0 :=
  (off_zero 25 (by decide)).mpr (by decide)
private theorem n26 : ¬ Z 26 :=
  fun h => (by decide : ¬ 26%2=1) ((off_zero 26 (by decide)).mp h)
private theorem n27 : ¬ Z 27 :=
  fun h => ((zero 27 (by decide)).mp h).1 g24
private theorem g29 : G 29 = 0 :=
  (off_zero 29 (by decide)).mpr (by decide)
private theorem g30 : G 30 = 0 :=
  (zero 30 (by decide)).mpr ⟨n27, (clear 30).mpr ⟨fun _ => n15, fun _ => n10⟩⟩
private theorem g37 : G 37 = 0 :=
  (off_zero 37 (by decide)).mpr (by decide)
private theorem n38 : ¬ Z 38 :=
  fun h => (by decide : ¬ 38%2=1) ((off_zero 38 (by decide)).mp h)
private theorem n39 : ¬ Z 39 :=
  fun h => ((clear 39).mp ((zero 39 (by decide)).mp h).2).2 (by decide) g13
private theorem n40 : ¬ Z 40 :=
  fun h => (by decide : ¬ 40%2=1) ((off_zero 40 (by decide)).mp h)
private theorem g42 : G 42 = 0 :=
  (zero 42 (by decide)).mpr ⟨n39, (clear 42).mpr ⟨fun _ => n21, fun _ => n14⟩⟩
private theorem g55 : G 55 = 0 :=
  (off_zero 55 (by decide)).mpr (by decide)
private theorem n56 : ¬ Z 56 :=
  fun h => (by decide : ¬ 56%2=1) ((off_zero 56 (by decide)).mp h)
private theorem n57 : ¬ Z 57 :=
  fun h => ((clear 57).mp ((zero 57 (by decide)).mp h).2).2 (by decide) g19
private theorem n58 : ¬ Z 58 :=
  fun h => (by decide : ¬ 58%2=1) ((off_zero 58 (by decide)).mp h)
private theorem g59 : G 59 = 0 :=
  (off_zero 59 (by decide)).mpr (by decide)
private theorem n60 : ¬ Z 60 :=
  fun h => ((clear 60).mp ((zero 60 (by decide)).mp h).2).1 (by decide) g30
private theorem n75 : ¬ Z 75 :=
  fun h => ((clear 75).mp ((zero 75 (by decide)).mp h).2).2 (by decide) g25
private theorem g78 : G 78 = 0 :=
  (zero 78 (by decide)).mpr ⟨n75, (clear 78).mpr ⟨fun _ => n39, fun _ => n26⟩⟩
private theorem g79 : G 79 = 0 :=
  (off_zero 79 (by decide)).mpr (by decide)
private theorem n81 : ¬ Z 81 :=
  fun h => ((zero 81 (by decide)).mp h).1 g78
private theorem n84 : ¬ Z 84 :=
  fun h => ((clear 84).mp ((zero 84 (by decide)).mp h).2).1 (by decide) g42
private theorem n87 : ¬ Z 87 :=
  fun h => ((clear 87).mp ((zero 87 (by decide)).mp h).2).2 (by decide) g29
private theorem n90 : ¬ Z 90 :=
  fun h => ((clear 90).mp ((zero 90 (by decide)).mp h).2).2 (by decide) g30
private theorem g91 : G 91 = 0 :=
  (off_zero 91 (by decide)).mpr (by decide)
private theorem n111 : ¬ Z 111 :=
  fun h => ((clear 111).mp ((zero 111 (by decide)).mp h).2).2 (by decide) g37
private theorem g114 : G 114 = 0 :=
  (zero 114 (by decide)).mpr ⟨n111, (clear 114).mpr ⟨fun _ => n57, fun _ => n38⟩⟩
private theorem g115 : G 115 = 0 :=
  (off_zero 115 (by decide)).mpr (by decide)
private theorem n117 : ¬ Z 117 :=
  fun h => ((zero 117 (by decide)).mp h).1 g114
private theorem mx00 : mex [0, 0] = 1 := by
  apply mex_eq
  · simp
  · intro b h; simp <;> omega
private theorem g118 : G 118 = 1 := by
  rw [grundy 118 (by decide)]
  change mex [G 115, G 59] = 1
  simp only [g59, g115, mx00]
private theorem n118 : ¬ Z 118 := by simp [Z,g118]
private theorem g119 : G 119 = 0 :=
  (off_zero 119 (by decide)).mpr (by decide)
private theorem g120 : G 120 = 0 :=
  (zero 120 (by decide)).mpr ⟨n117, (clear 120).mpr ⟨fun _ => n60, fun _ => n40⟩⟩
private theorem g121 : G 121 = 0 :=
  (off_zero 121 (by decide)).mpr (by decide)
private theorem g157 : G 157 = 0 :=
  (off_zero 157 (by decide)).mpr (by decide)
private theorem n158 : ¬ Z 158 :=
  fun h => (by decide : ¬ 158%2=1) ((off_zero 158 (by decide)).mp h)
private theorem n160 : ¬ Z 160 :=
  fun h => (by decide : ¬ 160%2=1) ((off_zero 160 (by decide)).mp h)
private theorem g161 : G 161 = 0 :=
  (off_zero 161 (by decide)).mpr (by decide)
private theorem n165 : ¬ Z 165 :=
  fun h => ((clear 165).mp ((zero 165 (by decide)).mp h).2).2 (by decide) g55
private theorem g168 : G 168 = 0 :=
  (zero 168 (by decide)).mpr ⟨n165, (clear 168).mpr ⟨fun _ => n84, fun _ => n56⟩⟩
private theorem n171 : ¬ Z 171 :=
  fun h => ((zero 171 (by decide)).mp h).1 g168
private theorem g174 : G 174 = 0 :=
  (zero 174 (by decide)).mpr ⟨n171, (clear 174).mpr ⟨fun _ => n87, fun _ => n58⟩⟩
private theorem g177 : G 177 = 1 := by
  rw [grundy 177 (by decide)]
  change mex [G 174, G 59] = 1
  simp only [g59, g174, mx00]
private theorem n177 : ¬ Z 177 :=
  fun h => ((clear 177).mp ((zero 177 (by decide)).mp h).2).2 (by decide) g59
private theorem g179 : G 179 = 0 :=
  (off_zero 179 (by decide)).mpr (by decide)
private theorem g180 : G 180 = 0 :=
  (zero 180 (by decide)).mpr ⟨n177, (clear 180).mpr ⟨fun _ => n90, fun _ => n60⟩⟩
private theorem g181 : G 181 = 0 :=
  (off_zero 181 (by decide)).mpr (by decide)
private theorem g182 : G 182 = 1 := by
  rw [grundy 182 (by decide)]
  change mex [G 179, G 91] = 1
  simp only [g91, g179, mx00]
private theorem n182 : ¬ Z 182 :=
  fun h => (by decide : ¬ 182%2=1) ((off_zero 182 (by decide)).mp h)
private theorem n237 : ¬ Z 237 :=
  fun h => ((clear 237).mp ((zero 237 (by decide)).mp h).2).2 (by decide) g79
private theorem g239 : G 239 = 0 :=
  (off_zero 239 (by decide)).mpr (by decide)
private theorem n240 : ¬ Z 240 :=
  fun h => ((clear 240).mp ((zero 240 (by decide)).mp h).2).1 (by decide) g120
private theorem g241 : G 241 = 0 :=
  (off_zero 241 (by decide)).mpr (by decide)
private theorem g242 : G 242 = 1 := by
  rw [grundy 242 (by decide)]
  change mex [G 239, G 121] = 1
  simp only [g121, g239, mx00]
private theorem n242 : ¬ Z 242 :=
  fun h => (by decide : ¬ 242%2=1) ((off_zero 242 (by decide)).mp h)
private theorem g243 : G 243 = 0 :=
  (zero 243 (by decide)).mpr ⟨n240, (clear 243).mpr ⟨fun h => False.elim ((by decide : ¬ 243%2=0) h), fun _ => n81⟩⟩
private theorem n273 : ¬ Z 273 :=
  fun h => ((clear 273).mp ((zero 273 (by decide)).mp h).2).2 (by decide) g91
private theorem n348 : ¬ Z 348 :=
  fun h => ((clear 348).mp ((zero 348 (by decide)).mp h).2).1 (by decide) g174
private theorem g351 : G 351 = 0 :=
  (zero 351 (by decide)).mpr ⟨n348, (clear 351).mpr ⟨fun h => False.elim ((by decide : ¬ 351%2=0) h), fun _ => n117⟩⟩
private theorem mx011 : mex [0, 1, 1] = 2 := by
  apply mex_eq
  · simp
  · intro b h; simp <;> omega
private theorem g354 : G 354 = 2 := by
  rw [grundy 354 (by decide)]
  change mex [G 351, G 177, G 118] = 2
  simp only [g118, g177, g351, mx011]
private theorem n354 : ¬ Z 354 := by simp [Z,g354]
private theorem mx20 : mex [2, 0] = 1 := by
  apply mex_eq
  · simp
  · intro b h; simp <;> omega
private theorem g357 : G 357 = 1 := by
  rw [grundy 357 (by decide)]
  change mex [G 354, G 119] = 1
  simp only [g119, g354, mx20]
private theorem n357 : ¬ Z 357 := by simp [Z,g357]
private theorem g359 : G 359 = 0 :=
  (off_zero 359 (by decide)).mpr (by decide)
private theorem mx100 : mex [1, 0, 0] = 2 := by
  apply mex_eq
  · simp
  · intro b h; simp <;> omega
private theorem g360 : G 360 = 2 := by
  rw [grundy 360 (by decide)]
  change mex [G 357, G 180, G 120] = 2
  simp only [g120, g180, g357, mx100]
private theorem n360 : ¬ Z 360 := by simp [Z,g360]
private theorem g361 : G 361 = 0 :=
  (off_zero 361 (by decide)).mpr (by decide)
private theorem g362 : G 362 = 1 := by
  rw [grundy 362 (by decide)]
  change mex [G 359, G 181] = 1
  simp only [g181, g359, mx00]
private theorem n362 : ¬ Z 362 :=
  fun h => (by decide : ¬ 362%2=1) ((off_zero 362 (by decide)).mp h)
private theorem g363 : G 363 = 1 := by
  rw [grundy 363 (by decide)]
  change mex [G 360, G 121] = 1
  simp only [g121, g360, mx20]
private theorem n363 : ¬ Z 363 := by simp [Z,g363]
private theorem mx01 : mex [0, 1] = 2 := by
  apply mex_eq
  · simp
  · intro b h; simp <;> omega
private theorem g364 : G 364 = 2 := by
  rw [grundy 364 (by decide)]
  change mex [G 361, G 182] = 2
  simp only [g182, g361, mx01]
private theorem n364 : ¬ Z 364 := by simp [Z,g364]
private theorem g365 : G 365 = 0 :=
  (off_zero 365 (by decide)).mpr (by decide)
private theorem n471 : ¬ Z 471 :=
  fun h => ((clear 471).mp ((zero 471 (by decide)).mp h).2).2 (by decide) g157
private theorem g474 : G 474 = 0 :=
  (zero 474 (by decide)).mpr ⟨n471, (clear 474).mpr ⟨fun _ => n237, fun _ => n158⟩⟩
private theorem n477 : ¬ Z 477 :=
  fun h => ((zero 477 (by decide)).mp h).1 g474
private theorem g480 : G 480 = 0 :=
  (zero 480 (by decide)).mpr ⟨n477, (clear 480).mpr ⟨fun _ => n240, fun _ => n160⟩⟩
private theorem g481 : G 481 = 0 :=
  (off_zero 481 (by decide)).mpr (by decide)
private theorem n482 : ¬ Z 482 :=
  fun h => (by decide : ¬ 482%2=1) ((off_zero 482 (by decide)).mp h)
private theorem g483 : G 483 = 1 := by
  rw [grundy 483 (by decide)]
  change mex [G 480, G 161] = 1
  simp only [g161, g480, mx00]
private theorem n483 : ¬ Z 483 := by simp [Z,g483]
private theorem g484 : G 484 = 2 := by
  rw [grundy 484 (by decide)]
  change mex [G 481, G 242] = 2
  simp only [g242, g481, mx01]
private theorem n484 : ¬ Z 484 := by simp [Z,g484]
private theorem g485 : G 485 = 0 :=
  (off_zero 485 (by decide)).mpr (by decide)
private theorem n486 : ¬ Z 486 :=
  fun h => ((clear 486).mp ((zero 486 (by decide)).mp h).2).1 (by decide) g243
private theorem g487 : G 487 = 0 :=
  (off_zero 487 (by decide)).mpr (by decide)
private theorem n543 : ¬ Z 543 :=
  fun h => ((clear 543).mp ((zero 543 (by decide)).mp h).2).2 (by decide) g181
private theorem g546 : G 546 = 0 :=
  (zero 546 (by decide)).mpr ⟨n543, (clear 546).mpr ⟨fun _ => n273, fun _ => n182⟩⟩
private theorem n717 : ¬ Z 717 :=
  fun h => ((clear 717).mp ((zero 717 (by decide)).mp h).2).2 (by decide) g239
private theorem g720 : G 720 = 0 :=
  (zero 720 (by decide)).mpr ⟨n717, (clear 720).mpr ⟨fun _ => n360, fun _ => n240⟩⟩
private theorem g721 : G 721 = 0 :=
  (off_zero 721 (by decide)).mpr (by decide)
private theorem n722 : ¬ Z 722 :=
  fun h => (by decide : ¬ 722%2=1) ((off_zero 722 (by decide)).mp h)
private theorem g723 : G 723 = 1 := by
  rw [grundy 723 (by decide)]
  change mex [G 720, G 241] = 1
  simp only [g241, g720, mx00]
private theorem n723 : ¬ Z 723 :=
  fun h => ((clear 723).mp ((zero 723 (by decide)).mp h).2).2 (by decide) g241
private theorem g724 : G 724 = 2 := by
  rw [grundy 724 (by decide)]
  change mex [G 721, G 362] = 2
  simp only [g362, g721, mx01]
private theorem n724 : ¬ Z 724 := by simp [Z,g724]
private theorem g725 : G 725 = 0 :=
  (off_zero 725 (by decide)).mpr (by decide)
private theorem g726 : G 726 = 0 :=
  (zero 726 (by decide)).mpr ⟨n723, (clear 726).mpr ⟨fun _ => n363, fun _ => n242⟩⟩
private theorem g727 : G 727 = 0 :=
  (off_zero 727 (by decide)).mpr (by decide)
private theorem mx02 : mex [0, 2] = 1 := by
  apply mex_eq
  · simp
  · intro b h; simp <;> omega
private theorem g728 : G 728 = 1 := by
  rw [grundy 728 (by decide)]
  change mex [G 725, G 364] = 1
  simp only [g364, g725, mx02]
private theorem n728 : ¬ Z 728 :=
  fun h => (by decide : ¬ 728%2=1) ((off_zero 728 (by decide)).mp h)
private theorem g729 : G 729 = 1 := by
  rw [grundy 729 (by decide)]
  change mex [G 726, G 243] = 1
  simp only [g243, g726, mx00]
private theorem n729 : ¬ Z 729 := by simp [Z,g729]
private theorem g730 : G 730 = 1 := by
  rw [grundy 730 (by decide)]
  change mex [G 727, G 365] = 1
  simp only [g365, g727, mx00]
private theorem n730 : ¬ Z 730 :=
  fun h => (by decide : ¬ 730%2=1) ((off_zero 730 (by decide)).mp h)
private theorem n1083 : ¬ Z 1083 :=
  fun h => ((clear 1083).mp ((zero 1083 (by decide)).mp h).2).2 (by decide) g361
private theorem g1086 : G 1086 = 0 :=
  (zero 1086 (by decide)).mpr ⟨n1083, (clear 1086).mpr ⟨fun _ => n543, fun _ => n362⟩⟩
private theorem g1089 : G 1089 = 2 := by
  rw [grundy 1089 (by decide)]
  change mex [G 1086, G 363] = 2
  simp only [g363, g1086, mx01]
private theorem n1089 : ¬ Z 1089 := by simp [Z,g1089]
private theorem n1092 : ¬ Z 1092 :=
  fun h => ((clear 1092).mp ((zero 1092 (by decide)).mp h).2).1 (by decide) g546
private theorem n1095 : ¬ Z 1095 :=
  fun h => ((clear 1095).mp ((zero 1095 (by decide)).mp h).2).2 (by decide) g365
private theorem n1443 : ¬ Z 1443 :=
  fun h => ((clear 1443).mp ((zero 1443 (by decide)).mp h).2).2 (by decide) g481
private theorem g1446 : G 1446 = 0 :=
  (zero 1446 (by decide)).mpr ⟨n1443, (clear 1446).mpr ⟨fun _ => n723, fun _ => n482⟩⟩
private theorem g1449 : G 1449 = 2 := by
  rw [grundy 1449 (by decide)]
  change mex [G 1446, G 483] = 2
  simp only [g483, g1446, mx01]
private theorem n1449 : ¬ Z 1449 := by simp [Z,g1449]
private theorem g1451 : G 1451 = 0 :=
  (off_zero 1451 (by decide)).mpr (by decide)
private theorem mx202 : mex [2, 0, 2] = 1 := by
  apply mex_eq
  · simp
  · intro b h; simp <;> omega
private theorem g1452 : G 1452 = 1 := by
  rw [grundy 1452 (by decide)]
  change mex [G 1449, G 726, G 484] = 1
  simp only [g484, g726, g1449, mx202]
private theorem n1452 : ¬ Z 1452 := by simp [Z,g1452]
private theorem g1453 : G 1453 = 0 :=
  (off_zero 1453 (by decide)).mpr (by decide)
private theorem g1454 : G 1454 = 1 := by
  rw [grundy 1454 (by decide)]
  change mex [G 1451, G 727] = 1
  simp only [g727, g1451, mx00]
private theorem n1454 : ¬ Z 1454 := by simp [Z,g1454]
private theorem mx10 : mex [1, 0] = 2 := by
  apply mex_eq
  · simp
  · intro b h; simp <;> omega
private theorem g1455 : G 1455 = 2 := by
  rw [grundy 1455 (by decide)]
  change mex [G 1452, G 485] = 2
  simp only [g485, g1452, mx10]
private theorem n1455 : ¬ Z 1455 := by simp [Z,g1455]
private theorem g1456 : G 1456 = 2 := by
  rw [grundy 1456 (by decide)]
  change mex [G 1453, G 728] = 2
  simp only [g728, g1453, mx01]
private theorem n1456 : ¬ Z 1456 := by simp [Z,g1456]
private theorem g1457 : G 1457 = 0 :=
  (off_zero 1457 (by decide)).mpr (by decide)
private theorem g1458 : G 1458 = 0 :=
  (zero 1458 (by decide)).mpr ⟨n1455, (clear 1458).mpr ⟨fun _ => n729, fun _ => n486⟩⟩
private theorem g1459 : G 1459 = 0 :=
  (off_zero 1459 (by decide)).mpr (by decide)
private theorem g1460 : G 1460 = 2 := by
  rw [grundy 1460 (by decide)]
  change mex [G 1457, G 730] = 2
  simp only [g730, g1457, mx01]
private theorem n1460 : ¬ Z 1460 := by simp [Z,g1460]
private theorem g1461 : G 1461 = 1 := by
  rw [grundy 1461 (by decide)]
  change mex [G 1458, G 487] = 1
  simp only [g487, g1458, mx00]
private theorem n1461 : ¬ Z 1461 := by simp [Z,g1461]
private theorem n2163 : ¬ Z 2163 :=
  fun h => ((clear 2163).mp ((zero 2163 (by decide)).mp h).2).2 (by decide) g721
private theorem g2166 : G 2166 = 0 :=
  (zero 2166 (by decide)).mpr ⟨n2163, (clear 2166).mpr ⟨fun _ => n1083, fun _ => n722⟩⟩
private theorem g2169 : G 2169 = 2 := by
  rw [grundy 2169 (by decide)]
  change mex [G 2166, G 723] = 2
  simp only [g723, g2166, mx01]
private theorem n2169 : ¬ Z 2169 := by simp [Z,g2169]
private theorem g2172 : G 2172 = 1 := by
  rw [grundy 2172 (by decide)]
  change mex [G 2169, G 1086, G 724] = 1
  simp only [g724, g1086, g2169, mx202]
private theorem n2172 : ¬ Z 2172 := by simp [Z,g2172]
private theorem g2175 : G 2175 = 2 := by
  rw [grundy 2175 (by decide)]
  change mex [G 2172, G 725] = 2
  simp only [g725, g2172, mx10]
private theorem n2175 : ¬ Z 2175 := by simp [Z,g2175]
private theorem mx220 : mex [2, 2, 0] = 1 := by
  apply mex_eq
  · simp
  · intro b h; simp <;> omega
private theorem g2178 : G 2178 = 1 := by
  rw [grundy 2178 (by decide)]
  change mex [G 2175, G 1089, G 726] = 1
  simp only [g726, g1089, g2175, mx220]
private theorem n2178 : ¬ Z 2178 := by simp [Z,g2178]
private theorem g2181 : G 2181 = 2 := by
  rw [grundy 2181 (by decide)]
  change mex [G 2178, G 727] = 2
  simp only [g727, g2178, mx10]
private theorem n2181 : ¬ Z 2181 := by simp [Z,g2181]
private theorem g2184 : G 2184 = 0 :=
  (zero 2184 (by decide)).mpr ⟨n2181, (clear 2184).mpr ⟨fun _ => n1092, fun _ => n728⟩⟩
private theorem g2187 : G 2187 = 2 := by
  rw [grundy 2187 (by decide)]
  change mex [G 2184, G 729] = 2
  simp only [g729, g2184, mx01]
private theorem n2187 : ¬ Z 2187 := by simp [Z,g2187]
private theorem g2190 : G 2190 = 0 :=
  (zero 2190 (by decide)).mpr ⟨n2187, (clear 2190).mpr ⟨fun _ => n1095, fun _ => n730⟩⟩
-- Check the complete two traces, including the eighth update.
def trace (x : Nat) := (List.range 9).map fun i => guess 4357 (0,0,x) (2+3*i)
private theorem t0_0 : guess 4357 (0,0,0) 2 = 0 := by rfl
private theorem mx021 : mex [0, 2, 1] = 3 := by
  apply mex_eq
  · simp
  · intro b h; simp <;> omega
private theorem t0_1 : guess 4357 (0,0,0) 5 = 3 := by
  change mex [guess 4357 (0,0,0) 2, G 2181, G 1454] = 3
  rw [t0_0, g2181, g1454, mx021]
private theorem mx32 : mex [3, 2] = 0 := by
  rw [mex_zero]; decide
private theorem t0_2 : guess 4357 (0,0,0) 8 = 0 := by
  change mex [guess 4357 (0,0,0) 5, G 1455] = 0
  rw [t0_1, g1455, mx32]
private theorem mx002 : mex [0, 0, 2] = 1 := by
  apply mex_eq
  · simp
  · intro b h; simp <;> omega
private theorem t0_3 : guess 4357 (0,0,0) 11 = 1 := by
  change mex [guess 4357 (0,0,0) 8, G 2184, G 1456] = 1
  rw [t0_2, g2184, g1456, mx002]
private theorem t0_4 : guess 4357 (0,0,0) 14 = 2 := by
  change mex [guess 4357 (0,0,0) 11, G 1457] = 2
  rw [t0_3, g1457, mx10]
private theorem t0_5 : guess 4357 (0,0,0) 17 = 1 := by
  change mex [guess 4357 (0,0,0) 14, G 2187, G 1458] = 1
  rw [t0_4, g2187, g1458, mx220]
private theorem t0_6 : guess 4357 (0,0,0) 20 = 2 := by
  change mex [guess 4357 (0,0,0) 17, G 1459] = 2
  rw [t0_5, g1459, mx10]
private theorem t0_7 : guess 4357 (0,0,0) 23 = 1 := by
  change mex [guess 4357 (0,0,0) 20, G 2190, G 1460] = 1
  rw [t0_6, g2190, g1460, mx202]
private theorem mx11 : mex [1, 1] = 0 := by
  rw [mex_zero]; decide
private theorem t0_8 : guess 4357 (0,0,0) 26 = 0 := by
  change mex [guess 4357 (0,0,0) 23, G 1461] = 0
  rw [t0_7, g1461, mx11]
theorem trace0 : trace 0 = [0, 3, 0, 1, 2, 1, 2, 1, 0] := by
  change [guess 4357 (0,0,0) 2, guess 4357 (0,0,0) 5, guess 4357 (0,0,0) 8, guess 4357 (0,0,0) 11, guess 4357 (0,0,0) 14, guess 4357 (0,0,0) 17, guess 4357 (0,0,0) 20, guess 4357 (0,0,0) 23, guess 4357 (0,0,0) 26] = _
  rw [t0_0, t0_1, t0_2, t0_3, t0_4, t0_5, t0_6, t0_7, t0_8]
private theorem t1_0 : guess 4357 (0,0,1) 2 = 1 := by rfl
private theorem mx121 : mex [1, 2, 1] = 0 := by
  rw [mex_zero]; decide
private theorem t1_1 : guess 4357 (0,0,1) 5 = 0 := by
  change mex [guess 4357 (0,0,1) 2, G 2181, G 1454] = 0
  rw [t1_0, g2181, g1454, mx121]
private theorem t1_2 : guess 4357 (0,0,1) 8 = 1 := by
  change mex [guess 4357 (0,0,1) 5, G 1455] = 1
  rw [t1_1, g1455, mx02]
private theorem mx102 : mex [1, 0, 2] = 3 := by
  apply mex_eq
  · simp
  · intro b h; simp <;> omega
private theorem t1_3 : guess 4357 (0,0,1) 11 = 3 := by
  change mex [guess 4357 (0,0,1) 8, G 2184, G 1456] = 3
  rw [t1_2, g2184, g1456, mx102]
private theorem mx30 : mex [3, 0] = 1 := by
  apply mex_eq
  · simp
  · intro b h; simp <;> omega
private theorem t1_4 : guess 4357 (0,0,1) 14 = 1 := by
  change mex [guess 4357 (0,0,1) 11, G 1457] = 1
  rw [t1_3, g1457, mx30]
private theorem mx120 : mex [1, 2, 0] = 3 := by
  apply mex_eq
  · simp
  · intro b h; simp <;> omega
private theorem t1_5 : guess 4357 (0,0,1) 17 = 3 := by
  change mex [guess 4357 (0,0,1) 14, G 2187, G 1458] = 3
  rw [t1_4, g2187, g1458, mx120]
private theorem t1_6 : guess 4357 (0,0,1) 20 = 1 := by
  change mex [guess 4357 (0,0,1) 17, G 1459] = 1
  rw [t1_5, g1459, mx30]
private theorem t1_7 : guess 4357 (0,0,1) 23 = 3 := by
  change mex [guess 4357 (0,0,1) 20, G 2190, G 1460] = 3
  rw [t1_6, g2190, g1460, mx102]
private theorem mx31 : mex [3, 1] = 0 := by
  rw [mex_zero]; decide
private theorem t1_8 : guess 4357 (0,0,1) 26 = 0 := by
  change mex [guess 4357 (0,0,1) 23, G 1461] = 0
  rw [t1_7, g1461, mx31]
theorem trace1 : trace 1 = [1, 0, 1, 3, 1, 3, 1, 3, 0] := by
  change [guess 4357 (0,0,1) 2, guess 4357 (0,0,1) 5, guess 4357 (0,0,1) 8, guess 4357 (0,0,1) 11, guess 4357 (0,0,1) 14, guess 4357 (0,0,1) 17, guess 4357 (0,0,1) 20, guess 4357 (0,0,1) 23, guess 4357 (0,0,1) 26] = _
  rw [t1_0, t1_1, t1_2, t1_3, t1_4, t1_5, t1_6, t1_7, t1_8]

theorem witness : guess 4357 (0,0,0) 23 = 1 ∧ guess 4357 (0,0,1) 23 = 3 :=
  ⟨t0_7,t1_7⟩
end IMark24
namespace IMark24

-- As in the authors' ancillary program, count each legal move.
def degree (m : Nat) : Nat :=
  if m = 0 then 0 else (if 3 ≤ m then 1 else 0) +
    (if m%2 = 0 then 1 else 0) + (if m%3 = 0 then 1 else 0)

def Legal (n : Nat) (p : Seed) :=
  p.1 ≤ degree n ∧ p.2.1 ≤ degree (n+1) ∧ p.2.2 ≤ degree (n+2)

def Agree (n : Nat) (p q : Seed) (c : Nat) :=
  guess n p c = guess n q c ∧
  guess n p (c+1) = guess n q (c+1) ∧
  guess n p (c+2) = guess n q (c+2)

def Uniform (c : Nat) : Prop :=
  3 ≤ c ∧ ∀ (n : Nat) (p q : Seed), Legal n p → Legal n q → Agree n p q c

theorem agreement_persists {n c : Nat} {p q : Seed} (e : Agree n p q c)
    (u : Nat) (hu : c ≤ u) : guess n p u = guess n q u := by
  by_cases h : u%3 = c%3
  · exact persist e.1 u hu h
  by_cases j : u%3 = (c+1)%3
  · exact persist e.2.1 u (by omega) j
  exact persist e.2.2 u (by omega) (by omega)

theorem legal_witness : Legal 4357 (0,0,0) ∧ Legal 4357 (0,0,1) := by
  unfold Legal
  decide

theorem exact24 (c : Nat) : Uniform c ↔ 24 ≤ c := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro small
    have e := h.2 4357 _ _ legal_witness.1 legal_witness.2
    have bad := agreement_persists e 23 (by omega)
    rw [witness.1,witness.2] at bad
    contradiction
  · intro h
    exact ⟨by omega, fun n p q _ _ =>
      ⟨sync n p q c h, sync n p q (c+1) (by omega), sync n p q (c+2) (by omega)⟩⟩

def trueSeed (n : Nat) : Seed := (G n,G (n+1),G (n+2))

theorem actual (n t : Nat) : guess n (trueSeed n) t = G (n+t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | v+3 =>
      rw [guess,ih v (by omega),grundy (n+(v+3)) (by omega),
        show n+(v+3)-3=n+v by omega]

theorem convergence (n : Nat) (p : Seed) (t : Nat) (h : 24 ≤ t) :
    guess n p t = G (n+t) :=
  (sync n p (trueSeed n) t h).trans (actual n t)

#check exact24
#check convergence
#check legal_witness
#check witness
#check trace0
#check trace1
#print axioms special
#print axioms sync
#print axioms legal_witness
#print axioms trace0
#print axioms trace1
#print axioms witness
#print axioms exact24
#print axioms convergence
end IMark24
