import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Real.Basic

/-!
An integer single-path linear-constraint loop is a finite list of inequalities
on the old and new state. The two coefficient vectors of a row are the two
column blocks of its matrix. The iteration count is not a state coordinate.
-/
namespace ShortestLoop

abbrev State (n : ℕ) := Fin n → ℤ
abbrev Row (n : ℕ) := State n × State n × ℤ
abbrev Loop (n : ℕ) := List (Row n)

variable {n d m k : ℕ}

def Step (R : Loop n) (s t : State n) : Prop :=
  ∀ a ∈ R, (∑ i, a.1 i * s i) + (∑ i, a.2.1 i * t i) ≤ a.2.2

def Cycle (R : Loop n) (k : ℕ) : Prop :=
  0 < k ∧ ∃ w : ℕ → State n, w k = w 0 ∧ ∀ i < k, Step R (w i) (w (i + 1))

def BoundedAt (n : ℕ) : Prop :=
  ∃ b : ℕ, ∀ R : Loop n, (∃ k, Cycle R k) → ∃ k ≤ b, Cycle R k

def pair (d : ℕ) (x y : ℤ) : State (d+2) :=
  Fin.cases x (Fin.cases y fun _ => 0)

def row (d : ℕ) (a b c e z : ℤ) : Row (d+2) := (pair d a b, pair d c e, z)

def skeleton (d m : ℕ) : Loop (d+2) :=
  [row d (-1) 0 1 m 1, row d 1 0 (-1) (-(m:ℤ)) (-1)]

def counter (d m : ℕ) : Loop (d+2) :=
  [row d (-1) 0 0 0 0, row d 1 0 0 0 (m-1:ℤ),
   row d (-1) (-(m:ℤ)) 0 0 (-1), row d 1 m 0 0 m,
   row d 0 0 (-1) 0 0, row d 0 0 1 0 (m-1:ℤ)] ++ skeleton d m

def Valid (m : ℕ) (s : State (d+2)) : Prop :=
  0 ≤ s 0 ∧ s 0 < m ∧ 1 ≤ s 0 + m * s 1 ∧ s 0 + m * s 1 ≤ m

def Advance (m : ℕ) (s t : State (d+2)) : Prop :=
  t 0 + m * t 1 = s 0 + 1

theorem dot_pair (a b : ℤ) (s : State (d+2)) :
    (∑ i, pair d a b i * s i) = a*s 0 + b*s 1 := by
  simp [Fin.sum_univ_succ, pair]

theorem skeleton_iff (s t : State (d+2)) :
    Step (skeleton d m) s t ↔ Advance m s t := by
  simp [Step, skeleton, row, dot_pair, Advance]
  omega

theorem counter_iff (s t : State (d+2)) :
    Step (counter d m) s t ↔ Valid m s ∧ Valid m t ∧ Advance m s t := by
  simp [Step, counter, skeleton, row, dot_pair, Advance, Valid]
  omega

theorem integral_balance (w : ℕ → State (d+2)) (k : ℕ)
    (ht : ∀ i < k, Advance m (w i) (w (i+1))) :
    w k 0 + m * (∑ i ∈ Finset.range k, w (i+1) 1) = w 0 0 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih fun i hi => ht i (by omega)
    have hlast := ht k (by omega)
    unfold Advance at hlast
    rw [Finset.sum_range_succ, Int.natCast_succ, mul_add]
    omega

theorem return_dvd {w : ℕ → State (d+2)} (hw : w k = w 0)
    (ht : ∀ i < k, Advance m (w i) (w (i+1))) : m ∣ k := by
  have H := integral_balance w k ht
  rw [hw] at H
  have dk : (m:ℤ) ∣ (k:ℤ) := ⟨∑ i ∈ Finset.range k, w (i+1) 1, by omega⟩
  exact_mod_cast dk

def mark (d x : ℕ) : State (d+2) := pair d x (if x = 0 then 1 else 0)
def orbit (d m i : ℕ) := mark d (i % m)

@[simp] theorem mark_zero (x : ℕ) : mark d x 0 = x := by simp [mark, pair]
@[simp] theorem mark_one (x : ℕ) : mark d x 1 = if x = 0 then 1 else 0 := by
  rw [show (1 : Fin (d+2)) = (0:Fin (d+1)).succ by rfl]
  simp only [mark,pair,Fin.cases_succ,Fin.cases_zero]

theorem mark_valid (x : ℕ) (hx : x < m) : Valid m (mark d x) := by
  by_cases h : x = 0
  · simp [Valid, h]
    omega
  · simp [Valid, h]
    omega

theorem wrap (hm : 0 < m) (i : ℕ) :
    Advance m (orbit d m i) (orbit d m (i+1)) := by
  have hi := Nat.mod_lt i hm
  unfold Advance orbit
  rw [← Nat.mod_add_mod i m 1]
  rcases lt_or_eq_of_le (show i % m + 1 ≤ m by omega) with h | h
  · rw [Nat.mod_eq_of_lt h]
    simp
  · rw [h, Nat.mod_self]
    simp
    omega

theorem steps (hm : 0 < m) (i : ℕ) :
    Step (counter d m) (orbit d m i) (orbit d m (i+1)) :=
  (counter_iff _ _).mpr ⟨mark_valid _ (Nat.mod_lt i hm),
    mark_valid _ (Nat.mod_lt _ hm), wrap hm _⟩

theorem embed {s t : State (d+2)} (hs : Step (counter d m) s t) :
    Step (skeleton d m) s t :=
  (skeleton_iff _ _).mpr ((counter_iff _ _).mp hs).2.2

theorem spectrum (hm : 0 < m) :
    Cycle (counter d m) k ↔ 0 < k ∧ m ∣ k := by
  constructor
  · rintro ⟨hk,w,hw,ht⟩
    exact ⟨hk,return_dvd hw fun i hi => ((counter_iff _ _).mp (ht i hi)).2.2⟩
  · rintro ⟨hk,hk'⟩
    exact ⟨hk,orbit d m, by simp [orbit, Nat.mod_eq_zero_of_dvd hk'], fun i _ => steps hm i⟩

theorem skeleton_spectrum (hm : 0 < m) :
    Cycle (skeleton d m) k ↔ 0 < k ∧ m ∣ k := by
  constructor
  · rintro ⟨hk,w,hw,ht⟩
    exact ⟨hk,return_dvd hw fun i hi => (skeleton_iff _ _).mp (ht i hi)⟩
  · intro h
    obtain ⟨hk,w,hw,ht⟩ := (spectrum (d:=d) hm).mpr h
    exact ⟨hk,w,hw,fun i hi => embed (ht i hi)⟩

theorem unbounded (d : ℕ) : ¬ BoundedAt (d+2) := by
  rintro ⟨b,hb⟩
  have p := Nat.succ_pos b
  have cy : Cycle (counter d (b+1)) (b+1) := (spectrum p).mpr ⟨p,dvd_refl _⟩
  obtain ⟨k, hk, hcy⟩ := hb _ ⟨_,cy⟩
  obtain ⟨kpos,d⟩ := (spectrum p).mp hcy
  have := Nat.le_of_dvd kpos d
  omega

theorem question12 : ¬ ∀ n : ℕ, BoundedAt n := fun h => unbounded 0 (h 2)

/- In the following results the dimension really is two; padding coordinates
are free and are used only for the unbounded-period conclusion. -/
private theorem same_first {s t : State 2} (hs : Valid m s) (ht : Valid m t)
    (e : s 0 = t 0) : s = t := by
  rcases hs with ⟨_,_,hs1,hs2⟩
  rcases ht with ⟨_,_,ht1,ht2⟩
  have h : s 1 = t 1 := by
    rcases lt_trichotomy (s 1) (t 1) with h|h|h
    · have hle := mul_le_mul_of_nonneg_left (show s 1 + 1 ≤ t 1 by omega)
        (show (0:ℤ) ≤ m by omega)
      rw [mul_add, mul_one] at hle
      omega
    · exact h
    · have hle := mul_le_mul_of_nonneg_left (show t 1 + 1 ≤ s 1 by omega)
        (show (0:ℤ) ≤ m by omega)
      rw [mul_add, mul_one] at hle
      omega
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl
  · exact e
  · exact h

theorem deterministic {s t u : State 2}
    (ht : Step (counter 0 m) s t) (hu : Step (counter 0 m) s u) : t = u := by
  obtain ⟨_,vt,et⟩ := (counter_iff _ _).mp ht
  obtain ⟨_,vu,eu⟩ := (counter_iff _ _).mp hu
  apply same_first vt vu
  unfold Advance at et eu
  obtain ⟨at0,at1,_⟩ := vt
  obtain ⟨au0,au1,_⟩ := vu
  rcases lt_trichotomy (t 1) (u 1) with h|h|h
  · have hle := mul_le_mul_of_nonneg_left (show t 1 + 1 ≤ u 1 by omega)
      (show (0:ℤ) ≤ m by omega)
    rw [mul_add, mul_one] at hle
    omega
  · rw [h] at et
    omega
  · have hle := mul_le_mul_of_nonneg_left (show u 1 + 1 ≤ t 1 by omega)
      (show (0:ℤ) ≤ m by omega)
    rw [mul_add, mul_one] at hle
    omega

theorem on_cycle (s : State 2) :
    Valid m s ↔ ∃ i < m, orbit 0 m i = s := by
  constructor
  · intro hs
    have hlo := hs.1
    have hhi := hs.2.1
    have hx : (s 0).toNat < m := by omega
    refine ⟨_,hx,?_⟩
    rw [orbit,Nat.mod_eq_of_lt hx]
    apply same_first (mark_valid _ hx) hs
    rw [mark_zero]
    omega
  · rintro ⟨i,hi,rfl⟩
    rw [orbit,Nat.mod_eq_of_lt hi]
    exact mark_valid _ hi

theorem edges (s t : State 2) :
    Step (counter 0 m) s t ↔
      ∃ i < m, orbit 0 m i = s ∧ orbit 0 m (i+1) = t := by
  constructor
  · intro hst
    obtain ⟨i,hi,rfl⟩ := (on_cycle s).mp ((counter_iff _ _).mp hst).1
    exact ⟨i,hi,rfl,deterministic (steps (by omega) _) hst⟩
  · rintro ⟨i,hi,rfl,rfl⟩
    exact steps (by omega) _

theorem distinct {i j : ℕ} (hi : i < m) (hj : j < m)
    (h : orbit 0 m i = orbit 0 m j) : i = j := by
  have eq := congrFun h 0
  rw [orbit, orbit,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,mark_zero,mark_zero] at eq
  omega

theorem empty_dimension : ∀ R : Loop 0, (∃ k, Cycle R k) → Cycle R 1 := by
  rintro R ⟨k,hk,w,_,ht⟩
  have eq : ∀ u v : State 0, u = v := fun _ _ => funext fun i => i.elim0
  refine ⟨by decide, fun _ => w 0, rfl, fun _ _ => ?_⟩
  have h := ht 0 hk
  rw [eq (w (0+1)) (w 0)] at h
  exact h

def flip : Loop 1 :=
  [(fun _ => 1,fun _ => 1,1),(fun _ => -1,fun _ => -1,-1)]

theorem flip_iff (s t : State 1) : Step flip s t ↔ s 0 + t 0 = 1 := by
  simp [Step,flip]
  omega

theorem one_sharp : Cycle flip 2 ∧ ¬ Cycle flip 1 := by
  constructor
  · refine ⟨by decide, fun i _ => if i = 1 then 1 else 0,rfl,?_⟩
    intro i hi
    rw [flip_iff]
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl|rfl <;> decide
  · rintro ⟨_,w,hw,ht⟩
    have h := (flip_iff _ _).mp (ht 0 (by decide))
    rw [show 0+1 = (1:ℕ) from rfl,hw] at h
    omega

/- One inequality can never force a nontrivial shortest period: if there
is no diagonal step, its next-state linear form strictly decreases. -/
theorem one_row (a : Row n) (hc : Cycle [a] k) : Cycle [a] 1 := by
  obtain ⟨hk,w,hw,ht⟩ := hc
  by_contra bad
  let v (i : ℕ) := ∑ j, a.2.1 j * w i j
  have dec (i : ℕ) (hi : i < k) : v (i+1) < v i := by
    have hstep := ht i hi a (by simp)
    by_contra! hle
    apply bad
    refine ⟨by decide, fun _ => w i,rfl,?_⟩
    intro t _ b hb
    obtain rfl : b = a := by simpa using hb
    dsimp only [v] at hle
    exact le_trans (add_le_add (le_refl _) hle) hstep
  have dist (i : ℕ) (hi : i ≤ k) : v i + i ≤ v 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := dec i hi
      have e := ih (by omega)
      omega
  have h := dist k (le_refl _)
  have eq : v k = v 0 := by simp only [v,hw]
  omega

theorem at_most_one_row {R : Loop n} (hr : R.length ≤ 1)
    (hc : Cycle R k) : Cycle R 1 := by
  match R with
  | [] => exact ⟨by decide, fun _ _ => 0,rfl,by simp [Step]⟩
  | [a] => exact one_row a hc
  | _::_::_ => simp at hr

theorem two_rows_no_bound (d b : ℕ) :
    ∃ R : Loop (d+2), R.length = 2 ∧ Cycle R (b+1) ∧
      ∀ k, Cycle R k → b < k := by
  have p := Nat.succ_pos b
  refine ⟨skeleton d (b+1),rfl,(skeleton_spectrum p).mpr ⟨p,dvd_refl _⟩,?_⟩
  intro k h
  obtain ⟨kp,div⟩ := (skeleton_spectrum p).mp h
  exact Nat.le_of_dvd kp div

/- Integer-preserving strict thickening: replace each u ≤ b by 2u ≤ 2b+1.
In particular each surviving integer edge satisfies every row strictly. -/
def thicken (a : Row n) : Row n :=
  (fun i => 2*a.1 i, fun i => 2*a.2.1 i, 2*a.2.2+1)

theorem thicken_iff {R : Loop n} (s t : State n) :
    Step (R.map thicken) s t ↔ Step R s t := by
  simp only [Step, List.forall_mem_map, thicken, mul_assoc, ← Finset.mul_sum]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  omega

theorem thicken_strict {R : Loop n} (s t : State n) (h : Step R s t)
    (a : Row n) (ha : a ∈ R) :
    (∑ i, (thicken a).1 i * s i) + (∑ i, (thicken a).2.1 i * t i)
      < (thicken a).2.2 := by
  simp only [thicken,mul_assoc, ← Finset.mul_sum]
  have := h a ha
  omega

theorem thicken_cycles (R : Loop n) :
    Cycle (R.map thicken) k ↔ Cycle R k := by
  simp only [Cycle, thicken_iff]

/- Five facets suffice in dimension four. Here m = c+3 and c ≥ 1. -/
def five (c : ℕ) : Loop 2 :=
  [row 0 (-1) (-1) 0 ((c:ℤ)+1) (-1), row 0 0 (-1) 0 0 0,
   row 0 0 0 0 (-1) 0, row 0 1 0 (-1) (-((c:ℤ)+3)) (-1),
   row 0 (-(c:ℤ)) ((c:ℤ)+1) ((c:ℤ)+1) (((c:ℤ)+1)*((c:ℤ)+3)-1) (2*(c:ℤ)+2)]

def p (c : ℕ) (s t : State 2) : ℤ := s 0 + s 1 - ((c:ℤ)+1)*t 1 - 1
def h (c : ℕ) (s t : State 2) : ℤ := t 0 + ((c:ℤ)+3)*t 1 - s 0 - 1

def Shape (c : ℕ) (s t : State 2) : Prop :=
  0 ≤ p c s t ∧ 0 ≤ s 1 ∧ 0 ≤ t 1 ∧ 0 ≤ h c s t ∧
  p c s t + c*(s 1 + t 1) + ((c:ℤ)+1)*h c s t ≤ c

theorem five_rows (c : ℕ) (s t : State 2) : Step (five c) s t ↔ Shape c s t := by
  have eq : p c s t + c*(s 1 + t 1) + ((c:ℤ)+1)*h c s t =
      -(c:ℤ)*s 0 + ((c:ℤ)+1)*s 1 +
      (((c:ℤ)+1)*t 0 + (((c:ℤ)+1)*((c:ℤ)+3)-1)*t 1) - c - 2 := by
    unfold p h
    ring
  unfold Shape
  rw [eq]
  simp only [Step, five, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, row, dot_pair, p, h,
    zero_mul, one_mul, neg_mul, zero_add, add_zero]
  omega

private theorem bit {m : ℕ} {s : State 2} (v : Valid m s) : s 1 = 0 ∨ s 1 = 1 := by
  obtain ⟨h0,h1,h2,h3⟩ := v
  have hm : (0:ℤ) ≤ m := by omega
  by_contra bad
  rcases (show s 1 ≤ -1 ∨ 2 ≤ s 1 by omega) with h|h
  · have := mul_le_mul_of_nonneg_left h hm
    rw [mul_neg_one] at this
    omega
  · have := mul_le_mul_of_nonneg_left h hm
    rw [mul_two] at this
    omega

theorem five_edges {c : ℕ} (hc : 0 < c) (s t : State 2) :
    Step (five c) s t ↔ Step (counter 0 (c+3)) s t := by
  rw [five_rows,counter_iff]
  have cp : (0:ℤ) < c := by omega
  constructor
  · rintro ⟨hp,hq,hr,hh,hs⟩
    have w := mul_nonneg cp.le (add_nonneg hq hr)
    have e : h c s t = 0 := by
      by_contra bad
      have hh1 : (1:ℤ) ≤ h c s t := by omega
      have ha := mul_le_mul_of_nonneg_left hh1 (show (0:ℤ) ≤ c+1 by omega)
      rw [mul_one] at ha
      omega
    rw [e,mul_zero] at hs
    have b : s 1 + t 1 ≤ 1 := by
      by_contra bad
      have ha := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ s 1 + t 1 by omega) cp.le
      rw [mul_two] at ha
      omega
    unfold Valid Advance
    unfold p at hp hs
    unfold h at e
    rcases (show s 1 = 0 ∨ s 1 = 1 by omega) with bs|bs <;>
      rcases (show t 1 = 0 ∨ t 1 = 1 by omega) with bt|bt <;>
      simp only [bs,bt,mul_zero,mul_one,zero_add,add_zero,Nat.cast_add,Nat.cast_ofNat] at * <;>
      omega
  · rintro ⟨vs,vt,he⟩
    have bs := bit vs
    have bt := bit vt
    have ee : h c s t = 0 := by
      unfold h
      unfold Advance at he
      push_cast at he
      omega
    unfold Shape
    rw [ee,mul_zero]
    unfold Valid at vs vt
    unfold Advance at he
    unfold p
    rcases bs with bs|bs <;> rcases bt with bt|bt <;>
      simp only [bs,bt,mul_zero,mul_one,zero_add,add_zero,Nat.cast_add,Nat.cast_ofNat] at * <;>
      omega

theorem five_spectrum {c : ℕ} (hc : 0 < c) :
    Cycle (five c) k ↔ 0 < k ∧ c+3 ∣ k := by
  rw [← spectrum (d:=0) (m:=c+3) (by omega)]
  simp only [Cycle, five_edges hc]

/- A nonempty intersection of at most four half-spaces in four dimensions
contains a nonconstant ray. Missing rows may be padded with 0 ≤ 0. -/
abbrev Space := Fin 4 → ℝ

theorem four_rows_ray (L : Space →ₗ[ℝ] Space) (b x : Space)
    (hx : ∀ i, L x i ≤ b i) :
    ∃ v : Space, v ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → ∀ i, L (x + t • v) i ≤ b i := by
  have gain : ∃ v : Space, v ≠ 0 ∧ ∀ i, L v i ≤ 0 := by
    by_cases hi : Function.Injective L
    · obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hi (fun _ => -(1:ℝ))
      refine ⟨v,?_,?_⟩
      · intro he
        rw [he,map_zero] at hv
        have h0 := congrFun hv 0
        simp at h0
      · rw [hv]
        simp
    · unfold Function.Injective at hi
      push Not at hi
      obtain ⟨v,w,hvw,hne⟩ := hi
      refine ⟨v - w,sub_ne_zero.mpr hne,?_⟩
      simp [hvw]
  obtain ⟨v,hv,hg⟩ := gain
  refine ⟨v,hv,?_⟩
  intro t ht i
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (hg i))).trans (hx i)

/- Shift by a margin e in every transformed row. For e=0 this is the
original simplex; e=1/2 is its lattice-preserving enlargement. -/
theorem shifted_bound {c e u v w z : ℝ} (hc : 1 ≤ c) (_hu : -e ≤ u)
    (hv : -e ≤ v) (hw : -e ≤ w) (hz : -e ≤ z)
    (hs : u + c*(v+w) + (c+1)*z ≤ c+e) :
    u+e + (v+e) + (w+e) + (z+e) ≤ c + (3*c+3)*e := by
  have hcv : 0 ≤ (c-1) * (v+e) := mul_nonneg (by linarith) (by linarith)
  have hcw : 0 ≤ (c-1) * (w+e) := mul_nonneg (by linarith) (by linarith)
  have hcz : 0 ≤ c * (z+e) := mul_nonneg (by linarith) (by linarith)
  linarith only [hs,hcv,hcw,hcz]

/- The change of variables is an affine bijection over every commutative
ring. The same inverse works over the integers and the reals. -/
def transform {R : Type*} [CommRing R] (c : R) (a : R × R × R × R) : R × R × R × R :=
  let (x,y,u,v) := a
  (x+y-(c+1)*v-1,y,v,u+(c+3)*v-x-1)

def backward {R : Type*} [CommRing R] (c : R) (a : R × R × R × R) : R × R × R × R :=
  let (p,q,r,h) := a
  (p-q+(c+1)*r+1,q,h+p-q-2*r+2,r)

theorem left_inverse {R : Type*} [CommRing R] (c : R) :
    Function.LeftInverse (backward c) (transform c) := by
  rintro ⟨x,y,u,v⟩
  simp only [backward,transform,Prod.mk.injEq]
  refine ⟨by ring,trivial,by ring,trivial⟩

theorem right_inverse {R : Type*} [CommRing R] (c : R) :
    Function.RightInverse (backward c) (transform c) := by
  rintro ⟨p,q,r,h⟩
  simp only [backward,transform,Prod.mk.injEq]
  refine ⟨by ring,trivial,trivial,by ring⟩

theorem shifted_simplex (c e x y u v : ℝ) :
    let (p,q,r,h) := transform c (x,y,u,v)
    (-x-y+(c+1)*v ≤ -1+e ∧ -y ≤ e ∧ -v ≤ e ∧ x-u-(c+3)*v ≤ -1+e ∧
     -c*x+(c+1)*y+(c+1)*u+((c+1)*(c+3)-1)*v ≤ 2*c+2+e) ↔
    (0 ≤ p+e ∧ 0 ≤ q+e ∧ 0 ≤ r+e ∧ 0 ≤ h+e ∧
      (p+e) + c*((q+e)+(r+e)) + (c+1)*(h+e) ≤ c+(3*c+3)*e) := by
  simp only [transform]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))) <;>
    constructor <;> intro h <;> linarith only [h]

end ShortestLoop

#print axioms ShortestLoop.dot_pair
#print axioms ShortestLoop.skeleton_iff
#print axioms ShortestLoop.counter_iff
#print axioms ShortestLoop.integral_balance
#print axioms ShortestLoop.return_dvd
#print axioms ShortestLoop.mark_zero
#print axioms ShortestLoop.mark_one
#print axioms ShortestLoop.mark_valid
#print axioms ShortestLoop.wrap
#print axioms ShortestLoop.steps
#print axioms ShortestLoop.embed
#print axioms ShortestLoop.spectrum
#print axioms ShortestLoop.skeleton_spectrum
#print axioms ShortestLoop.unbounded
#print axioms ShortestLoop.question12
#print axioms ShortestLoop.deterministic
#print axioms ShortestLoop.on_cycle
#print axioms ShortestLoop.edges
#print axioms ShortestLoop.distinct
#print axioms ShortestLoop.empty_dimension
#print axioms ShortestLoop.flip_iff
#print axioms ShortestLoop.one_sharp
#print axioms ShortestLoop.one_row
#print axioms ShortestLoop.at_most_one_row
#print axioms ShortestLoop.two_rows_no_bound
#print axioms ShortestLoop.thicken_iff
#print axioms ShortestLoop.thicken_strict
#print axioms ShortestLoop.thicken_cycles
#print axioms ShortestLoop.five_rows
#print axioms ShortestLoop.five_edges
#print axioms ShortestLoop.five_spectrum
#print axioms ShortestLoop.four_rows_ray
#print axioms ShortestLoop.shifted_bound
#print axioms ShortestLoop.left_inverse
#print axioms ShortestLoop.right_inverse
#print axioms ShortestLoop.shifted_simplex
