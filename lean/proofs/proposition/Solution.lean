import Target
import Mathlib.Tactic

/-!
Strict moves are linear: the vertex `i` goes to `c + l (P i - c)`, where `c` is the mean of the other
vertices. Words of eight such moves of two vertices add to one vertex any multiple of the difference
of two others. So a vertex can go anywhere as soon as three others are not collinear, and the
vertices can be put one after another on a regular polygon.
-/

/-- The cross product that detects collinear points. -/
def crossOf (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Reachability by finitely many moves. -/
def Walk {n : ℕ} (p : Bool) : ToppPolygon n → ToppPolygon n → Prop :=
  Relation.ReflTransGen (toppCentroidMove p)

theorem Walk.seq {n : ℕ} {p : Bool} {P Q : ToppPolygon n} (h : Walk p P Q) :
    ∃ (m : ℕ) (F : ℕ → ToppPolygon n), F 0 = P ∧ F m = Q ∧
      ∀ k < m, toppCentroidMove p (F k) (F (k + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => Q, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | @head P1 P2 h1 _ ih =>
    obtain ⟨m, F, f0, fm, hF⟩ := ih
    refine ⟨m + 1, fun k => Nat.casesOn k P1 F, rfl, fm, ?_⟩
    intro k hk
    cases k with
    | zero => show toppCentroidMove p P1 (F 0); rw [f0]; exact h1
    | succ k => exact hF k (by omega)

theorem Walk.weaken {n : ℕ} {P Q : ToppPolygon n} (h : Walk false P Q) : Walk true P Q := by
  refine Relation.ReflTransGen.mono ?_ P Q h
  rintro A B ⟨i, h1, h2⟩
  refine ⟨i, h1, ?_⟩
  rcases h2 with h2 | ⟨h2, _⟩
  · exact Or.inl h2
  · exact absurd h2 Bool.false_ne_true

theorem sum_update_fst {n : ℕ} (P : ToppPolygon n) (i : Fin n) (u : ℝ × ℝ) :
    ∑ l, (Function.update P i u l).1 = ∑ l, (P l).1 + (u.1 - (P i).1) := by
  have h1 : ∑ l, ((Function.update P i u l).1 - (P l).1) = u.1 - (P i).1 := by
    rw [Finset.sum_eq_single i]
    · rw [Function.update_self]
    · intro j _ hj
      rw [Function.update_of_ne hj, sub_self]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [Finset.sum_sub_distrib] at h1
  linarith

theorem sum_update_snd {n : ℕ} (P : ToppPolygon n) (i : Fin n) (u : ℝ × ℝ) :
    ∑ l, (Function.update P i u l).2 = ∑ l, (P l).2 + (u.2 - (P i).2) := by
  have h1 : ∑ l, ((Function.update P i u l).2 - (P l).2) = u.2 - (P i).2 := by
    rw [Finset.sum_eq_single i]
    · rw [Function.update_self]
    · intro j _ hj
      rw [Function.update_of_ne hj, sub_self]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [Finset.sum_sub_distrib] at h1
  linarith

/-- The polygon `P` with the vertices `i` and `j` put at `u` and `v`. -/
def duo {n : ℕ} (P : ToppPolygon n) (i j : Fin n) (u v : ℝ × ℝ) : ToppPolygon n :=
  Function.update (Function.update P i u) j v

theorem duo_swap {n : ℕ} (P : ToppPolygon n) {i j : Fin n} (hij : i ≠ j) (u v : ℝ × ℝ) :
    duo P i j u v = duo P j i v u := by
  unfold duo
  exact Function.update_comm hij u v P

theorem duo_fst {n : ℕ} (P : ToppPolygon n) {i j : Fin n} (hij : i ≠ j) (u v : ℝ × ℝ) :
    duo P i j u v i = u := by
  rw [duo, Function.update_of_ne hij, Function.update_self]

theorem duo_other {n : ℕ} (P : ToppPolygon n) {i j l : Fin n} (hl : l ≠ i) (u u' v : ℝ × ℝ) :
    duo P i j u v l = duo P i j u' v l := by
  by_cases h : l = j
  · subst h
    simp [duo]
  · simp [duo, hl, h]

/-- The mean of the vertices other than `i` and `j`. -/
noncomputable def restMean {n : ℕ} (P : ToppPolygon n) (i j : Fin n) : ℝ × ℝ :=
  ((∑ l, (P l).1 - (P i).1 - (P j).1) / ((n : ℝ) - 2),
   (∑ l, (P l).2 - (P i).2 - (P j).2) / ((n : ℝ) - 2))

theorem restMean_swap {n : ℕ} (P : ToppPolygon n) (i j : Fin n) :
    restMean P i j = restMean P j i := by
  simp only [restMean]
  congr 2 <;> ring

/-- The pair `i, j` at the positions `x, y` relative to the mean of the others. -/
noncomputable def pairAt {n : ℕ} (P : ToppPolygon n) (i j : Fin n) (x y : ℝ × ℝ) :
    ToppPolygon n := duo P i j (restMean P i j + x) (restMean P i j + y)

theorem pairAt_swap {n : ℕ} (P : ToppPolygon n) {i j : Fin n} (hij : i ≠ j) (x y : ℝ × ℝ) :
    pairAt P i j x y = pairAt P j i y x := by
  rw [pairAt, pairAt, duo_swap P hij, restMean_swap]

/-- One strict move of the first vertex of the pair. -/
theorem pair_step {n : ℕ} (hn : 3 ≤ n) (P : ToppPolygon n) {i j : Fin n} (hij : i ≠ j)
    (x y : ℝ × ℝ) (l : ℝ) :
    Walk false (pairAt P i j x y)
      (pairAt P i j (l • x + ((1 - l) / ((n : ℝ) - 1)) • y) y) := by
  apply Relation.ReflTransGen.single
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  refine ⟨i, fun k hk => duo_other P hk _ _ _, Or.inl ⟨(1 - l) * n / (n - 1), ?_⟩⟩
  rw [pairAt, pairAt, duo_fst P hij, duo_fst P hij]
  have e1 : ∑ k, (duo P i j (restMean P i j + x) (restMean P i j + y) k).1 =
      n * (restMean P i j).1 + x.1 + y.1 := by
    rw [duo, sum_update_fst, sum_update_fst, Function.update_of_ne hij.symm]
    simp only [restMean, Prod.fst_add]
    field_simp
    ring
  have e2 : ∑ k, (duo P i j (restMean P i j + x) (restMean P i j + y) k).2 =
      n * (restMean P i j).2 + x.2 + y.2 := by
    rw [duo, sum_update_snd, sum_update_snd, Function.update_of_ne hij.symm]
    simp only [restMean, Prod.snd_add]
    field_simp
    ring
  rw [toppVertexCentroid, e1, e2]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    field_simp
    ring

theorem pair_step' {n : ℕ} (hn : 3 ≤ n) (P : ToppPolygon n) {i j : Fin n} (hij : i ≠ j)
    (x y : ℝ × ℝ) (l : ℝ) :
    Walk false (pairAt P i j x y)
      (pairAt P i j x (l • y + ((1 - l) / ((n : ℝ) - 1)) • x)) := by
  rw [pairAt_swap P hij, pairAt_swap P hij]
  exact pair_step hn P hij.symm y x l

/-- Three moves reflect the second vertex of the pair and shear the first one. -/
theorem pair_flip {n : ℕ} (hn : 3 ≤ n) (P : ToppPolygon n) {i j : Fin n} (hij : i ≠ j)
    (x y : ℝ × ℝ) :
    Walk false (pairAt P i j x y)
      (pairAt P i j (x - (2 * (((n : ℝ) - 1) ^ 2 - 1) / (n - 1)) • y) (-y)) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : ((n : ℝ) - 1) ^ 2 - 1 ≠ 0 := by nlinarith
  have s1 := pair_step' hn P hij x y (-(((n : ℝ) - 1) ^ 2 - 1))
  set y1 := (-(((n : ℝ) - 1) ^ 2 - 1)) • y +
    ((1 - -(((n : ℝ) - 1) ^ 2 - 1)) / ((n : ℝ) - 1)) • x with hy1
  have s2 := pair_step hn P hij x y1 (-1)
  set x1 := (-1 : ℝ) • x + ((1 - -1) / ((n : ℝ) - 1)) • y1 with hx1
  have s3 := pair_step' hn P hij x1 y1 (-(1 / (((n : ℝ) - 1) ^ 2 - 1)))
  have ex : x1 = x - (2 * (((n : ℝ) - 1) ^ 2 - 1) / (n - 1)) • y := by
    rw [hx1, hy1]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp
      ring
  have ey : (-(1 / (((n : ℝ) - 1) ^ 2 - 1))) • y1 +
      ((1 - -(1 / (((n : ℝ) - 1) ^ 2 - 1))) / ((n : ℝ) - 1)) • x1 = -y := by
    rw [ex, hy1]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_neg]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, Prod.snd_neg]
      field_simp
      ring
  rw [ey, ex] at s3
  rw [ex] at s2
  exact (s1.trans s2).trans s3

theorem pair_shear_aux {n : ℕ} (hn : 3 ≤ n) (P : ToppPolygon n) {i j : Fin n} (hij : i ≠ j)
    (x y : ℝ × ℝ) (k : ℝ) (hk : k ≠ 0) :
    Walk false (pairAt P i j x y)
      (pairAt P i j (x + ((1 / k - 1) * (2 * (((n : ℝ) - 1) ^ 2 - 2) / (n - 1))) • y) y) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have s1 := pair_flip hn P hij x y
  set x1 := x - (2 * (((n : ℝ) - 1) ^ 2 - 1) / (n - 1)) • y with hx1
  have s2 := pair_step hn P hij x1 (-y) k
  set x2 := k • x1 + ((1 - k) / ((n : ℝ) - 1)) • (-y) with hx2
  have s3 := pair_flip hn P hij x2 (-y)
  rw [neg_neg] at s3
  set x3 := x2 - (2 * (((n : ℝ) - 1) ^ 2 - 1) / (n - 1)) • (-y) with hx3
  have s4 := pair_step hn P hij x3 y (1 / k)
  have ex : (1 / k) • x3 + ((1 - 1 / k) / ((n : ℝ) - 1)) • y =
      x + ((1 / k - 1) * (2 * (((n : ℝ) - 1) ^ 2 - 2) / (n - 1))) • y := by
    rw [hx3, hx2, hx1]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_neg]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, Prod.snd_neg]
      field_simp
      ring
  rw [ex] at s4
  exact ((s1.trans s2).trans s3).trans s4

/-- The first vertex of a pair can be moved by any multiple of the second one. -/
theorem pair_shear {n : ℕ} (hn : 3 ≤ n) (P : ToppPolygon n) {i j : Fin n} (hij : i ≠ j)
    (x y : ℝ × ℝ) (s : ℝ) :
    Walk false (pairAt P i j x y) (pairAt P i j (x + s • y) y) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 - 2 := by nlinarith
  have hd : 0 < 2 * (((n : ℝ) - 1) ^ 2 - 2) / (n - 1) := by positivity
  set d := 2 * (((n : ℝ) - 1) ^ 2 - 2) / (n - 1) with hdd
  have key : ∀ (z : ℝ × ℝ) (r : ℝ), r + d ≠ 0 →
      Walk false (pairAt P i j z y) (pairAt P i j (z + r • y) y) := by
    intro z r hr
    have := pair_shear_aux hn P hij z y (d / (r + d)) (div_ne_zero hd.ne' hr)
    rw [← hdd] at this
    have e : (1 / (d / (r + d)) - 1) * d = r := by
      field_simp
      ring
    rwa [e] at this
  by_cases hs : s + d = 0
  · have hs' : s / 2 + d ≠ 0 := by
      intro h
      linarith
    have := (key x (s / 2) hs').trans (key (x + (s / 2) • y) (s / 2) hs')
    rwa [add_assoc, ← add_smul, add_halves] at this
  · exact key x s hs

theorem pairAt_self {n : ℕ} (P : ToppPolygon n) {i j : Fin n} (hij : i ≠ j) (z : ℝ × ℝ) :
    pairAt P i j (z - restMean P i j) (P j - restMean P i j) = Function.update P i z := by
  rw [pairAt, duo, add_sub_cancel, add_sub_cancel]
  funext l
  by_cases hl : l = j
  · subst hl
    simp [hij.symm]
  · simp [hl]

theorem vertex_shear {n : ℕ} (hn : 3 ≤ n) (P : ToppPolygon n) {i j : Fin n} (hij : i ≠ j)
    (s : ℝ) : Walk false P (Function.update P i (P i + s • (P j - restMean P i j))) := by
  have h := pair_shear hn P hij (P i - restMean P i j) (P j - restMean P i j) s
  have e : P i - restMean P i j + s • (P j - restMean P i j) =
      (P i + s • (P j - restMean P i j)) - restMean P i j := by abel
  rw [e, pairAt_self P hij, pairAt_self P hij, Function.update_eq_self] at h
  exact h

/-- A vertex can be moved by any multiple of the difference of two other vertices. -/
theorem vertex_add {n : ℕ} (hn : 3 ≤ n) (P : ToppPolygon n) {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (s : ℝ) :
    Walk false P (Function.update P i (P i + s • (P j - P k))) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  set r := s * ((n - 2) / (n - 1)) with hr
  have s1 := vertex_shear hn P hij r
  set P1 := Function.update P i (P i + r • (P j - restMean P i j)) with hP1
  have s2 := vertex_shear hn P1 hik (-r)
  have e1 : P1 i = P i + r • (P j - restMean P i j) := Function.update_self ..
  have e2 : P1 k = P k := Function.update_of_ne hik.symm ..
  have e3 : restMean P1 i k = restMean P i k := by
    simp only [restMean]
    rw [e1, e2, hP1, sum_update_fst, sum_update_snd]
    congr 2 <;> ring
  have e4 : P1 i + (-r) • (P1 k - restMean P1 i k) = P i + s • (P j - P k) := by
    rw [e1, e2, e3, hr]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, restMean]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, restMean]
      field_simp
      ring
  rw [e4, hP1, Function.update_idem] at s2
  exact s1.trans s2

/-- A vertex can go anywhere if three other vertices are not collinear. -/
theorem vertex_free {n : ℕ} (hn : 3 ≤ n) (P : ToppPolygon n) {i a b c : Fin n} (ha : i ≠ a)
    (hb : i ≠ b) (hc : i ≠ c) (h : crossOf (P a) (P b) (P c) ≠ 0) (z : ℝ × ℝ) :
    Walk false P (Function.update P i z) := by
  set D := crossOf (P a) (P b) (P c) with hD
  set w := z - P i with hw
  set r := (w.1 * ((P c).2 - (P a).2) - w.2 * ((P c).1 - (P a).1)) / D with hr
  set s := (((P b).1 - (P a).1) * w.2 - ((P b).2 - (P a).2) * w.1) / D with hs
  have s1 := vertex_add hn P hb ha r
  set P1 := Function.update P i (P i + r • (P b - P a)) with hP1
  have s2 := vertex_add hn P1 hc ha s
  have e1 : P1 i = P i + r • (P b - P a) := Function.update_self ..
  have e2 : P1 c = P c := Function.update_of_ne hc.symm ..
  have e3 : P1 a = P a := Function.update_of_ne ha.symm ..
  have e4 : P1 i + s • (P1 c - P1 a) = z := by
    rw [e1, e2, e3]
    have hz : z = P i + w := by rw [hw]; abel
    rw [hz, add_assoc]
    congr 1
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      rw [hr, hs]
      field_simp
      rw [hD, crossOf]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      rw [hr, hs]
      field_simp
      rw [hD, crossOf]
      ring
  rw [e4, hP1, Function.update_idem] at s2
  exact s1.trans s2

/-- Vertices outside a noncollinear triple can be put anywhere. -/
theorem set_many {n : ℕ} (hn : 3 ≤ n) (P Q : ToppPolygon n) {a b c : Fin n}
    (h : crossOf (P a) (P b) (P c) ≠ 0) (S : Finset (Fin n)) (ha : a ∉ S) (hb : b ∉ S)
    (hc : c ∉ S) : Walk false P (fun l => if l ∈ S then Q l else P l) := by
  induction S using Finset.induction_on with
  | empty =>
    have : (fun l => if l ∈ (∅ : Finset (Fin n)) then Q l else P l) = P := by
      funext l
      simp
    rw [this]
    exact Relation.ReflTransGen.refl
  | insert x S hx ih =>
    rw [Finset.mem_insert, not_or] at ha hb hc
    have s1 := ih ha.2 hb.2 hc.2
    set P1 : ToppPolygon n := fun l => if l ∈ S then Q l else P l with hP1
    have e1 : P1 a = P a := by simp [hP1, ha.2]
    have e2 : P1 b = P b := by simp [hP1, hb.2]
    have e3 : P1 c = P c := by simp [hP1, hc.2]
    have s2 := vertex_free hn P1 (i := x) (Ne.symm ha.1) (Ne.symm hb.1) (Ne.symm hc.1)
      (by rw [e1, e2, e3]; exact h) (Q x)
    have e4 : Function.update P1 x (Q x) = fun l => if l ∈ insert x S then Q l else P l := by
      funext l
      by_cases hl : l = x
      · subst hl
        simp
      · simp [hP1, hl]
    rw [e4] at s2
    exact s1.trans s2

theorem crossOf_swap (a b c : ℝ × ℝ) : crossOf a c b = -crossOf a b c := by
  simp only [crossOf]
  ring

theorem crossOf_rot (a b c : ℝ × ℝ) : crossOf b c a = crossOf a b c := by
  simp only [crossOf]
  ring

/-- All triples of vertices are noncollinear. -/
def General {n : ℕ} (Q : ToppPolygon n) : Prop :=
  ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → crossOf (Q i) (Q j) (Q k) ≠ 0

theorem last_vertex {n : ℕ} (hn : 3 ≤ n) {R Q : ToppPolygon n} (hQ : General Q) {a b c d : Fin n}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d)
    (hR : ∀ l, l ≠ c → R l = Q l) : Walk false R Q := by
  have s := vertex_free hn R hca hcb hcd (by
    rw [hR a hca.symm, hR b hcb.symm, hR d hcd.symm]
    exact hQ a b d hab hbd had) (Q c)
  have e : Function.update R c (Q c) = Q := by
    funext l
    by_cases hl : l = c
    · subst hl
      simp
    · simp [hl, hR l hl]
  rwa [e] at s

theorem last_two {n : ℕ} (hn : 3 ≤ n) {R Q : ToppPolygon n} (hQ : General Q) {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hR : ∀ l, l ≠ b → l ≠ c → R l = Q l) (h : crossOf (R b) (R c) (R d) ≠ 0) :
    Walk false R Q := by
  by_cases h1 : crossOf (R a) (R c) (R d) = 0
  · by_cases h2 : crossOf (R a) (R b) (R d) = 0
    · exfalso
      have h3 : crossOf (R a) (R b) (R c) = crossOf (R b) (R c) (R d) := by
        have : crossOf (R a) (R b) (R c) = crossOf (R b) (R c) (R d)
            - crossOf (R a) (R c) (R d) + crossOf (R a) (R b) (R d) := by
          simp only [crossOf]
          ring
        rw [this, h1, h2]
        ring
      have hne : R a ≠ R d := by
        intro h4
        rw [hR a hab hac, hR d hbd.symm hcd.symm] at h4
        apply hQ a b d hab hbd had
        rw [h4]
        simp only [crossOf]
        ring
      have k1 : ((R a).1 - (R d).1) * crossOf (R b) (R c) (R d) = 0 := by
        have : ((R a).1 - (R d).1) * crossOf (R b) (R c) (R d) =
            ((R b).1 - (R d).1) * crossOf (R a) (R c) (R d)
              - ((R c).1 - (R d).1) * crossOf (R a) (R b) (R d) := by
          simp only [crossOf]
          ring
        rw [this, h1, h2]
        ring
      have k2 : ((R a).2 - (R d).2) * crossOf (R b) (R c) (R d) = 0 := by
        have : ((R a).2 - (R d).2) * crossOf (R b) (R c) (R d) =
            ((R b).2 - (R d).2) * crossOf (R a) (R c) (R d)
              - ((R c).2 - (R d).2) * crossOf (R a) (R b) (R d) := by
          simp only [crossOf]
          ring
        rw [this, h1, h2]
        ring
      apply hne
      apply Prod.ext
      · rcases mul_eq_zero.mp k1 with h5 | h5
        · linarith
        · exact absurd h5 h
      · rcases mul_eq_zero.mp k2 with h5 | h5
        · linarith
        · exact absurd h5 h
    · have s := vertex_free hn R hac.symm hbc.symm hcd h2 (Q c)
      refine s.trans (last_vertex hn hQ hac had hcd hab.symm hbc hbd ?_)
      intro l hl
      by_cases hlc : l = c
      · subst hlc
        simp
      · simp [hlc, hR l hl hlc]
  · have s := vertex_free hn R hab.symm hbc hbd h1 (Q b)
    refine s.trans (last_vertex hn hQ hab had hbd hac.symm hbc.symm hcd ?_)
    intro l hl
    by_cases hlb : l = b
    · subst hlb
      simp
    · simp [hlb, hR l hlb hl]

theorem last_three {n : ℕ} (hn : 3 ≤ n) {R Q : ToppPolygon n} (hQ : General Q) {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hR : ∀ l, l ≠ a → l ≠ b → l ≠ c → R l = Q l) (h : crossOf (R b) (R c) (R d) ≠ 0) :
    Walk false R Q := by
  have s := vertex_free hn R hab hac had h (Q a)
  refine s.trans (last_two hn hQ hab hac had hbc hbd hcd ?_ ?_)
  · intro l hb hc
    by_cases hla : l = a
    · subst hla
      simp
    · simp [hla, hR l hla hb hc]
  · rw [Function.update_of_ne hab.symm, Function.update_of_ne hac.symm,
      Function.update_of_ne had.symm]
    exact h

theorem walk_large {n : ℕ} (hn : 4 ≤ n) {P Q : ToppPolygon n} (hQ : General Q) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : crossOf (P a) (P b) (P c) ≠ 0) :
    Walk false P Q := by
  obtain ⟨d, hd⟩ : ∃ d, d ∉ ({a, b, c} : Finset (Fin n)) := by
    by_contra hcon
    have h1 : (Finset.univ : Finset (Fin n)) ⊆ {a, b, c} := by
      intro x _
      by_contra hx
      exact hcon ⟨x, hx⟩
    have h2 := Finset.card_le_card h1
    have h3 : ({a, b, c} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  obtain ⟨hda, hdb, hdc⟩ := hd
  have kda : a ≠ d := fun h => hda h.symm
  have kdb : b ≠ d := fun h => hdb h.symm
  have kdc : c ≠ d := fun h => hdc h.symm
  have hn3 : 3 ≤ n := by omega
  have s := set_many hn3 P Q h (Finset.univ \ {a, b, c}) (by simp) (by simp) (by simp)
  set R : ToppPolygon n := fun l => if l ∈ Finset.univ \ {a, b, c} then Q l else P l with hR
  have ea : R a = P a := by simp [hR]
  have eb : R b = P b := by simp [hR]
  have ec : R c = P c := by simp [hR]
  have hRQ : ∀ l, l ≠ a → l ≠ b → l ≠ c → R l = Q l := by
    intro l h1 h2 h3
    simp [hR, h1, h2, h3]
  refine s.trans ?_
  rw [← ea, ← eb, ← ec] at h
  have hsum : crossOf (R a) (R b) (R c) = crossOf (R b) (R c) (R d)
      + crossOf (R c) (R a) (R d) + crossOf (R a) (R b) (R d) := by
    simp only [crossOf]
    ring
  by_cases h1 : crossOf (R b) (R c) (R d) = 0
  · by_cases h2 : crossOf (R c) (R a) (R d) = 0
    · have h3 : crossOf (R a) (R b) (R d) ≠ 0 := by
        intro h3
        apply h
        rw [hsum, h1, h2, h3]
        ring
      exact last_three hn3 hQ hac.symm hbc.symm kdc hab kda kdb
        (fun l k1 k2 k3 => hRQ l k2 k3 k1) h3
    · exact last_three hn3 hQ hbc hab.symm kdb hac.symm kdc kda
        (fun l k1 k2 k3 => hRQ l k3 k1 k2) h2
  · exact last_three hn3 hQ hab hac kda hbc kdb kdc hRQ h1

theorem third_mean (P : ToppPolygon 3) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    restMean P i j = P k := by
  have h1 : ∑ l, (P l).1 = (P i).1 + (P j).1 + (P k).1 := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik | (simp; try ring)
  have h2 : ∑ l, (P l).2 = (P i).2 + (P j).2 + (P k).2 := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik | (simp; try ring)
  rw [restMean, h1, h2]
  apply Prod.ext
  · simp only [Nat.cast_ofNat]
    ring
  · simp only [Nat.cast_ofNat]
    ring

/-- In a proper triangle every vertex can go anywhere. -/
theorem triangle_free (P : ToppPolygon 3) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (h : crossOf (P i) (P j) (P k) ≠ 0) (z : ℝ × ℝ) :
    Walk false P (Function.update P i z) := by
  have hc := third_mean P hij hjk hik
  set x := P i - restMean P i j with hx
  set y := P j - restMean P i j with hy
  set w := z - restMean P i j with hw
  have hD : x.1 * y.2 - x.2 * y.1 ≠ 0 := by
    intro h0
    apply h
    rw [hx, hy, hc] at h0
    simp only [Prod.fst_sub, Prod.snd_sub] at h0
    simp only [crossOf]
    linarith
  set D := x.1 * y.2 - x.2 * y.1 with hDD
  set l := (w.1 * y.2 - w.2 * y.1) / D with hl
  set m := (x.1 * w.2 - x.2 * w.1) / D with hm
  have s1 := pair_step (le_refl 3) P hij x y l
  have s2 := pair_shear (le_refl 3) P hij (l • x + ((1 - l) / (((3 : ℕ) : ℝ) - 1)) • y) y
    (m - (1 - l) / (((3 : ℕ) : ℝ) - 1))
  have e : l • x + ((1 - l) / (((3 : ℕ) : ℝ) - 1)) • y
      + (m - (1 - l) / (((3 : ℕ) : ℝ) - 1)) • y = w := by
    rw [add_assoc, ← add_smul, add_sub_cancel]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [hl, hm]
      field_simp
      rw [hDD]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [hl, hm]
      field_simp
      rw [hDD]
      ring
  rw [e] at s2
  have s3 := s1.trans s2
  rwa [hx, hy, hw, pairAt_self P hij, pairAt_self P hij, Function.update_eq_self] at s3

/-- Two lines do not cover the plane. -/
theorem avoid_lines (a b a' b' : ℝ × ℝ) (h : a ≠ b) (h' : a' ≠ b') :
    ∃ r, crossOf r a b ≠ 0 ∧ crossOf r a' b' ≠ 0 := by
  have off : ∀ p q : ℝ × ℝ, p ≠ q → ∃ r, crossOf r p q ≠ 0 := by
    intro p q hpq
    refine ⟨(p.1 - (q.2 - p.2), p.2 + (q.1 - p.1)), ?_⟩
    intro h0
    simp only [crossOf] at h0
    have h1 : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 = 0 := by nlinarith
    apply hpq
    apply Prod.ext
    · nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
    · nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
  obtain ⟨r, hr⟩ := off a b h
  obtain ⟨r', hr'⟩ := off a' b' h'
  by_cases h1 : crossOf r a' b' = 0
  · by_cases h2 : crossOf r' a b = 0
    · refine ⟨((r.1 + r'.1) / 2, (r.2 + r'.2) / 2), ?_, ?_⟩
      · intro h0
        apply hr
        simp only [crossOf] at h0 h2 ⊢
        linarith
      · intro h0
        apply hr'
        simp only [crossOf] at h0 h1 ⊢
        linarith
    · exact ⟨r', h2, hr'⟩
  · exact ⟨r, hr, h1⟩

theorem ne_of_cross {a b c : ℝ × ℝ} (h : crossOf a b c ≠ 0) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> apply h <;> rw [h0] <;> simp only [crossOf] <;> ring

theorem walk_triangle {P Q : ToppPolygon 3} (hP : crossOf (P 0) (P 1) (P 2) ≠ 0)
    (hQ : crossOf (Q 0) (Q 1) (Q 2) ≠ 0) : Walk false P Q := by
  have tri : ∀ a b c : ℝ × ℝ, crossOf a b c ≠ 0 → ∀ z,
      Walk false (![a, b, c] : ToppPolygon 3) ![z, b, c] ∧
      Walk false (![a, b, c] : ToppPolygon 3) ![a, z, c] ∧
      Walk false (![a, b, c] : ToppPolygon 3) ![a, b, z] := by
    intro a b c h z
    have s0 := triangle_free (![a, b, c] : ToppPolygon 3) (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) h z
    have s1 := triangle_free (![a, b, c] : ToppPolygon 3) (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide) (by
        show crossOf b c a ≠ 0
        rwa [crossOf_rot]) z
    have s2 := triangle_free (![a, b, c] : ToppPolygon 3) (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide) (by
        show crossOf c a b ≠ 0
        rwa [crossOf_rot, crossOf_rot]) z
    have e0 : Function.update (![a, b, c] : ToppPolygon 3) 0 z = ![z, b, c] := by
      funext l
      fin_cases l <;> rfl
    have e1 : Function.update (![a, b, c] : ToppPolygon 3) 1 z = ![a, z, c] := by
      funext l
      fin_cases l <;> rfl
    have e2 : Function.update (![a, b, c] : ToppPolygon 3) 2 z = ![a, b, z] := by
      funext l
      fin_cases l <;> rfl
    rw [e0] at s0
    rw [e1] at s1
    rw [e2] at s2
    exact ⟨s0, s1, s2⟩
  have eP : P = ![P 0, P 1, P 2] := by
    funext l
    fin_cases l <;> rfl
  have eQ : Q = ![Q 0, Q 1, Q 2] := by
    funext l
    fin_cases l <;> rfl
  rw [eP, eQ]
  obtain ⟨r, hr, hr'⟩ := avoid_lines (P 0) (P 1) (Q 0) (Q 1) (ne_of_cross hP).1 (ne_of_cross hQ).1
  have hr2 : r ≠ P 0 := (ne_of_cross hr).1
  have hr3 : r ≠ Q 0 := (ne_of_cross hr').1
  obtain ⟨t, ht, ht'⟩ := avoid_lines r (P 0) r (Q 0) hr2 hr3
  have k1 := (tri _ _ _ hP r).2.2
  have k2 := (tri (P 0) (P 1) r (by rwa [crossOf_rot]) t).2.1
  have k3 := (tri (P 0) t r (by rwa [← crossOf_rot]) (Q 0)).1
  have k4 := (tri (Q 0) t r (by rwa [← crossOf_rot]) (Q 1)).2.1
  have k5 := (tri (Q 0) (Q 1) r (by rwa [crossOf_rot]) (Q 2)).2.2
  exact (((k1.trans k2).trans k3).trans k4).trans k5

theorem circle_cross (a b r u v w : ℝ) :
    crossOf (a + r * Real.cos u, b + r * Real.sin u) (a + r * Real.cos v, b + r * Real.sin v)
      (a + r * Real.cos w, b + r * Real.sin w) =
    4 * r ^ 2 * (Real.sin ((v - u) / 2) * Real.sin ((w - u) / 2) * Real.sin ((w - v) / 2)) := by
  have h1 := Real.cos_sub_cos v u
  have h2 := Real.sin_sub_sin w u
  have h3 := Real.sin_sub_sin v u
  have h4 := Real.cos_sub_cos w u
  have h5 : Real.sin ((w - v) / 2) = Real.sin ((w + u) / 2) * Real.cos ((v + u) / 2)
      - Real.cos ((w + u) / 2) * Real.sin ((v + u) / 2) := by
    rw [← Real.sin_sub]
    congr 1
    ring
  have h6 : crossOf (a + r * Real.cos u, b + r * Real.sin u)
      (a + r * Real.cos v, b + r * Real.sin v) (a + r * Real.cos w, b + r * Real.sin w) =
      r ^ 2 * ((Real.cos v - Real.cos u) * (Real.sin w - Real.sin u)
        - (Real.sin v - Real.sin u) * (Real.cos w - Real.cos u)) := by
    simp only [crossOf]
    ring
  rw [h6, h1, h2, h3, h4, h5]
  ring

theorem regular_general {n : ℕ} {Q : ToppPolygon n} (h : toppRegularPolygon Q) : General Q := by
  obtain ⟨a, b, r, θ, s, hr, hs, hQ⟩ := h
  have hsin : ∀ i j : Fin n, i ≠ j → Real.sin ((θ + s * 2 * Real.pi * (j.val : ℝ) / (n : ℝ)
      - (θ + s * 2 * Real.pi * (i.val : ℝ) / (n : ℝ))) / 2) ≠ 0 := by
    have pos : ∀ i j : Fin n, i.val < j.val →
        0 < Real.sin (Real.pi * (((j.val : ℝ) - i.val) / n)) := by
      intro i j hij
      have h1 : (i.val : ℝ) < j.val := by exact_mod_cast hij
      have h2 : (j.val : ℝ) < n := by exact_mod_cast j.isLt
      have h3 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      have h4 : (0 : ℝ) < n := by linarith
      have h5 : ((j.val : ℝ) - i.val) / n < 1 := by
        rw [div_lt_one h4]
        linarith
      have h6 : 0 < ((j.val : ℝ) - i.val) / n := div_pos (by linarith) h4
      apply Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h6)
      calc Real.pi * (((j.val : ℝ) - i.val) / n) < Real.pi * 1 :=
            mul_lt_mul_of_pos_left h5 Real.pi_pos
        _ = Real.pi := mul_one _
    intro i j hij
    have e : (θ + s * 2 * Real.pi * (j.val : ℝ) / (n : ℝ)
        - (θ + s * 2 * Real.pi * (i.val : ℝ) / (n : ℝ))) / 2
        = s * (Real.pi * (((j.val : ℝ) - i.val) / n)) := by ring
    have hne : Real.sin (Real.pi * (((j.val : ℝ) - i.val) / n)) ≠ 0 := by
      rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
      · exact (pos i j h).ne'
      · have h1 := pos j i h
        have e2 : Real.pi * (((j.val : ℝ) - i.val) / n)
            = -(Real.pi * (((i.val : ℝ) - j.val) / n)) := by ring
        rw [e2, Real.sin_neg]
        exact neg_ne_zero.mpr h1.ne'
    rw [e]
    rcases hs with hs | hs
    · rwa [hs, one_mul]
    · rw [hs, neg_one_mul, Real.sin_neg]
      exact neg_ne_zero.mpr hne
  intro i j k hij hjk hik
  rw [hQ i, hQ j, hQ k, circle_cross]
  exact mul_ne_zero (by positivity)
    (mul_ne_zero (mul_ne_zero (hsin i j hij) (hsin i k hik)) (hsin j k hjk))

theorem noncollinear_iff {n : ℕ} (P : ToppPolygon n) :
    toppNoncollinear P ↔ ∃ i j k, crossOf (P i) (P j) (P k) ≠ 0 := by
  constructor
  · rintro ⟨i, j, k, h⟩
    exact ⟨i, j, k, fun h0 => h (sub_eq_zero.mp h0)⟩
  · rintro ⟨i, j, k, h⟩
    exact ⟨i, j, k, fun h0 => h (sub_eq_zero.mpr h0)⟩

/-- From any noncollinear polygon a regular one can be reached by strict moves. -/
theorem reach_regular {n : ℕ} (hn : 3 ≤ n) {P : ToppPolygon n} (hP : toppNoncollinear P) :
    ∃ Q, toppRegularPolygon Q ∧ Walk false P Q := by
  let Q : ToppPolygon n := fun i =>
    (0 + 1 * Real.cos (0 + 1 * 2 * Real.pi * (i.val : ℝ) / (n : ℝ)),
     0 + 1 * Real.sin (0 + 1 * 2 * Real.pi * (i.val : ℝ) / (n : ℝ)))
  have hQ : toppRegularPolygon Q :=
    ⟨0, 0, 1, 0, 1, one_pos, Or.inl rfl, fun _ => rfl⟩
  have hG := regular_general hQ
  refine ⟨Q, hQ, ?_⟩
  obtain ⟨i, j, k, h⟩ := (noncollinear_iff P).mp hP
  have hne := ne_of_cross h
  have hij : i ≠ j := fun e => hne.1 (by rw [e])
  have hjk : j ≠ k := fun e => hne.2.1 (by rw [e])
  have hik : i ≠ k := fun e => hne.2.2 (by rw [e])
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · obtain rfl : n = 3 := by omega
    apply walk_triangle _ (hG 0 1 2 (by decide) (by decide) (by decide))
    intro h0
    apply h
    simp only [crossOf] at h0 ⊢
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
        | exact absurd rfl hij
        | exact absurd rfl hjk
        | exact absurd rfl hik
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)
  · exact walk_large h4 hG hij hik hjk h

/-- All vertices lie on one line. -/
def OnLine {n : ℕ} (P : ToppPolygon n) : Prop :=
  ∃ u v w : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ i, u * (P i).1 + v * (P i).2 = w

theorem onLine_of_not {n : ℕ} (hn : 3 ≤ n) {P : ToppPolygon n} (h : ¬toppNoncollinear P) :
    OnLine P := by
  have h0 : ∀ i j k, crossOf (P i) (P j) (P k) = 0 := by
    intro i j k
    by_contra hc
    exact h ((noncollinear_iff P).mpr ⟨i, j, k, hc⟩)
  by_cases hall : ∃ i j, P i ≠ P j
  · obtain ⟨i, j, hij⟩ := hall
    refine ⟨-((P j).2 - (P i).2), (P j).1 - (P i).1,
      -((P j).2 - (P i).2) * (P i).1 + ((P j).1 - (P i).1) * (P i).2, ?_, ?_⟩
    · by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      apply hij
      apply Prod.ext
      · linarith [hcon.2]
      · linarith [hcon.1]
    · intro k
      have := h0 i j k
      simp only [crossOf] at this
      linarith
  · have hn0 : 0 < n := by omega
    refine ⟨1, 0, (P ⟨0, hn0⟩).1, Or.inl one_ne_zero, ?_⟩
    intro i
    have : P i = P ⟨0, hn0⟩ := by
      by_contra hc
      exact hall ⟨_, _, hc⟩
    rw [this]
    ring

theorem OnLine.move {n : ℕ} (hn : 3 ≤ n) {P Q : ToppPolygon n} (h : OnLine P)
    (hm : toppCentroidMove false P Q) : OnLine Q := by
  obtain ⟨u, v, w, huv, hP⟩ := h
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : u * (toppVertexCentroid P).1 + v * (toppVertexCentroid P).2 = w := by
    have h1 : ∑ i, (u * (P i).1 + v * (P i).2) = n * w := by
      rw [Finset.sum_congr rfl (fun i _ => hP i)]
      simp
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 : (n : ℝ) ≠ 0 := by linarith
    simp only [toppVertexCentroid]
    field_simp
    linarith
  refine ⟨u, v, w, huv, ?_⟩
  obtain ⟨i, h1, h2⟩ := hm
  intro j
  by_cases hj : j = i
  · rcases h2 with ⟨t, ht⟩ | ⟨h2, _⟩
    · rw [hj, ht]
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.snd_add, Prod.smul_snd,
        Prod.snd_sub, smul_eq_mul]
      have := hP i
      linear_combination (1 - t) * this + t * hc
    · exact absurd h2 Bool.false_ne_true
  · rw [h1 j hj]
    exact hP j

theorem OnLine.cross {n : ℕ} {P : ToppPolygon n} (h : OnLine P) (i j k : Fin n) :
    crossOf (P i) (P j) (P k) = 0 := by
  obtain ⟨u, v, w, huv, hP⟩ := h
  have h1 := hP i
  have h2 := hP j
  have h3 := hP k
  have k1 : u * crossOf (P i) (P j) (P k) = 0 := by
    simp only [crossOf]
    linear_combination ((P k).2 - (P i).2) * (h2 - h1) - ((P j).2 - (P i).2) * (h3 - h1)
  have k2 : v * crossOf (P i) (P j) (P k) = 0 := by
    simp only [crossOf]
    linear_combination ((P j).1 - (P i).1) * (h3 - h1) - ((P k).1 - (P i).1) * (h2 - h1)
  rcases huv with hu | hv
  · exact (mul_eq_zero.mp k1).resolve_left hu
  · exact (mul_eq_zero.mp k2).resolve_left hv

/-- If two other vertices differ, the free rule makes the polygon noncollinear. -/
theorem leave_line {n : ℕ} (hn : 3 ≤ n) (P : ToppPolygon n) {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (h : P j ≠ P k) : ∃ Q, toppNoncollinear Q ∧ Walk true P Q := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  set c := P i + ((n : ℝ) / (n - 1)) • (toppVertexCentroid P - P i) with hc
  set P1 := Function.update P i c with hP1
  have s1 : toppCentroidMove true P P1 :=
    ⟨i, fun l hl => Function.update_of_ne hl .., Or.inl ⟨(n : ℝ) / (n - 1), by
      rw [hP1, Function.update_self]⟩⟩
  have e1 : P1 i = toppVertexCentroid P1 := by
    rw [toppVertexCentroid, hP1, sum_update_fst, sum_update_snd, Function.update_self, hc]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, toppVertexCentroid]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, toppVertexCentroid]
      field_simp
      ring
  obtain ⟨r, hr, -⟩ := avoid_lines (P j) (P k) (P j) (P k) h h
  have s2 : toppCentroidMove true P1 (Function.update P1 i r) :=
    ⟨i, fun l hl => Function.update_of_ne hl .., Or.inr ⟨rfl, e1⟩⟩
  refine ⟨Function.update P1 i r, ?_, (Relation.ReflTransGen.single s1).tail s2⟩
  rw [noncollinear_iff]
  refine ⟨i, j, k, ?_⟩
  rw [Function.update_self, Function.update_of_ne hij.symm, Function.update_of_ne hik.symm, hP1,
    Function.update_of_ne hij.symm, Function.update_of_ne hik.symm]
  exact hr

theorem other_index {n : ℕ} (hn : 3 ≤ n) (j k : Fin n) : ∃ i, i ≠ j ∧ i ≠ k := by
  by_contra hcon
  have h1 : (Finset.univ : Finset (Fin n)) ⊆ {j, k} := by
    intro x _
    by_contra hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hcon ⟨x, hx⟩
  have h2 := Finset.card_le_card h1
  have h3 : ({j, k} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

theorem reach_noncollinear {n : ℕ} (hn : 3 ≤ n) (P : ToppPolygon n) :
    ∃ Q, toppNoncollinear Q ∧ Walk true P Q := by
  have main : ∀ P : ToppPolygon n, (∃ j k, P j ≠ P k) →
      ∃ Q, toppNoncollinear Q ∧ Walk true P Q := by
    rintro P ⟨j, k, hjk⟩
    obtain ⟨i, h1, h2⟩ := other_index hn j k
    exact leave_line hn P h1 h2 hjk
  by_cases hall : ∃ j k, P j ≠ P k
  · exact main P hall
  · have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (n : ℝ) ≠ 0 := by linarith
    have hn0 : 0 < n := by omega
    have hn1 : 1 < n := by omega
    have heq : ∀ l, P l = P ⟨0, hn0⟩ := by
      intro l
      by_contra hc
      exact hall ⟨_, _, hc⟩
    have hcen : P ⟨0, hn0⟩ = toppVertexCentroid P := by
      rw [toppVertexCentroid, Finset.sum_congr rfl (fun l _ => congrArg Prod.fst (heq l)),
        Finset.sum_congr rfl (fun l _ => congrArg Prod.snd (heq l))]
      apply Prod.ext
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
    set P1 := Function.update P ⟨0, hn0⟩ (P ⟨0, hn0⟩ + (1, 0)) with hP1
    have s1 : toppCentroidMove true P P1 :=
      ⟨⟨0, hn0⟩, fun l hl => Function.update_of_ne hl .., Or.inr ⟨rfl, hcen⟩⟩
    have hne : (⟨1, hn1⟩ : Fin n) ≠ ⟨0, hn0⟩ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    obtain ⟨Q, h1, h2⟩ := main P1 ⟨⟨0, hn0⟩, ⟨1, hn1⟩, by
      rw [hP1, Function.update_self, Function.update_of_ne hne, heq ⟨1, hn1⟩]
      intro h
      have := congrArg Prod.fst h
      simp at this⟩
    exact ⟨Q, h1, (Relation.ReflTransGen.single s1).trans h2⟩

theorem regularizable_of_walk {n : ℕ} {p : Bool} {P Q : ToppPolygon n} (h : Walk p P Q)
    (hQ : toppRegularPolygon Q) : toppRegularizable p P := by
  obtain ⟨m, F, h0, hm, hF⟩ := h.seq
  exact ⟨m, F, h0, by rw [hm]; exact hQ, hF⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn P
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨m, F, h0, hm, hF⟩
    by_contra hcon
    have hline : ∀ k ≤ m, OnLine (F k) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [h0]
        exact onLine_of_not hn hcon
      | succ k ih =>
        intro hk
        exact (ih (by omega)).move hn (hF k (by omega))
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
    have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
    exact regular_general hm _ _ _ h01 h12 h02 ((hline m le_rfl).cross _ _ _)
  · intro h
    obtain ⟨Q, hQ, hw⟩ := reach_regular hn h
    exact regularizable_of_walk hw hQ
  · obtain ⟨P1, h1, hw1⟩ := reach_noncollinear hn P
    obtain ⟨Q, hQ, hw⟩ := reach_regular hn h1
    exact regularizable_of_walk (hw1.trans hw.weaken) hQ
