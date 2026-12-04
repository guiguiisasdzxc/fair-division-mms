import Mathlib

/-!
# An exact maximin-share threshold with four independent real amplitudes

Goods are the twelve off-diagonal cells of a four-by-four matrix, in row order.
Each triple gives the common base weight and the signed shifts for the two types.
Agents 0 and 1 use the row-preserving shifts. Agents 2 and 3 use the
column-preserving shifts. All eight witness allocations appear below.
-/
namespace CubePhase

abbrev Good := ℤ × ℤ × ℤ
abbrev Tagged := Fin 4 × Good

def goods : List Good :=
  [(1, 0, 1), (8, 0, 1), (8, 0, 1),
   (3, 1, 0), (7, -1, -1), (7, 0, 0),
   (3, 1, 0), (12, 0, 0), (2, -1, -1),
   (11, 1, 0), (4, -1, -1), (2, 0, 0)]

structure Allocation where
  tagged : List Tagged
  covers : tagged.map Prod.snd = goods

def slope (i : Fin 4) (g : Good) : ℤ :=
  if i.val < 2 then g.2.1 else g.2.2

def mass (f : Good → ℤ) (gs : List Good) : ℤ := (gs.map f).sum

def bundle (a : Allocation) (i : Fin 4) : List Good :=
  (a.tagged.filter (fun g => g.1 == i)).map Prod.snd

def value (i : Fin 4) (s : ℝ) (gs : List Good) : ℝ :=
  (mass Prod.fst gs : ℝ) + s * (mass (slope i) gs : ℝ)

/-- Bundle value is the sum of additive item valuations. -/
theorem value_sum (i : Fin 4) (s : ℝ) (gs : List Good) :
    value i s gs = (gs.map (fun g => (g.1 : ℝ) + s * (slope i g : ℝ))).sum := by
  induction gs with
  | nil => simp [value,mass]
  | cons g rest ih =>
    simp only [value,mass,List.map_cons,List.sum_cons,Int.cast_add] at ih ⊢
    rw [← ih]
    ring

/-- The interval [0,2] gives nonnegative item valuations. -/
theorem item_nonnegative (i : Fin 4) (s : ℝ) (h0 : 0 ≤ s) (h2 : s ≤ 2)
    (g : Good) (hg : g ∈ goods) : 0 ≤ value i s [g] := by
  simp only [goods,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases i <;> norm_num [value,mass,slope] <;> linarith

def JointFeasible (s : Fin 4 → ℝ) (q : ℝ) : Prop :=
  ∃ a : Allocation, ∀ i, q ≤ value i (s i) (bundle a i)

def ShareFeasible (i : Fin 4) (s q : ℝ) : Prop :=
  ∃ a : Allocation, ∀ j, q ≤ value i s (bundle a j)

private def splits : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs => (splits xs).flatMap fun (l,r) => [(x :: l,r),(l,x :: r)]

private theorem split_mem (gs : List α) (p : α → Bool) (f : α → β) :
    ((gs.filter p).map f, (gs.filter (fun g => !p g)).map f) ∈ splits (gs.map f) := by
  induction gs with
  | nil => simp [splits]
  | cons x xs ih =>
    simp only [List.map_cons, splits]
    refine List.mem_flatMap.mpr ⟨_, ih, ?_⟩
    cases hp : p x <;> simp [hp]

private theorem sum_four (f : Good → ℤ) (ts : List Tagged) :
    mass f ((ts.filter (fun g => g.1 == 0)).map Prod.snd) +
    mass f ((ts.filter (fun g => g.1 == 1)).map Prod.snd) +
    mass f ((ts.filter (fun g => g.1 == 2)).map Prod.snd) +
    mass f ((ts.filter (fun g => g.1 == 3)).map Prod.snd) = mass f (ts.map Prod.snd) := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,g⟩ := x
    fin_cases i <;> norm_num [mass] at * <;> omega

private theorem bundle_total (a : Allocation) (f : Good → ℤ) :
    mass f (bundle a 0) + mass f (bundle a 1) + mass f (bundle a 2) +
      mass f (bundle a 3) = mass f goods := by
  simpa only [bundle, a.covers] using sum_four f a.tagged

private def rows : Allocation :=
  ⟨[0,0,0,1,1,1,2,2,2,3,3,3].zip goods, by decide +kernel⟩
private def cols : Allocation :=
  ⟨[1,2,3,0,2,3,0,1,3,0,1,2].zip goods, by decide +kernel⟩

/-- The maximin share is exactly 17 for every legal amplitude. -/
theorem share_feasible_iff (i : Fin 4) (s q : ℝ) : ShareFeasible i s q ↔ q ≤ 17 := by
  constructor
  · rintro ⟨a,h⟩
    have hb := bundle_total a Prod.fst
    have hd := bundle_total a (slope i)
    have hb' : mass Prod.fst goods = 68 := by decide +kernel
    have hd' : mass (slope i) goods = 0 := by fin_cases i <;> decide +kernel
    rw [hb'] at hb
    rw [hd'] at hd
    have rb := congrArg (fun z : ℤ => (z : ℝ)) hb
    have rd := congrArg (fun z : ℤ => (z : ℝ)) hd
    push_cast at rb rd
    have hh0 := h 0
    have hh1 := h 1
    have hh2 := h 2
    have hh3 := h 3
    unfold value at hh0 hh1 hh2 hh3
    have hz := congrArg (fun z : ℝ => s*z) rd
    nlinarith
  · intro h
    let a := if i.val < 2 then rows else cols
    refine ⟨a, fun j => ?_⟩
    have hb : mass Prod.fst (bundle a j) = 17 := by
      fin_cases i <;> fin_cases j <;> decide +kernel
    have hd : mass (slope i) (bundle a j) = 0 := by
      fin_cases i <;> fin_cases j <;> decide +kernel
    simpa [value, hb, hd] using h

private def smallBundle (gs : List Good) : Bool :=
  decide (mass Prod.fst gs ≤ 16 ∧ (2 < mass (fun g : Good => g.2.1) gs ∨ 2 < mass (fun g : Good => g.2.2) gs))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem small_checked : (splits goods).any (fun p => smallBundle p.1) = false := by
  decide +kernel

private theorem small_bound (a : Allocation) (i : Fin 4)
    (h : mass Prod.fst (bundle a i) ≤ 16) : mass (slope i) (bundle a i) ≤ 2 := by
  by_contra hn
  have hm := split_mem a.tagged (fun g => g.1 == i) Prod.snd
  rw [a.covers] at hm
  have hf : (splits goods).any (fun p => smallBundle p.1) = true := by
    apply List.any_eq_true.mpr
    refine ⟨_, hm, ?_⟩
    apply decide_eq_true
    refine ⟨h, ?_⟩
    by_cases ht : i.val < 2
    · left
      have he : slope i = (fun g : Good => g.2.1) := by funext g; simp [slope, ht]
      rw [he] at hn
      exact lt_of_not_ge hn
    · right
      have he : slope i = (fun g : Good => g.2.2) := by funext g; simp [slope, ht]
      rw [he] at hn
      exact lt_of_not_ge hn
  rw [small_checked] at hf
  cases hf

private def passes (d : Good → ℤ) (gs : List Good) : Prop :=
  mass Prod.fst gs = 17 ∧ 0 ≤ mass d gs
instance (d : Good → ℤ) (gs : List Good) : Decidable (passes d gs) := by
  unfold passes
  infer_instance

private def pairPass (d : Good → ℤ) (gs : List Good) : Bool :=
  (splits gs).any (fun p => decide (passes d p.1 ∧ passes d p.2))

private def bothPass (p : List Good × List Good) : Bool :=
  decide (mass Prod.fst p.1 = 34) && pairPass (fun g : Good => g.2.1) p.1 && pairPass (fun g : Good => g.2.2) p.2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem balanced_checked : (splits goods).any bothPass = false := by
  decide +kernel

private def firstType (g : Tagged) : Bool := decide (g.1.val < 2)

private theorem split_totals (gs : List Good) (d : Good → ℤ) (p : List Good × List Good)
    (hm : p ∈ splits gs) : mass d p.1 + mass d p.2 = mass d gs := by
  induction gs generalizing p with
  | nil =>
    have h : p = ([], []) := by simpa [splits] using hm
    subst p
    rfl
  | cons x xs ih =>
    simp only [splits] at hm
    obtain ⟨⟨l,r⟩,hmem,hh⟩ := List.mem_flatMap.mp hm
    rcases (show p = (x::l,r) ∨ p = (l,x::r) by simpa using hh) with h | h
    · subst p
      have ht := ih (l,r) hmem
      simp [mass] at *
      omega
    · subst p
      have ht := ih (l,r) hmem
      simp [mass] at *
      omega

private theorem pair_from_bundles (a : Allocation) (i j : Fin 4)
    (hij : i ≠ j) (pick : Tagged → Bool) (hp : ∀ g, pick g = true ↔ g.1 = i ∨ g.1 = j)
    (d : Good → ℤ) (hi : passes d (bundle a i)) (hj : passes d (bundle a j)) :
    mass Prod.fst ((a.tagged.filter pick).map Prod.snd) = 34 ∧
    pairPass d ((a.tagged.filter pick).map Prod.snd) = true := by
  let ts := a.tagged.filter pick
  let own (g : Tagged) : Bool := g.1 == i
  have ei : ts.filter own = a.tagged.filter (fun g => g.1 == i) := by
    dsimp only [ts]
    rw [List.filter_filter]
    apply List.filter_congr
    intro g _
    by_cases h : g.1 = i
    · simp [own,h,(hp g).mpr (Or.inl h)]
    · simp [own,h]
  have ej : ts.filter (fun g => !own g) = a.tagged.filter (fun g => g.1 == j) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro g _
    by_cases h : g.1 = i
    · simp [own,h,hij]
    · by_cases h' : g.1 = j
      · simp [own,h',Ne.symm hij,(hp g).mpr (Or.inr h')]
      · have hn : pick g = false := by
          cases he : pick g
          · rfl
          · exact ((hp g).mp he).elim (False.elim ∘ h) (False.elim ∘ h')
        simp [h',hn]
  have hm := split_mem ts own Prod.snd
  rw [ei,ej] at hm
  change (bundle a i, bundle a j) ∈ splits (ts.map Prod.snd) at hm
  have ht := split_totals _ Prod.fst _ hm
  constructor
  · exact ht.symm.trans (by rw [hi.1, hj.1]; decide)
  · exact List.any_eq_true.mpr ⟨_,hm,decide_eq_true ⟨hi,hj⟩⟩

private theorem balanced_bad (a : Allocation) (h : ∀ i, mass Prod.fst (bundle a i) = 17) :
    ∃ i, mass (slope i) (bundle a i) < 0 := by
  by_contra hn
  push Not at hn
  have ha : ∀ i, passes (slope i) (bundle a i) := fun i => ⟨h i,hn i⟩
  have hfirst (g : Tagged) : firstType g = true ↔ g.1 = 0 ∨ g.1 = 1 := by
    rcases g with ⟨i,g⟩
    fin_cases i <;> simp [firstType, Fin.ext_iff]
  have hsecond (g : Tagged) : (!firstType g) = true ↔ g.1 = 2 ∨ g.1 = 3 := by
    rcases g with ⟨i,g⟩
    fin_cases i <;> simp [firstType, Fin.ext_iff]
  obtain ⟨hl, pl⟩ := pair_from_bundles a 0 1 (by decide) firstType hfirst
    (fun g : Good => g.2.1) (ha 0) (ha 1)
  obtain ⟨_, pr⟩ := pair_from_bundles a 2 3 (by decide) (fun g => !firstType g) hsecond
    (fun g : Good => g.2.2) (ha 2) (ha 3)
  have hm := split_mem a.tagged firstType Prod.snd
  rw [a.covers] at hm
  have hc : (splits goods).any bothPass = true := by
    exact List.any_eq_true.mpr ⟨_,hm,by simp [bothPass,hl,pl,pr]⟩
  rw [balanced_checked] at hc
  cases hc

private def lowWitness (i : Fin 4) : Allocation :=
  match i with
  | 0 => ⟨[0,2,3,1,2,3,1,0,3,1,0,2].zip goods, by decide +kernel⟩
  | 1 => ⟨[1,2,3,0,2,3,0,1,3,0,1,2].zip goods, by decide +kernel⟩
  | 2 => ⟨[3,3,3,2,2,2,0,0,0,1,1,1].zip goods, by decide +kernel⟩
  | 3 => ⟨[2,2,2,3,3,3,0,0,0,1,1,1].zip goods, by decide +kernel⟩

private def highWitness (i : Fin 4) : Allocation :=
  match i with
  | 0 => ⟨[2,3,3,1,1,1,0,2,3,0,2,0].zip goods, by decide +kernel⟩
  | 1 => ⟨[2,3,3,0,0,0,1,2,3,1,2,1].zip goods, by decide +kernel⟩
  | 2 => ⟨[2,3,2,3,3,2,1,1,1,0,0,0].zip goods, by decide +kernel⟩
  | 3 => ⟨[3,2,3,2,2,3,1,1,1,0,0,0].zip goods, by decide +kernel⟩

private theorem low_scores (i j : Fin 4) :
    let gs := bundle (lowWitness i) j
    if j = i then mass Prod.fst gs = 17 ∧ mass (slope j) gs = -1
    else 17 ≤ mass Prod.fst gs ∧ 0 ≤ mass (slope j) gs := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem high_scores (i j : Fin 4) :
    let gs := bundle (highWitness i) j
    if j = i then mass Prod.fst gs = 16 ∧ mass (slope j) gs = 2
    else 17 ≤ mass Prod.fst gs ∧ 0 ≤ mass (slope j) gs := by
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- For any target at most 17, these two conditions describe its exact feasibility. -/
theorem joint_feasible_iff (s : Fin 4 → ℝ) (q : ℝ) (hs : ∀ i, 0 ≤ s i) (hq : q ≤ 17) :
    JointFeasible s q ↔ (∃ i, q ≤ 17 - s i) ∨ (∃ i, q ≤ 16 + 2 * s i) := by
  constructor
  · rintro ⟨a,h⟩
    have ht := bundle_total a Prod.fst
    have h68 : mass Prod.fst goods = 68 := by decide +kernel
    rw [h68] at ht
    by_cases hb : ∃ i, mass Prod.fst (bundle a i) ≤ 16
    · obtain ⟨i,hbi⟩ := hb
      right
      refine ⟨i,?_⟩
      have hd := small_bound a i hbi
      have hrb : (mass Prod.fst (bundle a i) : ℝ) ≤ 16 := by exact_mod_cast hbi
      have hrd : (mass (slope i) (bundle a i) : ℝ) ≤ 2 := by exact_mod_cast hd
      have hh := h i
      unfold value at hh
      nlinarith [mul_le_mul_of_nonneg_left hrd (hs i)]
    · have hb' (i : Fin 4) : 17 ≤ mass Prod.fst (bundle a i) := by
        by_contra hn
        exact hb ⟨i,by omega⟩
      have he (i : Fin 4) : mass Prod.fst (bundle a i) = 17 := by
        have h0 := hb' 0
        have h1 := hb' 1
        have h2 := hb' 2
        have h3 := hb' 3
        have hall : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
          fin_cases i <;> decide +kernel
        rcases hall with rfl | rfl | rfl | rfl <;> omega
      obtain ⟨i,hi⟩ := balanced_bad a he
      have hd : mass (slope i) (bundle a i) ≤ -1 := by omega
      have hrd : (mass (slope i) (bundle a i) : ℝ) ≤ -1 := by exact_mod_cast hd
      have hh := h i
      unfold value at hh
      rw [he i] at hh
      push_cast at hh
      exact Or.inl ⟨i, by nlinarith [mul_le_mul_of_nonneg_left hrd (hs i)]⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · refine ⟨lowWitness i, fun j => ?_⟩
      by_cases h : j = i
      · subst j
        obtain ⟨hb,hd⟩ := by simpa using low_scores i i
        simpa [value,hb,hd,sub_eq_add_neg,mul_neg] using hi
      · have hh := low_scores i j
        simp only [h, ite_false] at hh
        have hb : (17:ℝ) ≤ (mass Prod.fst (bundle (lowWitness i) j) : ℝ) := by exact_mod_cast hh.1
        have hd : (0:ℝ) ≤ (mass (slope j) (bundle (lowWitness i) j) : ℝ) := by exact_mod_cast hh.2
        unfold value
        linarith [mul_nonneg (hs j) hd]
    · refine ⟨highWitness i, fun j => ?_⟩
      by_cases h : j = i
      · subst j
        obtain ⟨hb,hd⟩ := by simpa using high_scores i i
        simpa [value,hb,hd,mul_comm] using hi
      · have hh := high_scores i j
        simp only [h, ite_false] at hh
        have hb : (17:ℝ) ≤ (mass Prod.fst (bundle (highWitness i) j) : ℝ) := by exact_mod_cast hh.1
        have hd : (0:ℝ) ≤ (mass (slope j) (bundle (highWitness i) j) : ℝ) := by exact_mod_cast hh.2
        unfold value
        linarith [mul_nonneg (hs j) hd]

/-- Full fairness holds exactly at zero or at amplitudes reaching one half. -/
theorem full_mms_iff (s : Fin 4 → ℝ) (hs : ∀ i, 0 ≤ s i) :
    JointFeasible s 17 ↔ (∃ i, s i = 0) ∨ (∃ i, (1:ℝ)/2 ≤ s i) := by
  rw [joint_feasible_iff s 17 hs le_rfl]
  constructor
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact Or.inl ⟨i,by linarith [hs i]⟩
    · exact Or.inr ⟨i,by linarith⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact Or.inl ⟨i,by linarith⟩
    · exact Or.inr ⟨i,by linarith⟩

/-- Every legal amplitude profile admits a common score of at least 50/3. -/
theorem worst_floor_feasible (s : Fin 4 → ℝ) (hs : ∀ i, 0 ≤ s i) :
    JointFeasible s ((50 : ℝ)/3) := by
  rw [joint_feasible_iff s _ hs (by norm_num)]
  by_cases h : s 0 ≤ (1:ℝ)/3
  · exact Or.inl ⟨0, by linarith⟩
  · exact Or.inr ⟨0, by linarith⟩

/-- Equal one-third amplitudes attain the worst common score. -/
theorem equal_thirds_iff (q : ℝ) :
    JointFeasible (fun _ => (1:ℝ)/3) q ↔ q ≤ (50:ℝ)/3 := by
  let s : Fin 4 → ℝ := fun _ => (1:ℝ)/3
  have hs : ∀ i, 0 ≤ s i := by intro i; norm_num [s]
  constructor
  · intro h
    by_cases hq : q ≤ 17
    · rw [joint_feasible_iff s q hs hq] at h
      rcases h with ⟨i,hi⟩ | ⟨i,hi⟩ <;> norm_num [s] at hi <;> linarith
    · exfalso
      obtain ⟨a,ha⟩ := h
      have hf : JointFeasible s 17 := ⟨a,fun i => le_trans (le_of_lt (lt_of_not_ge hq)) (ha i)⟩
      rw [full_mms_iff s hs] at hf
      rcases hf with ⟨i,hi⟩ | ⟨i,hi⟩ <;> norm_num [s] at hi
  · intro h
    obtain ⟨a,ha⟩ := worst_floor_feasible s hs
    exact ⟨a, fun i => le_trans h (ha i)⟩

#print axioms value_sum
#print axioms item_nonnegative
#print axioms share_feasible_iff
#print axioms joint_feasible_iff
#print axioms full_mms_iff
#print axioms worst_floor_feasible
#print axioms equal_thirds_iff

end CubePhase
