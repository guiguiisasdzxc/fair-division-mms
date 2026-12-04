import Mathlib

/-! Four-agent maximin-share example with two different restoration thresholds. -/
namespace CubePhase19

abbrev Good := ℤ × ℤ × ℤ
abbrev Tagged := Fin 4 × Good

def goods : List Good :=
  [(1, 0, 1), (9, 0, 1), (9, 0, 1),
   (8, 1, 0), (5, -1, -1), (6, 0, 0),
   (3, 1, 0), (12, 0, 0), (4, -1, -1),
   (8, 1, 0), (6, -1, -1), (5, 0, 0)]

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

theorem value_sum (i : Fin 4) (s : ℝ) (gs : List Good) :
    value i s gs = (gs.map (fun g => (g.1 : ℝ) + s * (slope i g : ℝ))).sum := by
  induction gs with
  | nil => simp [value,mass]
  | cons g rest ih =>
    simp only [value,mass,List.map_cons,List.sum_cons,Int.cast_add] at ih ⊢
    rw [← ih]
    ring

theorem item_nonnegative (i : Fin 4) (s : ℝ) (h0 : 0 ≤ s) (h4 : s ≤ 4)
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

theorem share_feasible_iff (i : Fin 4) (s q : ℝ) : ShareFeasible i s q ↔ q ≤ 19 := by
  constructor
  · rintro ⟨a,h⟩
    have hb := bundle_total a Prod.fst
    have hd := bundle_total a (slope i)
    have hb' : mass Prod.fst goods = 76 := by decide +kernel
    have hd' : mass (slope i) goods = 0 := by fin_cases i <;> decide +kernel
    rw [hb'] at hb
    rw [hd'] at hd
    have rb := congrArg (fun z : ℤ => (z : ℝ)) hb
    have rd := congrArg (fun z : ℤ => (z : ℝ)) hd
    push_cast at rb rd
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    unfold value at h0 h1 h2 h3
    have hz := congrArg (fun z : ℝ => s*z) rd
    nlinarith
  · intro h
    let a := if i.val < 2 then rows else cols
    refine ⟨a, fun j => ?_⟩
    have hb : mass Prod.fst (bundle a j) = 19 := by
      fin_cases i <;> fin_cases j <;> decide +kernel
    have hd : mass (slope i) (bundle a j) = 0 := by
      fin_cases i <;> fin_cases j <;> decide +kernel
    simpa [value, hb, hd] using h

-- A bundle scoring 19 in the open interval must exceed 19 at an endpoint,
-- or have constant value 19. k is twice the upper endpoint.
private def passes (k : ℤ) (d : Good → ℤ) (gs : List Good) : Prop :=
  19 < mass Prod.fst gs ∨ 38 < 2 * mass Prod.fst gs + k * mass d gs ∨
    (mass Prod.fst gs = 19 ∧ mass d gs = 0)

instance (k : ℤ) (d : Good → ℤ) (gs : List Good) : Decidable (passes k d gs) := by
  unfold passes
  infer_instance

private theorem passes_of_value (i : Fin 4) (s : ℝ) (k : ℤ) (gs : List Good)
    (hs : 0 < s) (hk : 2*s < (k:ℝ)) (hv : 19 ≤ value i s gs) :
    passes k (slope i) gs := by
  unfold passes
  by_cases hb : 19 < mass Prod.fst gs
  · exact Or.inl hb
  · right
    have hb' : (mass Prod.fst gs : ℝ) ≤ 19 := by exact_mod_cast le_of_not_gt hb
    by_cases hd : 0 < mass (slope i) gs
    · left
      have hd' : (0:ℝ) < (mass (slope i) gs : ℝ) := by exact_mod_cast hd
      have hp := mul_lt_mul_of_pos_right hk hd'
      have he : (38:ℝ) < 2*(mass Prod.fst gs : ℝ) + (k:ℝ)*(mass (slope i) gs : ℝ) := by
        unfold value at hv
        nlinarith
      exact_mod_cast he
    · right
      have hz : mass (slope i) gs = 0 := by
        by_contra hn
        have hneg : mass (slope i) gs < 0 := lt_of_le_of_ne (le_of_not_gt hd) hn
        have hneg' : (mass (slope i) gs : ℝ) < 0 := by exact_mod_cast hneg
        unfold value at hv
        linarith [mul_neg_of_pos_of_neg hs hneg']
      refine ⟨?_, hz⟩
      have hb'' : (mass Prod.fst gs : ℝ) = 19 := by
        simp [value, hz] at hv
        linarith
      exact_mod_cast hb''

private theorem split_totals (gs : List Good) (p : List Good × List Good)
    (hm : p ∈ splits gs) : mass Prod.fst p.1 + mass Prod.fst p.2 = mass Prod.fst gs := by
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

private def enoughBase (gs : List Good) : Bool :=
  decide ((passes 2 (fun g : Good => g.2.1) gs ∨ passes 1 (fun g : Good => g.2.2) gs) →
    18 ≤ mass Prod.fst gs)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem enough_base_checked : (splits goods).all (fun p => enoughBase p.1) = true := by
  decide +kernel

private theorem enough_base_of_bundle (a : Allocation) (i : Fin 4) (h :
    passes 2 (fun g : Good => g.2.1) (bundle a i) ∨
    passes 1 (fun g : Good => g.2.2) (bundle a i)) : 18 ≤ mass Prod.fst (bundle a i) := by
  have hm := split_mem a.tagged (fun g => g.1 == i) Prod.snd
  rw [a.covers] at hm
  have hB := List.all_eq_true.mp enough_base_checked _ hm
  exact (of_decide_eq_true hB) h

private def pairPass (k : ℤ) (d : Good → ℤ) (gs : List Good) : Bool :=
  (splits gs).any (fun p => decide (passes k d p.1 ∧ passes k d p.2))

private def bothPass (p : List Good × List Good) : Bool :=
  decide (36 ≤ mass Prod.fst p.1 ∧ 36 ≤ mass Prod.fst p.2) &&
    pairPass 2 (fun g : Good => g.2.1) p.1 && pairPass 1 (fun g : Good => g.2.2) p.2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked : (splits goods).any bothPass = false := by
  decide +kernel

private def firstType (g : Tagged) : Bool := decide (g.1.val < 2)

private theorem pair_from_bundles (a : Allocation) (i j : Fin 4)
    (hij : i ≠ j) (pick : Tagged → Bool) (hp : ∀ g, pick g = true ↔ g.1 = i ∨ g.1 = j)
    (k : ℤ) (d : Good → ℤ) (hi : passes k d (bundle a i)) (hj : passes k d (bundle a j)) :
    mass Prod.fst ((a.tagged.filter pick).map Prod.snd) =
      mass Prod.fst (bundle a i) + mass Prod.fst (bundle a j) ∧
    pairPass k d ((a.tagged.filter pick).map Prod.snd) = true := by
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
  exact ⟨(split_totals _ _ hm).symm, List.any_eq_true.mpr ⟨_,hm,decide_eq_true ⟨hi,hj⟩⟩⟩

private def twiceThreshold (i : Fin 4) : ℤ := if i.val < 2 then 2 else 1

private theorem infeasible_in_open_box (s : Fin 4 → ℝ) (hs : ∀ i, 0 < s i)
    (ht : ∀ i, 2*s i < (twiceThreshold i : ℝ)) : ¬ JointFeasible s 19 := by
  rintro ⟨a,ha⟩
  have admissible (i : Fin 4) := passes_of_value i (s i) (twiceThreshold i) (bundle a i)
    (hs i) (ht i) (ha i)
  have hfirst (g : Tagged) : firstType g = true ↔ g.1 = 0 ∨ g.1 = 1 := by
    rcases g with ⟨i,g⟩
    fin_cases i <;> simp [firstType, Fin.ext_iff]
  have hsecond (g : Tagged) : (!firstType g) = true ↔ g.1 = 2 ∨ g.1 = 3 := by
    rcases g with ⟨i,g⟩
    fin_cases i <;> simp [firstType, Fin.ext_iff]
  have left := pair_from_bundles a 0 1 (by decide) firstType hfirst 2
    (fun g : Good => g.2.1) (admissible 0) (admissible 1)
  have right := pair_from_bundles a 2 3 (by decide) (fun g => !firstType g) hsecond 1
    (fun g : Good => g.2.2) (admissible 2) (admissible 3)
  have hm := split_mem a.tagged firstType Prod.snd
  rw [a.covers] at hm
  have hc : (splits goods).any bothPass = true := by
    have l0 := enough_base_of_bundle a 0 (Or.inl (admissible 0))
    have l1 := enough_base_of_bundle a 1 (Or.inl (admissible 1))
    have r2 := enough_base_of_bundle a 2 (Or.inr (admissible 2))
    have r3 := enough_base_of_bundle a 3 (Or.inr (admissible 3))
    have el : 36 ≤ mass Prod.fst ((a.tagged.filter firstType).map Prod.snd) := by
      rw [left.1]
      omega
    have er : 36 ≤ mass Prod.fst ((a.tagged.filter (fun g => !firstType g)).map Prod.snd) := by
      rw [right.1]
      omega
    exact List.any_eq_true.mpr ⟨_,hm,by simp [bothPass,el,er,left.2,right.2]⟩
  rw [checked] at hc
  cases hc

private def zeroWitness (i : Fin 4) : Allocation :=
  match i with
  | 0 => ⟨[2,3,0,1,0,3,1,2,3,1,2,0].zip goods, by decide +kernel⟩
  | 1 => ⟨[2,3,1,0,1,3,0,2,3,0,2,1].zip goods, by decide +kernel⟩
  | 2 => ⟨[3,3,3,2,2,2,1,1,1,0,0,0].zip goods, by decide +kernel⟩
  | 3 => ⟨[2,2,2,3,3,3,1,1,1,0,0,0].zip goods, by decide +kernel⟩

private def highWitness (i : Fin 4) : Allocation :=
  match i with
  | 0 => ⟨[0,3,2,1,2,3,0,1,3,0,0,2].zip goods, by decide +kernel⟩
  | 1 => ⟨[2,3,2,1,2,1,1,3,2,0,0,0].zip goods, by decide +kernel⟩
  | 2 => ⟨[2,3,2,2,3,3,1,1,1,0,0,0].zip goods, by decide +kernel⟩
  | 3 => ⟨[2,3,3,2,2,2,1,1,1,0,0,0].zip goods, by decide +kernel⟩

private theorem zero_scores (i j : Fin 4) :
    let gs := bundle (zeroWitness i) j
    if j = i then mass Prod.fst gs = 19
    else 19 ≤ mass Prod.fst gs ∧ 0 ≤ mass (slope j) gs := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem high_scores (i j : Fin 4) :
    let gs := bundle (highWitness i) j
    let b := mass Prod.fst gs
    let d := mass (slope j) gs
    0 ≤ d ∧ (if j = i then 38 ≤ 2*b + twiceThreshold i*d else 19 ≤ b) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem threshold_iff (s : Fin 4 → ℝ) (hs : ∀ i, 0 ≤ s i) :
    JointFeasible s 19 ↔ (∃ i, s i = 0) ∨ (∃ i, (twiceThreshold i : ℝ) ≤ 2*s i) := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact infeasible_in_open_box s (fun i => lt_of_le_of_ne (hs i) (Ne.symm (hn.1 i))) hn.2 h
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · refine ⟨zeroWitness i, fun j => ?_⟩
      have hz := zero_scores i j
      by_cases h : j = i
      · subst j
        have hb : mass Prod.fst (bundle (zeroWitness i) i) = 19 := by simpa using hz
        norm_num [value, hi, hb]
      · simp only [h, ite_false] at hz
        have hb : (19:ℝ) ≤ (mass Prod.fst (bundle (zeroWitness i) j) : ℝ) := by exact_mod_cast hz.1
        have hd : (0:ℝ) ≤ (mass (slope j) (bundle (zeroWitness i) j) : ℝ) := by exact_mod_cast hz.2
        unfold value
        linarith [mul_nonneg (hs j) hd]
    · refine ⟨highWitness i, fun j => ?_⟩
      have hz := high_scores i j
      dsimp only at hz
      have hd : (0:ℝ) ≤ (mass (slope j) (bundle (highWitness i) j) : ℝ) := by exact_mod_cast hz.1
      by_cases h : j = i
      · subst j
        have hb := hz.2
        have hb' : 38 ≤ 2 * mass Prod.fst (bundle (highWitness i) i) +
            twiceThreshold i * mass (slope i) (bundle (highWitness i) i) := by simpa using hb
        have hr : (38:ℝ) ≤ 2*(mass Prod.fst (bundle (highWitness i) i) : ℝ) +
            (twiceThreshold i : ℝ)*(mass (slope i) (bundle (highWitness i) i) : ℝ) := by exact_mod_cast hb'
        unfold value
        nlinarith [mul_le_mul_of_nonneg_right hi hd]
      · have hb := hz.2
        simp only [h, ite_false] at hb
        have hr : (19:ℝ) ≤ (mass Prod.fst (bundle (highWitness i) j) : ℝ) := by exact_mod_cast hb
        unfold value
        linarith [mul_nonneg (hs j) hd]

/-- Exact full-MMS condition for the four independent amplitudes in [0,4]. -/
theorem full_mms_iff (s : Fin 4 → ℝ) (hs : ∀ i, 0 ≤ s i) :
    JointFeasible s 19 ↔ (∃ i, s i = 0) ∨
      (1 ≤ s 0 ∨ 1 ≤ s 1) ∨ ((1:ℝ)/2 ≤ s 2 ∨ (1:ℝ)/2 ≤ s 3) := by
  rw [threshold_iff s hs]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨i,hi⟩
    have hall : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide +kernel
    rcases hall with rfl | rfl | rfl | rfl <;> norm_num [twiceThreshold] at hi
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro ((h|h)|(h|h))
    · exact ⟨0, by norm_num [twiceThreshold]; linarith⟩
    · exact ⟨1, by norm_num [twiceThreshold]; linarith⟩
    · exact ⟨2, by norm_num [twiceThreshold]; linarith⟩
    · exact ⟨3, by norm_num [twiceThreshold]; linarith⟩

#print axioms value_sum
#print axioms item_nonnegative
#print axioms share_feasible_iff
#print axioms full_mms_iff

end CubePhase19
